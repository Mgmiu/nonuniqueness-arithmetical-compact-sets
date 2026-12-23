"""Replay the Revision 3 checks. Requires Python 3.9+ and the pinned Lean toolchain."""
import argparse
import difflib
import hashlib
from pathlib import Path
import re
import subprocess
import sys


ROOT = Path(__file__).resolve().parent
AUDITED = {"CompactAudit.lean", "check_compact_v3.py", "compact_v3.tex",
           "compact_v3.pdf", "compact_v3_zh.md"}


def check_files(lines):
    seen = set()
    for line in lines:
        match = re.fullmatch(r"([a-fA-F0-9]{64})  (.+)", line)
        if not match:
            break
        digest, name = match.groups()
        if name not in AUDITED or name in seen:
            raise ValueError("Unexpected or repeated checksum entry: " + name)
        seen.add(name)
        actual = hashlib.sha256((ROOT / name).read_bytes()).hexdigest()
        if actual != digest.lower():
            raise ValueError("SHA-256 mismatch: " + name +
                             ". Check local edits and line endings. See REVIEW.md.")
    if seen != AUDITED:
        raise ValueError("Missing hashes: " + ", ".join(sorted(AUDITED - seen)))
    print("SHA-256: all five archived files match.", flush=True)


def run(*args):
    result = subprocess.run(args, cwd=ROOT, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, encoding="utf-8", errors="replace")
    if result.returncode:
        raise ValueError(f"{args[0]} exited with {result.returncode}\n{result.stdout}")
    return result.stdout.splitlines()


def compare(log, start, end, observed):
    first = log.index(start) + 1
    expected = log[first:log.index(end, first)]
    if observed != expected:
        delta = difflib.unified_diff(expected, observed, "recorded", "observed", lineterm="")
        raise ValueError("Output differs from Revision 3:\n" + "\n".join(delta))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--hashes-only", action="store_true",
                        help="check the five files without running Lean or finite tests")
    args = parser.parse_args()
    log = (ROOT / "compact_v3_checks.log").read_text(encoding="utf-8").splitlines()
    check_files(log)
    if args.hashes_only:
        return
    version = (ROOT / "lean-toolchain").read_text(encoding="utf-8").strip().split(":v")[-1]
    if not any(f"version {version}," in line for line in run("lean", "--version")):
        raise ValueError("Expected Lean " + version + ". See lean-toolchain.")
    axioms = run("lean", "-DwarningAsError=true", "CompactAudit.lean")
    compare(log, "lean -DwarningAsError=true CompactAudit.lean", "Lean exit 0", axioms)
    if len(axioms) != 19 or any("depends on axioms:" not in s or "sorryAx" in s for s in axioms):
        raise ValueError("Unexpected axiom report.")
    print(f"Lean {version}: 19 axiom reports match.", flush=True)
    finite = run(sys.executable, "-I", "-B", "-S", "check_compact_v3.py")
    compare(log, "python -I -B -S check_compact_v3.py", "Python exit 0", finite)
    print(*finite, sep="\n")
    print("Revision 3 checks reproduced.")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError) as error:
        sys.exit(str(error))
