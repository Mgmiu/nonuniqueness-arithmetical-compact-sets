# A guide to checking Revision 3

[Manuscript](compact_v3.pdf) · [Source](compact_v3.tex) · [中文导读](compact_v3_zh.md) · [Editorial corrections](ERRATA.md) · [Preparation history](PROVENANCE.md)

Each numbered section starts on the page with the same number. The shortest route to the nonuniqueness claim runs through §§1–5. The stronger family construction uses §§6–7.

## Start with the two examples

Take the rules in §2. A leaf labelled 1 costs one, multiplication adds the two costs, and taking a successor adds one. The second model also allows a leaf labelled 17 at cost eight.

1. **Membership.** For a positive triadic rational $n/3^k$, equation (5) asks for some $h\geq 0$ and an expression for $n3^h$ of cost at most $3(k+h)+2$. Compare [`Rep` and `InK`](CompactAudit.lean#L14-L22) with [`stableCriterion`](CompactAudit.lean#L1088).
2. **A witness.** Take $n=17$, $k=2$ and $h=0$. The new leaf has exactly the available cost $3\cdot2+2=8$. Both systems already express 16 at cost eight by multiplying four twos.
3. **An exclusion.** Testing the cost of 17 alone cannot rule out a later witness for $17\cdot3^h$. Read Lemma 5 for the argument covering all shifts. The Lean theorem [`separation`](CompactAudit.lean#L328) states the two membership conclusions together.
4. **The axioms.** Before drawing a conclusion about uniqueness, check why both systems give arithmetical compact sets. This step uses Lemmas 2–3 and Proposition 4. It needs a mathematical review beyond the Lean membership check.

## Compare the text with Lean

All declarations below are in the `CompactAudit` namespace. The links refer to the unchanged Revision 3 source.

| Page | Manuscript | Relevant Lean declarations | What to check by hand |
|---|---|---|---|
| 2 | Stable costs | [`stableExists`, `eventual`, `stableCriterion`](CompactAudit.lean#L1048-L1096) | Identify a witness after a shift with the normalized cost inequality. |
| 3 | Lemma 2 | [`pruning`, `squeeze`](CompactAudit.lean#L974-L1028) | Justify the fixed tree shape after extraction and the passage from ratios to limits. |
| 4 | Lemma 3 and Proposition 4 | [`oneLoss`, `additive`, `modelWitness`, `successorWitness`](CompactAudit.lean#L1128-L1170) | Check compactness, the derived sets, the ordinal blocks and both directions of the finite symmetric difference assertion. |
| 5 | Lemma 5 | [`top_iff`](CompactAudit.lean#L351), [`slice`](CompactAudit.lean#L920) | Match the strict inequality in the upper classification to the separate endpoint $16/9$. |
| 6 | Lemma 6 and Theorem 1 | [`localization`](CompactAudit.lean#L117), [`read`, `inclusion`, `largest`](CompactAudit.lean#L439-L480) | Track which system contains the changed point. The bound depends on both value and cost, as noted in [ERRATA](ERRATA.md). |
| 6 | Corollary 7 | [`commonPrefix`](CompactAudit.lean#L864) | Use zero as a common point to pass to Hausdorff distance, then justify the homeomorphism. |
| 7 | Explicit choice of points | [`treeDigits`](CompactAudit.lean#L574), [`freshAt`](CompactAudit.lean#L674), [`finiteLabels`](CompactAudit.lean#L900) | Match index conventions and check the growth bound for ternary digit sums. |

**Index conventions.** The paper starts the optional choices at 1. Lean uses `Nat` starting at 0, so index $i$ in Lean represents $t_{i+1}$ in the paper. A pair $(m,k)$ in [`Points`](CompactAudit.lean#L790-L797) represents the fraction $m/3^k$. A pair $(m,w)$ in a system instead gives a value and its cost. [`arithmeticSummary`](CompactAudit.lean#L933-L946) collects the arithmetic conclusions for the constructed systems.

## Reproduce the archived checks

Use a fresh clone with Python 3.9 or newer and Lean 4.35.0 available as `lean`. Run from the repository root. The Lean file imports `Std` and the Python files use only the standard library.

```sh
python -I -B -S verify.py
```

The [runner](verify.py) checks the five byte-level SHA-256 digests in the [recorded log](compact_v3_checks.log), reads the [Lean version](lean-toolchain), and compares both programs' output with the recorded lines. The log is a reference for reproducibility. It cannot independently authenticate the files or establish the manuscript's correctness.

To check just the files, or to run each tool separately, use the corresponding command below.

```sh
python -I -B -S verify.py --hashes-only
lean -DwarningAsError=true CompactAudit.lean
python -I -B -S check_compact_v3.py
```

**If a digest differs**, check local edits and line endings first. The [Git attributes](.gitattributes) preserve the original bytes in a fresh checkout, including mixed line endings in the Chinese guide. Keep local changes and compare against a separate fresh clone.

**If output differs**, the runner displays a diff. Check the toolchain version and rerun the failing command separately. An output difference alone does not identify a mathematical error.

## What the finite checks measure

| Check in [the Python script](check_compact_v3.py) | Recorded range | Interpretation |
|---|---|---|
| Deletion identity | 21,098 distinct states counted across sizes 1–10 | Different marked trees can lead to the same state. |
| Two cost algorithms | Every integer from 1 through 200,000 in five systems | One propagates costs by value and the other builds layers by cost. The comparison concerns raw costs. |
| Negative control | 19 at cost 8 | This violates the hypotheses and admits $19/9>2$. Its presence is expected. |
| Inclusion and largest difference | 32 finite models, 1,024 ordered pairs, numerators through 10,000 | Five optional upper points give a finite test. The infinite family in §6 varies points below the fixed upper interval. |

The 19 printed axiom reports cover selected Lean declarations. They do not count every theorem in the file. The topology and ordinal arguments still require independent review.

## Build the manuscript

With pdfLaTeX and the packages listed in [the source](compact_v3.tex) installed, run two passes in a separate build directory. This preserves the archived PDF.

```sh
mkdir build
pdflatex -halt-on-error -output-directory=build compact_v3.tex
pdflatex -halt-on-error -output-directory=build compact_v3.tex
```

The bibliography is included in the source. Build dates and TeX versions can change the PDF hash.
