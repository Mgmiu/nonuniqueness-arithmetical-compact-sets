# Nonuniqueness of arithmetical self-similar compact sets

**Xiangpeng Zhu** — Beijing Institute of Technology

Research draft and reproducible verification materials, maintained by [Mgmiu](https://github.com/Mgmiu).

The manuscript constructs a family of arithmetical compact sets of ratio and module three, all with largest element two. For every finite set of triadic rationals in (16/9, 2), the construction prescribes exactly those points in that interval. The family is indexed by subsets of the positive integers, and inclusion of compact sets agrees exactly with inclusion of the index sets.

This addresses the abstract uniqueness question in [Arias de Reyna, *Arithmetical self-similar compact sets*, INTEGERS 24 (2024), A21, Section 4](https://math.colgate.edu/~integers/y21/y21.pdf#page=11). The two specific sets compared in that paper's Section 4.2 have not been separated here.

| File | Contents |
|---|---|
| [compact_v3.pdf](compact_v3.pdf) | English manuscript, Revision 3 |
| [compact_v3.tex](compact_v3.tex) | LaTeX source |
| [compact_v3_zh.md](compact_v3_zh.md) | Chinese explanation and proof guide |
| [CompactAudit.lean](CompactAudit.lean) | Lean proofs of the arithmetic construction and discrete parts of the limit argument |
| [check_compact_v3.py](check_compact_v3.py) | Finite checks using two cost algorithms |
| [compact_v3_checks.log](compact_v3_checks.log) | Recorded verification output and SHA-256 checksums |
| [PROVENANCE.md](PROVENANCE.md) | Preparation history, verification scope, and related work |
| [ERRATA.md](ERRATA.md) | Two editorial clarifications for Revision 3 |
| [CITATION.cff](CITATION.cff) | Author, affiliation and citation metadata |

The draft and supporting files were prepared with substantial assistance from OpenAI ChatGPT and Codex, including mathematical arguments, exposition, code, and review. Independent peer review has not been obtained. The accompanying Lean file verifies specific statements. The full manuscript, including its topology and ordinal arguments, has not been formalized. Public literature searches have not established exhaustive priority.

With Lean 4.35.0 installed, run

```sh
lean -DwarningAsError=true CompactAudit.lean
```

The proof imports only Lean's standard library. Its final commands print the axiom dependencies of 19 selected theorems. The recorded run contains no placeholder proof axioms.

With Python 3.9 or later, run

```sh
python -I -B -S check_compact_v3.py
```

The script uses only the standard library. It compares raw costs through 200,000 in five example systems, including one negative control, and checks finite deletion and inclusion examples. Finite tests alone do not prove stabilization or infinite statements.

中文读者可以先阅读[中文导读](compact_v3_zh.md)。当前版本是待独立审阅的研究草稿。Lean 验证覆盖具体命题，全文尚未完全形式化。相关方法已有前例，贡献边界和两处编辑修正见配套说明。
