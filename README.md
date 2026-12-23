# Nonuniqueness of arithmetical self-similar compact sets

**Xiangpeng Zhu** · Research draft · Revision 3 · 22 December 2026

[Read the paper (7 pages)](compact_v3.pdf) · [Download PDF](https://raw.githubusercontent.com/Mgmiu/nonuniqueness-arithmetical-compact-sets/main/compact_v3.pdf) · [中文导读](compact_v3_zh.md) · [Review guide](REVIEW.md) · [Errata](ERRATA.md)

**Does the largest point determine the whole set?** For arithmetical compact sets of ratio and module three with largest point 2, this draft gives a negative answer. The simplest examples already differ at their second-largest point.

![All points in the interval from 16/9 to 2. Both models contain the endpoints. The model allowing 17 at cost eight also contains 17/9.](assets/upper-slice.svg)

Start with 1 and allow multiplication and the successor operation. In this model the second-largest point is $16/9$. Allowing the constant 17 at cost eight moves it to $17/9$. The extra point has an immediate witness. The harder step is ruling it out in the first model at **every** power-of-three rescaling. See [the two examples](REVIEW.md#start-with-the-two-examples) and [the Lean separation theorem](CompactAudit.lean#L328).

The question comes from [Arias de Reyna, *Arithmetical self-similar compact sets*, INTEGERS 24 (2024), A21, §4](https://math.colgate.edu/~integers/y21/y21.pdf#page=11). Whether the two particular sets compared in §4.2 of that paper coincide remains outside the scope of this draft.

## The stronger result

Choose any finite set $E$ of triadic rationals in $(16/9,2)$. A triadic rational is a fraction with a power of three in the denominator. Theorem 1 constructs one compact set $K_I$ for each subset $I$ of the positive integers, with

$$
K_I \cap [16/9,\infty) = E \cup \{16/9,2\},
\qquad K_I \subseteq K_J \iff I \subseteq J.
$$

Thus even fixing **every point from $16/9$ upwards** leaves continuum many choices. For two different index sets, the first index where they disagree identifies the largest point where the compact sets differ. Corollary 7 shows that this family is homeomorphic to Cantor space in the Hausdorff metric.

## Check the argument

| Goal | Where to start |
|---|---|
| Read the proof | [English manuscript](compact_v3.pdf) · [LaTeX source](compact_v3.tex) · [Two editorial clarifications](ERRATA.md) |
| Compare the proof with Lean | [Section-by-section guide](REVIEW.md#compare-the-text-with-lean) · [Arithmetic summary](CompactAudit.lean#L933-L946) |
| Reproduce the computation | [Python tests](check_compact_v3.py) · [Recorded output and hashes](compact_v3_checks.log) · [Verification runner](verify.py) |
| Assess related work and scope | [Preparation history and references](PROVENANCE.md) · [Citation metadata](CITATION.cff) |

With Python 3.9+ and [Lean 4.35.0](lean-toolchain) installed, run the following from the repository root.

```sh
python -I -B -S verify.py
```

The command checks five SHA-256 digests, runs Lean with warnings treated as errors, and compares 19 axiom reports and the finite test output with the original log. The Python tests compare two raw-cost algorithms through 200,000 in five systems. See [reproduction instructions](REVIEW.md#reproduce-the-archived-checks) for separate commands and [the test ranges](REVIEW.md#what-the-finite-checks-measure) for interpretation.

**Review status.** Lean covers the arithmetic construction and discrete parts of the limit argument. The topology, ordinal blocks and full finite-symmetric-difference argument still require human review. The finite checks alone cannot establish the infinite claims. The draft has not undergone independent peer review, and priority has not been established. OpenAI ChatGPT and Codex contributed substantially to the mathematics, writing, formalization, tests and review. [Full disclosure](PROVENANCE.md).

## 中文阅读入口

[中文导读与证明](compact_v3_zh.md)从两个最大点同为 2 的集合讲起。只增加一条规则，允许用 8 个单位的成本直接写出 17，第二大点就从 $16/9$ 变为 $17/9$。更强的结果是，即使固定从 $16/9$ 起的全部点，仍有连续统多个满足条件的集合。

建议先读导读第 1–3 节，再对照[证明索引](REVIEW.md)和[两处勘误](ERRATA.md)。本文是待独立审阅的研究草稿，Lean 形式化覆盖部分命题。

## Cite this draft

Xiangpeng Zhu (2026). *Nonuniqueness of arithmetical self-similar compact sets*. Research draft, Revision 3. [Repository](https://github.com/Mgmiu/nonuniqueness-arithmetical-compact-sets) · [Citation file](CITATION.cff).
