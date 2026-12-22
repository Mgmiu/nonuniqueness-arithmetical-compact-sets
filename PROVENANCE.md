# Preparation and verification

This repository publishes Revision 3 and its verification files under the GitHub account Mgmiu. The author is Xiangpeng Zhu, Beijing Institute of Technology, matching the author's existing GitHub research note. The public PDF and source add this author and affiliation to the title block and author metadata. The mathematical text is unchanged from the reviewed snapshot. Editorial clarifications are recorded separately in ERRATA.md. The checksums in compact_v3_checks.log identify this public edition. The verification output is retained from the reviewed arithmetic code, which is unchanged.

OpenAI ChatGPT and Codex substantially assisted with the research development, proof writing, exposition, literature comparisons, Lean formalization, Python tests, and repository preparation. The materials have not undergone independent peer review. Publication here does not certify correctness or priority.

The Lean file proves stabilization and the expression criterion for positive triadic points, upper-slice classification, separation of the empty and cost-eight-17 systems, localization of changes, the explicit recursive construction, local finiteness, inclusion, and the largest symmetric-difference point. It also proves discrete pruning statements and a uniform ratio bound used in the paper's limit argument.

The extraction of fixed-shape subsequences, the passage to limits, compactness, derived-set identities, ordinal blocks, and the complete finite-symmetric-difference axiom are argued in the manuscript. Their full combination has not been formalized in Lean.

The Python script checks finite raw expression costs. It provides examples and regression checks. It does not compute all stable costs or prove infinite-order properties.

Related work includes the abstract compact-set framework and Altman's multiplication-and-successor model described in [Arias de Reyna (2024), Sections 2 and 4.2](https://math.colgate.edu/~integers/y21/y21.pdf), bounded-defect representations in [Altman (2016)](https://arxiv.org/abs/1603.06122), the classical finite-symmetric-difference theorem in [Altman and Arias de Reyna, Theorem 5.3](https://arxiv.org/html/2111.00671v6#S5), and the deletion method for addition chains in [Blanchi (2026), Section 2](https://hexagonmath.org/pdf/2612.03038v1).

The manuscript's proposed contribution is a construction with locally finite weighted constants that satisfies the fixed compact-set axioms and allows prescribed upper points and independent choices preserving inclusion. The general ideas of bounded-defect structure, stabilization, and deletion have precedents. The Cantor-space conclusion follows from the construction and its localization estimate.
