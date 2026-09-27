# Determinants and unstable cores in sequential distributive phosphorylation

Vassena and Stadler ([arXiv:2308.11486v3](https://arxiv.org/abs/2308.11486v3), Supplementary Example D) conjectured that sequential distributive phosphorylation cycles have only unstable-positive cores and that every invertible child-selection matrix has determinant of absolute value one. We prove the determinant assertion and refute the restriction to unstable-positive cores. In the n-site cycle, every child-selection matrix has determinant 0, 1 or -1. For every n >= 3, a six-species child-selection matrix is minimally Hurwitz-unstable and has determinant 1, giving an unstable-negative core. For every n >= 2, there is an unstable-positive core on 2n+1 species, so their sizes are unbounded; every proper principal submatrix remains nonunstable under every positive column scaling. For every n >= 3, there is also a five-species D-unstable core: a positive column scaling makes it unstable, while every proper principal submatrix remains nonunstable under all such scalings.

[Challenge](../../Registry/P038/Challenge.lean) · [Solution](../../Registry/P038/Solution.lean) · [Comparator](comparator.json) · [Manuscript](../../papers/P038/paper.pdf) · [Metadata](formalization.yaml) · [Theorem correspondence](CLAIM-EVIDENCE.md)

## Verification

The three selected theorems passed exact statement comparison and verification by con-ron, NanoDa and the Lean kernel on Lean 4.35.0-rc2. [Verification report](../../preparation/verification/P038-release-candidate-run/result.json).
