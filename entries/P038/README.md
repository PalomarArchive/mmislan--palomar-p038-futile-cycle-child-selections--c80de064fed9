# P038: Determinants and unstable cores in sequential distributive phosphorylation

Author: Michael Mislan.

Literature problem numbers: 18.

For every `n`, every child-selection matrix of the n-site sequential distributive
futile cycle has determinant 0, 1 or -1. For `n ≥ 3` the cycle contains a
six-species child that is minimally unstable at unit rates with determinant 1,
the unstable-negative sign. For `n ≥ 2` it contains a `(2n+1)`-species child with
determinant 1, the unstable-positive sign. That child is minimally unstable, and
its proper restrictions stay nonunstable under every positive column scaling.
The Vassena–Stadler determinant assertion therefore holds, while the structural
assertion fails. For `n ≥ 3` there is also a five-species D-unstable core.
"Unstable" means at least one eigenvalue with positive real part. No exact root
count is formalized.

[Companion manuscript](../../papers/P038/paper.pdf) · [Metadata](formalization.yaml) · [Readiness](readiness.json) · [Claim-to-evidence](CLAIM-EVIDENCE.md)

## Candidate declarations for selection review

These are an inventory, not a claim that every declaration will be registered.

- `FutileCycle.allN_child_det`
- `FutileCycle.child_det_bound`
- `FutileCycle.negativeFive_core_all_n`
- `FutileCycle.negativeFive_scaled_unstable`
- `FutileCycle.positive_all_rates`
- `FutileCycle.positive_all_rates_minimal`
- `FutileCycle.resolution`
- `FutileCycle.positive_core_all_n`
- `FutileCycle.negative_core_all_n`

## Statement draft

[Challenge](../../Registry/P038/Challenge.lean) · [Solution](../../Registry/P038/Solution.lean) · [Comparator](comparator.json)

The Challenge and Solution compile on the target toolchain. Comparator, con-ron,
NanoDa and Lean default-kernel verification pass. The selected declarations are:

- `FutileCycle.resolution`
- `FutileCycle.positive_core_all_n`
- `FutileCycle.negativeFive_core_all_n`

## Companion-paper scope

The manuscript's exact Routh root counts, the determinant of the five-species core
and its strict unit-rate stability are not part of the selected statements. The
return equation, rate comparisons, asymptotics and kinetic realization are
conventional. Target-toolchain verification is recorded separately from the
historical Lean 4.30.0 receipts.
## Verification

The three selected theorems passed exact statement comparison and verification by con-ron, NanoDa and the Lean kernel on Lean 4.35.0-rc2. The verification report is in `preparation/verification/P038-release-candidate-run/result.json`.
