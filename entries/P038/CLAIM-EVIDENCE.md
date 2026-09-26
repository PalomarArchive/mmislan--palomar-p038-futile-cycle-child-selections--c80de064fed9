# P038: claim-to-evidence correspondence

Source-reading review dated 2026-09-24; target verification completed 2026-09-26.

This is an agent-assisted reading of `Registry/P038/Challenge.lean`, the proof
sources imported by `Registry/P038/Solution.lean`, and the companion manuscript.
It is not an independent human review. Target-toolchain Challenge and Solution
compilation, Comparator comparison, con-ron, NanoDa and Lean default-kernel
checks passed. The exact immutable-candidate receipt is maintained under
`preparation/verification/remaining-submit-ready/`.

## Common setting (Challenge definitions)

`futile n` is the n-site sequential distributive cycle. It has substrates
`Fin (n+1)`, enzymes `Bool` (`false` = kinase, `true` = phosphatase) and
intermediates `Bool × Fin n`. Every intermediate has bind, unbind and convert
reactions, giving `3n+3` species and `6n` reactions. `stoich` is product minus
reactant coefficient. A `Child` on index type `I` consists of injective species
and reaction assignments where each species is a reactant of its own reaction.
Its matrix is `stoich (species i) (reaction j)`, so restrictions are principal.

- `HurwitzUnstable A` means that some complex eigenpair has `0 < re λ`.
  `HurwitzNonpositive` is its negation, so imaginary-axis roots are allowed.
- `MinimalUnstable A` means that `A` itself (unit column rates) is Hurwitz
  unstable and every proper principal submatrix, including the empty one, is
  Hurwitz nonpositive.
- `DUnstable A` means that `A·diag(d)` is Hurwitz unstable for some `d > 0`.
  `DNonUnstable A` means that `A·diag(d)` is Hurwitz nonpositive for every
  `d > 0`. Scaling is on the right (columns).
- `PositiveIndex n = Fin (2n-1+1) ⊕ Unit`. For `n ≥ 2` it has `2n+1` elements
  (`positive_dimension` in the proof source).
- `AllPositiveClaim`: for every `n` and finite `I : Type`, every child with a
  `MinimalUnstable` matrix has `det = (-1)^(|I|-1)`.
- `BoundedPositiveClaim B`: every such child with `det = (-1)^(|I|-1)` has
  `|I| ≤ B`. This concerns literal species counts, not templates modulo
  contraction.

## Selected declarations

| Declaration | Exact formal content | Informal claim | Manuscript | Evidence |
|---|---|---|---|---|
| `FutileCycle.resolution` | A conjunction of five statements. (1) `DeterminantClaim`: for every `n : ℕ` (including `n = 0`), every finite `I : Type` and every child of `futile n`, the determinant is `0`, `1` or `-1`. (2) For every `n ≥ 3` there is a `Fin 6` child with `det = 1` and a `MinimalUnstable` matrix. (3) For every `n ≥ 2` there is a `PositiveIndex n` child with `det = 1` and a `MinimalUnstable` matrix. (4) `¬AllPositiveClaim`. (5) `∀ B, ¬BoundedPositiveClaim B`. | (C2) holds in a strengthened form. (C1) fails: a six-species minimal unstable core has `det = 1 = (-1)^6`, the negative sign, for `n ≥ 3`. Minimal unstable cores with the positive sign have unbounded literal dimension `2n+1`. | Theorems 3.1 (futile-cycle case), 3.2 and 3.3 (existence and determinant); Corollary 3.5 | Target-toolchain build, Comparator and independent-kernel checks passed. The matching historical Lean 4.30.0 receipt is `migration/historical-receipts/b804613b09e644cf4e23.json`; its 29 recorded source hashes match the current proof sources. Recorded axioms: `propext`, `Quot.sound`, `Classical.choice`. |
| `FutileCycle.positive_core_all_n` | For every `n ≥ 2` there is a child `J` of `futile n` on `PositiveIndex n` with `det = 1`, a `MinimalUnstable` matrix, and `DNonUnstable` for every proper principal submatrix. | For `n ≥ 2` the `(2n+1)`-species child is an unstable-positive core at unit rates. Every proper restriction stays nonunstable under every positive column scaling, so the child is also a D-unstable core. | Theorem 3.3 (all-scaling minimality of proper restrictions; Proposition 6.5) | Same target receipt and recorded axioms. |
| `FutileCycle.negativeFive_core_all_n` | For every `n ≥ 3` there is a child `J` of `futile n` on `Fin 5` whose matrix is `DUnstable` and whose proper principal submatrices are all `DNonUnstable`. | A five-species D-unstable core exists for every `n ≥ 3`. | Theorem 3.4 (D-instability and D-nonunstable restrictions) | Same target receipt and recorded axioms. The matching historical Lean 4.30.0 receipt is `migration/historical-receipts/c1fa2398e55d0ff58fcd.json`; its 22 recorded source hashes match the current proof sources. |

The Challenge does not state these companion claims:

- The explicit species/reaction lists (5) and (6).
- Independence of `A-` from `n`.
- `A_2 = S2`.
- The determinant `det B = -1` of the five-core, which fixes its negative sign.
  In the proof, `negativeFive` has determinant `-1`.
- Strict Hurwitz stability of `B` at unit scaling.
- That `A-` is not a D-unstable core.
- That `A_n D` has a positive real eigenvalue for every `D`
  (`positive_all_rates`, not selected).

## Unstable-root counts

`HurwitzUnstable` and `DUnstable` assert that at least one eigenvalue has
positive real part. The selected declarations do not state how many unstable
eigenvalues exist, whether they are real, or whether they form a conjugate pair.
The manuscript's "exactly two eigenvalues in the open right half-plane, a
nonreal conjugate pair" (Theorems 3.2 and 3.4) is an exact Routh computation
outside the formal scope (Remark 3.6, Appendix B).

## Literature correspondence

N. Vassena and P. F. Stadler, *Unstable cores are the source of instability in
chemical reaction networks*, Proceedings of the Royal Society A 480 (2024),
no. 2285, article 20230694, doi:10.1098/rspa.2023.0694; arXiv:2308.11486. The
manuscript bibliography says that version 3 contains the supplementary material.
Supplementary Example D treats the sequential distributive dual futile cycle. Its
conjecture for the n-site cycle, as quoted in the companion manuscript
(Section 2.4), has two parts:

- (C1) Only unstable-positive cores appear, with matrices as S1 = S2 or S3.
- (C2) `|det| = 1` for every invertible child-selection matrix.

The entry proves (C2) for every `futile n`. The manuscript's general
enzyme-conversion-system version is not selected. The entry refutes (C1) at
unit column rates in two ways. For `n ≥ 3` it gives a minimal unstable child with
the negative determinant sign. For `n ≥ 2` it gives minimal unstable children
with the positive sign and unbounded literal dimension. It also exhibits a
five-species D-unstable core for `n ≥ 3`. This review relied on the manuscript's
quotation of Example D and did not read the primary supplement directly.

## Evidence boundary

- Unit-rate versus scaling-invariant cores: the negative-sign refutation of (C1)
  in `resolution` uses `MinimalUnstable` at unit rates. Under a D-unstable-core
  reading of "unstable core", the formal negative witness is the five-species
  core. Its determinant, and hence its negative sign, is not part of
  `negativeFive_core_all_n`. The unbounded positive family is a D-unstable core
  under either reading.
- The unboundedness refutation concerns literal species counts. It does not refute
  a reading of (C1) in terms of templates modulo subdivision or contraction. The
  negative core refutes (C1) independently of that reading.
- Not formalized: exact unstable-root counts, the return equation (Theorem 7.1),
  rate comparisons (Corollaries 7.2 and 7.3), asymptotics of the unit-rate
  eigenvalue (Proposition 7.4), and the saturating-kinetic realization of the
  full network (Proposition 8.1).
- The historical receipts use Lean 4.30.0. Target-toolchain success is established
  separately by the immutable-candidate receipt under
  `preparation/verification/remaining-submit-ready/`.
- `preparation/P038-companion-attribution.json` records only a manuscript
  bibliography regeneration (`refs.bib`, `main.bbl`) replacing author placeholders
  with Michael Mislan. It does not touch Lean sources or theorem statements.
