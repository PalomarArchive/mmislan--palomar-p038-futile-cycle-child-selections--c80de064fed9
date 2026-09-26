import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.DeriveFintype

/-!
# Futile-cycle child determinants and unstable cores
Literature problem 18: determinant classification and the structural split
between positive and negative unstable cores. All child selections retain their
literal reaction ownership. The boundedness claim concerns actual species
counts, not templates modulo contraction. Right diagonal scalings are positive.
The manuscript's exact count of two unstable roots is outside this formal scope.
-/

namespace DUnstableCores
variable {ι : Type*}
def rightScale (A : Matrix ι ι ℝ) (d : ι → ℝ) : Matrix ι ι ℝ :=
  fun i j => A i j * d j

def complexify (A : Matrix ι ι ℝ) : Matrix ι ι ℂ :=
  fun i j => (A i j : ℂ)

def HasEigenpair [Fintype ι] (A : Matrix ι ι ℝ) (lam : ℂ) (v : ι → ℂ) : Prop :=
  v ≠ 0 ∧ ∀ i, Matrix.mulVec (complexify A) v i = lam * v i

def HurwitzUnstable [Fintype ι] (A : Matrix ι ι ℝ) : Prop :=
  ∃ lam : ℂ, ∃ v : ι → ℂ, 0 < lam.re ∧ HasEigenpair A lam v

def HurwitzNonpositive [Fintype ι] (A : Matrix ι ι ℝ) : Prop :=
  ¬ HurwitzUnstable A

def DUnstable [Fintype ι] (A : Matrix ι ι ℝ) : Prop :=
  ∃ d : ι → ℝ, (∀ i, 0 < d i) ∧ HurwitzUnstable (rightScale A d)

def DNonUnstable [Fintype ι] (A : Matrix ι ι ℝ) : Prop :=
  ∀ d : ι → ℝ, (∀ i, 0 < d i) → HurwitzNonpositive (rightScale A d)

end DUnstableCores

namespace FutileCycle

/-- Disjoint substrate, enzyme and intermediate roles. -/
abbrev Species (S E C : Type*) := S ⊕ (E ⊕ C)

inductive Direction
  | bind | unbind | convert
  deriving DecidableEq

abbrev Reaction (C : Type*) := C × Direction

structure ConversionSystem (S E C : Type*) where
  input : C → S
  output : C → S
  enzyme : C → E

section
variable {S E C : Type*} [DecidableEq S] [DecidableEq E] [DecidableEq C]

def reactant (N : ConversionSystem S E C) (x : Species S E C)
    (r : Reaction C) : ℤ :=
  match r.2 with
  | .bind => if x = .inl (N.input r.1) ∨ x = .inr (.inl (N.enzyme r.1)) then 1 else 0
  | .unbind | .convert => if x = .inr (.inr r.1) then 1 else 0

def product (N : ConversionSystem S E C) (x : Species S E C)
    (r : Reaction C) : ℤ :=
  match r.2 with
  | .bind => if x = .inr (.inr r.1) then 1 else 0
  | .unbind => if x = .inl (N.input r.1) ∨ x = .inr (.inl (N.enzyme r.1)) then 1 else 0
  | .convert => if x = .inl (N.output r.1) ∨ x = .inr (.inl (N.enzyme r.1)) then 1 else 0

def stoich (N : ConversionSystem S E C) (x : Species S E C)
    (r : Reaction C) : ℤ := product N x r - reactant N x r

/-- The owner fixes the reaction column; no independent column permutation. -/
structure Child (N : ConversionSystem S E C) (I : Type*) where
  species : I → Species S E C
  species_injective : Function.Injective species
  reaction : I → Reaction C
  reaction_injective : Function.Injective reaction
  supported : ∀ i, 0 < reactant N (species i) (reaction i)

def Child.matrix {N : ConversionSystem S E C} {I : Type*} (J : Child N I) :
    Matrix I I ℤ := fun i j => stoich N (J.species i) (J.reaction j)

def futile (n : ℕ) : ConversionSystem (Fin (n+1)) Bool (Bool × Fin n) where
  input c := if c.1 then c.2.succ else c.2.castSucc
  output c := if c.1 then c.2.castSucc else c.2.succ
  enzyme c := c.1

end
open DUnstableCores

def MinimalUnstable {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) : Prop :=
  HurwitzUnstable A ∧ ∀ s : Finset I, s ≠ Finset.univ →
    HurwitzNonpositive (A.submatrix (fun i : s => i.val) (fun i : s => i.val))

abbrev PositiveIndex (n : ℕ) := Fin (2*n-1+1) ⊕ Unit

def DeterminantClaim : Prop := ∀ (n : ℕ) (I : Type) [Fintype I] [DecidableEq I]
    (J : Child (futile n) I), J.matrix.det=0 ∨ J.matrix.det=1 ∨ J.matrix.det = -1

def AllPositiveClaim : Prop := ∀ (n : ℕ) (I : Type) [Fintype I] [DecidableEq I]
    (J : Child (futile n) I),
    MinimalUnstable (J.matrix.map (fun x : ℤ => (x:ℝ))) →
    J.matrix.det=(-1)^(Fintype.card I-1)

def BoundedPositiveClaim (B : ℕ) : Prop :=
  ∀ (n : ℕ) (I : Type) [Fintype I] [DecidableEq I] (J : Child (futile n) I),
    MinimalUnstable (J.matrix.map (fun x : ℤ => (x:ℝ))) →
    J.matrix.det=(-1)^(Fintype.card I-1) → Fintype.card I ≤ B

theorem resolution :
    DeterminantClaim ∧
    (∀ n, 3 ≤ n → ∃ J : Child (futile n) (Fin 6), J.matrix.det=1 ∧
      MinimalUnstable (J.matrix.map (fun x : ℤ => (x:ℝ)))) ∧
    (∀ n, 2 ≤ n → ∃ J : Child (futile n) (PositiveIndex n), J.matrix.det=1 ∧
      MinimalUnstable (J.matrix.map (fun x : ℤ => (x:ℝ)))) ∧
    ¬AllPositiveClaim ∧ (∀ B, ¬BoundedPositiveClaim B) := by
  sorry

theorem positive_core_all_n (n : ℕ) (hn : 2 ≤ n) :
    ∃ J : Child (futile n) (PositiveIndex n),
      J.matrix.det=1 ∧ MinimalUnstable (J.matrix.map (fun x : ℤ => (x:ℝ))) ∧
      ∀ (s : Finset (PositiveIndex n)), s ≠ Finset.univ →
        DUnstableCores.DNonUnstable ((J.matrix.map (fun x : ℤ => (x:ℝ))).submatrix
          (fun i : s => i.val) (fun i : s => i.val)) := by
  sorry

theorem negativeFive_core_all_n (n : ℕ) (hn : 3 ≤ n) :
    ∃ J : Child (futile n) (Fin 5),
      DUnstable (J.matrix.map (fun x : ℤ => (x:ℝ))) ∧
      ∀ s : Finset (Fin 5), s ≠ Finset.univ →
        DNonUnstable ((J.matrix.map (fun x : ℤ => (x:ℝ))).submatrix
          (fun i : s => i.val) (fun i : s => i.val)) := by
  sorry

end FutileCycle
