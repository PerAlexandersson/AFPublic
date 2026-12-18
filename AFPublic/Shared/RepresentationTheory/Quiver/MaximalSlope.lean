/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.SubrepLattice
public import AFPublic.Shared.RepresentationTheory.Quiver.Stability
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-! # The largest subrepresentation of maximal slope -/

public section

noncomputable section

namespace Quiver.RepSpace

variable {k Q : Type*} [Field k] [Fintype Q] [Quiver Q]
  {V : Q → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
  [∀ i, FiniteDimensional k (V i)] {A : RepSpace k Q V} (θ : Q → ℤ)

/-- Rational degree of the actual invariant subspaces. -/
@[expose]
def Subrep.slopeDegree (K : Subrep A) : ℚ := (weight θ K.dimensionVector : ℚ)

/-- The conventional slope; the zero object's value is zero and is excluded in maxima. -/
@[expose]
def Subrep.slopeRatio (K : Subrep A) : ℚ := K.slopeDegree θ / K.totalDimension

/-- The finite-dimensional numerical key, with the dimension tie-break retained. -/
@[expose]
def dimensionSlopeKey (d : Q → ℕ) : ℚ ×ₗ ℕ :=
  toLex ((weight θ d : ℚ) / (∑ i, d i), ∑ i, d i)

/-- The key of an actual subrepresentation. -/
@[expose]
def Subrep.slopeKey (K : Subrep A) : ℚ ×ₗ ℕ := dimensionSlopeKey θ K.dimensionVector

/-- Maximization uses the actual subobjects. It includes the essential size tie-break. -/
structure MaximalSlopeSubrep (A : RepSpace k Q V) where
  subrep : Subrep A
  nonzero : subrep ≠ ⊥
  maximal : ∀ L : Subrep A, L ≠ ⊥ → L.slopeKey θ ≤ subrep.slopeKey θ

/-- Only finitely many dimension vectors occur, even though subspaces themselves vary. -/
theorem exists_maximalSlopeSubrep (hA : ∃ K : Subrep A, K ≠ ⊥) :
    Nonempty (MaximalSlopeSubrep θ A) := by
  classical
  let D := ∀ i, Fin (Module.finrank k (V i) + 1)
  let dims (d : D) : Q → ℕ := fun i ↦ (d i).val
  let s : Finset D := Finset.univ.filter fun d ↦
    ∃ K : Subrep A, K ≠ ⊥ ∧ K.dimensionVector = dims d
  have hencode (K : Subrep A) (hK : K ≠ ⊥) :
      ∃ d ∈ s, K.dimensionVector = dims d := by
    let d : D := fun i ↦ ⟨K.dimensionVector i,
      Nat.lt_succ_of_le (Submodule.finrank_le (K.carrier i))⟩
    exact ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, K, hK, rfl⟩, rfl⟩
  obtain ⟨K, hK⟩ := hA
  obtain ⟨d₀, hd₀, _⟩ := hencode K hK
  obtain ⟨d, hd, hmax⟩ := s.exists_max_image (fun d ↦ dimensionSlopeKey θ (dims d)) ⟨d₀, hd₀⟩
  obtain ⟨E, hE, hEd⟩ := (Finset.mem_filter.mp hd).2
  refine ⟨⟨E, hE, ?_⟩⟩
  intro L hL
  obtain ⟨dL, hdL, hLd⟩ := hencode L hL
  change dimensionSlopeKey θ L.dimensionVector ≤ dimensionSlopeKey θ E.dimensionVector
  rw [hEd, hLd]
  exact hmax dL hdL

namespace Subrep

omit [∀ i, FiniteDimensional k (V i)] in
@[simp] theorem slopeDegree_bot : slopeDegree θ (⊥ : Subrep A) = 0 := by
  simp [slopeDegree, weight]

/-- Degree is a valuation on actual sums and intersections. -/
theorem slopeDegree_sup_add_inf (K L : Subrep A) :
    (K ⊔ L).slopeDegree θ + (K ⊓ L).slopeDegree θ =
      K.slopeDegree θ + L.slopeDegree θ := by
  simp only [slopeDegree, weight, dimensionVector, sup_carrier, inf_carrier,
    ← Int.cast_add, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_add, ← mul_add, ← Nat.cast_add, ← Nat.cast_add]
  rw [Submodule.finrank_sup_add_finrank_inf_eq]

end Subrep

namespace MaximalSlopeSubrep

variable {θ} (E : MaximalSlopeSubrep θ A)

@[expose]
def slope : ℚ := E.subrep.slopeRatio θ

theorem size_pos : 0 < E.subrep.totalDimension :=
  Nat.pos_of_ne_zero ((E.subrep.totalDimension_eq_zero_iff).not.mpr E.nonzero)

omit [∀ i, FiniteDimensional k (V i)] in
theorem slope_le {L : Subrep A} (hL : L ≠ ⊥) : L.slopeRatio θ ≤ E.slope :=
  Prod.Lex.monotone_fst _ _ (E.maximal L hL)

/-- Division is cleared only for nonzero subobjects; the zero case has degree zero. -/
theorem bound (L : Subrep A) : L.slopeDegree θ ≤ E.slope * L.totalDimension := by
  by_cases hL : L = ⊥
  · subst L
    simp
  have hpos : (0 : ℚ) < L.totalDimension := by
    exact_mod_cast Nat.pos_of_ne_zero ((L.totalDimension_eq_zero_iff).not.mpr hL)
  exact (div_le_iff₀ hpos).mp (E.slope_le hL)

theorem degree_eq : E.subrep.slopeDegree θ = E.slope * E.subrep.totalDimension := by
  have hne : (E.subrep.totalDimension : ℚ) ≠ 0 := by exact_mod_cast E.size_pos.ne'
  exact (div_mul_cancel₀ _ hne).symm

omit [∀ i, FiniteDimensional k (V i)] in
/-- The size tie-break applies at the same maximal slope. -/
theorem size_le_of_slope_eq {L : Subrep A} (hL : L ≠ ⊥)
    (hμ : L.slopeRatio θ = E.slope) : L.totalDimension ≤ E.subrep.totalDimension := by
  rcases Prod.Lex.toLex_le_toLex.mp (E.maximal L hL) with h | h
  · exact False.elim ((ne_of_lt h) hμ)
  · exact h.2

/-- The sum of two maximal-slope objects again has maximal slope. The size
tie-break then forces containment in the chosen actual object. -/
theorem largest {L : Subrep A} (hL : L.slopeDegree θ = E.slope * L.totalDimension) :
    L ≤ E.subrep := by
  have hd := E.subrep.slopeDegree_sup_add_inf θ L
  have hm := congrArg (fun n : ℕ ↦ E.slope * (n : ℚ))
    (E.subrep.totalDimension_sup_add_inf L)
  push_cast at hm
  simp only [mul_add] at hm
  have hsup := E.bound (E.subrep ⊔ L)
  have hinf := E.bound (E.subrep ⊓ L)
  have heq := E.degree_eq
  have hs : (E.subrep ⊔ L).slopeDegree θ = E.slope * (E.subrep ⊔ L).totalDimension := by
    linarith
  have hsize : 0 < (E.subrep ⊔ L).totalDimension :=
    lt_of_lt_of_le E.size_pos (Subrep.totalDimension_mono le_sup_left)
  have hne : E.subrep ⊔ L ≠ ⊥ := by
    intro h
    rw [h, Subrep.totalDimension_bot] at hsize
    exact Nat.not_lt_zero _ hsize
  have hμ : (E.subrep ⊔ L).slopeRatio θ = E.slope :=
    (div_eq_iff (by exact_mod_cast hsize.ne')).mpr hs
  have hle := E.size_le_of_slope_eq hne hμ
  have he : E.subrep ⊔ L = E.subrep :=
    (Subrep.eq_of_le_of_totalDimension_eq le_sup_left
      (Nat.le_antisymm (Subrep.totalDimension_mono le_sup_left) hle)).symm
  exact he ▸ (le_sup_right : L ≤ E.subrep ⊔ L)

/-- The maximizer is unique as an actual family of invariant vertex subspaces. -/
theorem subrep_unique (F : MaximalSlopeSubrep θ A) : E.subrep = F.subrep := by
  have hμ : E.slope = F.slope := le_antisymm (F.slope_le E.nonzero) (E.slope_le F.nonzero)
  apply le_antisymm
  · apply F.largest
    rw [← hμ]
    exact E.degree_eq
  · apply E.largest
    rw [hμ]
    exact F.degree_eq

/-- An unstable representation has strictly positive maximal slope. -/
theorem positive_of_unstable (hA : ¬ IsSemistable θ A) : 0 < E.slope := by
  change ¬ ∀ K : Subrep A, weight θ K.dimensionVector ≤ 0 at hA
  obtain ⟨K, hK⟩ : ∃ K : Subrep A, 0 < weight θ K.dimensionVector := by
    simpa only [not_forall, not_le] using hA
  have hdeg : (0 : ℚ) < K.slopeDegree θ := by
    change (0 : ℚ) < (weight θ K.dimensionVector : ℚ)
    exact_mod_cast hK
  have hb := E.bound K
  have hm : (0 : ℚ) ≤ K.totalDimension := by positivity
  nlinarith

end MaximalSlopeSubrep

/-- Instability supplies a nonzero subobject, without any nonzero ambient hypothesis. -/
theorem exists_maximalSlopeSubrep_of_unstable (hA : ¬ IsSemistable θ A) :
    Nonempty (MaximalSlopeSubrep θ A) := by
  apply exists_maximalSlopeSubrep θ
  change ¬ ∀ K : Subrep A, weight θ K.dimensionVector ≤ 0 at hA
  obtain ⟨K, hK⟩ := not_forall.mp hA
  refine ⟨K, ?_⟩
  intro h
  apply hK
  simp [h, weight]

end Quiver.RepSpace
