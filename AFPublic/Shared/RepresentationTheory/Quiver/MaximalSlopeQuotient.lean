/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.MaximalSlope
public import AFPublic.Shared.RepresentationTheory.Quiver.SubrepCorrespondence
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

/-! # Strict quotient slopes and vanishing of the actual Hom space -/

public section

noncomputable section

namespace Quiver.RepSpace

variable {k Q : Type*} [Field k] [Fintype Q] [Quiver Q]
  {V : Q → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
  [∀ i, FiniteDimensional k (V i)] {A : RepSpace k Q V} {θ : Q → ℤ}

namespace Subrep

omit [∀ i, FiniteDimensional k (V i)] in
theorem slopeDegree_ofRestrict (K : Subrep A) (L : Subrep K.restrict) :
    (K.ofRestrict L).slopeDegree θ = L.slopeDegree θ := by
  rw [slopeDegree, dimensionVector_ofRestrict]
  rfl

theorem slopeDegree_quotientPreimage (K : Subrep A) (L : Subrep K.quotient) :
    (K.quotientPreimage L).slopeDegree θ = K.slopeDegree θ + L.slopeDegree θ := by
  simp only [slopeDegree, weight, dimensionVector_quotientPreimage, Nat.cast_add,
    mul_add, Finset.sum_add_distrib, Int.cast_add]

end Subrep

namespace MaximalSlopeSubrep

variable (E : MaximalSlopeSubrep θ A)

/-- Every subobject of the chosen block satisfies the same slope bound. -/
theorem restriction_bound (L : Subrep E.subrep.restrict) :
    L.slopeDegree θ ≤ E.slope * L.totalDimension := by
  simpa only [Subrep.slopeDegree_ofRestrict, Subrep.totalDimension_ofRestrict]
    using E.bound (E.subrep.ofRestrict L)

/-- Non-strict inequality follows directly by lifting to the ambient representation. -/
theorem quotient_bound (L : Subrep E.subrep.quotient) :
    L.slopeDegree θ ≤ E.slope * L.totalDimension := by
  have h := E.bound (E.subrep.quotientPreimage L)
  rw [Subrep.slopeDegree_quotientPreimage, Subrep.totalDimension_quotientPreimage,
    Nat.cast_add, mul_add, E.degree_eq] at h
  linarith

/-- Equality in the quotient would enlarge the unique largest maximal-slope block. -/
theorem quotient_strict (L : Subrep E.subrep.quotient) (hL : L ≠ ⊥) :
    L.slopeDegree θ < E.slope * L.totalDimension := by
  apply lt_of_le_of_ne (E.quotient_bound L)
  intro heq
  have hp : (E.subrep.quotientPreimage L).slopeDegree θ =
      E.slope * (E.subrep.quotientPreimage L).totalDimension := by
    rw [Subrep.slopeDegree_quotientPreimage, Subrep.totalDimension_quotientPreimage,
      Nat.cast_add, mul_add, E.degree_eq, heq]
  have he : E.subrep.quotientPreimage L = E.subrep :=
    le_antisymm (E.largest hp) (E.subrep.le_quotientPreimage L)
  have hd := E.subrep.totalDimension_quotientPreimage L
  rw [he] at hd
  have hz : L.totalDimension = 0 := by lia
  exact hL (L.totalDimension_eq_zero_iff.mp hz)

/-- The actual quiver Hom space vanishes, not just its predicted Euler dimension. -/
theorem hom_eq_zero (f : homSpace E.subrep.restrict E.subrep.quotient) : f = 0 := by
  classical
  by_contra hf
  have hr : Subrep.range f ≠ ⊥ := by
    intro h
    apply hf
    apply Subtype.ext
    funext i
    exact LinearMap.range_eq_bot.mp (congrArg (fun K : Subrep E.subrep.quotient ↦ K.carrier i) h)
  have hb := E.restriction_bound (Subrep.ker f)
  have hs := E.quotient_strict (Subrep.range f) hr
  have hv (i : Q) :
      (Subrep.range f).dimensionVector i + (Subrep.ker f).dimensionVector i =
        E.subrep.dimensionVector i :=
    LinearMap.finrank_range_add_finrank_ker (f.val i)
  have hm : (Subrep.range f).totalDimension + (Subrep.ker f).totalDimension =
      E.subrep.totalDimension := by
    simp only [Subrep.totalDimension, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ hv i
  have hd : (Subrep.range f).slopeDegree θ + (Subrep.ker f).slopeDegree θ =
      E.subrep.slopeDegree θ := by
    simp only [Subrep.slopeDegree, weight, ← Int.cast_add, ← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [← mul_add, ← Nat.cast_add, hv]
  have he := E.degree_eq
  have hm' := congrArg (fun n : ℕ ↦ E.slope * (n : ℚ)) hm
  push_cast at hm'
  simp only [mul_add] at hm'
  linarith

end MaximalSlopeSubrep
end Quiver.RepSpace
