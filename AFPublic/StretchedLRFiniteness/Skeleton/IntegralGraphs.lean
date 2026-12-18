/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.BranchSwap
import AFPublic.Shared.RingTheory.MvPolynomial.ShearIntegral
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.UpperTranslation
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.GraphShear
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.ChartSubring
import Mathlib.Tactic

/-!
# Integrality of all conjugate graphs

For `factors-proposition-3`, change the splitting at a marked graph
by one upper triangular matrix entry. A pole in the corresponding
entry of a second graph would contradict its polynomial relation.
-/

public section

namespace StretchedLRFiniteness.Skeleton

open MvPolynomial Quiver.RepSpace

variable {Q : FiniteAcyclicQuiver} {s t : Q.Vertex → ℕ}

local notation "R₀" => MvPolynomial (ChartVar s t) ℂ
local notation "P" => chartPoly s t ℂ

private theorem eval_of_constants {N σ : Type} [Field N] [Algebra ℂ N]
    (p : MvPolynomial σ ℂ →+* N) (hp : ∀ t, p (C t) = algebraMap ℂ N t)
    (f : MvPolynomial σ ℂ) : aeval (p ∘ X) f = p f := by
  have he : (aeval (R := ℂ) (p ∘ X)).toRingHom = p := by
    apply ringHom_ext
    · intro a
      change aeval (p ∘ X) (C a) = _
      rw [aeval_C, hp]
    · intro i
      change aeval (p ∘ X) (X i) = _
      rw [aeval_X]
      rfl
  exact DFunLike.congr_fun he f

private theorem upperShift_critical (ι : AIdx s t ≃ VIdx s t)
    (U : ∀ i, Matrix (Fin (s i)) (Fin (t i)) ℂ) :
    upperShiftEquiv U (criticalEquation ι) = criticalEquation ι := by
  rw [criticalEquation, rename_rename]
  have he : (Sum.inr ∘ diagonalEntry : RepVar s ⊕ RepVar t → ChartVar s t) =
      Sum.elim (fun i ↦ Sum.inr (Sum.inl i)) (fun i ↦ Sum.inr (Sum.inr (Sum.inl i))) := by
    funext j
    cases j <;> rfl
  rw [he, upperShiftEquiv_rename_diagonal]

/-- All solutions over the same ambient representation are integral
at a place with generic reduction on the critical divisor. -/
theorem integral_of_chart (hp : Pair.IsReduced ⟨Q, s, t⟩) (ι : AIdx s t ≃ VIdx s t)
    (hir : Irreducible (determinantPolynomial ι)) {N : Type} [Field N] [Algebra ℂ N]
    (A : Subring N) {K : Type} [Field K] (r : A →+* K)
    (hu : ∀ a, r a ≠ 0 → IsUnit a) (hv : ∀ z : N, z ∈ A ∨ z⁻¹ ∈ A)
    (p : R₀ →+* A) (hx : ∀ t, (p (C t) : N) = algebraMap ℂ N t)
    (hd : ∀ f, r (p f) = 0 ↔ criticalEquation ι ∣ f)
    (y : R₀ →+* N) (hy : ∀ t, y (C t) = algebraMap ℂ N t)
    (he : ∀ j, y (P j) = p (P j)) (f : R₀) : y f ∈ A := by
  classical
  let x := (A.subtype.comp p) ∘ X
  let v := y ∘ X
  have hex (f : R₀) : aeval x f = (p f : N) := eval_of_constants (A.subtype.comp p) hx f
  have hev (f : R₀) : aeval v f = y f := eval_of_constants y hy f
  have hmap : chartMap x = chartMap v := by
    funext j
    rw [← aeval_chartPoly (k := ℂ), ← aeval_chartPoly (k := ℂ), hex, hev, he]
  have hm (j) : chartMap v j ∈ A := by
    rw [← aeval_chartPoly (k := ℂ), hev, he]
    exact (p _).property
  have hC (i : VIdx s t) : v (.inl i) ∈ A := by
    let u : R₀ := X (.inl i)
    let z := y u - (p u : N)
    suffices hz : z ∈ A by
      change y u ∈ A
      exact sub_add_cancel (y u) (p u : N) ▸ A.add_mem hz (p u).property
    obtain ⟨g, hg, hc, _⟩ := critical_divisor_double ι hp hir
    let e := (Fintype.equivOfCardEq (card_chartVar_eq ι)).symm
    apply mem_of_shear P e (independent_chartPoly hp.1.1) _ g hg hc A r hu hv p hx hd u z
    intro a ha
    obtain ⟨U, w, hw, hw'⟩ := exists_chart_shiftUpper_graph_entry
      (chartPtEquiv x) (chartPtEquiv v)
      (by simpa only [Equiv.symm_apply_apply] using hmap) i a
      (by simpa only [Equiv.symm_apply_apply] using! ha)
    refine ⟨upperShiftEquiv U, (aeval (R := ℂ) (chartPtEquiv.symm w)).toRingHom,
      upperShift_critical ι U, upperShiftEquiv_X_inl U i, ?_, ?_, ?_⟩
    · intro b
      exact aeval_C _ _
    · intro j
      change aeval (chartPtEquiv.symm w) (P j) = _
      rw [← hex, aeval_upperShiftEquiv, aeval_chartPoly, aeval_chartPoly]
      exact congrFun hw.symm j
    · change aeval (chartPtEquiv.symm w) (X (.inl i) : R₀) = _
      rw [aeval_X]
      simpa only [Equiv.symm_apply_apply] using! hw'
  have hall := chartCoords_mem_subring A v hm hC
  induction f using MvPolynomial.induction_on with
  | C a => rw [hy, ← hx]; exact (p _).property
  | add a b ha hb => rw [map_add]; exact A.add_mem ha hb
  | mul_X a i ha => rw [map_mul]; exact A.mul_mem ha (hall i)

end StretchedLRFiniteness.Skeleton
