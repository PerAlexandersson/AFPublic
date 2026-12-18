/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.CommonBase
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.MvPolynomial.Funext

/-! # Extending vanishing of a based system -/

public section

noncomputable section

namespace StretchedLRFiniteness.Skeleton

open Quiver Quiver.RepSpace Quiver.RepSpace.Reduction MvPolynomial

/-- Extending coefficients of the target determinant extends the fixed source. -/
theorem map_schofieldPolyRight {k F Q : Type} [Field k] [Field F] [Algebra F k]
    [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] {a b : Q → ℕ}
    (τ : AIdx a b ≃ VIdx a b) (U : CoordRep F Q a) :
    MvPolynomial.map (algebraMap F k) (Reduction.schofieldPolyRight τ U) =
      Reduction.schofieldPolyRight τ
        ((arrowCoords a a k).symm (algebraMap F k ∘ arrowCoords a a F U)) := by
  simp only [Reduction.schofieldPolyRight, MvPolynomial.map_eval₂Hom]
  apply MvPolynomial.eval₂Hom_congr
  · ext t
    simp
  · funext t
    cases t <;> simp [Function.comp_apply]
  · rfl

/-- Vanishing of all complex test sections forces vanishing after any source specialization. -/
theorem TestDecomposition.aeval_eq_zero_of_based {p : Pair} (D : TestDecomposition p)
    {k F : Type} [Field k] [Field F] [Algebra ℂ k] [Algebra F k]
    {B : CoordRep k p.quiver.Vertex p.target} {i : Fin D.count}
    (hi : ∀ f ∈ D.testSections k i, MvPolynomial.eval (arrowCoords p.target p.target k B) f = 0)
    (U : CoordRep F p.quiver.Vertex (D.dimension i)) :
    MvPolynomial.aeval (arrowCoords p.target p.target k B)
      (Reduction.schofieldPolyRight (D.test i).indexing U) = 0 := by
  let a := D.dimension i
  let τ := (D.test i).indexing
  let T : MvPolynomial (RepVar a) k := schofieldPolyLeft τ B
  have hT : T = 0 := by
    apply MvPolynomial.funext_set (fun _ ↦ Set.range (algebraMap ℂ k))
      (fun _ ↦ Set.infinite_range_of_injective (algebraMap ℂ k).injective)
    intro x hx
    choose u hu using fun r ↦ hx r (Set.mem_univ _)
    let U₀ : CoordRep ℂ p.quiver.Vertex a := (arrowCoords a a ℂ).symm u
    let U₁ : CoordRep k p.quiver.Vertex a :=
      (arrowCoords a a k).symm (algebraMap ℂ k ∘ arrowCoords a a ℂ U₀)
    have hU₁ : arrowCoords a a k U₁ = x := by
      simp only [U₁, U₀, LinearEquiv.apply_symm_apply]
      funext t
      exact hu t
    have h₀ := hi (map (algebraMap ℂ k) (targetDeterminant τ U₀)) ⟨U₀, rfl⟩
    change eval _ (map (algebraMap ℂ k) (schofieldPolyRight τ U₀)) = 0 at h₀
    rw [map_schofieldPolyRight] at h₀
    calc
      eval x T = schofieldDet τ U₁ B := by
        rw [← hU₁]
        exact eval_schofieldPolyLeft τ U₁ B
      _ = eval (arrowCoords _ _ k B) (schofieldPolyRight τ U₁) :=
        (eval_schofieldPolyRight τ U₁ B).symm
      _ = eval x 0 := h₀.trans (map_zero (eval x)).symm
  let A : CoordRep k p.quiver.Vertex a :=
    (arrowCoords a a k).symm (algebraMap F k ∘ arrowCoords a a F U)
  rw [aeval_def, eval₂_eq_eval_map, map_schofieldPolyRight]
  calc
    eval (arrowCoords _ _ k B) (schofieldPolyRight τ A) = schofieldDet τ A B :=
      eval_schofieldPolyRight τ A B
    _ = eval (arrowCoords a a k A) T := (eval_schofieldPolyLeft τ A B).symm
    _ = 0 := by rw [hT, map_zero]

end StretchedLRFiniteness.Skeleton
