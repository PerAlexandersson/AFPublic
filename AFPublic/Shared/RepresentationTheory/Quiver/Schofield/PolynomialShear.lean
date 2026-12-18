/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.SplitGauge
public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.EquivariantSlice
public import AFPublic.Shared.RingTheory.MvPolynomial.PolynomialFamily
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! # Polynomiality of the lower shear -/

public section

noncomputable section

namespace Quiver.RepSpace

open MvPolynomial

variable {Q : Type} [Quiver.{0} Q] {b : Q → ℕ} {A : CoordRep ℂ Q b} {β : Type}

theorem exists_slicePoint {B : (β → ℂ) → CoordRep ℂ Q b} (h : IsPolynomialFamily B) :
    ∃ F : RepVar b → MvPolynomial β ℂ, ∀ x, slicePoint F x = B x := by
  let L : CoordRep ℂ Q b →ₗ[ℂ] (RepVar b → ℂ) := (arrowCoords b b ℂ).toLinearMap
  choose F hF using fun i => h ((LinearMap.proj i).comp L)
  refine ⟨F, fun x => ?_⟩
  exact (arrowCoords b b ℂ).symm_apply_eq.mpr (funext fun i => hF i x)

namespace Subrep.VertexSplitting

variable {K : Subrep A} (s : K.VertexSplitting)

private def offDiag (r : K.Shear) (i : Q) : Module.End ℂ (Fin (b i) → ℂ) :=
  ((s.e i).toLinearMap.comp (LinearMap.inr ℂ _ _)).comp
    ((r i).comp ((LinearMap.fst ℂ _ _).comp (s.e i).symm.toLinearMap))

private theorem shear_add (r : K.Shear) (i : Q) (v : Fin (b i) → ℂ) :
    s.shear r i v = v + s.offDiag r i v := by
  obtain ⟨⟨x, y⟩, rfl⟩ := (s.e i).surjective v
  rw [shear_apply]
  simp [offDiag, ← map_add]

private theorem shear_sub (r : K.Shear) (i : Q) (v : Fin (b i) → ℂ) :
    (s.shear r i).symm v = v - s.offDiag r i v := by
  obtain ⟨⟨x, y⟩, rfl⟩ := (s.e i).surjective v
  rw [shear_inv_apply]
  simp [offDiag, ← map_sub]

private def post : K.Shear →ₗ[ℂ] CoordRep ℂ Q b →ₗ[ℂ] CoordRep ℂ Q b := by
  refine LinearMap.mk₂ ℂ (fun r B i j a => (s.offDiag r j).comp (B i j a)) ?_ ?_ ?_ ?_
  all_goals
    intros
    refine RepSpace.ext fun i j a ↦ LinearMap.ext fun v ↦ ?_
    simp only [RepSpace.add_apply, RepSpace.smul_apply, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.comp_apply, offDiag, Pi.add_apply, Pi.smul_apply,
      map_add, map_smul]
    rfl

private def pre : K.Shear →ₗ[ℂ] CoordRep ℂ Q b →ₗ[ℂ] CoordRep ℂ Q b := by
  refine LinearMap.mk₂ ℂ (fun r B i j a => (B i j a).comp (s.offDiag r i)) ?_ ?_ ?_ ?_
  all_goals
    intros
    refine RepSpace.ext fun i j a ↦ LinearMap.ext fun v ↦ ?_
    simp only [RepSpace.add_apply, RepSpace.smul_apply, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.comp_apply, offDiag, Pi.add_apply, Pi.smul_apply,
      map_add, map_smul]
    rfl

/-- A polynomial representation remains polynomial after a polynomial shear. -/
theorem polynomial_shear [Finite Q] {r : (β → ℂ) → K.Shear} {B : (β → ℂ) → CoordRep ℂ Q b}
    (hr : IsPolynomialFamily r) (hB : IsPolynomialFamily B) :
    IsPolynomialFamily (fun x => s.shear (r x) • B x) := by
  let C := fun x => B x - s.pre (r x) (B x)
  have hc : IsPolynomialFamily C := hB.sub (hr.bilinear hB s.pre)
  have he : (fun x => s.shear (r x) • B x) = fun x => C x + s.post (r x) (C x) := by
    funext x
    refine RepSpace.ext fun i j a ↦ LinearMap.ext fun v ↦ ?_
    simp only [gaugeSmul_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, shear_add,
      shear_sub, map_sub, C, RepSpace.sub_apply, RepSpace.add_apply, LinearMap.add_apply,
      LinearMap.sub_apply]
    rw [add_sub_add_comm]
    rfl
  rw [he]
  exact hc.add (hr.bilinear hc s.post)

end Subrep.VertexSplitting
end Quiver.RepSpace
