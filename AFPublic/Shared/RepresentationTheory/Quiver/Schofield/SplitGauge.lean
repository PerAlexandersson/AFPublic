/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.SplitBlocks
public import AFPublic.Shared.RepresentationTheory.Quiver.SchofieldDeterminant.Characters
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! # Scaling and shearing a split representation -/

public section

noncomputable section

namespace Quiver.RepSpace.Subrep.VertexSplitting

open Reduction

variable {Q : Type} [Quiver.{0} Q] {b : Q → ℕ} {A : CoordRep ℂ Q b}
  {K : Subrep A} (s : K.VertexSplitting)

/-- The unit used for the single scaling test. -/
@[expose] def half : ℂˣ := (Units.mk0 2 (by norm_num))⁻¹

@[simp] theorem half_val : (half : ℂ) = 1 / 2 := by simp [half]
@[simp] theorem half_inv_val : ((half⁻¹ : ℂˣ) : ℂ) = 2 := by simp [half]

theorem scale_quadratic (i : Q) (x : Fin (b i) → ℂ) :
    s.scale half i (s.scale half i x) =
      (3 / 2 : ℂ) • s.scale half i x - (1 / 2 : ℂ) • x := by
  obtain ⟨⟨u, v⟩, rfl⟩ := (s.e i).surjective x
  rw [scale_apply, scale_apply, ← map_smul, ← map_smul, ← map_sub, half_val]
  apply congrArg (s.e i)
  apply Prod.ext <;> simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd] <;> module

theorem inverse_quadratic (i : Q) (x : Fin (b i) → ℂ) :
    (s.scale half)⁻¹ i ((s.scale half)⁻¹ i x) =
      (3 : ℂ) • (s.scale half)⁻¹ i x - (2 : ℂ) • x := by
  change (s.scale half i).symm ((s.scale half i).symm x) =
    (3 : ℂ) • (s.scale half i).symm x - (2 : ℂ) • x
  obtain ⟨⟨u, v⟩, rfl⟩ := (s.e i).surjective x
  rw [scale_inv_apply, scale_inv_apply, ← map_smul, ← map_smul, ← map_sub, half_inv_val]
  apply congrArg (s.e i)
  apply Prod.ext <;> simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd] <;> module

private def lower {E F : Type} [AddCommGroup E] [AddCommGroup F] [Module ℂ E] [Module ℂ F]
    (r : E →ₗ[ℂ] F) : (E × F) ≃ₗ[ℂ] (E × F) where
  toFun x := (x.1, x.2 + r x.1)
  invFun x := (x.1, x.2 - r x.1)
  left_inv x := by simp
  right_inv x := by simp
  map_add' x y := by simp [add_add_add_comm]
  map_smul' c x := by simp [smul_add]

/-- Lower unipotent shear by a family of vertex maps. -/
def shear (r : K.Shear) : GaugeGroup ℂ Q (fun i => Fin (b i) → ℂ) :=
  fun i => ((s.e i).symm.trans (lower (r i))).trans (s.e i)

theorem shear_apply (r : K.Shear) (i : Q) (x : K.TopSpace i) (y : K.BottomSpace i) :
    s.shear r i (s.e i (x, y)) = s.e i (x, y + r i x) := by
  simp only [shear, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  rfl

theorem shear_inv_apply (r : K.Shear) (i : Q) (x : K.TopSpace i) (y : K.BottomSpace i) :
    (s.shear r i).symm (s.e i (x, y)) = s.e i (x, y - r i x) := by
  apply (s.shear r i).injective
  rw [LinearEquiv.apply_symm_apply, shear_apply, sub_add_cancel]

/-- The determinant is one since the shear is conjugate to its square. -/
theorem det_shear (r : K.Shear) (i : Q) : LinearEquiv.det (s.shear r i) = 1 := by
  let L := s.shear r i
  let D := s.scale half i
  have he : D * L = L * L * D := by
    refine LinearEquiv.ext fun x ↦ ?_
    obtain ⟨⟨u, v⟩, rfl⟩ := (s.e i).surjective x
    simp only [D, L, mul_apply_eq_comp, shear_apply, scale_apply, map_smul, half_val]
    congr 2
    module
  have hd := congrArg LinearEquiv.det he
  rw [map_mul, map_mul, map_mul, mul_comm _ (LinearEquiv.det D)] at hd
  have h := mul_left_cancel hd
  exact mul_left_cancel (h.symm.trans (mul_one _).symm)

/-- At the split point every shear is a pure lower coboundary. -/
theorem shear_diagonal (r : K.Shear) :
    s.shear r • s.assemble (K.diagonal, 0, 0) =
      s.assemble (K.diagonal, 0, -homDifferential K.restrict K.quotient r) := by
  refine s.ext fun i j a x y ↦ ?_
  rw [gaugeSmul_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.coe_coe, shear_inv_apply, assemble_apply,
    shear_apply, assemble_apply]
  simp [diagonal]
  abel

theorem det_scale (c : ℂˣ) (i : Q) :
    LinearEquiv.det (s.scale c i) = c ^ K.dimensionVector i := by
  rw [scale, LinearEquiv.det_conj]
  apply Units.ext
  rw [LinearEquiv.coe_det]
  change LinearMap.det (((c : ℂ) • LinearMap.id : K.TopSpace i →ₗ[ℂ] K.TopSpace i).prodMap
    (LinearMap.id : K.BottomSpace i →ₗ[ℂ] K.BottomSpace i)) = _
  simp [LinearMap.det_prodMap, LinearMap.det_smul, dimensionVector, TopSpace]

variable [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]

theorem character_shear (a : Q → ℕ) (r : K.Shear) :
    χ_right a (s.shear r) = 1 := by
  simp [χ_right_eq_prod_zpow, det_shear]

theorem character_scale (a : Q → ℕ) :
    χ_right a (s.scale half) = (2 : ℂ) ^ weight (coordLeftEulerWeight a) K.dimensionVector := by
  classical
  have h (t : Finset Q) (f : Q → ℤ) :
      (2 : ℂ) ^ (∑ i ∈ t, f i) = ∏ i ∈ t, (2 : ℂ) ^ f i := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert i t hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi,
        zpow_add₀ (by norm_num : (2 : ℂ) ≠ 0), ih]
  rw [χ_right_eq_prod_zpow, weight, h, ← Units.coeHom_apply, map_prod]
  simp only [Units.coeHom_apply]
  apply Finset.prod_congr rfl
  intro i _
  rw [det_scale, Units.val_zpow_eq_zpow_val, Units.val_pow_eq_pow_val, half_val, one_div,
    inv_pow, ← zpow_natCast, ← zpow_neg, ← zpow_mul]
  congr 1
  unfold coordLeftEulerWeight
  ring

end Quiver.RepSpace.Subrep.VertexSplitting
