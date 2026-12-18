/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularExtComplexCoordinates
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.SubcomplexDeterminant
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.DifferentialDeterminantCoordinates
import Mathlib.Tactic

/-! # Determinant of the actual Ext-family complex in fixed coordinates -/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

namespace Quiver.RepSpace.Reduction

attribute [local instance] Fintype.ofFinite

variable {k Q : Type} [Field k] [Finite Q] [Quiver.{0} Q]
variable [∀ i j : Q, Finite (i ⟶ j)]

/-- The fixed square-index identification as an equivalence of actual cochain spaces. -/
def schofieldArrowVertexEquiv {a b : Q → ℕ} (τ : AIdx a b ≃ VIdx a b) :
    ArrowMaps k Q (fun i ↦ Fin (a i) → k) (fun i ↦ Fin (b i) → k) ≃ₗ[k]
      VertexMaps k Q (fun i ↦ Fin (a i) → k) (fun i ↦ Fin (b i) → k) :=
  ((arrowCoords a b k).trans (LinearEquiv.funCongrLeft k k τ.symm)).trans
    (vertexCoords a b k).symm

/-- The ordinary coordinate determinant agrees with the determinant on actual arrow cochains. -/
theorem schofieldDet_eq_arrow_det {a b : Q → ℕ} (τ : AIdx a b ≃ VIdx a b)
    (A : CoordRep k Q a) (B : CoordRep k Q b) :
    schofieldDet τ A B =
      LinearMap.det ((homDifferential A B).comp
        (schofieldArrowVertexEquiv (k := k) τ).toLinearMap) := by
  classical
  rw [schofieldDet_eq_det]
  have h := LinearMap.det_conj ((homDifferential A B).comp
    (schofieldArrowVertexEquiv (k := k) τ).toLinearMap) (arrowCoords a b k)
  rw [← h]
  congr 1
  exact LinearMap.ext fun z ↦ by simp [schofieldArrowVertexEquiv]

variable {e : Q → ℕ} {E : CoordRep k Q e} {T : ∀ v, UniversalProjectiveExtension E v}

namespace PerpendicularBasicPresentation

variable (P : PerpendicularBasicPresentation E T)
variable (hT : ∀ v, Subsingleton (homSpace E (T v).total) ∧
  Subsingleton (extSpace E (T v).total)) {height : Q → ℕ} (hQ : IsAcyclicBy height)

/-- Identity plus the actual quotient perturbation has determinant one in any basis. -/
theorem quotientPerturbation_det {h : P.Vertex → ℕ} (hR : IsAcyclicBy h)
    (x y : P.Vertex → ℕ)
    (X : ArrowMaps k P.Vertex (fun i ↦ Fin (x i) → k) (fun i ↦ Fin (x i) → k))
    (Y : ArrowMaps k P.Vertex (fun i ↦ Fin (y i) → k) (fun i ↦ Fin (y i) → k)) :
    LinearMap.det (LinearMap.id + P.quotientPerturbation hT hQ x y X Y) = 1 := by
  classical
  let c := P.complementCoordinates hT hQ x y
  have hm : LinearMap.toMatrix'
      (c.toLinearMap.comp ((LinearMap.id + P.quotientPerturbation hT hQ x y X Y).comp
        c.symm.toLinearMap)) = 1 + P.quotientPerturbationMatrix hT hQ x y X Y := by
    have hadd : c.toLinearMap.comp
        ((LinearMap.id + P.quotientPerturbation hT hQ x y X Y).comp c.symm.toLinearMap) =
        LinearMap.id + c.toLinearMap.comp
          ((P.quotientPerturbation hT hQ x y X Y).comp c.symm.toLinearMap) := by
      refine LinearMap.ext fun z ↦ ?_
      change c (c.symm z + P.quotientPerturbation hT hQ x y X Y (c.symm z)) =
        z + c (P.quotientPerturbation hT hQ x y X Y (c.symm z))
      exact (c.map_add' _ _).trans (congrArg
        (fun w : P.ComplementIndex hT hQ x y → k ↦
          w + c (P.quotientPerturbation hT hQ x y X Y (c.symm z)))
        (c.apply_symm_apply z))
    rw [hadd, map_add, LinearMap.toMatrix'_id]
    rfl
  rw [← LinearMap.det_conj (LinearMap.id + P.quotientPerturbation hT hQ x y X Y) c,
    ← LinearMap.det_toMatrix', hm]
  exact P.quotientPerturbationMatrix_det hT hQ hR x y X Y

/-- In the fixed coordinates the old complex contributes exactly the ordinary new determinant. -/
theorem extComplexDeterminant {h : P.Vertex → ℕ} (hR : IsAcyclicBy h)
    (x y : P.Vertex → ℕ) (τ : AIdx x y ≃ VIdx x y)
    (X : ArrowMaps k P.Vertex (fun i ↦ Fin (x i) → k) (fun i ↦ Fin (x i) → k))
    (Y : ArrowMaps k P.Vertex (fun i ↦ Fin (y i) → k) (fun i ↦ Fin (y i) → k)) :
    LinearMap.det ((P.extComplexDifferential hT hQ x y X Y).comp
      ((schofieldArrowVertexEquiv (k := k) τ).prodCongr
        (LinearEquiv.refl k (P.semisimpleComplement hT hQ x y))).toLinearMap) =
      schofieldDet τ X Y := by
  classical
  rw [LinearMap.det_of_subcomplex _
    ((homDifferential X Y).comp (schofieldArrowVertexEquiv (k := k) τ).toLinearMap)
    (LinearMap.id + P.quotientPerturbation hT hQ x y X Y)]
  · rw [P.quotientPerturbation_det hT hQ hR, mul_one, ← schofieldDet_eq_arrow_det]
  · intro f
    exact P.extComplexDifferential_left hT hQ x y X Y (schofieldArrowVertexEquiv τ f)
  · intro z
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.prodCongr_apply,
      map_zero, LinearEquiv.refl_apply, LinearMap.add_apply, LinearMap.id_apply] using
        P.extComplexDifferential_right hT hQ x y X Y z

end PerpendicularBasicPresentation

end Quiver.RepSpace.Reduction
