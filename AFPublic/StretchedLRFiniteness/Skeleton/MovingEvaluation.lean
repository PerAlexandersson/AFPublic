/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.ResidueCycleRelations
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableRaySchofieldLocalization

/-! # Evaluation of residue matrices on the moving support -/

public section

namespace StretchedLRFiniteness.Skeleton.TestDecomposition

open Quiver Quiver.RepSpace Quiver.RepSpace.Reduction MvPolynomial

variable {p : Pair} (D : TestDecomposition p) {F R α : Type}
  [Field F] [Algebra ℂ F] [CommRing R] (i : Fin D.count)
  (U : CoordRep F p.quiver.Vertex (D.dimension i)) (d : RepVar (D.dimension i) → α)
  (ρ : MvPolynomial (RepVar p.target) F →+* R)
  (φ : MvPolynomial α (TargetFunctionField p.target) →+* R)
  (ht : ∀ a : MvPolynomial (RepVar p.target) ℂ,
    φ (C (algebraMap (MvPolynomial (RepVar p.target) ℂ) _ a)) = ρ (map (algebraMap ℂ F) a))
  (hu : ∀ l, φ (X (d l)) = ρ (C (arrowCoords _ _ F U l)))

include ht hu

private theorem specialize_joint
    (a : MvPolynomial (RepVar (D.dimension i) ⊕ RepVar p.target) ℂ) :
    φ (rename d (atGenericTarget a)) =
      ρ (eval₂Hom (C.comp (algebraMap ℂ F))
        (Sum.elim (fun l ↦ C (arrowCoords _ _ F U l)) X) a) := by
  let B := MvPolynomial (RepVar p.target) ℂ
  let L := TargetFunctionField p.target
  let W := MvPolynomial (RepVar (D.dimension i)) L
  let η : MvPolynomial (RepVar (D.dimension i) ⊕ RepVar p.target) ℂ →+* W :=
    eval₂Hom (algebraMap ℂ W) (Sum.elim X (fun j ↦ C (algebraMap B L (X j))))
  let ψ : MvPolynomial (RepVar (D.dimension i) ⊕ RepVar p.target) ℂ →+*
      MvPolynomial (RepVar p.target) F :=
    eval₂Hom (C.comp (algebraMap ℂ F)) (Sum.elim (fun l ↦ C (arrowCoords _ _ F U l)) X)
  have hc : algebraMap ℂ W = (C (σ := RepVar (D.dimension i))).comp
      ((algebraMap B L).comp (C (σ := RepVar p.target))) := by
    rw [IsScalarTower.algebraMap_eq ℂ L W, IsScalarTower.algebraMap_eq ℂ B L]
    rfl
  have he : φ.comp ((rename d).toRingHom.comp η) = ρ.comp ψ := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change φ (rename d (η (C c))) = ρ (ψ (C c))
      simp only [η, ψ, eval₂Hom_C, hc, RingHom.comp_apply, rename_C]
      simpa only [map_C] using ht (C c)
    · rintro (l | j)
      · change φ (rename d (η (X (.inl l)))) = ρ (ψ (X (.inl l)))
        simpa only [η, ψ, eval₂Hom_X', Sum.elim_inl, rename_X] using hu l
      · change φ (rename d (η (X (.inr j)))) = ρ (ψ (X (.inr j)))
        simpa only [η, ψ, eval₂Hom_X', Sum.elim_inr, rename_C, map_X] using ht (X j)
  exact DFunLike.congr_fun he a

/-- Source factors become their scalar source evaluations under the moving specialization. -/
theorem map_source_factor_of_specialization (a : MvPolynomial (RepVar (D.dimension i)) ℂ) :
    φ (rename d (atGenericTarget (rename Sum.inl a :
      MvPolynomial (RepVar (D.dimension i) ⊕ RepVar p.target) ℂ))) =
      ρ (C (aeval (arrowCoords _ _ F U) a)) := by
  rw [specialize_joint D i U d ρ φ ht hu, eval₂Hom_rename, aeval_eq_eval₂Hom]
  congr 1
  exact (map_eval₂Hom (algebraMap ℂ F) (arrowCoords _ _ F U) C a).symm

/-- The residue matrix specializes to the Schofield matrix with the prescribed source. -/
theorem map_residueTestMatrix_of_specialization :
    ((D.residueTestMatrix i).map (rename d)).map φ =
      (rightSchofieldMatrix (D.test i).indexing U).map ρ := by
  ext r c
  change φ (rename d (atGenericTarget (map (Int.castRingHom ℂ)
    (diffMatrixPoly (D.dimension i) p.target r ((D.test i).indexing c))))) = _
  rw [specialize_joint D i U d ρ φ ht hu, eval₂Hom_map_hom,
    show (C.comp (algebraMap ℂ F)).comp (Int.castRingHom ℂ) =
      Int.castRingHom (MvPolynomial (RepVar p.target) F) from RingHom.ext_int _ _]
  rfl

end StretchedLRFiniteness.Skeleton.TestDecomposition
