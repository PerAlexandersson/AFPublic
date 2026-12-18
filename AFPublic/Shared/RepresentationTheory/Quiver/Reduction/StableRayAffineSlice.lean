/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableRayJets
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.Tactic
public import AFPublic.Shared.RepresentationTheory.Quiver.SchofieldDeterminant
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableRayDegreeBound

/-! # Affine coordinates transverse to the gauge tangent -/

@[expose] public section

noncomputable section

namespace MvPolynomial

variable {k σ ι : Type*} [Field k] [Fintype ι] [DecidableEq ι]

/-- The coordinate polynomials of `x + L(v)`. -/
def affineCoordinates (x : σ → k) (L : (ι → k) →ₗ[k] (σ → k)) :
    σ → MvPolynomial ι k :=
  fun i ↦ C (x i) + ∑ j, C (L (Pi.single j 1) i) * X j

/-- The first jet of an affine coordinate map has the expected linear part. -/
theorem jetEval_affineCoordinates (x : σ → k) (L : (ι → k) →ₗ[k] (σ → k))
    (v : ι → k) (i : σ) :
    jetEval 0 v (affineCoordinates x L i) = (⟨x i, L v i⟩ : DualNumber k) := by
  have hL : L v = ∑ j, v j • L (Pi.single j 1) := by
    calc
      _ = L (∑ j, v j • Pi.single j 1) := by
        congr 1
        simpa only [← Pi.single_smul, smul_eq_mul, mul_one] using
          (Finset.univ_sum_single v).symm
      _ = _ := by rw [map_sum]; simp only [map_smul]
  apply TrivSqZeroExt.ext
  · simp [affineCoordinates, TrivSqZeroExt.fst_sum, TrivSqZeroExt.fst_mul,
      TrivSqZeroExt.algebraMap_eq_inl]
  · simp only [affineCoordinates, map_add, map_sum, map_mul, jetEval_C, jetEval_X,
      TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_sum, DualNumber.snd_mul,
      TrivSqZeroExt.algebraMap_eq_inl, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl,
      DualNumber.fst_firstOrder, DualNumber.snd_firstOrder, Pi.zero_apply,
      mul_zero, zero_add, add_zero]
    rw [hL]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- Affine coordinate polynomials have total degree at most one. -/
theorem totalDegree_affineCoordinates_le (x : σ → k)
    (L : (ι → k) →ₗ[k] (σ → k)) (i : σ) :
    (affineCoordinates x L i).totalDegree ≤ 1 := by
  refine (totalDegree_add _ _).trans (max_le (by simp) (totalDegree_finsetSum_le fun j _ ↦ ?_))
  exact (totalDegree_mul _ _).trans (by simp)

end MvPolynomial

namespace Quiver.RepSpace.Reduction

open Module

variable {k : Type*} {Q : Type} [Field k] [Finite Q] [Quiver Q]
variable [∀ i j : Q, Finite (i ⟶ j)]

/-- A linear slice of the representation space with one coordinate per cokernel
basis vector. Its sum with the infinitesimal gauge image is the whole space. -/
theorem exists_transverse_linearSlice {b : Q → ℕ} (B : CoordRep k Q b) :
    ∃ L : (Fin (finrank k (extSpace B B)) → k) →ₗ[k] (RepVar b → k),
      ∀ v : RepVar b → k, ∃ (H : VertexMaps k Q (fun i ↦ Fin (b i) → k)
          (fun i ↦ Fin (b i) → k)) (x : Fin (finrank k (extSpace B B)) → k),
        v = arrowCoords b b k (-(homDifferential B B H)) + L x := by
  classical
  let : Fintype Q := Fintype.ofFinite Q
  let instArrows (i j : Q) : Fintype (i ⟶ j) := Fintype.ofFinite (i ⟶ j)
  let E := (Module.finBasis k (extSpace B B)).equivFun
  let q : (RepVar b → k) →ₗ[k] (Fin (finrank k (extSpace B B)) → k) :=
    E.toLinearMap.comp ((LinearMap.range (homDifferential B B)).mkQ.comp
      (arrowCoords b b k).symm.toLinearMap)
  have hq : Function.Surjective q := E.surjective.comp
    ((Submodule.mkQ_surjective _).comp (arrowCoords b b k).symm.surjective)
  obtain ⟨L, hL⟩ := q.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hq)
  refine ⟨L, fun v ↦ ?_⟩
  have hv : q (v - L (q v)) = 0 := by
    rw [map_sub]
    have h := LinearMap.congr_fun hL (q v)
    change q (L (q v)) = q v at h
    rw [h, sub_self]
  have hv' : (arrowCoords b b k).symm (v - L (q v)) ∈
      LinearMap.range (homDifferential B B) := by
    exact (Submodule.Quotient.mk_eq_zero _).mp (E.injective (by simpa [q] using hv))
  obtain ⟨H, hH⟩ := hv'
  refine ⟨-H, q v, ?_⟩
  have h := congrArg (arrowCoords b b k) hH
  simp only [LinearEquiv.apply_symm_apply] at h
  simp only [map_neg, neg_neg]
  exact eq_add_of_sub_eq h.symm

end Quiver.RepSpace.Reduction
