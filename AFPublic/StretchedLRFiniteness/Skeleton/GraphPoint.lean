/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.NumericalThreeDimensions
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.RestrictionRank
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-!
# A generic target with free graph coordinates

The full graph chart is flat at the generic diagonal. We retain independent
graph variables over the field of extension entries. They give a generic
target whose semi-invariant evaluations agree with the triangular restrictions.
-/

public section

namespace StretchedLRFiniteness.Skeleton

open Quiver Quiver.RepSpace MvPolynomial

variable {Q : FiniteAcyclicQuiver} {a c : Q.Vertex → ℕ}
  {L : Type} [Field L] [Algebra ℂ L]

local notation "R" => ChartDiagonalField ℂ a c
local notation "P" => MvPolynomial (AIdx c a) R
local notation "Ω" => FractionRing P
local notation "ρ" => algebraMap P Ω
local notation "G" => VIdx a c
local notation "M" => MvPolynomial (ChartMovingVar a c) R
local notation "I" => MvPolynomial (ChartDiagonalVar a c) ℂ

/-- A graph over the function field of the triangular extension. -/
@[expose] noncomputable def graphPoint (φ : Ω →ₐ[ℂ] L) (g : G → L) : ChartVar a c → L :=
  Sum.elim g (Sum.elim (fun i => φ (ρ (C (algebraMap I R (X (.inl i))))))
    (Sum.elim (fun i => φ (ρ (C (algebraMap I R (X (.inr i))))))
      (fun i => φ (ρ (X i)))))

private theorem injective_flat_map {A B : Type} [CommRing A] [IsDomain A]
    [CommRing B] [Nontrivial B] (f : A →+* B) (hf : f.Flat) : Function.Injective f := by
  let _ := f.toAlgebra
  let _ : Module.Flat A B := hf
  exact FaithfulSMul.algebraMap_injective A B

private noncomputable def movingEval (φ : Ω →ₐ[ℂ] L) (g : G → L) : M →+* L :=
  ((eval₂Hom φ.toRingHom g).comp (MvPolynomial.map ρ)).comp
    (sumAlgEquiv R G (AIdx c a)).toRingHom

private theorem movingEval_injective (φ : Ω →ₐ[ℂ] L) (g : G → L)
    (hg : Function.Injective (eval₂Hom φ.toRingHom g)) :
    Function.Injective (movingEval φ g) :=
  (hg.comp (MvPolynomial.map_injective _ (IsFractionRing.injective P Ω))).comp
    (sumAlgEquiv R G (AIdx c a)).injective

private theorem movingEval_rename (φ : Ω →ₐ[ℂ] L) (g : G → L) (f : P) :
    movingEval φ g (rename Sum.inr f) = φ (ρ f) := by
  have he := AlgHom.congr_fun (sumAlgEquiv_comp_rename_inr R G (AIdx c a)) f
  change sumAlgEquiv R G (AIdx c a) (rename Sum.inr f) = C f at he
  change eval₂Hom φ.toRingHom g (MvPolynomial.map ρ
    (sumAlgEquiv R G (AIdx c a) (rename Sum.inr f))) = _
  rw [he, map_C, eval₂Hom_C]
  rfl

private theorem movingEval_comp_chart (φ : Ω →ₐ[ℂ] L) (g : G → L) :
    (movingEval φ g).comp (chartGenericMap ℂ) = (aeval (graphPoint φ g)).toRingHom := by
  have hc (t : ℂ) : φ (ρ (C (algebraMap I R (C t)))) = algebraMap ℂ L t := by
    rw [show (C t : I) = algebraMap ℂ I t from rfl, ← IsScalarTower.algebraMap_apply ℂ I R,
      ← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply ℂ R P,
      ← IsScalarTower.algebraMap_apply ℂ P Ω, AlgHom.commutes]
  apply MvPolynomial.ringHom_ext
  · intro t
    simp [movingEval, chartGenericMap, chartCoefficientEquiv, hc]
  · rintro (i | (i | (i | i))) <;>
      simp [movingEval, chartGenericMap, chartCoefficientEquiv, chartVariableEquiv, graphPoint]

/-- The target remains generic and its sections have the triangular chart values. -/
theorem graphPoint_generic (hExt : genericExt a c ℂ = 0)
    (φ : Ω →ₐ[ℂ] L) (g : G → L) (hg : Function.Injective (eval₂Hom φ.toRingHom g)) :
    let y := chartMap (graphPoint φ g)
    AlgebraicIndependent ℂ y ∧
      ∀ g' ∈ semiInvariants ℂ (a + c) (eulerWeightLeft a),
        φ (ρ (chartExtensionRestriction ℂ a c g')) = aeval y g' := by
  let ψ := (chartGenericMap ℂ).comp (eval₂Hom C (chartPoly a c ℂ))
  have hh : ψ.Flat := chartGenericMap_flat_of_surjective_diagonal ℂ
    (chartDiagonal_surjective_of_genericExt_eq_zero hExt)
  have he : (movingEval φ g).comp ψ = (aeval (chartMap (graphPoint φ g))).toRingHom := by
    unfold ψ
    rw [← RingHom.comp_assoc, movingEval_comp_chart]
    apply MvPolynomial.ringHom_ext
    · simp
    · simp [aeval_chartPoly]
  refine ⟨algebraicIndependent_iff_injective_aeval.mpr ?_, ?_⟩
  · change Function.Injective (aeval (chartMap (graphPoint φ g))).toRingHom
    rw [← he]
    exact (movingEval_injective φ g hg).comp (injective_flat_map ψ hh)
  · intro f hf
    have h := DFunLike.congr_fun he f
    change movingEval φ g (chartGenericMap ℂ (eval₂Hom C (chartPoly a c ℂ) f)) = _ at h
    rw [chartGenericMap_semiInvariant hf, movingEval_rename] at h
    exact h

end StretchedLRFiniteness.Skeleton
