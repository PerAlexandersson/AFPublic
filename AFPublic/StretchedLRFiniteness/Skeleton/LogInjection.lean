/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.ColumnLog
public import AFPublic.StretchedLRFiniteness.Skeleton.FramedLift
import AFPublic.StretchedLRFiniteness.Skeleton.RowResidue
import AFPublic.StretchedLRFiniteness.Skeleton.SourceVelocity
import AFPublic.StretchedLRFiniteness.Skeleton.ProjectiveTangent
import AFPublic.Shared.LinearAlgebra.Matrix.DivisorAdjugate
import Mathlib.Tactic

/-!
# Injecting the fixed-determinant tangent into scalar classes

For `local-theorem-1` we retain one column on one fixed divisor.
The target consists of families of rational functions modulo integral
families and diagonal rational functions. Only the image of the
logarithmic derivative is used for the dimension estimate.
-/

public section

namespace StretchedLRFiniteness.Skeleton

open MvPolynomial Quiver Quiver.RepSpace Quiver.RepSpace.Reduction

variable {p : Pair} {F : Type} [Field F] [Algebra ℂ F]

open Classical in
/-- The projectively stationary self-extensions inject into the scalar
obstruction for one column. The derivations fix all target variables
and act on coefficients through absolute derivations of the constants. -/
theorem exists_log_injection (hp : p.IsReduced)
    (τ : AIdx p.source p.target ≃ VIdx p.source p.target)
    (U : CoordRep ℂ p.quiver.Vertex p.source)
    (hu : AlgebraicIndependent ℚ (arrowCoords p.source p.source ℂ U))
    (φ : MvPolynomial (RepVar p.target) ℂ →+* F)
    (hC : ∀ c : ℂ, φ (C c) = algebraMap ℂ F c) :
    let A := rightSchofieldMatrix τ U
    let B := (A.map φ).adjugate
    Irreducible A.det → (∀ r, φ r = 0 ↔ A.det ∣ r) →
    (∀ x : F, ∃ a b, φ b ≠ 0 ∧ φ b * x = φ a) →
    ∃ (j : AIdx p.source p.target) (c : ColumnPlace p.source φ A.det → F)
      (dp : extSpace U U →ₗ[ℂ] (Fin (p.coeff - 1) → ℂ))
      (δ : LinearMap.ker dp →ₗ[ℂ] Derivation ℤ F F),
      (fun i ↦ B i j) ≠ 0 ∧ ColumnPlace.Primitive (fun i ↦ B i j) c ∧
      (∀ v, (∀ i, δ v (φ (X i)) = 0) ∧ ∃ d : Derivation ℤ ℂ ℂ,
        ∀ x, δ v (algebraMap ℂ F x) = algebraMap ℂ F (d x)) ∧
      let κ := (Derivation.logClass ℂ ColumnPlace.R (ColumnPlace.constants hC) c).comp δ
      Function.Injective κ ∧
        p.sourceDegree ≤ p.coeff - 1 + Module.finrank ℂ (LinearMap.range κ) := by
  intro A B hf hker hφ
  have hn : B ≠ 0 := Matrix.map_adjugate_ne_zero_of_irreducible A hf φ hker
  obtain ⟨j, hj⟩ : ∃ j, (fun i ↦ B i j) ≠ 0 := by
    by_contra! h
    exact hn (Matrix.ext fun i j ↦ congrFun (h j) i)
  obtain ⟨c, hc⟩ := ColumnPlace.exists_primitive τ U hu φ hf hker hφ _ hj
  obtain ⟨σ, dp, hσ, ht⟩ := exists_projective_trace hp τ U hf.ne_zero
  obtain ⟨δ, hδ⟩ := exists_source_velocity τ U hu φ hC (σ.comp (LinearMap.ker dp).subtype)
    hker hφ (fun v ↦ (ht v).mp v.property)
  refine ⟨j, c, dp, δ, hj, hc, ?_, ?_⟩
  · intro v
    obtain ⟨D, _, he, hx, d, hd⟩ := hδ v
    refine ⟨fun i ↦ by rw [he, hx, map_zero], d, fun x ↦ ?_⟩
    rw [← hC, he, hd, hC]
  let κ := (Derivation.logClass ℂ ColumnPlace.R (ColumnPlace.constants hC) c).comp δ
  suffices hi : Function.Injective κ by
    refine ⟨hi, ?_⟩
    have hu' : p.sourceDegree ≤ Module.finrank ℂ (extSpace U U) :=
      euler_le_selfExt U hp.2.2.2.1.1
    apply hu'.trans
    rw [← dp.finrank_range_add_finrank_ker]
    refine Nat.add_le_add ?_ (LinearMap.finrank_le_finrank_of_injective
      ((LinearMap.injective_rangeRestrict_iff κ).mpr hi))
    simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using
      (LinearMap.range dp).finrank_le
  obtain ⟨Y, hY, hrel, hO⟩ := exists_second_determinant hp τ U hf
  apply injective_of_framed_splitting hp τ U Y hf.ne_zero hY hrel
  intro v hv
  obtain ⟨D, hJ, he, hx, d, hd⟩ := hδ v
  have h := residue_of_log τ U (σ v) hu φ hC D (δ v) he
    (fun i ↦ by rw [he, hx, map_zero]) d (fun x ↦ by rw [← hC, he, hd, hC])
    hf hker hφ hJ j hj c hc hv
  have hs := h.divisorial hf.ne_zero
  obtain ⟨n, hn', V, hV⟩ := (hs.regular hf.ne_zero).clear hf.ne_zero _ hO
  obtain ⟨Z, hz, hZ⟩ := hV.exists_twisted τ U Y (σ v)
  exact ⟨σ v, hσ v, n, hn', Z, hz, hZ⟩

end StretchedLRFiniteness.Skeleton
