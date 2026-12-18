/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.Defs
public import AFPublic.Shared.RepresentationTheory.Quiver.SelfExtensionVelocity
public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.TangentTrace
import AFPublic.StretchedLRFiniteness.Skeleton.LeadingCover
import AFPublic.StretchedLRFiniteness.Skeleton.NumericalTwo
import AFPublic.StretchedLRFiniteness.Skeleton.StabilityInterface
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-!
# The projective trace map on a slice

For `local-theorem-1` we choose any linear section of the quotient by
infinitesimal base change. The trace of the adjugate against an extension
block is a target section. We take its coordinates modulo the line
spanned by the determinant.
-/

public section

namespace StretchedLRFiniteness.Skeleton

open MvPolynomial Quiver Quiver.RepSpace Quiver.RepSpace.Reduction

variable {p : Pair}

open Classical in
/-- The projective trace has at most one fewer coordinate than the
coefficient. On its kernel the trace is a scalar times the determinant. -/
theorem exists_projective_trace (hp : p.IsReduced)
    (τ : AIdx p.source p.target ≃ VIdx p.source p.target)
    (U : CoordRep ℂ p.quiver.Vertex p.source) (hf : (rightSchofieldMatrix τ U).det ≠ 0) :
    ∃ (σ : extSpace U U →ₗ[ℂ] CoordRep ℂ p.quiver.Vertex p.source)
      (dp : extSpace U U →ₗ[ℂ] (Fin (p.coeff - 1) → ℂ)),
      (∀ v, (LinearMap.range (homDifferential U U)).mkQ (σ v) = v) ∧
      ∀ v, dp v = 0 ↔ ∃ c : ℂ,
        ((rightSchofieldMatrix τ U).adjugate * sourceExtensionBlock τ (σ v)).trace =
          c • (rightSchofieldMatrix τ U).det := by
  let S := semiInvariants ℂ p.target (coordLeftEulerWeight p.source)
  have hS : Module.finrank ℂ S = p.coeff := by
    unfold S
    rw [← eulerWeightLeft_eq_coordLeftEulerWeight]
    exact target_finrank_eq_circ τ
  let : FiniteDimensional ℂ S := Module.finite_of_finrank_pos (by
    rw [hS]
    have := three_le_coeff_of_reduced p hp
    lia)
  let A := rightSchofieldMatrix τ U
  have ha : A.det ∈ S := by
    rw [show A.det = _ from rightSchofieldMatrix_det τ U]
    exact schofieldPolyRight_mem_semiInvariants τ U
  let f : S := ⟨A.det, ha⟩
  have hne : f ≠ 0 := fun h ↦ hf (congrArg Subtype.val h)
  let L := Submodule.span ℂ ({f} : Set S)
  have hr : Module.finrank ℂ (S ⧸ L) = p.coeff - 1 := by
    have hh := L.finrank_quotient_add_finrank
    rw [finrank_span_singleton hne, hS] at hh
    lia
  let e := (Module.finBasisOfFinrankEq ℂ (S ⧸ L) hr).equivFun
  let D := LinearMap.range (homDifferential U U)
  obtain ⟨σ, hσ⟩ := D.mkQ.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr D.mkQ_surjective)
  let t : CoordRep ℂ p.quiver.Vertex p.source →ₗ[ℂ] MvPolynomial (RepVar p.target) ℂ :=
    { toFun := fun ξ ↦ (A.adjugate * sourceExtensionBlock τ ξ).trace
      map_add' := by intros; rw [map_add, Matrix.mul_add, Matrix.trace_add]
      map_smul' := by intros; rw [map_smul, Matrix.mul_smul, Matrix.trace_smul]; rfl }
  let T := t.codRestrict S (sourceTangentTrace_mem τ U)
  refine ⟨σ, e.toLinearMap.comp (L.mkQ.comp (T.comp σ)), fun v ↦ LinearMap.congr_fun hσ v, ?_⟩
  intro v
  change e (L.mkQ (T (σ v))) = 0 ↔ _
  rw [map_eq_zero_iff e e.injective]
  change Submodule.Quotient.mk (T (σ v)) = (0 : S ⧸ L) ↔ _
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c, congrArg Subtype.val hc.symm⟩
  · rintro ⟨c, hc⟩
    exact ⟨c, Subtype.ext hc.symm⟩

end StretchedLRFiniteness.Skeleton
