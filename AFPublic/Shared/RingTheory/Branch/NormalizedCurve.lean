/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.Branch.MarkedSpread
public import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Adjoin.Polynomial.Transcendental

/-! # Points and dimension of a normalized marked curve

The first chart of a normalized marked curve is integral over the polynomial ring in
its parameter. It therefore has dimension at most one, and every value of the parameter
lifts to a point. -/

public section

namespace ParameterCurve

open Polynomial

/-- An integral extension of a polynomial ring has dimension at most one, and every
value of the parameter lifts to a point. -/
theorem curve_points {K E : Type} [Field K] [IsAlgClosed K] [Field E]
    [Algebra K E] (U : Subalgebra K E) (hU : U.FG) {t : E} (ht : t ∈ U)
    (htr : Transcendental K t) (hint : ∀ z ∈ U, IsIntegral (Algebra.adjoin K {t}) z) :
    Ring.DimensionLEOne U ∧ ∀ x : K, ∃ q : U →ₐ[K] K, q ⟨t, ht⟩ = x := by
  let e := Polynomial.algEquivOfTranscendental K t htr
  let φ : K[X] →ₐ[K] U := aeval (⟨t, ht⟩ : U)
  have hφE (f : K[X]) : ((φ f : U) : E) = aeval t f :=
    (aeval_algHom_apply U.val (⟨t, ht⟩ : U) f).symm
  have hφ : Function.Injective φ := by
    intro f g h
    exact (transcendental_iff_injective.mp htr) (by rw [← hφE, ← hφE, h])
  let : Algebra K[X] U := φ.toRingHom.toAlgebra
  have hi : Algebra.IsIntegral K[X] U := by
    refine ⟨fun z => ?_⟩
    obtain ⟨p, hp, hz⟩ := hint z z.2
    refine ⟨p.map e.symm.toRingEquiv.toRingHom, hp.map _, ?_⟩
    apply Subtype.val_injective
    have h1 := Polynomial.hom_eval₂ (p.map e.symm.toRingEquiv.toRingHom) (algebraMap K[X] U)
      (U.val.toRingHom) z
    simp only [Polynomial.eval₂_map] at h1
    have h2 : (U.val.toRingHom.comp (algebraMap K[X] U)).comp e.symm.toRingEquiv.toRingHom =
        algebraMap (Algebra.adjoin K {t}) E := by
      ext c
      change ((φ (e.symm c) : U) : E) = c
      rw [hφE]
      have h3 : ((e (e.symm c) : Algebra.adjoin K {t}) : E) = aeval t (e.symm c) :=
        (aeval_algHom_apply (Algebra.adjoin K {t}).val
          (⟨t, Algebra.self_mem_adjoin_singleton K t⟩ : Algebra.adjoin K {t}) (e.symm c)).symm
      rw [← h3, e.apply_symm_apply]
    rw [Polynomial.eval₂_map]
    exact (h2 ▸ h1).trans hz
  refine ⟨Ring.DimensionLEOne.of_isIntegral K[X] U, fun x => ?_⟩
  let ev : K[X] →ₐ[K] K := aeval x
  have hev : Function.Surjective ev := fun c => ⟨C c, by simp [ev]⟩
  have hm : (RingHom.ker ev).IsMaximal := RingHom.ker_isMaximal_of_surjective _ hev
  have hker : RingHom.ker (algebraMap K[X] U) ≤ RingHom.ker ev := by
    rw [(RingHom.injective_iff_ker_eq_bot (algebraMap K[X] U)).mp hφ]
    exact bot_le
  obtain ⟨Q, hQ, hQm⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := U) _ hker
  have : Algebra.FiniteType K U := (Subalgebra.fg_iff_finiteType U).mp hU
  let : Field (U ⧸ Q) := Ideal.Quotient.field Q
  have : Module.Finite K (U ⧸ Q) := finite_of_finite_type_of_isJacobsonRing K (U ⧸ Q)
  let q : U →ₐ[K] K := (IsAlgClosed.lift (M := K) (R := K) (S := U ⧸ Q)).comp
    (Ideal.Quotient.mkₐ K Q)
  refine ⟨q, ?_⟩
  have hmem : (⟨t, ht⟩ : U) - algebraMap K U x ∈ Q := by
    have : X - C x ∈ Q.under K[X] := by
      rw [hQm, RingHom.mem_ker]
      simp [ev]
    have h : φ (X - C x) ∈ Q := this
    simpa [φ] using h
  change IsAlgClosed.lift (Ideal.Quotient.mk Q ⟨t, ht⟩) = x
  rw [Ideal.Quotient.eq.mpr hmem, ← Ideal.Quotient.algebraMap_eq]
  exact (IsAlgClosed.lift (M := K) (R := K) (S := U ⧸ Q)).commutes x

private theorem integral_map_adjoin {K A B : Type} [Field K] [Field A] [Field B] [Algebra K A]
    [Algebra K B] (η : A →ₐ[K] B) {t z : A} (h : IsIntegral (Algebra.adjoin K {t}) z) :
    IsIntegral (Algebra.adjoin K {η t}) (η z) := by
  have hle : (Algebra.adjoin K {t}).map η ≤ Algebra.adjoin K {η t} := by
    rw [AlgHom.map_adjoin_singleton]
  let φ : Algebra.adjoin K {t} →ₐ[K] Algebra.adjoin K {η t} :=
    (Subalgebra.inclusion hle).comp (η.subalgebraMap (Algebra.adjoin K {t}))
  exact h.map_of_comp_eq φ.toRingHom η.toRingHom (by ext; rfl)

/-- The first chart of a normalized marked curve, transported along an embedding,
satisfies the hypotheses of `curve_points`. -/
theorem MarkedFrames.Normalized.curve {K F E D I : Type} [Field K] [IsAlgClosed K]
    [Field F] [Algebra K F] [Field E] [Algebra K E] [Algebra F E] [IsScalarTower K F E]
    [Field D] [Algebra K D] {w : I → F} {Z : Derivation ℤ F F} {M : MarkedFrames K w Z E}
    (h : M.Normalized) (η : E →ₐ[K] D) :
    (∀ z ∈ M.U, IsIntegral (Algebra.adjoin K {M.t}) z) ∧ Ring.DimensionLEOne (M.U.map η) ∧
      ∀ x : K, ∃ q : M.U.map η →ₐ[K] K, q ⟨η M.t, M.t, M.bounds.param, rfl⟩ = x := by
  obtain ⟨_, _, _, t, htr, hU, ht⟩ := h
  have hint : ∀ z ∈ M.U, IsIntegral (Algebra.adjoin K {M.t}) z := by
    intro z hz
    rw [hU] at hz
    obtain ⟨y, hy, rfl⟩ := Subalgebra.mem_map.mp hz
    rw [ht]
    exact integral_map_adjoin M.T.val hy
  have htE : Transcendental K M.t := by
    rw [ht]
    exact fun h ↦ htr ((isAlgebraic_algHom_iff M.T.val M.T.val.injective).mp h)
  have htD : Transcendental K (η M.t) :=
    fun h ↦ htE ((isAlgebraic_algHom_iff η η.injective).mp h)
  obtain ⟨hd, hq⟩ := curve_points (M.U.map η) (M.first.map η)
    (Subalgebra.mem_map.mpr ⟨M.t, M.bounds.param, rfl⟩) htD fun z hz ↦ by
      obtain ⟨u, hu, rfl⟩ := Subalgebra.mem_map.mp hz
      exact integral_map_adjoin η (hint u hu)
  exact ⟨hint, hd, hq⟩

end ParameterCurve
