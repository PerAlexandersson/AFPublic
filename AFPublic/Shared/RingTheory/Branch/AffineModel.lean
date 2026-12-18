/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Localization.Integral
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import Mathlib.RingTheory.Localization.FractionRing
import AFPublic.Shared.RingTheory.FractionSubring
import TauCeti.RingTheory.UniversallyJapanese

/-! # The affine model of a hypersurface inside its function field -/

public section

open MvPolynomial

namespace RingHom

/-- Identify the coordinate algebra with the image of the polynomial evaluation. -/
theorem affine_model {K F σ : Type} [Field K] [Field F] [Algebra K F] [_root_.Finite σ]
    (φ : MvPolynomial σ K →+* F) (hC : ∀ a, φ (C a) = algebraMap K F a)
    (hφ : ∀ x : F, ∃ a b, φ b ≠ 0 ∧ φ b * x = φ a) :
    let R := Algebra.adjoin K (Set.range fun i ↦ φ (X i))
    Algebra.FiniteType K R ∧ IsFractionRing R F ∧
      ∃ π : MvPolynomial σ K →+* R, Function.Surjective π ∧ ∀ a, (π a : F) = φ a := by
  intro R
  let ψ : MvPolynomial σ K →ₐ[K] F := { toRingHom := φ, commutes' := hC }
  have he : R = ψ.range := by
    unfold R
    rw [Algebra.adjoin_range_eq_range_aeval]
    congr 1
    apply MvPolynomial.algHom_ext
    intro i
    exact aeval_X _ _
  have hm (a) : φ a ∈ R := by rw [he]; exact ⟨a, rfl⟩
  refine ⟨Algebra.FiniteType.adjoin_of_finite (Set.finite_range _),
    R.toSubring.isFractionRing_of_contains φ hφ hm, φ.codRestrict R hm, ?_, fun _ ↦ rfl⟩
  intro a
  obtain ⟨x, hx⟩ := show (a : F) ∈ ψ.range from he ▸ a.property
  exact ⟨x, Subtype.ext hx⟩

end RingHom

/-- The normalization remains a normal affine model of the same field. -/
theorem Subalgebra.normalized_affine {K F : Type} [Field K] [Field F] [Algebra K F]
    (R : Subalgebra K F) [Algebra.FiniteType K R] [IsFractionRing R F] :
    let A := (integralClosure R F).restrictScalars K
    Algebra.FiniteType K A ∧ IsIntegrallyClosed A ∧ IsFractionRing A F := by
  let : TauCeti.Ring.IsJapanese R := TauCeti.Ring.IsUniversallyJapanese.isJapanese K R
  let : Module.Finite R (integralClosure R F) := TauCeti.Ring.IsN1.finite_integralClosure F
  exact ⟨Algebra.FiniteType.trans (R := K) (S := R) (A := integralClosure R F)
      inferInstance inferInstance,
    integralClosure.isIntegrallyClosedOfFiniteExtension F,
    IsIntegralClosure.isFractionRing_of_finite_extension R F F (integralClosure R F)⟩
