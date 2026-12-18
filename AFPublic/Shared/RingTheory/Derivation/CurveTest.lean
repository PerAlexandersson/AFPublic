/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.Derivation.LocalPole
public import AFPublic.Shared.RingTheory.Derivation.CurveGround
public import Mathlib.RingTheory.Derivation.Basic
import AFPublic.Shared.RingTheory.Derivation.CurveNormalization
import AFPublic.Shared.RingTheory.Derivation.LocalDenominator
import AFPublic.Shared.RingTheory.Derivation.Uniformizer
import AFPublic.Shared.RingTheory.Derivation.PoleDerivative
import AFPublic.Shared.RingTheory.MvPolynomial.JacobianModPrime

/-! # Detecting a nonconstant rational function by differentiation at a pole -/

public section

namespace Derivation

variable {k K : Type} [Field k] [CharZero k] [Field K] [Algebra k K]

/-- The uniformizer derivative is integral on the ring. After subtracting a
multiple of this derivative, directions preserving the coefficient field
are integral as well. -/
structure CurvePlace (S : Subalgebra k K) (D : Derivation ℤ K K) (π : S) : Prop where
  prime : Irreducible π
  unit : D π.val = 1
  base : ∀ a : k, D (algebraMap k K a) = 0
  integral : ∀ a : S, D a.val ∈ S
  adjust : ∀ Y : Derivation ℤ K K, (∀ a : k, Y (algebraMap k K a) ∈ S) →
    ∀ a : S, (Y - Y π.val • D) a.val ∈ S

/-- Above a nonzero nonunit on the affine curve we can choose a local coordinate
and its derivative. -/
theorem exists_curve_place (A : Subalgebra k K) [IsDedekindDomain A] [IsFractionRing A K]
    (hA : A.FG) {x : A} (hx0 : x ≠ 0) (hn : ¬ IsUnit x) :
    ∃ (S : Subalgebra k K) (_ : IsDiscreteValuationRing S) (_ : IsFractionRing S K)
      (D : Derivation ℤ K K) (π : S) (ha : A ≤ S),
      CurvePlace S D π ∧ ¬ IsUnit (⟨x.val, ha x.property⟩ : S) := by
  obtain ⟨S, _, _, _, ha, hns, hl⟩ := exists_local_pole A hA hx0 hn
  obtain ⟨π, hp⟩ := IsDiscreteValuationRing.exists_irreducible S
  have hπ : Transcendental k π.val := by
    intro halg
    have hi : IsIntegral k π.val := halg.isIntegral
    have h : IsIntegral k π := (isIntegral_algHom_iff S.val Subtype.val_injective).mp hi
    exact hp.not_isUnit (h.isUnit hp.ne_zero)
  have hpi : AlgebraicIndependent k (fun _ : Unit ↦ π.val) :=
    (algebraicIndependent_singleton_iff ()).mpr hπ
  obtain ⟨d, hd⟩ := exists_derivation_apply_eq_single hpi ()
  let D := d.restrictScalars ℤ
  have hD : D π.val = 1 := by
    change d π.val = 1
    simpa using hd ()
  have hk (a : k) : D (algebraMap k K a) = 0 := d.map_algebraMap a
  have hs := mem_subalgebra_of_bounded_uniformizer S hp D hk (by rw [hD]; exact S.one_mem)
    (exists_local_denominator S hp D hk A hA ha hl)
  refine ⟨S, inferInstance, inferInstance, D, π, ha, ⟨hp, hD, hk, hs, ?_⟩, hns⟩
  intro Y hy
  let Z := Y - Y π.val • D
  have hz (a : k) : Z (algebraMap k K a) ∈ S := by
    change Y _ - Y π.val * D (algebraMap k K a) ∈ S
    rw [hk, mul_zero, sub_zero]
    exact hy a
  have hπz : Z π.val ∈ S := by
    change Y π.val - Y π.val * D π.val ∈ S
    rw [hD, mul_one, sub_self]
    exact S.zero_mem
  exact mem_of_bounded_uniformizer S hp Z hz hπz
    (exists_local_denominator_of_mem S hp Z hz A hA ha hl)

/-- At a zero of a parameter in a one-variable function field, there is a derivation
preserving the local ring whose value on the inverse has a pole. -/
theorem curve_pole_derivation {t : K} (ht : Transcendental k t)
    [FiniteDimensional (IntermediateField.adjoin k ({t} : Set K)) K] :
    ∃ (S : Subalgebra k K) (_ : IsDiscreteValuationRing S) (_ : IsFractionRing S K)
      (D : Derivation ℤ K K), (∀ a : k, D (algebraMap k K a) = 0) ∧
        (∀ a : S, D a.val ∈ S) ∧ D t⁻¹ ∉ S := by
  obtain ⟨A, _, _, hA, x, hx, hn⟩ := curve_normalization ht
  have hx0 : x ≠ 0 := fun h ↦ ht.ne_zero (hx.symm.trans (congrArg Subtype.val h))
  obtain ⟨S, _, _, D, π, ha, h, hns⟩ := exists_curve_place A hA hx0 hn
  refine ⟨S, inferInstance, inferInstance, D, h.base, h.integral, ?_⟩
  rw [← hx]
  have hxs : (⟨x.val, ha x.property⟩ : S) ≠ 0 := by
    intro he
    have hh := congrArg (fun z : S ↦ z.val) he
    exact hx0 (Subtype.ext hh)
  exact not_mem_of_pole S h.prime D h.unit h.integral hxs hns

end Derivation
