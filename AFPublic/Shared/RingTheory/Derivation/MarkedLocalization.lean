/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.Localization.AsSubring
import TauCeti.RingTheory.Derivation.Localization

/-! # The local ring and derivation at a marked parameter -/

public section

namespace ParameterCurve

/-- A marking and a derivation extend to the ring of fractions defined at the marked point. -/
theorem marked_localization {F A E : Type} [Field F] [CommRing A]
    [IsDedekindDomain A] [Field E]
    [Algebra F A] [Algebra A E] [IsFractionRing A E] [Algebra F E] [IsScalarTower F A E]
    (r : A →ₐ[F] F) (D : Derivation F A A) :
    ∃ (P : Subring E) (ρ : P →+* F) (δ : Derivation F E E),
      IsDedekindDomain P ∧ IsFractionRing P E ∧
      (∀ a : A, ∃ y : P, (y : E) = algebraMap A E a ∧ ρ y = r a) ∧
      (∀ y : P, ρ y ≠ 0 → IsUnit y) ∧ (∀ y ∈ P, δ y ∈ P) ∧
      ∀ a : A, δ (algebraMap A E a) = algebraMap A E (D a) := by
  let Q := RingHom.ker r.toRingHom
  let : Q.IsPrime := RingHom.ker_isPrime r.toRingHom
  let M := Q.primeCompl
  let P := Localization.subalgebra.ofField E M Q.primeCompl_le_nonZeroDivisors
  have hr (b : M) : IsUnit (r.toRingHom b) :=
    isUnit_iff_ne_zero.mpr fun h ↦ b.property (RingHom.mem_ker.mpr h)
  let ρ : P →+* F := IsLocalization.lift hr
  have hρ (a : A) : ρ (algebraMap A P a) = r a := IsLocalization.lift_eq hr a
  let D' := (Algebra.linearMap A E).compDer D
  let δ : Derivation F E E := D'.extendOfIsLocalization (nonZeroDivisors A)
  have hδ (a : A) : δ (algebraMap A E a) = algebraMap A E (D a) :=
    Derivation.extendOfIsLocalization_algebraMap (nonZeroDivisors A) D' a
  have hdP : IsDedekindDomain P :=
    IsLocalization.isDedekindDomain A Q.primeCompl_le_nonZeroDivisors P
  have hfP : IsFractionRing P E := inferInstance
  refine ⟨P.toSubring, ρ, δ, hdP, hfP, fun a ↦ ?_, fun y hy ↦ ?_, fun y hy ↦ ?_, hδ⟩
  · exact ⟨algebraMap A P a, rfl, hρ a⟩
  · obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj M (show P from y)
    have he := congrArg ρ hab
    change ρ (y * algebraMap A P (b : A)) = ρ (algebraMap A P a) at he
    rw [map_mul, hρ, hρ] at he
    have ha : r a ≠ 0 := by
      rw [← he]
      exact mul_ne_zero hy (hr b).ne_zero
    have ha' : a ∈ M := fun hz ↦ ha (RingHom.mem_ker.mp hz)
    apply isUnit_of_mul_isUnit_left (y := algebraMap A P (b : A))
    change IsUnit ((show P from y) * algebraMap A P (b : A))
    rw [hab]
    exact IsLocalization.map_units P (⟨a, ha'⟩ : M)
  · obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj M (⟨y, hy⟩ : P)
    have he : y * algebraMap A E (b : A) = algebraMap A E a := congrArg Subtype.val hab
    have hne : algebraMap A E (b : A) ≠ 0 := by
      intro hz
      have hb : (b : A) = 0 := IsFractionRing.injective A E (hz.trans (map_zero _).symm)
      exact (hr b).ne_zero (by rw [hb, map_zero])
    have hi : (algebraMap A E (b : A))⁻¹ ∈ P := by
      change ∃ (a s : A) (_ : s ∈ M),
        (algebraMap A E (b : A))⁻¹ = algebraMap A E a * (algebraMap A E s)⁻¹
      exact ⟨1, b, b.property, by rw [map_one, one_mul]⟩
    have hd := congrArg δ he
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hδ, hδ] at hd
    have hf : δ y = (algebraMap A E (b : A))⁻¹ *
        (algebraMap A E (D a) - y * algebraMap A E (D b)) := by
      rw [← hd, add_sub_cancel_left, inv_mul_cancel_left₀ hne]
    rw [hf]
    exact P.mul_mem hi (P.sub_mem (P.algebraMap_mem _) (P.mul_mem hy (P.algebraMap_mem _)))

end ParameterCurve
