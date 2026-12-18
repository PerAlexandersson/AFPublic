/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.MvPolynomial.IntegralRelation
import Mathlib.Tactic

/-!
# Detecting poles by a fractional linear change of coordinates

At a pole of z, the value z/(1+tz) reduces to 1/t. If the
transformation preserves a prime divisor and a relation for a marked
coordinate, this would give infinitely many roots at that divisor.
-/

public section

namespace MvPolynomial

variable {k σ ι K N : Type} [Field k] [Field K] [Field N]

theorem pole_shift (A : Subring N) (r : A →+* K)
    (hu : ∀ a, r a ≠ 0 → IsUnit a) (hv : ∀ z : N, z ∈ A ∨ z⁻¹ ∈ A)
    (z : N) (hz : z ∉ A) (a b : A) (hab : a * b = 1) :
    1 + (a : N) * z ≠ 0 ∧ ∃ w : A, r w = r b ∧ (w : N) = z / (1 + (a : N) * z) := by
  let u : A := ⟨z⁻¹, (hv z).resolve_left hz⟩
  have hn : z ≠ 0 := fun h ↦ hz (h.symm ▸ A.zero_mem)
  have he : z * (u : N) = 1 := mul_inv_cancel₀ hn
  have hr : r u = 0 := by
    by_contra h
    obtain ⟨v, hv⟩ := (hu u h).exists_right_inv
    have hh : z = v.val := mul_right_cancel₀ (show u.val ≠ 0 from inv_ne_zero hn)
      (he.trans (by rw [mul_comm]; exact congrArg Subtype.val hv.symm))
    exact hz (hh.symm ▸ v.property)
  have ha : r a * r b = 1 := by rw [← map_mul, hab, map_one]
  have hunit := hu (a + u) (by rw [map_add, hr, add_zero]; exact left_ne_zero_of_mul_eq_one ha)
  obtain ⟨w, hw⟩ := hunit.exists_right_inv
  have heq : 1 + (a : N) * z = (↑(a + u : A) : N) * z := by
    rw [Subring.coe_add, add_mul, mul_comm (u : N), he, add_comm]
  have hne : (↑(a + u : A) : N) ≠ 0 := (map_ne_zero_iff A.subtype Subtype.val_injective).mpr
    hunit.ne_zero
  have hden : 1 + (a : N) * z ≠ 0 := heq.symm ▸ mul_ne_zero hne hn
  refine ⟨hden, w, ?_, (eq_div_iff hden).mpr ?_⟩
  · have hh := congrArg r hw
    rw [map_mul, map_add, hr, add_zero, map_one] at hh
    exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one ha) (hh.trans ha.symm)
  · rw [heq, ← mul_assoc, mul_comm (w : N), ← Subring.coe_mul, hw, Subring.coe_one, one_mul]

local notation "R₀" => MvPolynomial σ k
local notation "B" => MvPolynomial ι k

/-- A pole is impossible if all fractional linear shifts are realized
by changes of variables preserving the first coordinate and its divisor. -/
theorem mem_of_shear [Algebra k N] [Infinite k] [Finite ι]
    (P : ι → R₀) (e : ι ≃ σ) (hi : AlgebraicIndependent k P)
    (D : R₀) (g : B) (hg : Irreducible g) (hc : ∀ q : B, D ∣ aeval P q ↔ g ∣ q)
    (A : Subring N) (r : A →+* K) (hu : ∀ a, r a ≠ 0 → IsUnit a)
    (hv : ∀ z : N, z ∈ A ∨ z⁻¹ ∈ A)
    (p : R₀ →+* A) (hp : ∀ t, (p (C t) : N) = algebraMap k N t)
    (hd : ∀ f, r (p f) = 0 ↔ D ∣ f)
    (f : R₀) (z : N)
    (hs : ∀ t : k, 1 + algebraMap k N t * z ≠ 0 →
      ∃ (τ : R₀ ≃ₐ[k] R₀) (y : R₀ →+* N), τ D = D ∧ τ f = f ∧
        (∀ t, y (C t) = algebraMap k N t) ∧
        (∀ j, y (P j) = p (τ (P j))) ∧ y f = (p f : N) + z / (1 + algebraMap k N t * z)) :
    z ∈ A := by
  by_contra hz
  let φ := (aeval (R := k) P).toRingHom
  obtain ⟨H, c, hc₀, hH, hn⟩ :=
    exists_translated_relation P e hi f (r.comp p) g hg (fun q ↦ (hd _).trans (hc q))
  have hab : p (C c⁻¹) * p (C c) = 1 := by
    rw [← map_mul, ← map_mul, inv_mul_cancel₀ hc₀, map_one, map_one]
  obtain ⟨hden, w, hw, hw'⟩ := pole_shift A r hu hv z hz _ _ hab
  rw [hp] at hden hw'
  obtain ⟨τ, y, hD, hf, hy, he, hyf⟩ := hs c⁻¹ hden
  let ψ := p.comp (τ.toAlgHom.toRingHom.comp φ)
  have heq : y.comp φ = A.subtype.comp ψ := by
    apply ringHom_ext
    · intro a
      change y (aeval P (C a)) = (p (τ (aeval P (C a))) : N)
      rw [aeval_C, AlgEquiv.commutes]
      exact (hy a).trans (hp a).symm
    · intro i
      change y (aeval P (X i)) = (p (τ (aeval P (X i))) : N)
      rw [aeval_X]
      exact he i
  have heval : H.eval₂ ψ (p f + w) = 0 := by
    apply A.subtype_injective
    have hh := congrArg y hH
    change y (H.eval₂ φ f) = _ at hh
    rw [Polynomial.hom_eval₂, heq, hyf, ← hw', map_zero] at hh
    rw [Polynomial.hom_eval₂, map_add, map_zero]
    exact hh
  have hz' : r (p (τ (H.eval₂ φ (f + C c)))) = 0 := by
    have hh := congrArg r heval
    rw [Polynomial.hom_eval₂, map_add, hw, map_zero] at hh
    change (r.comp p) (τ.toAlgHom.toRingHom (H.eval₂ φ (f + C c))) = 0
    rw [Polynomial.hom_eval₂, Polynomial.hom_eval₂]
    change H.eval₂ (r.comp ψ) (r (p (τ (f + C c)))) = 0
    rw [map_add, hf, show τ (C c) = C c from τ.commutes c, map_add, map_add]
    exact hh
  have hdv := map_dvd τ.symm ((hd _).mp hz')
  rw [τ.symm_apply_apply, show τ.symm D = D from τ.symm_apply_eq.mpr hD.symm] at hdv
  exact hn ((hd _).mpr hdv)

end MvPolynomial
