/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.MvPolynomial.ImplicitGradient
public import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

/-!
# An implicit equation that survives specialization

We can translate the extra coordinate by a nonzero constant so that
the relation no longer vanishes after specialization to a divisor.
-/

public section

namespace MvPolynomial

variable {k σ ι K : Type} [Field k] [Field K]

local notation "R₀" => MvPolynomial σ k
local notation "B" => MvPolynomial ι k

private theorem option_relation (P : ι → R₀) (f : R₀) (q : MvPolynomial (Option ι) k) :
    (optionEquivLeft k ι q).eval₂ (aeval P).toRingHom f =
      aeval (fun i : Option ι ↦ i.elim f P) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [optionEquivLeft_C, Polynomial.eval₂_C]
  | add q r hq hr => rw [map_add, Polynomial.eval₂_add, hq, hr, map_add]
  | mul_X q i hq =>
    rw [map_mul, Polynomial.eval₂_mul, hq, map_mul, aeval_X]
    cases i <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]

/-- Over a generic point of a divisor, an implicit equation for a chart
coordinate can be chosen to detect a nonzero constant translation. -/
theorem exists_translated_relation [Infinite k] [Finite ι] (P : ι → R₀) (e : ι ≃ σ)
    (hi : AlgebraicIndependent k P) (f : R₀) (p : R₀ →+* K)
    (g : B) (hg : Irreducible g) (hc : ∀ q : B, p (aeval P q) = 0 ↔ g ∣ q) :
    ∃ (H : Polynomial B) (c : k), c ≠ 0 ∧ H.eval₂ (aeval P).toRingHom f = 0 ∧
      p (H.eval₂ (aeval P).toRingHom (f + C c)) ≠ 0 := by
  classical
  obtain ⟨q, hq, hrel⟩ := exists_implicit_equation P e hi f
  let H := optionEquivLeft k ι q
  let φ := (aeval (R := k) P).toRingHom
  have hh : H.eval₂ φ f = 0 := (option_relation P f q).trans ((hrel q).mpr dvd_rfl)
  have hir : Irreducible H := (MulEquiv.irreducible_iff (optionEquivLeft k ι)).mpr hq
  have hn : H.map (p.comp φ) ≠ 0 := by
    intro hz
    have hd : Polynomial.C g ∣ H := by
      refine (Polynomial.C_dvd_iff_dvd_coeff g H).mpr fun i ↦ (hc _).mp ?_
      have he := congrArg (fun h : Polynomial K ↦ h.coeff i) hz
      simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at he
      exact he
    have hu : ¬ IsUnit (Polynomial.C g) := fun h ↦ hg.not_isUnit (by
      simpa using h.map (Polynomial.evalRingHom (0 : B)))
    obtain ⟨b, hb⟩ := hd
    have hub := (hir.isUnit_or_isUnit hb).resolve_left hu
    have hd' : H ∣ Polynomial.C g := hb.dvd.trans (associated_mul_unit_left _ _ hub).dvd
    have hv := map_dvd (Polynomial.eval₂RingHom φ f) hd'
    rw [Polynomial.coe_eval₂RingHom, hh, zero_dvd_iff, Polynomial.eval₂_C] at hv
    exact hg.ne_zero (hi.eq_zero_of_aeval_eq_zero g hv)
  have hroot : Set.Infinite (Set.range fun c : k ↦ p (f + C c)) := by
    apply Set.infinite_range_of_injective
    intro a b h
    simp only [map_add, add_right_inj] at h
    exact (p.comp C).injective h
  by_contra! h
  apply hn
  apply Polynomial.eq_zero_of_infinite_isRoot
  apply hroot.mono
  rintro _ ⟨c, rfl⟩
  rw [Set.mem_ofPred_eq, Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.hom_eval₂]
  by_cases hz : c = 0
  · rw [hz, map_zero, add_zero, hh, map_zero]
  exact h H c hz hh

end MvPolynomial
