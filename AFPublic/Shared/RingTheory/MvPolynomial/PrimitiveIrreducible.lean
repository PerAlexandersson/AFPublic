/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.MvPolynomial.FactorEvaluation
import Mathlib.Algebra.MvPolynomial.Nilpotent

/-!
# Irreducibility and primitivity under specialization

The gcd-one condition keeps each irreducible factor visible over the
function field. Positive degree in a specialization in the opposite
direction excludes pure factors in the other variable block.
-/

namespace MvPolynomial

variable {k σ τ : Type} [Field k] {P : MvPolynomial (σ ⊕ τ) k}

/-- Irreducibility over the rational function field descends if the opposite
specializations share no irreducible factor. -/
public theorem irreducible_of_genericRight_of_gcdOne (hg : Irreducible (genericRight P))
    (h : ∀ r : MvPolynomial τ k, Irreducible r →
      ∃ x : σ → k, ¬ r ∣ specializeRight x (rename Sum.swap P)) : Irreducible P := by
  have hP : P ≠ 0 := fun hP ↦ hg.ne_zero (by rw [hP, map_zero])
  have lift_unit (a : MvPolynomial (σ ⊕ τ) k) (ha : a ∣ P)
      (hu : IsUnit (genericRight a)) : IsUnit a := by
    by_contra hn
    have ha₀ : a ≠ 0 := by
      intro hz
      rw [hz, zero_dvd_iff] at ha
      exact hP ha
    obtain ⟨r, hr, hra⟩ := WfDvdMonoid.exists_irreducible_factor hn ha₀
    exact not_isUnit_genericRight_of_gcdOne_flip hr (hra.trans ha) h
      (isUnit_of_dvd_unit (map_dvd genericRight hra) hu)
  refine ⟨fun hu ↦ hg.not_isUnit (hu.map genericRight), fun a b hab ↦ ?_⟩
  have he : genericRight P = genericRight a * genericRight b := by rw [hab, map_mul]
  exact (hg.isUnit_or_isUnit he).imp (lift_unit a ⟨b, hab⟩)
    (lift_unit b ⟨a, hab.trans (mul_comm a b)⟩)

private theorem specializeRight_rename_swap_inl (x : σ → k) (r : MvPolynomial σ k) :
    specializeRight x (rename Sum.swap (rename Sum.inl r : MvPolynomial (σ ⊕ τ) k)) =
      C (eval x r) := by
  rw [rename_rename]
  change specializeRight x (rename Sum.inr r) = C (eval x r)
  have he : (specializeRight x).comp (rename (Sum.inr : σ → τ ⊕ σ)).toRingHom =
      C.comp (eval x) := by
    apply MvPolynomial.ringHom_ext <;> simp [specializeRight]
  exact RingHom.congr_fun he r

/-- A factor in the left variables of an irreducible polynomial is a unit if
some specialization of the left variables has positive degree. -/
public theorem isUnit_of_rename_inl_dvd_of_positive_specialization (hi : Irreducible P)
    (hpos : ∃ x : σ → k, 0 < (specializeRight x (rename Sum.swap P)).totalDegree)
    (r : MvPolynomial σ k) (h : rename Sum.inl r ∣ P) : IsUnit r := by
  obtain ⟨q, hq⟩ := h
  rcases hi.isUnit_or_isUnit hq with hu | hu
  · simpa only [specializeRight_rename_inl] using hu.map (specializeRight (0 : τ → k))
  · obtain ⟨x, hx⟩ := hpos
    have hqu := (hu.map (rename Sum.swap)).map (specializeRight x)
    have hdeg := (isUnit_iff_totalDegree_of_isReduced.mp hqu).2
    rw [hq, map_mul, map_mul, specializeRight_rename_swap_inl] at hx
    have hle := totalDegree_mul (C (eval x r)) (specializeRight x (rename Sum.swap q))
    rw [totalDegree_C, hdeg, add_zero] at hle
    exact (not_lt_of_ge hle hx).elim

end MvPolynomial
