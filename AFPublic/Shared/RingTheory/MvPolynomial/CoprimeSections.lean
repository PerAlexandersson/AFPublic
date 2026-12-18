/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic

/-! # Coprime sections of a gcd-one polynomial system -/

public section

noncomputable section

namespace MvPolynomial

open UniqueFactorizationMonoid

variable {k σ : Type*} [Field k] [Infinite k]

/-- Avoid the finitely many prime factors of one nonzero section simultaneously. -/
theorem exists_relPrime_mem_of_gcdOne (V : Submodule k (MvPolynomial σ k))
    (hgcd : ∀ p : MvPolynomial σ k, Irreducible p → ∃ g ∈ V, ¬ p ∣ g)
    (f : MvPolynomial σ k) (hf : f ≠ 0) : ∃ g ∈ V, IsRelPrime f g := by
  classical
  let : StrongNormalizationMonoid (MvPolynomial σ k) :=
    UniqueFactorizationMonoid.strongNormalizationMonoid
  let I := {p // p ∈ (normalizedFactors f).toFinset}
  let D (p : I) : Submodule k V :=
    { carrier := {g | p.val ∣ g.val}
      zero_mem' := dvd_zero _
      add_mem' := fun hx hy => dvd_add hx hy
      smul_mem' := fun c g hg => by
        change p.val ∣ c • g.val
        rw [smul_eq_C_mul]
        exact dvd_mul_of_dvd_right hg _ }
  have hD (p : I) : D p ≠ ⊤ := by
    obtain ⟨g, hg, hnot⟩ := hgcd p.val
      (irreducible_of_normalized_factor _ (Multiset.mem_toFinset.mp p.property))
    intro he
    exact hnot (show (⟨g, hg⟩ : V) ∈ D p by rw [he]; trivial)
  obtain ⟨g, hg⟩ := Submodule.exists_forall_notMem_of_forall_ne_top D hD
  refine ⟨g.val, g.property, (isRelPrime_iff_no_prime_factors hf).mpr ?_⟩
  intro p hpf hpg hp
  obtain ⟨q, hq, hpq⟩ := exists_mem_normalizedFactors_of_dvd hf hp.irreducible hpf
  exact hg ⟨q, Multiset.mem_toFinset.mpr hq⟩ (hpq.symm.dvd.trans hpg)

/-- Any nonunit section of a gcd-one space admits an independent companion. -/
theorem exists_linearIndependent_pair_of_gcdOne (V : Submodule k (MvPolynomial σ k))
    (hgcd : ∀ p : MvPolynomial σ k, Irreducible p → ∃ g ∈ V, ¬ p ∣ g)
    (f : MvPolynomial σ k) (hf : f ≠ 0) (hunit : ¬ IsUnit f) :
    ∃ g ∈ V, LinearIndependent k ![f, g] := by
  obtain ⟨g, hg, hrel⟩ := exists_relPrime_mem_of_gcdOne V hgcd f hf
  refine ⟨g, hg, (LinearIndependent.pair_iff' hf).mpr fun c hc ↦ ?_⟩
  apply hunit
  apply hrel (dvd_refl f)
  refine ⟨C c, ?_⟩
  rw [← hc, smul_eq_C_mul, mul_comm]

/-- Positive homogeneous systems can use any nonzero section as the nonunit here. -/
theorem two_le_finrank_of_gcdOne_nonunit (V : Submodule k (MvPolynomial σ k))
    [Module.Finite k V]
    (hgcd : ∀ p : MvPolynomial σ k, Irreducible p → ∃ g ∈ V, ¬ p ∣ g)
    (f : MvPolynomial σ k) (hfV : f ∈ V) (hf : f ≠ 0) (hunit : ¬ IsUnit f) :
    2 ≤ Module.finrank k V := by
  obtain ⟨g, hg, hli⟩ := exists_linearIndependent_pair_of_gcdOne V hgcd f hf hunit
  let w : Fin 2 → V := ![⟨f, hfV⟩, ⟨g, hg⟩]
  have hw : LinearIndependent k w := by
    apply LinearIndependent.of_comp V.subtype
    have he : V.subtype ∘ w = ![f, g] := by
      funext i
      fin_cases i <;> rfl
    rw [he]
    exact hli
  simpa only [Fintype.card_fin] using hw.fintype_card_le_finrank

end MvPolynomial
