/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.CharacterStabilityFrontier
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.ExceptionalDivisorRepair
import AFPublic.Shared.RepresentationTheory.Quiver.SemiInvariant.PrimeOrder
import Mathlib.Tactic
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.ExceptionalOpen

/-! # Polynomial boundary rigidity of complete character opens -/

public section

noncomputable section

namespace Quiver.RepSpace.Reduction

variable {k Q : Type} [Field k] [Fintype Q] [Quiver.{0} Q]
variable [∀ i j : Q, Fintype (i ⟶ j)]
variable {b : Q → ℕ} {χ ε : Q → ℤ} {p : MvPolynomial (RepVar b) k}

private theorem quotient_semiInvariant {s q : MvPolynomial (RepVar b) k} {η : Q → ℤ}
    (hp : p ∈ semiInvariants k b ε) (hp0 : p ≠ 0) (m : ℕ)
    (hs : s ∈ semiInvariants k b η) (heq : s = p ^ m * q) :
    q ∈ semiInvariants k b (η - m • ε) := by
  apply semiInvariants_of_mul_mem (pow_mem_semiInvariants hp m) (pow_ne_zero _ hp0)
  have hweight : m • ε + (η - m • ε) = η := by abel
  rw [hweight, ← heq]
  exact hs

/-- Removing too few copies of the prime would produce a positive character-ray section
not divisible by the boundary prime. This is purely polynomial replacement. -/
theorem boundaryPrime_pow_dvd (hp : Prime p) (hpε : p ∈ semiInvariants k b ε)
    (hdiv : ∀ N : ℕ, 0 < N → ∀ s ∈ semiInvariants k b (N • χ), p ∣ s)
    (N : ℕ) (hN : 0 < N) (s : MvPolynomial (RepVar b) k)
    (hs : s ∈ semiInvariants k b (N • χ)) (hs0 : s ≠ 0)
    (n : ℕ) {q : MvPolynomial (RepVar b) k}
    (hq : q ∈ semiInvariants k b (n • ε)) : p ^ n ∣ q := by
  by_cases hq0 : q = 0
  · rw [hq0]
    exact dvd_zero _
  let m := multiplicity p s
  let r := multiplicity p q
  obtain ⟨a, ha, hpa⟩ := (FiniteMultiplicity.of_prime_left hp hs0).exists_eq_pow_mul_and_not_dvd
  obtain ⟨c, hc, hpc⟩ := (FiniteMultiplicity.of_prime_left hp hq0).exists_eq_pow_mul_and_not_dvd
  have hsa := quotient_semiInvariant hpε hp.ne_zero m hs ha
  have hqc := quotient_semiInvariant hpε hp.ne_zero r hq hc
  by_contra hn
  have hrn : r < n := Nat.lt_of_not_ge (fun h ↦ hn (pow_dvd_of_le_multiplicity h))
  have hweight : (n - r) • (N • χ - m • ε) + m • (n • ε - r • ε) =
      ((n - r) * N) • χ := by
    funext v
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
    simp only [nsmul_eq_mul, Nat.cast_mul, Nat.cast_sub hrn.le]
    ring
  have ht := mul_mem_semiInvariants (pow_mem_semiInvariants hsa (n - r))
    (pow_mem_semiInvariants hqc m)
  rw [hweight] at ht
  have hpd := hdiv ((n - r) * N) (Nat.mul_pos (Nat.sub_pos_of_lt hrn) hN) _ ht
  rcases hp.dvd_or_dvd hpd with hd | hd
  · exact hpa (hp.dvd_of_dvd_pow hd)
  · exact hpc (hp.dvd_of_dvd_pow hd)

/-- The complete boundary-prime ray consists of scalar multiples of the corresponding power. -/
theorem semiInvariants_boundary_ray_eq_span [Infinite k] {height : Q → ℕ}
    (hQ : IsAcyclicBy height) (hp : Prime p) (hpε : p ∈ semiInvariants k b ε)
    (hdiv : ∀ N : ℕ, 0 < N → ∀ s ∈ semiInvariants k b (N • χ), p ∣ s)
    (N : ℕ) (hN : 0 < N) (s : MvPolynomial (RepVar b) k)
    (hs : s ∈ semiInvariants k b (N • χ)) (hs0 : s ≠ 0) (n : ℕ) :
    semiInvariants k b (n • ε) = Submodule.span k {p ^ n} := by
  apply le_antisymm
  · intro q hq
    obtain ⟨c, hc⟩ := boundaryPrime_pow_dvd hp hpε hdiv N hN s hs hs0 n hq
    have hc0 := quotient_semiInvariant hpε hp.ne_zero n hq hc
    rw [sub_self] at hc0
    obtain ⟨t, ht⟩ := (semiInvariants_zero_eq_range_C hQ).le hc0
    rw [hc, ← ht, mul_comm, ← MvPolynomial.smul_eq_C_mul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  · apply Submodule.span_le.mpr
    intro q hq
    rw [Set.mem_singleton_iff.mp hq]
    exact pow_mem_semiInvariants hpε n

/-- Actual complete character opens have boundary rigidity by polynomial replacement. -/
theorem divisorWeightRigidity_of_completeCharacterOpen [IsAlgClosed k]
    {height : Q → ℕ} (hQ : IsAcyclicBy height)
    (hO : {B | CharacterNonvanishing (k := k) b χ B}.Nonempty) :
    DivisorWeightRigidity {B | CharacterNonvanishing (k := k) b χ B} := by
  intro p ε hp hmiss hpε
  obtain ⟨B, N, hN, s, hs, hv⟩ := hO
  have hs0 : s ≠ 0 := by intro hz; rw [hz, map_zero] at hv; exact hv rfl
  have hdiv (n : ℕ) (hn : 0 < n) (q : MvPolynomial (RepVar b) k)
      (hq : q ∈ semiInvariants k b (n • χ)) : p ∣ q :=
    dvd_of_principalChart hp hmiss (fun A hA ↦ ⟨n, hn, q, hq, hA⟩)
  simpa only [one_nsmul, pow_one] using
    semiInvariants_boundary_ray_eq_span hQ hp.prime hpε hdiv N hN s hs hs0 1

end Quiver.RepSpace.Reduction
