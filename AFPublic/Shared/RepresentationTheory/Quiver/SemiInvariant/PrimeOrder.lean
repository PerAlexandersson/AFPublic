/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Analysis.Subadditive
public import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Tactic
import AFPublic.Shared.RepresentationTheory.Quiver.FixedDivisor.EqualDimensional
public import AFPublic.Shared.RepresentationTheory.Quiver.SemiInvariant.WeightSpaces
import AFPublic.Shared.RepresentationTheory.Quiver.SemiInvariant.PrimeFactor
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.CharZero.Infinite

/-! # Asymptotic prime order of semi-invariant spaces -/

@[expose] public section

noncomputable section

namespace MvPolynomial

variable {σ k : Type*} [Field k]

/-- A nonzero polynomial subspace has a section of some finite natural prime order. -/
theorem exists_primeMultiplicity (p : MvPolynomial σ k)
    (V : Submodule k (MvPolynomial σ k)) (hV : V ≠ ⊥) :
    ∃ n : ℕ, ∃ s ∈ V, s ≠ 0 ∧ multiplicity p s = n := by
  obtain ⟨s, hs, hs0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV
  exact ⟨_, s, hs, hs0, rfl⟩

/-- The minimum prime order in a nonzero polynomial subspace. -/
def minPrimeMultiplicity (p : MvPolynomial σ k)
    (V : Submodule k (MvPolynomial σ k)) (hV : V ≠ ⊥) : ℕ := by
  classical
  exact Nat.find (exists_primeMultiplicity p V hV)

/-- A nonzero section realizes the minimum order. -/
theorem exists_minPrimeMultiplicity (p : MvPolynomial σ k)
    (V : Submodule k (MvPolynomial σ k)) (hV : V ≠ ⊥) :
    ∃ s ∈ V, s ≠ 0 ∧ multiplicity p s = minPrimeMultiplicity p V hV :=
  by
    classical
    exact Nat.find_spec (exists_primeMultiplicity p V hV)

/-- The minimum order is bounded by the order of every nonzero section. -/
theorem minPrimeMultiplicity_le (p : MvPolynomial σ k)
    {V : Submodule k (MvPolynomial σ k)} (hV : V ≠ ⊥)
    {s : MvPolynomial σ k} (hs : s ∈ V) (hs0 : s ≠ 0) :
    minPrimeMultiplicity p V hV ≤ multiplicity p s :=
  by
    classical
    exact Nat.find_min' (exists_primeMultiplicity p V hV) ⟨s, hs, hs0, rfl⟩

/-- Multiplication by a fixed nonzero polynomial shifts the minimum order exactly. -/
theorem minPrimeMultiplicity_map_mul (p : MvPolynomial σ k) (hp : Prime p)
    {f : MvPolynomial σ k} (hf : f ≠ 0)
    {V : Submodule k (MvPolynomial σ k)} (hV : V ≠ ⊥)
    (hmap : V.map (LinearMap.mulLeft k f) ≠ ⊥) :
    minPrimeMultiplicity p (V.map (LinearMap.mulLeft k f)) hmap =
      multiplicity p f + minPrimeMultiplicity p V hV := by
  apply le_antisymm
  · obtain ⟨s, hs, hs0, hmin⟩ := exists_minPrimeMultiplicity p V hV
    have hle := minPrimeMultiplicity_le p hmap
      (Submodule.mem_map.mpr ⟨s, hs, rfl⟩) (mul_ne_zero hf hs0)
    simpa only [LinearMap.mulLeft_apply,
      multiplicity_mul hp (FiniteMultiplicity.of_prime_left hp (mul_ne_zero hf hs0)),
      hmin] using hle
  · obtain ⟨s, hs, hs0, hmin⟩ :=
      exists_minPrimeMultiplicity p (V.map (LinearMap.mulLeft k f)) hmap
    obtain ⟨t, ht, rfl⟩ := Submodule.mem_map.mp hs
    have ht0 : t ≠ 0 := by intro hz; simp [hz] at hs0
    rw [← hmin, LinearMap.mulLeft_apply,
      multiplicity_mul hp (FiniteMultiplicity.of_prime_left hp (mul_ne_zero hf ht0))]
    exact Nat.add_le_add_left (minPrimeMultiplicity_le p hV ht ht0) _

end MvPolynomial

namespace Quiver.RepSpace

open MvPolynomial Filter
open scoped Topology

universe u v w

variable {k : Type u} [Field k] {Q : Type v} [Quiver.{w} Q]
variable [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]
variable {α : Q → ℕ} {θ η : Q → ℤ}

/-- Effectivity is preserved by every nonnegative dilation, including zero. -/
theorem semiInvariants_nsmul_ne_bot_of_ne_bot
    (hθ : semiInvariants k α θ ≠ ⊥) (N : ℕ) :
    semiInvariants k α (N • θ) ≠ ⊥ := by
  obtain ⟨s, hs, hs0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hθ
  exact (Submodule.ne_bot_iff _).mpr ⟨s ^ N, pow_mem_semiInvariants hs N, pow_ne_zero N hs0⟩

/-- Effective weights are closed under addition. -/
theorem semiInvariants_add_ne_bot (hθ : semiInvariants k α θ ≠ ⊥)
    (hη : semiInvariants k α η ≠ ⊥) : semiInvariants k α (θ + η) ≠ ⊥ := by
  obtain ⟨s, hs, hs0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hθ
  obtain ⟨t, ht, ht0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hη
  exact (Submodule.ne_bot_iff _).mpr ⟨s * t, mul_mem_semiInvariants hs ht, mul_ne_zero hs0 ht0⟩

/-- Minimum prime order in the `N`th dilated weight space. -/
def minPrimeMultiplicityAt (p : MvPolynomial (RepVar α) k) (θ : Q → ℤ)
    (hθ : semiInvariants k α θ ≠ ⊥) (N : ℕ) : ℕ :=
  minPrimeMultiplicity p (semiInvariants k α (N • θ))
    (semiInvariants_nsmul_ne_bot_of_ne_bot hθ N)

/-- Multiplication of minimizing sections gives subadditivity in the scale. -/
theorem minPrimeMultiplicityAt_add_le (p : MvPolynomial (RepVar α) k) (hp : Prime p)
    (hθ : semiInvariants k α θ ≠ ⊥) (M N : ℕ) :
    minPrimeMultiplicityAt p θ hθ (M + N) ≤
      minPrimeMultiplicityAt p θ hθ M + minPrimeMultiplicityAt p θ hθ N := by
  obtain ⟨s, hs, hs0, hsm⟩ := exists_minPrimeMultiplicity p _
    (semiInvariants_nsmul_ne_bot_of_ne_bot hθ M)
  obtain ⟨t, ht, ht0, htm⟩ := exists_minPrimeMultiplicity p _
    (semiInvariants_nsmul_ne_bot_of_ne_bot hθ N)
  have hst : s * t ∈ semiInvariants k α ((M + N) • θ) := by
    simpa only [add_nsmul] using mul_mem_semiInvariants hs ht
  exact (minPrimeMultiplicity_le p _ hst (mul_ne_zero hs0 ht0)).trans_eq
    (by rw [multiplicity_mul hp (FiniteMultiplicity.of_prime_left hp
      (mul_ne_zero hs0 ht0)), hsm, htm]; rfl)

/-- The real-valued minimum-order sequence is subadditive. -/
theorem subadditive_minPrimeMultiplicityAt (p : MvPolynomial (RepVar α) k) (hp : Prime p)
    (hθ : semiInvariants k α θ ≠ ⊥) :
    Subadditive (fun N ↦ (minPrimeMultiplicityAt p θ hθ N : ℝ)) := by
  intro M N
  dsimp only
  exact_mod_cast minPrimeMultiplicityAt_add_le p hp hθ M N

private theorem primeMultiplicity_ratios_bddBelow (p : MvPolynomial (RepVar α) k)
    (hθ : semiInvariants k α θ ≠ ⊥) :
    BddBelow (Set.range fun N ↦ (minPrimeMultiplicityAt p θ hθ N : ℝ) / N) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨N, rfl⟩
  positivity

/-- The asymptotic prime order, defined by Fekete's infimum of normalized minimum orders. -/
def asymptoticPrimeMultiplicity (p : MvPolynomial (RepVar α) k) (hp : Prime p)
    (θ : Q → ℤ) (hθ : semiInvariants k α θ ≠ ⊥) : ℝ :=
  (subadditive_minPrimeMultiplicityAt p hp hθ).lim

/-- Fekete convergence for minimum orders. -/
theorem tendsto_asymptoticPrimeMultiplicity (p : MvPolynomial (RepVar α) k) (hp : Prime p)
    (hθ : semiInvariants k α θ ≠ ⊥) :
    Tendsto (fun N ↦ (minPrimeMultiplicityAt p θ hθ N : ℝ) / N) atTop
      (𝓝 (asymptoticPrimeMultiplicity p hp θ hθ)) :=
  (subadditive_minPrimeMultiplicityAt p hp hθ).tendsto_lim
    (primeMultiplicity_ratios_bddBelow p hθ)

/-- Asymptotic prime order is nonnegative. -/
theorem asymptoticPrimeMultiplicity_nonneg (p : MvPolynomial (RepVar α) k) (hp : Prime p)
    (hθ : semiInvariants k α θ ≠ ⊥) : 0 ≤ asymptoticPrimeMultiplicity p hp θ hθ :=
  ge_of_tendsto (tendsto_asymptoticPrimeMultiplicity p hp hθ)
    (Eventually.of_forall fun N ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg N))

/-- The asymptotic order is bounded by the minimum order at unit scale. -/
theorem asymptoticPrimeMultiplicity_le_unit (p : MvPolynomial (RepVar α) k) (hp : Prime p)
    (hθ : semiInvariants k α θ ≠ ⊥) :
    asymptoticPrimeMultiplicity p hp θ hθ ≤ minPrimeMultiplicityAt p θ hθ 1 := by
  simpa only [asymptoticPrimeMultiplicity, Nat.cast_one, div_one] using
    (subadditive_minPrimeMultiplicityAt p hp hθ).lim_le_div
    (primeMultiplicity_ratios_bddBelow p hθ) (n := 1) one_ne_zero

/-- Multiplying minimizing sections at equal scales gives weight subadditivity. -/
theorem minPrimeMultiplicityAt_weight_add_le (p : MvPolynomial (RepVar α) k) (hp : Prime p)
    (hθ : semiInvariants k α θ ≠ ⊥) (hη : semiInvariants k α η ≠ ⊥) (N : ℕ) :
    minPrimeMultiplicityAt p (θ + η) (semiInvariants_add_ne_bot hθ hη) N ≤
      minPrimeMultiplicityAt p θ hθ N + minPrimeMultiplicityAt p η hη N := by
  obtain ⟨s, hs, hs0, hsm⟩ := exists_minPrimeMultiplicity p _
    (semiInvariants_nsmul_ne_bot_of_ne_bot hθ N)
  obtain ⟨t, ht, ht0, htm⟩ := exists_minPrimeMultiplicity p _
    (semiInvariants_nsmul_ne_bot_of_ne_bot hη N)
  have hst : s * t ∈ semiInvariants k α (N • (θ + η)) := by
    simpa only [nsmul_add] using mul_mem_semiInvariants hs ht
  exact (minPrimeMultiplicity_le p _ hst (mul_ne_zero hs0 ht0)).trans_eq
    (by rw [multiplicity_mul hp (FiniteMultiplicity.of_prime_left hp
      (mul_ne_zero hs0 ht0)), hsm, htm]; rfl)

/-- Asymptotic prime order is subadditive in the weight. -/
theorem asymptoticPrimeMultiplicity_add_le (p : MvPolynomial (RepVar α) k) (hp : Prime p)
    (hθ : semiInvariants k α θ ≠ ⊥) (hη : semiInvariants k α η ≠ ⊥) :
    asymptoticPrimeMultiplicity p hp (θ + η) (semiInvariants_add_ne_bot hθ hη) ≤
      asymptoticPrimeMultiplicity p hp θ hθ + asymptoticPrimeMultiplicity p hp η hη := by
  apply le_of_tendsto_of_tendsto (tendsto_asymptoticPrimeMultiplicity p hp _)
    ((tendsto_asymptoticPrimeMultiplicity p hp hθ).add
      (tendsto_asymptoticPrimeMultiplicity p hp hη))
  apply Eventually.of_forall
  intro N
  dsimp only
  rw [← add_div]
  exact div_le_div_of_nonneg_right
    (by exact_mod_cast minPrimeMultiplicityAt_weight_add_le p hp hθ hη N)
    (Nat.cast_nonneg N)

/-- Iterated dilations agree without a finite-dimensionality assumption. -/
theorem minPrimeMultiplicityAt_nsmul (p : MvPolynomial (RepVar α) k)
    (hθ : semiInvariants k α θ ≠ ⊥) (q N : ℕ) :
    minPrimeMultiplicityAt p (q • θ) (semiInvariants_nsmul_ne_bot_of_ne_bot hθ q) N =
      minPrimeMultiplicityAt p θ hθ (q * N) := by
  simp only [minPrimeMultiplicityAt, smul_smul, mul_comm N q]

/-- Positive integral homogeneity, using convergence along the multiples of `q`. -/
theorem asymptoticPrimeMultiplicity_nsmul (p : MvPolynomial (RepVar α) k) (hp : Prime p)
    (hθ : semiInvariants k α θ ≠ ⊥) {q : ℕ} (hq : 0 < q) :
    asymptoticPrimeMultiplicity p hp (q • θ)
      (semiInvariants_nsmul_ne_bot_of_ne_bot hθ q) =
      q * asymptoticPrimeMultiplicity p hp θ hθ := by
  have hcofinal : Tendsto (fun N : ℕ ↦ q * N) atTop atTop := by
    apply tendsto_atTop_mono (fun N ↦ ?_) tendsto_id
    exact Nat.le_mul_of_pos_left N hq
  have hlim := ((tendsto_asymptoticPrimeMultiplicity p hp hθ).comp hcofinal).const_mul
    (q : ℝ)
  apply tendsto_nhds_unique (tendsto_asymptoticPrimeMultiplicity p hp _) (hlim.congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with N hN
  dsimp
  rw [minPrimeMultiplicityAt_nsmul p hθ q N, Nat.cast_mul]
  have hqr : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  field_simp

/-- An onto multiplier shifts minimum orders at every scale. -/
theorem minPrimeMultiplicityAt_add_eq_of_mul_eq [IsAlgClosed k] [CharZero k]
    (hDS : DeterminantalSpanning k α) (p : MvPolynomial (RepVar α) k) (hp : Prime p)
    {f : MvPolynomial (RepVar α) k} (hf : f ∈ semiInvariants k α η) (hf0 : f ≠ 0)
    (hθ : semiInvariants k α θ ≠ ⊥)
    (hmul : semiInvariants k α (θ + η) =
      (semiInvariants k α θ).map (LinearMap.mulLeft k f)) (N : ℕ) :
    minPrimeMultiplicityAt p (θ + η)
      (semiInvariants_add_ne_bot hθ ((Submodule.ne_bot_iff _).mpr ⟨f, hf, hf0⟩)) N =
      N * multiplicity p f + minPrimeMultiplicityAt p θ hθ N := by
  have heq := semiInvariants_nsmul_add_eq_pow_smul hDS hf hf0 hθ hmul N
  have htarget := semiInvariants_nsmul_ne_bot_of_ne_bot
    (semiInvariants_add_ne_bot hθ ((Submodule.ne_bot_iff _).mpr ⟨f, hf, hf0⟩)) N
  have hmap : (semiInvariants k α (N • θ)).map (LinearMap.mulLeft k (f ^ N)) ≠ ⊥ :=
    heq ▸ htarget
  have horder := minPrimeMultiplicity_map_mul p hp (pow_ne_zero N hf0)
    (semiInvariants_nsmul_ne_bot_of_ne_bot hθ N) hmap
  simpa only [minPrimeMultiplicityAt, ← heq, multiplicity_pow hp] using horder

/-- Onto multiplication shifts the asymptotic order by the order of its multiplier. -/
theorem asymptoticPrimeMultiplicity_add_eq_of_mul_eq [IsAlgClosed k] [CharZero k]
    (hDS : DeterminantalSpanning k α) (p : MvPolynomial (RepVar α) k) (hp : Prime p)
    {f : MvPolynomial (RepVar α) k} (hf : f ∈ semiInvariants k α η) (hf0 : f ≠ 0)
    (hθ : semiInvariants k α θ ≠ ⊥)
    (hmul : semiInvariants k α (θ + η) =
      (semiInvariants k α θ).map (LinearMap.mulLeft k f)) :
    asymptoticPrimeMultiplicity p hp (θ + η)
      (semiInvariants_add_ne_bot hθ ((Submodule.ne_bot_iff _).mpr ⟨f, hf, hf0⟩)) =
      asymptoticPrimeMultiplicity p hp θ hθ + multiplicity p f := by
  apply tendsto_nhds_unique (tendsto_asymptoticPrimeMultiplicity p hp _)
    (((tendsto_asymptoticPrimeMultiplicity p hp hθ).add_const
      (multiplicity p f : ℝ)).congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with N hN
  rw [minPrimeMultiplicityAt_add_eq_of_mul_eq hDS p hp hf hf0 hθ hmul, Nat.cast_add,
    Nat.cast_mul]
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  field_simp
  ring

/-- The zero weight is effective. -/
theorem semiInvariants_zero_ne_bot : semiInvariants k α (0 : Q → ℤ) ≠ ⊥ :=
  (Submodule.ne_bot_iff _).mpr ⟨1, one_mem_semiInvariants, one_ne_zero⟩

/-- The zero weight has zero asymptotic prime order. -/
theorem asymptoticPrimeMultiplicity_zero (p : MvPolynomial (RepVar α) k) (hp : Prime p) :
    asymptoticPrimeMultiplicity p hp (0 : Q → ℤ) semiInvariants_zero_ne_bot = 0 := by
  apply le_antisymm _ (asymptoticPrimeMultiplicity_nonneg p hp _)
  apply (asymptoticPrimeMultiplicity_le_unit p hp _).trans
  have hmin := minPrimeMultiplicity_le p
    (semiInvariants_nsmul_ne_bot_of_ne_bot
      (semiInvariants_zero_ne_bot (k := k) (α := α)) 1)
    (s := 1) (by simpa using (one_mem_semiInvariants (k := k) (α := α))) one_ne_zero
  have hz : minPrimeMultiplicityAt p (0 : Q → ℤ) semiInvariants_zero_ne_bot 1 = 0 :=
    Nat.eq_zero_of_le_zero
      (by simpa only [minPrimeMultiplicityAt, multiplicity_one_right] using hmin)
  simp only [hz, Nat.cast_zero, le_refl]

/-- Integral homogeneity also holds for the zero scalar. -/
theorem asymptoticPrimeMultiplicity_nsmul_all (p : MvPolynomial (RepVar α) k)
    (hp : Prime p) (hθ : semiInvariants k α θ ≠ ⊥) (q : ℕ) :
    asymptoticPrimeMultiplicity p hp (q • θ)
      (semiInvariants_nsmul_ne_bot_of_ne_bot hθ q) =
      q * asymptoticPrimeMultiplicity p hp θ hθ := by
  cases q with
  | zero => simpa only [zero_nsmul, Nat.cast_zero, zero_mul] using
      asymptoticPrimeMultiplicity_zero p hp
  | succ q => exact asymptoticPrimeMultiplicity_nsmul p hp hθ (Nat.succ_pos q)

/-- The right Euler weight is additive in the dimension vector. -/
theorem eulerWeightRight_add (x y : Q → ℕ) :
    eulerWeightRight (x + y) = eulerWeightRight x + eulerWeightRight y := by
  ext i
  simp [eulerWeightRight_apply, mul_add, Finset.sum_add_distrib]
  ring

/-- The right Euler weight respects integral dilation. -/
theorem eulerWeightRight_nsmul (N : ℕ) (x : Q → ℕ) :
    eulerWeightRight (N • x) = N • eulerWeightRight x := by
  ext i
  simp only [eulerWeightRight_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_mul]
  simp [Finset.mul_sum, mul_add, mul_neg, mul_left_comm]

/-- The zero dimension has zero Euler weight. -/
theorem eulerWeightRight_zero : eulerWeightRight (0 : Q → ℕ) = 0 := by
  ext i
  simp [eulerWeightRight_apply]

/-- On an acyclic quiver a nonzero dimension has nonzero right Euler weight. -/
theorem eulerWeightRight_ne_zero_of_ne_zero {h : Q → ℕ} (hQ : IsAcyclicBy h)
    {e : Q → ℕ} (he : e ≠ 0) : eulerWeightRight e ≠ 0 := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, e i ≠ 0 := by
    by_contra! hz
    exact he (funext hz)
  let S := Finset.univ.filter fun i ↦ e i ≠ 0
  obtain ⟨i, hi, hmax⟩ := S.exists_max_image h ⟨i, by simpa [S] using hi⟩
  have hei : e i ≠ 0 := (Finset.mem_filter.mp hi).2
  intro hz
  have hz' := congrFun hz i
  have hsum : ∑ j, (Fintype.card (i ⟶ j) : ℤ) * e j = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    by_cases hej : e j = 0
    · simp [hej]
    · have hji := hmax j (by simp [S, hej])
      have hn : IsEmpty (i ⟶ j) := ⟨fun a ↦ (hQ i j ⟨a⟩).not_ge hji⟩
      let := hn
      simp
  rw [eulerWeightRight_apply, hsum] at hz'
  simp only [Pi.zero_apply, add_zero, neg_eq_zero, Nat.cast_eq_zero] at hz'
  exact hei hz'

/-- A nonzero section of nonzero weight on a sincere source has a prime divisor. -/
theorem exists_prime_dvd_of_mem_semiInvariants [Infinite k] (hα : ∀ i, 0 < α i)
    (hη : η ≠ 0) {f : MvPolynomial (RepVar α) k}
    (hf : f ∈ semiInvariants k α η) (hf0 : f ≠ 0) :
    ∃ p : MvPolynomial (RepVar α) k, Irreducible p ∧ p ∣ f ∧
      0 < multiplicity p f := by
  have hfu : ¬ IsUnit f := by
    intro hunit
    obtain ⟨c, hc, rfl⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp hunit
    exact hη (eq_zero_of_C_mem_semiInvariants hc.ne_zero hf hα)
  obtain ⟨p, hp, hpf⟩ := WfDvdMonoid.exists_irreducible_factor hfu hf0
  exact ⟨p, hp, hpf, multiplicity_pos_of_dvd hpf (FiniteMultiplicity.of_prime_left
    hp.prime hf0)⟩

/-- Multiplication by a nonzero section is injective, so dimensions do not decrease. -/
theorem finrank_semiInvariants_le_add (hDS : DeterminantalSpanning k α)
    {f : MvPolynomial (RepVar α) k} (hf : f ∈ semiInvariants k α η) (hf0 : f ≠ 0) :
    Module.finrank k (semiInvariants k α θ) ≤
      Module.finrank k (semiInvariants k α (θ + η)) := by
  let := hDS.finiteDimensional (θ + η)
  have hinj : Function.Injective (LinearMap.mulLeft k f) :=
    fun _ _ hab ↦ mul_left_cancel₀ hf0 hab
  have hle : (semiInvariants k α θ).map (LinearMap.mulLeft k f) ≤
      semiInvariants k α (θ + η) := by
    intro t ht
    obtain ⟨s, hs, rfl⟩ := Submodule.mem_map.mp ht
    simpa only [LinearMap.mulLeft_apply, add_comm] using mul_mem_semiInvariants hf hs
  rw [(Submodule.equivMapOfInjective (LinearMap.mulLeft k f) hinj _).finrank_eq]
  exact Submodule.finrank_mono hle

/-- Equal finite dimensions turn multiplication into an equality of complete spaces. -/
theorem semiInvariants_add_eq_map_of_finrank_eq (hDS : DeterminantalSpanning k α)
    {f : MvPolynomial (RepVar α) k} (hf : f ∈ semiInvariants k α η) (hf0 : f ≠ 0)
    (hdim : Module.finrank k (semiInvariants k α θ) =
      Module.finrank k (semiInvariants k α (θ + η))) :
    semiInvariants k α (θ + η) =
      (semiInvariants k α θ).map (LinearMap.mulLeft k f) := by
  let := hDS.finiteDimensional (θ + η)
  have hinj : Function.Injective (LinearMap.mulLeft k f) :=
    fun _ _ hab ↦ mul_left_cancel₀ hf0 hab
  apply Eq.symm
  apply Submodule.eq_of_le_of_finrank_eq
  · intro t ht
    obtain ⟨s, hs, rfl⟩ := Submodule.mem_map.mp ht
    simpa only [LinearMap.mulLeft_apply, add_comm] using mul_mem_semiInvariants hf hs
  · rw [← (Submodule.equivMapOfInjective (LinearMap.mulLeft k f) hinj _).finrank_eq]
    exact hdim

/-- Reduction-lemma-1 for effective weights: every adjacent coefficient strictly increases
along a segment whose final complete weight space has no common prime divisor. -/
theorem finrank_lt_succ_along_effective_segment [IsAlgClosed k] [CharZero k]
    (hDS : DeterminantalSpanning k α) (hα : ∀ i, 0 < α i)
    (hθ : semiInvariants k α θ ≠ ⊥) (hη : semiInvariants k α η ≠ ⊥)
    (hη0 : η ≠ 0) {m j : ℕ} (hj : j < m)
    (hgcd : ∀ p : MvPolynomial (RepVar α) k, Irreducible p →
      ∃ s ∈ semiInvariants k α (θ + m • η), ¬ p ∣ s) :
    Module.finrank k (semiInvariants k α (θ + j • η)) <
      Module.finrank k (semiInvariants k α (θ + (j + 1) • η)) := by
  obtain ⟨f, hf, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hη
  have hstep : θ + (j + 1) • η = (θ + j • η) + η := by
    simp only [add_nsmul, one_nsmul, add_assoc]
  have hweak : Module.finrank k (semiInvariants k α (θ + j • η)) ≤
      Module.finrank k (semiInvariants k α (θ + (j + 1) • η)) := by
    rw [hstep]
    exact finrank_semiInvariants_le_add hDS hf hf0
  by_contra hn
  have heq := Nat.le_antisymm hweak (Nat.le_of_not_gt hn)
  have hmul := semiInvariants_add_eq_map_of_finrank_eq hDS (θ := θ + j • η) hf hf0
    (by rw [hstep] at heq; exact heq)
  obtain ⟨p, hp, _, hpf⟩ := exists_prime_dvd_of_mem_semiInvariants hα hη0 hf hf0
  have hR (n : ℕ) : semiInvariants k α (θ + n • η) ≠ ⊥ :=
    semiInvariants_add_ne_bot hθ (semiInvariants_nsmul_ne_bot_of_ne_bot hη n)
  let v (n : ℕ) := asymptoticPrimeMultiplicity p hp.prime (θ + n • η) (hR n)
  have hvstep : v (j + 1) = v j + multiplicity p f := by
    simpa only [v, ← hstep] using
      asymptoticPrimeMultiplicity_add_eq_of_mul_eq hDS p hp.prime hf hf0 (hR j) hmul
  let d := m - j - 1
  have hm : m = j + d + 1 := by dsimp [d]; lia
  have hinterp : (d + 1) • (θ + (j + 1) • η) =
      d • (θ + j • η) + (θ + m • η) := by
    rw [hm]
    module
  have hsub := asymptoticPrimeMultiplicity_add_le p hp.prime
    (semiInvariants_nsmul_ne_bot_of_ne_bot (hR j) d) (hR m)
  have hbound : (d + 1 : ℕ) * v (j + 1) ≤ d * v j + v m := by
    rw [← asymptoticPrimeMultiplicity_nsmul_all p hp.prime (hR (j + 1)) (d + 1)]
    simpa only [hinterp, v,
      asymptoticPrimeMultiplicity_nsmul_all p hp.prime (hR j) d] using hsub
  have hvj : 0 ≤ v j := asymptoticPrimeMultiplicity_nonneg p hp.prime (hR j)
  have hpos : (0 : ℝ) < multiplicity p f := by exact_mod_cast hpf
  have hvm : 0 < v m := by
    rw [hvstep] at hbound
    push_cast at hbound
    nlinarith [Nat.cast_nonneg (α := ℝ) d]
  obtain ⟨s, hs, hps⟩ := hgcd p hp
  have hs0 : s ≠ 0 := by intro hz; exact hps (hz ▸ dvd_zero p)
  have hunit := asymptoticPrimeMultiplicity_le_unit p hp.prime (hR m)
  have hmin := minPrimeMultiplicity_le p
    (semiInvariants_nsmul_ne_bot_of_ne_bot (hR m) 1) (by simpa using hs) hs0
  have hmult : 0 < multiplicity p s := by
    have hmin' : (minPrimeMultiplicityAt p (θ + m • η) (hR m) 1 : ℝ) ≤
        multiplicity p s := by exact_mod_cast hmin
    exact_mod_cast hvm.trans_le (hunit.trans hmin')
  exact hps (dvd_of_multiplicity_pos hmult)

/-- The nonzero Euler weight spaces and the circle coefficients have equivalent positivity
under determinantal spanning. -/
theorem circ_pos_iff_semiInvariants_ne_bot (hDS : DeterminantalSpanning k α)
    (x : Q → ℕ) :
    0 < circ k α x ↔ semiInvariants k α (eulerWeightRight x) ≠ ⊥ := by
  let := hDS.finiteDimensional (eulerWeightRight x)
  exact Module.finrank_pos_iff.trans Submodule.nontrivial_iff_ne_bot

/-- Effective dimensions are closed under addition. -/
theorem circ_add_pos (hDS : DeterminantalSpanning k α) {x y : Q → ℕ}
    (hx : 0 < circ k α x) (hy : 0 < circ k α y) : 0 < circ k α (x + y) := by
  apply (circ_pos_iff_semiInvariants_ne_bot hDS _).mpr
  rw [eulerWeightRight_add]
  exact semiInvariants_add_ne_bot ((circ_pos_iff_semiInvariants_ne_bot hDS x).mp hx)
    ((circ_pos_iff_semiInvariants_ne_bot hDS y).mp hy)

/-- Companion `reduction-lemma-1`: strict increase along an effective dimension segment.
The gcd hypothesis is written out so Shared does not import the paper's `unitGcdOne`. -/
theorem circ_lt_succ_along_effective_segment [IsAlgClosed k] [CharZero k]
    {h : Q → ℕ} (hQ : IsAcyclicBy h)
    (hDS : DeterminantalSpanning k α) (hα : ∀ i, 0 < α i)
    {b C e : Q → ℕ} {m j : ℕ} (hb : b = C + m • e)
    (hC : C = 0 ∨ 0 < circ k α C) (he0 : e ≠ 0) (he : 0 < circ k α e)
    (hgcd : ∀ p : MvPolynomial (RepVar α) k, Irreducible p →
      ∃ s ∈ semiInvariants k α (eulerWeightRight b), ¬ p ∣ s)
    (hj : j < m) :
    circ k α (C + j • e) < circ k α (C + (j + 1) • e) := by
  have hC' : semiInvariants k α (eulerWeightRight C) ≠ ⊥ := by
    rcases hC with rfl | hC
    · rw [eulerWeightRight_zero]
      exact semiInvariants_zero_ne_bot
    · exact (circ_pos_iff_semiInvariants_ne_bot hDS _).mp hC
  have he' := (circ_pos_iff_semiInvariants_ne_bot hDS _).mp he
  have hstrict := finrank_lt_succ_along_effective_segment hDS hα hC' he'
    (eulerWeightRight_ne_zero_of_ne_zero hQ he0) hj
  have hlinear (n : ℕ) : eulerWeightRight (C + n • e) =
      eulerWeightRight C + n • eulerWeightRight e := by
    rw [eulerWeightRight_add, eulerWeightRight_nsmul]
  have hgcd' : ∀ p : MvPolynomial (RepVar α) k, Irreducible p →
      ∃ s ∈ semiInvariants k α (eulerWeightRight C + m • eulerWeightRight e),
        ¬ p ∣ s := by
    intro p hp
    simpa only [← hlinear m, ← hb] using hgcd p hp
  unfold circ
  rw [hlinear, hlinear]
  exact hstrict hgcd'

/-- Companion `reduction-lemma-1`, final numerical bound. -/
theorem le_circ_sub_circ_of_effective_segment [IsAlgClosed k] [CharZero k]
    {h : Q → ℕ} (hQ : IsAcyclicBy h)
    (hDS : DeterminantalSpanning k α) (hα : ∀ i, 0 < α i)
    {b C e : Q → ℕ} {m : ℕ} (hb : b = C + m • e)
    (hC : C = 0 ∨ 0 < circ k α C) (he0 : e ≠ 0) (he : 0 < circ k α e)
    (hgcd : ∀ p : MvPolynomial (RepVar α) k, Irreducible p →
      ∃ s ∈ semiInvariants k α (eulerWeightRight b), ¬ p ∣ s) :
    m ≤ circ k α b - circ k α C := by
  have hbound : ∀ n : ℕ, n ≤ m →
      circ k α C + n ≤ circ k α (C + n • e) := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      have hi := ih (by lia)
      have hs := circ_lt_succ_along_effective_segment hQ hDS hα hb hC he0 he hgcd
        (j := n) (by lia)
      lia
  have hm := hbound m le_rfl
  rw [← hb] at hm
  lia

end Quiver.RepSpace
