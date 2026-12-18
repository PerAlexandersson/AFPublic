/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.SemiInvariant.King
public import AFPublic.Shared.RingTheory.MvPolynomial.PolynomialHartogs
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import AFPublic.Shared.RepresentationTheory.Quiver.SemiInvariant.WeightSpaces
import AFPublic.Shared.RingTheory.UniqueFactorizationDomain.SimultaneousCancellation
import AFPublic.Shared.RingTheory.RelativeEigenfraction
import AFPublic.Shared.AlgebraicGeometry.AffineVariety.Hypersurface
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Tactic

/-! # Boundary poles cancelled by numerical instability -/

public section

namespace Quiver.RepSpace

variable {k Q : Type} [Field k] [Fintype Q] [Quiver.{0} Q]
variable [∀ i j : Q, Fintype (i ⟶ j)] {b : Q → ℕ}

@[expose] def numericalLocus (chi : Q → ℤ) : Set (RepVar b → k) :=
  {x | IsSemistable chi ((arrowCoords b b k).symm x)}

@[expose] def FractionSemiInvariant (theta : Q → ℤ)
    (u v : MvPolynomial (RepVar b) k) : Prop :=
  ∀ g : GaugeGroup k Q (fun i ↦ Fin (b i) → k),
    polynomialGaugePullback b g u * v =
      MvPolynomial.C (weightCharacter theta g : k) * u * polynomialGaugePullback b g v

omit [Quiver Q] [∀ i j : Q, Fintype (i ⟶ j)] in
private theorem character_add (theta eta : Q → ℤ)
    (g : GaugeGroup k Q (fun i ↦ Fin (b i) → k)) :
    weightCharacter (theta + eta) g = weightCharacter theta g * weightCharacter eta g := by
  simp [weightCharacter, zpow_add, Finset.prod_mul_distrib]

omit [Quiver Q] [∀ i j : Q, Fintype (i ⟶ j)] in
private theorem character_nsmul (theta : Q → ℤ) (n : ℕ)
    (g : GaugeGroup k Q (fun i ↦ Fin (b i) → k)) :
    weightCharacter (n • theta) g = weightCharacter theta g ^ n := by
  induction n with
  | zero => simp [weightCharacter]
  | succ n ih => rw [add_nsmul, one_nsmul, character_add, ih, pow_succ]

theorem cleared_fraction_mem {theta eta : Q → ℤ}
    {u v s c : MvPolynomial (RepVar b) k} (hv : v ≠ 0)
    (hfrac : FractionSemiInvariant theta u v) (hs : s ∈ semiInvariants k b eta)
    (A B : ℕ) (hc : s ^ B = v ^ A * c) :
    c * u ^ A ∈ semiInvariants k b (B • eta + A • theta) := by
  intro g
  have he := relative_eigenfraction_power (polynomialGaugePullback b g).toRingHom
    u v s c (MvPolynomial.C (weightCharacter eta g : k))
    (MvPolynomial.C (weightCharacter theta g : k)) A B hv (hfrac g)
    (by simpa only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      MvPolynomial.smul_eq_C_mul] using hs g) hc
  simpa only [character_add, character_nsmul, Units.val_mul, Units.val_pow_eq_pow_val,
    MvPolynomial.smul_eq_C_mul, map_mul, map_pow, mul_assoc,
    AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] using he

omit [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] in
theorem pole_misses_of_local_fractions (O : Set (RepVar b → k))
    {u v : MvPolynomial (RepVar b) k} (hred : IsRelPrime u v)
    (hlocal : ∀ x ∈ O, ∃ a t : MvPolynomial (RepVar b) k,
      MvPolynomial.eval x t ≠ 0 ∧ u * t = v * a)
    {p : MvPolynomial (RepVar b) k} (hp : Prime p) (hpv : p ∣ v) :
    ∀ x ∈ O, MvPolynomial.eval x p ≠ 0 := by
  intro x hx hpx
  obtain ⟨a, t, ht, he⟩ := hlocal x hx
  have hpt : ¬p ∣ t := by
    rintro ⟨q, rfl⟩
    exact ht (by rw [map_mul, hpx, zero_mul])
  have hpu : p ∣ u := (hp.dvd_mul.mp (he.symm ▸ dvd_mul_of_dvd_left hpv a)).resolve_right hpt
  exact hp.not_isUnit (hred hpu hpv)

theorem positive_ray_nonvanishing_numerical [Infinite k] {chi : Q → ℤ}
    (N : ℕ) (hN : 0 < N) {s : MvPolynomial (RepVar b) k}
    (hs : s ∈ semiInvariants k b (N • chi)) (x : RepVar b → k)
    (hx : MvPolynomial.eval x s ≠ 0) : x ∈ numericalLocus chi := by
  have hsem := isSemistable_of_eval_ne_zero hs ((arrowCoords b b k).symm x)
    (by simpa only [LinearEquiv.apply_symm_apply] using hx)
  intro J
  have hh := hsem J
  have hw : weight (N • chi) (fun i ↦ Module.finrank k (J.carrier i)) =
      (N : ℤ) * weight chi (fun i ↦ Module.finrank k (J.carrier i)) := by
    simp [weight, Finset.mul_sum, mul_assoc]
  rw [hw] at hh
  have hNZ : (0 : ℤ) < N := by exact_mod_cast hN
  nlinarith

theorem numerical_denominator_isUnit [IsAlgClosed k] {chi sigma : Q → ℤ}
    {u v s : MvPolynomial (RepVar b) k} (hv : v ≠ 0) (hs0 : s ≠ 0)
    (hred : IsRelPrime u v) (M N : ℕ) (hN : 0 < N)
    (hfrac : FractionSemiInvariant (M • sigma) u v)
    (hs : s ∈ semiInvariants k b (N • chi))
    (hsign : ∀ d : Q → ℕ, d ≤ b → 0 < weight chi d → 0 ≤ weight sigma d)
    (hlocal : ∀ x ∈ numericalLocus chi, ∃ a t : MvPolynomial (RepVar b) k,
      MvPolynomial.eval x t ≠ 0 ∧ u * t = v * a) : IsUnit v := by
  let : StrongNormalizationMonoid (MvPolynomial (RepVar b) k) :=
    UniqueFactorizationMonoid.strongNormalizationMonoid
  by_contra hunit
  have hdiv (p : MvPolynomial (RepVar b) k) (hp : Prime p) (hpv : p ∣ v) : p ∣ s := by
    apply MvPolynomial.dvd_of_forall_eval_eq_zero hp.irreducible
    intro x hpx
    by_contra hx
    exact pole_misses_of_local_fractions _ hred hlocal hp hpv x
      (positive_ray_nonvanishing_numerical N hN hs x hx) hpx
  obtain ⟨p, A, B, c, hp, hpv, _, hB, hc, hpc⟩ :=
    UniqueFactorizationMonoid.exists_power_quotient_not_dvd hv hs0 hunit hdiv
  have hpu : ¬p ∣ u := fun h ↦ hp.not_isUnit (hred h hpv)
  have hph : ¬p ∣ c * u ^ A := fun h ↦
    (hp.dvd_or_dvd h).elim hpc (fun hh ↦ hpu (hp.dvd_of_dvd_pow hh))
  obtain ⟨x, hpx, hval⟩ : ∃ x : RepVar b → k,
      MvPolynomial.eval x p = 0 ∧ MvPolynomial.eval x (c * u ^ A) ≠ 0 := by
    by_contra! hh
    exact hph (MvPolynomial.dvd_of_forall_eval_eq_zero hp.irreducible hh)
  have hx : x ∉ numericalLocus chi := fun hh ↦
    pole_misses_of_local_fractions _ hred hlocal hp hpv x hh hpx
  obtain ⟨J, hJ⟩ : ∃ J : Subrep ((arrowCoords b b k).symm x),
      0 < weight chi (fun i ↦ Module.finrank k (J.carrier i)) := by
    by_contra! hh
    exact hx hh
  have hd : (fun i ↦ Module.finrank k (J.carrier i)) ≤ b := by
    intro i
    simpa using Submodule.finrank_le (J.carrier i)
  have hsig := hsign _ hd hJ
  have hmem := cleared_fraction_mem hv hfrac hs A B hc
  have hw : 0 < weight (B • (N • chi) + A • (M • sigma))
      (fun i ↦ Module.finrank k (J.carrier i)) := by
    have he (theta eta : Q → ℤ) (l m : ℕ) :
        weight (l • theta + m • eta) (fun i ↦ Module.finrank k (J.carrier i)) =
          (l : ℤ) * weight theta (fun i ↦ Module.finrank k (J.carrier i)) +
          (m : ℤ) * weight eta (fun i ↦ Module.finrank k (J.carrier i)) := by
      simp [weight, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
    simp only [smul_smul]
    rw [he]
    push_cast
    have hpN : (0 : ℤ) < B * N := by exact_mod_cast Nat.mul_pos hB hN
    have hm : (0 : ℤ) ≤ A * M := by positivity
    exact add_pos_of_pos_of_nonneg (mul_pos hpN hJ) (mul_nonneg hm hsig)
  exact hval (by simpa only [LinearEquiv.apply_symm_apply] using
    eval_eq_zero_of_mem_semiInvariants_of_weight_pos hmem ((arrowCoords b b k).symm x) J hw)

theorem polynomialGaugePullback_injective [Infinite k]
    (g : GaugeGroup k Q (fun i ↦ Fin (b i) → k)) :
    Function.Injective (polynomialGaugePullback b g) := by
  intro p q hpq
  refine MvPolynomial.funext fun x ↦ ?_
  have he := congrArg (MvPolynomial.eval ((inverseGaugeCoords b g).symm x)) hpq
  simpa only [eval_polynomialGaugePullback, LinearEquiv.apply_symm_apply] using he

theorem numerical_fraction_polynomial [IsAlgClosed k] {chi sigma : Q → ℤ}
    {u v s : MvPolynomial (RepVar b) k} (hv : v ≠ 0) (hs0 : s ≠ 0)
    (M N : ℕ) (hN : 0 < N) (hfrac : FractionSemiInvariant (M • sigma) u v)
    (hs : s ∈ semiInvariants k b (N • chi))
    (hsign : ∀ d : Q → ℕ, d ≤ b → 0 < weight chi d → 0 ≤ weight sigma d)
    (hlocal : ∀ x ∈ numericalLocus chi, ∃ a t : MvPolynomial (RepVar b) k,
      MvPolynomial.eval x t ≠ 0 ∧ u * t = v * a) :
    ∃ q ∈ semiInvariants k b (M • sigma), u = v * q := by
  obtain ⟨u', v', c, hred, rfl, rfl⟩ :=
    UniqueFactorizationMonoid.exists_reduced_factors' u v hv
  have hc : c ≠ 0 := left_ne_zero_of_mul hv
  have hv' : v' ≠ 0 := right_ne_zero_of_mul hv
  have hfrac' : FractionSemiInvariant (M • sigma) u' v' := by
    intro g
    have hcg : polynomialGaugePullback b g c ≠ 0 := fun hh ↦
      hc (polynomialGaugePullback_injective g (hh.trans (map_zero _).symm))
    apply mul_left_cancel₀ (mul_ne_zero hcg hc)
    have he := hfrac g
    simp only [map_mul] at he
    calc
      _ = polynomialGaugePullback b g c * polynomialGaugePullback b g u' * (c * v') := by
        ring
      _ = _ := he
      _ = _ := by ring
  have hlocal' : ∀ x ∈ numericalLocus chi, ∃ a t : MvPolynomial (RepVar b) k,
      MvPolynomial.eval x t ≠ 0 ∧ u' * t = v' * a := by
    intro x hx
    obtain ⟨a, t, ht, he⟩ := hlocal x hx
    refine ⟨a, t, ht, mul_left_cancel₀ hc ?_⟩
    simpa only [mul_assoc] using he
  have hunit := numerical_denominator_isUnit hv' hs0 hred M N hN hfrac' hs hsign hlocal'
  obtain ⟨q, hq⟩ := (hunit.dvd : v' ∣ u')
  refine ⟨q, ?_, by rw [hq]; ring⟩
  intro g
  have hvg : polynomialGaugePullback b g v' ≠ 0 :=
    (hunit.map (polynomialGaugePullback b g).toRingHom).ne_zero
  have he := hfrac' g
  rw [hq, map_mul] at he
  rw [MvPolynomial.smul_eq_C_mul]
  apply mul_left_cancel₀ (mul_ne_zero hvg hv')
  calc
    _ = polynomialGaugePullback b g v' * polynomialGaugePullback b g q * v' := by ring
    _ = _ := he
    _ = _ := by ring

/-- Exact multiplication by an arbitrary boundary product, simultaneously and
including M=0. Only its nonvanishing on the full numerical locus is used. -/
theorem numerical_multiplication_surjective [IsAlgClosed k] {chi sigma epsilon : Q → ℤ}
    {s P : MvPolynomial (RepVar b) k} (hs0 : s ≠ 0) (hP0 : P ≠ 0)
    (M N : ℕ) (hN : 0 < N) (hs : s ∈ semiInvariants k b (N • chi))
    (hP : P ∈ semiInvariants k b epsilon)
    (hsign : ∀ d : Q → ℕ, d ≤ b → 0 < weight chi d → 0 ≤ weight sigma d)
    (hnonvanish : ∀ x ∈ numericalLocus chi, MvPolynomial.eval x P ≠ 0)
    (h : MvPolynomial (RepVar b) k)
    (hh : h ∈ semiInvariants k b (M • sigma + epsilon)) :
    ∃ q ∈ semiInvariants k b (M • sigma), h = P * q := by
  apply numerical_fraction_polynomial hP0 hs0 M N hN ?_ hs hsign
    (fun x hx ↦ ⟨h, P, hnonvanish x hx, mul_comm _ _⟩)
  intro g
  have hhg := hh g
  have hPg := hP g
  simp only [character_add, Units.val_mul, MvPolynomial.smul_eq_C_mul, map_mul] at hhg
  simp only [MvPolynomial.smul_eq_C_mul] at hPg
  rw [hhg, hPg]
  ring

end Quiver.RepSpace
