/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import AFPublic.Shared.AlgebraicGeometry.AffineVariety.AffineZariski
public import Mathlib.RingTheory.KrullDimension.Basic

import AFPublic.Shared.AlgebraicGeometry.AffineVariety.PolynomialImageDim
import Mathlib.RingTheory.Extension.Presentation.Basic
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Algebraic.Integral
import TauCeti.RingTheory.KrullDimension.FiniteType
import AFPublic.Shared.AlgebraicGeometry.AffineVariety.BorelOrbit

/-!
# Algebraic Fiber-Dimension Lower Bound via Noether Normalization

Over an algebraically closed field `K` and finite coordinate index types `σ` and `τ`, this
supporting module proves the irreducible algebraic core of the finite-fiber dimension preservation
theorem: if `C ⊆ σ → K` is Zariski-closed and irreducible, `U₀ = C ∩ D(u₀)` is a nonempty basic
open subset of `C`, and a polynomial map `f x j := MvPolynomial.aeval x (p j)` has finite fibers
on `U₀`, then
`ringKrullDim (MvPolynomial σ K ⧸ MvPolynomial.vanishingIdeal K C) ≤ ringKrullDim (MvPolynomial τ K
⧸ MvPolynomial.vanishingIdeal K (f '' U₀))`.

The proof passes to the generic fiber over the fraction field `F` of the target coordinate domain
`A = K[τ] ⧸ I(f '' U₀)`, applies Noether normalization over `F` when `ringKrullDim A < ringKrullDim
B`, clears denominators of the Noether generators, integrality polynomials, and an integral
nonvanishing multiple of `u₀` into a single nonzero `c ∈ A`, specializes at a `K`-point of `f '' U₀`
where `c ≠ 0`, and uses Going-Up and Hilbert's Nullstellensatz to construct infinitely many points
in a single fiber.

Adapted from PaperLib `PaperLib/AlgebraicGeometry/Variety/AffineDimensionFiber.lean`,
commit `73c76b4` (google-deepmind/formal-papers, Apache-2.0); changes: imports rewritten,
`omega` replaced by `lia`, polynomial extensionality uses `Polynomial.ext`, and the
Jacobson finite-type result uses its Mathlib import directly.

## Main declarations

* `AlgebraicGeometry.ringKrullDim_le_of_finite_fibers_irreducible`: coordinate-ring Krull
  dimension lower bound for finite-fiber polynomial maps on nonempty basic open subsets of
  irreducible affine varieties.
-/

public section

open Order Set TopologicalSpace Topology

namespace AlgebraicGeometry

open MvPolynomial

private lemma exists_nonvanishing_multiple_of_isDomain_of_isIntegral
    {R S : Type*} [CommRing R] [CommRing S] [IsDomain R] [IsDomain S]
    [Algebra R S] [Algebra.IsIntegral R S] {x : S} (hx : x ≠ 0) :
    ∃ (v : S) (q : R), q ≠ 0 ∧ x * v = algebraMap R S q := by
  obtain ⟨v, _, q, hq, hv⟩ :=
    (Algebra.IsIntegral.isIntegral (R := R) x).isAlgebraic.exists_ne_zero_eq_adjoin_mul
      (mem_nonZeroDivisors_of_ne_zero hx)
  exact ⟨v, q, hq, hv⟩

private lemma infinite_nonvanishing_mvPolynomial {K : Type*} [Field K] [Infinite K] {d : ℕ}
    (hd : 0 < d) {q : MvPolynomial (Fin d) K} (hq : q ≠ 0) :
    {t : Fin d → K | MvPolynomial.aeval t q ≠ 0}.Infinite := by
  classical
  have hnot_van : q ∉ MvPolynomial.vanishingIdeal K (Set.univ : Set (Fin d → K)) := by
    rw [MvPolynomial.vanishingIdeal_univ, Ideal.mem_bot]
    exact hq
  rw [MvPolynomial.mem_vanishingIdeal_iff] at hnot_van
  push Not at hnot_van
  obtain ⟨t₀, -, ht₀⟩ := hnot_van
  let i₀ : Fin d := ⟨0, hd⟩
  let line : Fin d → Polynomial K := fun i ↦ if i = i₀ then Polynomial.X else Polynomial.C (t₀ i)
  let P : Polynomial K := MvPolynomial.aeval line q
  have hP_eval (lam : K) : P.eval lam = MvPolynomial.aeval (Function.update t₀ i₀ lam) q := by
    have hcomp := DFunLike.congr_fun
      (MvPolynomial.comp_aeval (R := K) line ((Polynomial.aeval lam).restrictScalars K)) q
    simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply,
      Polynomial.coe_aeval_eq_eval] at hcomp
    change P.eval lam = MvPolynomial.aeval (fun i ↦ (line i).eval lam) q at hcomp
    rw [hcomp]
    congr 2
    funext i
    by_cases hi : i = i₀ <;> simp [line, hi]
  have hP_ne : P ≠ 0 := fun h0 ↦ ht₀ (by simpa [h0] using (hP_eval (t₀ i₀)).symm)
  have hinf_lam : {lam : K | P.eval lam ≠ 0}.Infinite := by
    have hroots : ({lam : K | P.eval lam = 0}).Finite := by
      have : {lam : K | P.eval lam = 0} = (P.roots.toFinset : Set K) := by
        ext lam; simp [Polynomial.mem_roots hP_ne]
      exact this ▸ P.roots.toFinset.finite_toSet
    exact hroots.infinite_compl
  have hinj : Set.InjOn (fun lam ↦ Function.update t₀ i₀ lam) {lam : K | P.eval lam ≠ 0} :=
    fun _ _ _ _ heq ↦ by simpa using congrFun heq i₀
  refine (hinf_lam.image hinj).mono ?_
  rintro _ ⟨lam, hlam, rfl⟩
  change MvPolynomial.aeval (Function.update t₀ i₀ lam) q ≠ 0
  rwa [← hP_eval lam]

private lemma liftDivC_spec {A : Type*} [CommRing A] [IsDomain A] {c : A} (hc : c ≠ 0)
    (r : FractionRing A) (num den : A) (hden : den ∈ nonZeroDivisors A) (hdvd : den ∣ c)
    (hr : r = IsLocalization.mk' (FractionRing A) num ⟨den, hden⟩) :
    let hunit : IsUnit (algebraMap A (FractionRing A) c) :=
      isUnit_iff_ne_zero.2 (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
        (mem_nonZeroDivisors_of_ne_zero hc))
    let ι : Localization.Away c →+* FractionRing A := IsLocalization.Away.lift c hunit
    ι (algebraMap A (Localization.Away c) (num * hdvd.choose) * IsLocalization.Away.invSelf c) =
      r := by
  intro hunit ι
  have hinv_c : ι (IsLocalization.Away.invSelf c) = (algebraMap A (FractionRing A) c)⁻¹ := by
    apply hunit.mul_left_cancel
    conv_lhs => rw [← IsLocalization.Away.lift_eq (S := Localization.Away c) c hunit c]
    rw [← map_mul, IsLocalization.Away.mul_invSelf, map_one, mul_inv_cancel₀ hunit.ne_zero]
  apply (IsLocalization.map_units (FractionRing A) ⟨den, hden⟩).mul_right_cancel
  calc
    ι (algebraMap A _ (num * hdvd.choose) * IsLocalization.Away.invSelf c) *
        algebraMap A (FractionRing A) den
        = (algebraMap A (FractionRing A) (num * hdvd.choose) *
            (algebraMap A (FractionRing A) c)⁻¹) * algebraMap A (FractionRing A) den := by
          rw [map_mul, IsLocalization.Away.lift_eq, hinv_c]
    _ = algebraMap A (FractionRing A) num *
          (algebraMap A (FractionRing A) (den * hdvd.choose) *
            (algebraMap A (FractionRing A) c)⁻¹) := by rw [map_mul, map_mul]; ring
    _ = algebraMap A (FractionRing A) num := by
        rw [← hdvd.choose_spec, mul_inv_cancel₀ hunit.ne_zero, mul_one]
    _ = r * algebraMap A (FractionRing A) den := by
        rw [hr, IsLocalization.mk'_spec (FractionRing A) num ⟨den, hden⟩]

private lemma exists_integral_noether_away
    {K A B : Type*} [Field K] [CommRing A] [CommRing B] [IsDomain A] [IsDomain B]
    [Algebra K A] [Algebra K B] [Algebra.FiniteType K A] [Algebra.FiniteType K B]
    (φ : A →ₐ[K] B) (hφ_inj : Function.Injective φ) (hlt : ringKrullDim A < ringKrullDim B)
    (u₀_bar : B) (hu₀ : u₀_bar ≠ 0) :
    ∃ (d : ℕ) (c : A) (α₀ : Fin d →₀ ℕ) (num_α₀ den_α₀ : A)
      (v' : Localization.Away (φ c)) (q₁ : MvPolynomial (Fin d) (Localization.Away c))
      (g' : MvPolynomial (Fin d) (Localization.Away c) →+* Localization.Away (φ c)),
      0 < d ∧ c ≠ 0 ∧ num_α₀ ∣ c ∧ Function.Injective g' ∧ g'.IsIntegral ∧
      (∀ (a : A), g' (MvPolynomial.C (algebraMap A _ a)) = algebraMap B _ (φ a)) ∧
      (∀ (k : K), g' (MvPolynomial.C (algebraMap K _ k)) = algebraMap K _ k) ∧
      algebraMap B _ u₀_bar * v' = g' q₁ ∧
      algebraMap A (Localization.Away c) den_α₀ * q₁.coeff α₀ =
        algebraMap A (Localization.Away c) num_α₀ := by
  classical
  let _ : Algebra A B := φ.toRingHom.toAlgebra
  have _ : IsScalarTower K A B := IsScalarTower.of_algebraMap_eq fun c ↦ (φ.commutes c).symm
  have _ : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective A B).2 hφ_inj
  let F := FractionRing A
  let S₀ : Submonoid A := nonZeroDivisors A
  let M₀ : Submonoid B := Algebra.algebraMapSubmonoid B S₀
  have hM₀_le : M₀ ≤ nonZeroDivisors B := by
    rintro _ ⟨a, ha, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero fun h0 ↦
      nonZeroDivisors.ne_zero ha (hφ_inj (h0.trans (map_zero φ).symm))
  let B_F := Localization M₀
  have _ : IsDomain B_F := IsLocalization.isDomain_localization hM₀_le
  let f_FB : F →+* B_F := IsLocalization.map B_F φ.toRingHom fun a ha ↦
    Submonoid.mem_comap.2 (show φ.toRingHom a ∈ M₀ from ⟨a, ha, rfl⟩)
  let _ : Algebra F B_F := f_FB.toAlgebra
  have _ : IsScalarTower A F B_F := IsScalarTower.of_algebraMap_eq fun a ↦ by
    change algebraMap B B_F (φ a) = f_FB (algebraMap A F a)
    exact (IsLocalization.map_eq _ a).symm
  have _ : IsScalarTower A B B_F := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower K B B_F := IsScalarTower.of_algebraMap_eq fun r ↦ by
    rw [IsScalarTower.algebraMap_apply K B B_F, IsScalarTower.algebraMap_apply K A B]
  have _ : IsScalarTower K F B_F := IsScalarTower.of_algebraMap_eq fun r ↦ by
    rw [IsScalarTower.algebraMap_apply K A F, ← IsScalarTower.algebraMap_apply A F B_F,
      IsScalarTower.algebraMap_apply A B B_F, ← IsScalarTower.algebraMap_apply K A B,
      ← IsScalarTower.algebraMap_apply K B B_F]
  have hFB_inj : Function.Injective (algebraMap F B_F) := RingHom.injective f_FB
  have hB_BF_inj : Function.Injective (algebraMap B B_F) := IsLocalization.injective B_F hM₀_le
  have _ : FaithfulSMul F B_F := ⟨fun {x y} h ↦ hFB_inj (by simpa [Algebra.smul_def] using h 1)⟩
  have _ : FaithfulSMul A F :=
    ⟨fun {x y} h ↦ IsFractionRing.injective A F (by simpa [Algebra.smul_def] using h 1)⟩
  have _ : FaithfulSMul B B_F := ⟨fun {x y} h ↦ hB_BF_inj (by simpa [Algebra.smul_def] using h 1)⟩
  obtain ⟨nB, fB, hfB⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1 ‹Algebra.FiniteType K B›
  have hBF_ft : Algebra.FiniteType F B_F := by
    let ψ : MvPolynomial (Fin nB) F →ₐ[F] B_F :=
      MvPolynomial.aeval fun s ↦ algebraMap B B_F (fB (MvPolynomial.X s))
    refine Algebra.FiniteType.of_surjective ψ fun z ↦ ?_
    obtain ⟨⟨b, ⟨_, a, ha, rfl⟩⟩, rfl⟩ := IsLocalization.mk'_surjective M₀ z
    obtain ⟨P, rfl⟩ := hfB b
    let ainv : F := IsLocalization.mk' F (1 : A) ⟨a, ha⟩
    refine ⟨MvPolynomial.C ainv * P.map (algebraMap K F), ?_⟩
    have ha_inv_mul : algebraMap F B_F ainv * algebraMap A B_F a = 1 := by
      rw [IsScalarTower.algebraMap_apply A F B_F a, ← map_mul,
        IsLocalization.mk'_spec F 1 ⟨a, ha⟩, map_one, map_one]
    have hP_eval : ψ (P.map (algebraMap K F)) = algebraMap B B_F (fB P) := by
      induction P using MvPolynomial.induction_on with
      | C r =>
        rw [MvPolynomial.map_C]
        change (MvPolynomial.aeval fun s ↦ algebraMap B B_F (fB (MvPolynomial.X s)))
          (MvPolynomial.C (algebraMap K F r)) = algebraMap B B_F (fB (MvPolynomial.C r))
        rw [MvPolynomial.aeval_C, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
          ← IsScalarTower.algebraMap_apply K F B_F, ← IsScalarTower.algebraMap_apply K B B_F]
      | add P₁ P₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
      | mul_X P₁ s ih => simp only [ψ, map_mul, MvPolynomial.map_X, MvPolynomial.aeval_X, ih]
    rw [map_mul, MvPolynomial.aeval_C, hP_eval]
    have haM : algebraMap A B a ∈ M₀ := ⟨a, ha, rfl⟩
    apply (IsLocalization.map_units B_F ⟨algebraMap A B a, haM⟩).mul_right_cancel
    rw [IsLocalization.mk'_spec, mul_assoc]
    change algebraMap F B_F ainv * (algebraMap B B_F (fB P) * algebraMap A B_F a) =
      algebraMap B B_F (fB P)
    rw [mul_comm (algebraMap B B_F _), ← mul_assoc, ha_inv_mul, one_mul]
  let L := FractionRing B
  let f_BFL : B_F →+* L := IsLocalization.lift (M := M₀) fun ⟨_, a, ha, rfl⟩ ↦
    isUnit_iff_ne_zero.2
      (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (hM₀_le ⟨a, ha, rfl⟩))
  let _ : Algebra B_F L := f_BFL.toAlgebra
  have _ : IsScalarTower B B_F L :=
    IsScalarTower.of_algebraMap_eq fun b ↦ (IsLocalization.lift_eq _ b).symm
  have _ : IsScalarTower K B_F L := IsScalarTower.of_algebraMap_eq fun r ↦ by
    rw [IsScalarTower.algebraMap_apply K B L, IsScalarTower.algebraMap_apply B B_F L,
      ← IsScalarTower.algebraMap_apply K B B_F]
  have hBFL_inj : Function.Injective (algebraMap B_F L) := by
    change Function.Injective f_BFL
    rw [RingHom.injective_iff_ker_eq_bot, eq_bot_iff]
    intro z hz
    obtain ⟨⟨b, m⟩, rfl⟩ := IsLocalization.mk'_surjective M₀ z
    rw [RingHom.mem_ker, IsLocalization.lift_mk'_spec, mul_zero] at hz
    have hb0 : b = 0 := IsFractionRing.injective B L (hz.trans (map_zero _).symm)
    simp [hb0]
  have _ : FaithfulSMul B_F L := ⟨fun {x y} h ↦ hBFL_inj (by simpa [Algebra.smul_def] using h 1)⟩
  have _ : FaithfulSMul B L :=
    ⟨fun {x y} h ↦ IsFractionRing.injective B L (by simpa [Algebra.smul_def] using h 1)⟩
  have htrdeg_FB_pos : 0 < (Algebra.trdeg F B_F).toNat := by
    have hlt_nat : (Algebra.trdeg K A).toNat < (Algebra.trdeg K B).toNat := by
      rw [TauCeti.ringKrullDim_eq_toNat_trdeg K A, TauCeti.ringKrullDim_eq_toNat_trdeg K B] at hlt
      exact_mod_cast hlt
    have hF_eq : Algebra.trdeg K F = Algebra.trdeg K A := by
      have _ : Algebra.IsAlgebraic A F := IsLocalization.isAlgebraic F S₀
      have h := lift_trdeg_add_eq K A F
      rw [trdeg_eq_zero (R := A) (A := F), Cardinal.lift_zero, add_zero] at h
      exact Cardinal.lift_injective h.symm
    have hF_fin : Algebra.trdeg K F < Cardinal.aleph0 := hF_eq ▸ trdeg_lt_aleph0_of_finiteType
    have hBF_eq : Algebra.trdeg K B_F = Algebra.trdeg K B := by
      have h1 := lift_trdeg_le_of_injective (IsScalarTower.toAlgHom K B B_F)
        (FaithfulSMul.algebraMap_injective B B_F)
      have h2 := lift_trdeg_le_of_injective (IsScalarTower.toAlgHom K B_F L) hBFL_inj
      have _ : Algebra.IsAlgebraic B L := IsLocalization.isAlgebraic L (nonZeroDivisors B)
      have hL := lift_trdeg_add_eq K B L
      rw [trdeg_eq_zero (R := B) (A := L), Cardinal.lift_zero, add_zero] at hL
      exact le_antisymm (Cardinal.lift_le.1 (h2.trans hL.symm.le)) (Cardinal.lift_le.1 h1)
    have hFB_fin : Algebra.trdeg F B_F < Cardinal.aleph0 := trdeg_lt_aleph0_of_finiteType
    have hadd := congrArg Cardinal.toNat (lift_trdeg_add_eq K F B_F)
    rw [Cardinal.toNat_add (Cardinal.lift_lt_aleph0.2 hF_fin) (Cardinal.lift_lt_aleph0.2 hFB_fin),
      Cardinal.toNat_lift, Cardinal.toNat_lift, Cardinal.toNat_lift, hF_eq, hBF_eq] at hadd
    lia
  obtain ⟨d, g, hg_inj, hg_int⟩ := exists_integral_inj_algHom_of_fg F B_F
  have hd_pos : 0 < d := by
    have hdr := TauCeti.ringKrullDim_eq_of_injective_of_isIntegral_mvPolynomial g.toRingHom
      hg_inj hg_int
    rw [TauCeti.ringKrullDim_eq_toNat_trdeg F B_F] at hdr
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at hdr
    have hd_eq : d = (Algebra.trdeg F B_F).toNat := by exact_mod_cast hdr.symm
    lia
  let g_pair (k : Fin d) := (IsLocalization.mk'_surjective M₀ (g (MvPolynomial.X k))).choose
  let g_num (k : Fin d) : B := (g_pair k).1
  let g_den_sub (k : Fin d) : M₀ := (g_pair k).2
  have hg_spec (k : Fin d) :
      g (MvPolynomial.X k) = IsLocalization.mk' B_F (g_num k) (g_den_sub k) :=
    (IsLocalization.mk'_surjective M₀ (g (MvPolynomial.X k))).choose_spec.symm
  let g_den (k : Fin d) : A := (g_den_sub k).2.choose
  have hg_den_mem (k : Fin d) : g_den k ∈ S₀ ∧ φ (g_den k) = (g_den_sub k).1 :=
    (g_den_sub k).2.choose_spec
  let _ : Algebra (MvPolynomial (Fin d) F) B_F := g.toRingHom.toAlgebra
  have _ : Algebra.IsIntegral (MvPolynomial (Fin d) F) B_F := ⟨hg_int⟩
  have hP_int (s : Fin nB) : ∃ P : Polynomial (MvPolynomial (Fin d) F), P.Monic ∧
      P.eval₂ g.toRingHom (algebraMap B B_F (fB (MvPolynomial.X s))) = 0 :=
    Algebra.IsIntegral.isIntegral _
  let P_int (s : Fin nB) := (hP_int s).choose
  have hP_monic (s : Fin nB) : (P_int s).Monic := (hP_int s).choose_spec.1
  have hP_eval (s : Fin nB) : (P_int s).eval₂ g.toRingHom
      (algebraMap B B_F (fB (MvPolynomial.X s))) = 0 := (hP_int s).choose_spec.2
  have h_u₀_ne : algebraMap B B_F u₀_bar ≠ 0 := fun h0 ↦
    hu₀ (hB_BF_inj (h0.trans (map_zero _).symm))
  have _ : FaithfulSMul (MvPolynomial (Fin d) F) B_F :=
    ⟨fun {q₁ q₂} h ↦ hg_inj (by
      have h1 := h 1; change g q₁ * 1 = g q₂ * 1 at h1; simpa only [mul_one] using h1)⟩
  obtain ⟨v₀, q₀, hq₀_ne, hu₀_eq⟩ := exists_nonvanishing_multiple_of_isDomain_of_isIntegral
    (R := MvPolynomial (Fin d) F) (S := B_F) h_u₀_ne
  obtain ⟨⟨v_num, v_den_sub⟩, hv_eq⟩ := IsLocalization.mk'_surjective M₀ v₀
  let v_den : A := v_den_sub.2.choose
  have hv_den_mem : v_den ∈ S₀ ∧ φ v_den = v_den_sub.1 := v_den_sub.2.choose_spec
  obtain ⟨α₀, hα₀⟩ : ∃ α₀ : Fin d →₀ ℕ, q₀.coeff α₀ ≠ 0 := by
    by_contra hall; push Not at hall
    exact hq₀_ne (MvPolynomial.ext q₀ 0 fun α ↦ by simpa using hall α)
  let pA (r : F) := (IsLocalization.mk'_surjective S₀ r).choose
  let denA (r : F) : A := (pA r).2.1
  let numA (r : F) : A := (pA r).1
  have hdenA_mem (r : F) : denA r ∈ S₀ := (pA r).2.2
  have hr_eq (r : F) : r = IsLocalization.mk' F (numA r) ⟨denA r, hdenA_mem r⟩ :=
    (IsLocalization.mk'_surjective S₀ r).choose_spec.symm
  let c_q₀ : A := ∏ α ∈ q₀.support, denA (q₀.coeff α)
  let c_g : A := ∏ k : Fin d, g_den k
  let c_P : A := ∏ s : Fin nB, ∏ m ∈ (P_int s).support, ∏ α ∈ ((P_int s).coeff m).support,
    denA (((P_int s).coeff m).coeff α)
  let c : A := c_g * c_P * v_den * c_q₀ * numA (q₀.coeff α₀)
  have hnum_α₀_ne : numA (q₀.coeff α₀) ≠ 0 := fun h0 ↦
    hα₀ (by rw [hr_eq (q₀.coeff α₀), h0, IsLocalization.mk'_zero])
  have hc_ne : c ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (nonZeroDivisors.ne_zero (S₀.prod_mem fun k _ ↦ (hg_den_mem k).1))
    (nonZeroDivisors.ne_zero (S₀.prod_mem fun _ _ ↦ S₀.prod_mem fun _ _ ↦
      S₀.prod_mem fun _ _ ↦ hdenA_mem _)))
    (nonZeroDivisors.ne_zero hv_den_mem.1))
    (nonZeroDivisors.ne_zero (S₀.prod_mem fun α _ ↦ hdenA_mem (q₀.coeff α)))) hnum_α₀_ne
  let A' := Localization.Away c
  let B' := Localization.Away (φ c)
  let φ' : A' →ₐ[K] B' := IsLocalization.Away.liftAlgHom (S := A')
    (f := (IsScalarTower.toAlgHom K B B').comp φ) c (IsLocalization.Away.algebraMap_isUnit (φ c))
  have hφ'_mk (a : A) : φ' (algebraMap A A' a) = algebraMap B B' (φ a) :=
    IsLocalization.Away.lift_eq (S := A') c (IsLocalization.Away.algebraMap_isUnit (φ c)) a
  have hunit_F : IsUnit (algebraMap A F c) := isUnit_iff_ne_zero.2
    (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hc_ne))
  let ι_A' : A' →+* F := IsLocalization.Away.lift c hunit_F
  have hι_A'_inj : Function.Injective ι_A' := by
    rw [RingHom.injective_iff_ker_eq_bot, eq_bot_iff]; intro z hz
    obtain ⟨⟨a, m⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers c) z
    have hz' : IsLocalization.lift (M := Submonoid.powers c)
        (g := algebraMap A F)
        (fun y : Submonoid.powers c ↦ by
          obtain ⟨n, hn⟩ := y.2
          rw [← hn, map_pow]
          exact hunit_F.pow n)
        (IsLocalization.mk' A' a m) = 0 := hz
    rw [IsLocalization.lift_mk'_spec, mul_zero] at hz'
    have ha0 : a = 0 := IsFractionRing.injective A F (hz'.trans (map_zero _).symm)
    simp [ha0]
  have hφc_mem : φ c ∈ M₀ := ⟨c, mem_nonZeroDivisors_of_ne_zero hc_ne, rfl⟩
  let hunit_BF : IsUnit (algebraMap B B_F (φ c)) :=
    IsLocalization.map_units B_F ⟨φ c, hφc_mem⟩
  let ι_B' : B' →+* B_F := IsLocalization.Away.lift (φ c) hunit_BF
  have hι_B'_inj : Function.Injective ι_B' := by
    rw [RingHom.injective_iff_ker_eq_bot, eq_bot_iff]; intro z hz
    obtain ⟨⟨b, m⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers (φ c)) z
    have hz' : IsLocalization.lift (M := Submonoid.powers (φ c))
        (g := algebraMap B B_F)
        (fun y : Submonoid.powers (φ c) ↦ by
          obtain ⟨n, hn⟩ := y.2
          rw [← hn, map_pow]
          exact hunit_BF.pow n)
        (IsLocalization.mk' B' b m) = 0 := hz
    rw [IsLocalization.lift_mk'_spec, mul_zero] at hz'
    have hb0 : b = 0 := hB_BF_inj (hz'.trans (map_zero _).symm)
    simp [hb0]
  have hι_comm (a' : A') : ι_B' (φ' a') = algebraMap F B_F (ι_A' a') := by
    have hcomp : ι_B'.comp φ'.toRingHom = (algebraMap F B_F).comp ι_A' := by
      apply IsLocalization.ringHom_ext (Submonoid.powers c); ext a
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hφ'_mk, ι_B', ι_A',
        IsLocalization.Away.lift_eq]
      exact (IsLocalization.map_eq _ a).symm
    exact RingHom.congr_fun hcomp a'
  have hinv_BF : ι_B' (IsLocalization.Away.invSelf (φ c)) = ↑(hunit_BF.unit⁻¹) := by
    apply hunit_BF.mul_left_cancel
    conv_lhs => rw [← IsLocalization.Away.lift_eq (S := B') (φ c) hunit_BF (φ c)]
    rw [← map_mul, IsLocalization.Away.mul_invSelf, map_one]
    exact (Units.mul_inv hunit_BF.unit).symm
  let liftCoeff (q : MvPolynomial (Fin d) F)
      (hq : ∀ α ∈ q.support, denA (q.coeff α) ∣ c) : MvPolynomial (Fin d) A' :=
    ∑ α ∈ q.support.attach, MvPolynomial.monomial α.1
      (algebraMap A A' (numA (q.coeff α.1) * (hq α.1 α.2).choose) * IsLocalization.Away.invSelf c)
  have h_liftCoeff (q : MvPolynomial (Fin d) F)
      (hq : ∀ α ∈ q.support, denA (q.coeff α) ∣ c) : (liftCoeff q hq).map ι_A' = q := by
    rw [map_sum]; conv_rhs => rw [q.as_sum]
    rw [← Finset.sum_attach q.support fun α ↦ MvPolynomial.monomial α (q.coeff α)]
    refine Finset.sum_congr rfl fun α _ ↦ ?_; rw [MvPolynomial.map_monomial]; congr 1
    exact liftDivC_spec hc_ne (q.coeff α.1) (numA (q.coeff α.1)) (denA (q.coeff α.1))
      (hdenA_mem _) (hq α.1 α.2) (hr_eq _)
  let _ : Algebra A' B' := φ'.toRingHom.toAlgebra
  let lift_BF (b : B) (s : M₀) {a : A} (ha : φ a = s.1) (hdvd : a ∣ c) : B' :=
    algebraMap B B' (b * φ hdvd.choose) * IsLocalization.Away.invSelf (φ c)
  have h_lift_BF (b : B) (s : M₀) {a : A} (ha : φ a = s.1) (hdvd : a ∣ c) :
      ι_B' (lift_BF b s ha hdvd) = IsLocalization.mk' B_F b s := by
    apply (IsLocalization.map_units B_F s).mul_right_cancel
    rw [IsLocalization.mk'_spec, ← ha]
    calc
      ι_B' (lift_BF b s ha hdvd) * algebraMap B B_F (φ a)
          = (algebraMap B B_F (b * φ hdvd.choose) * ↑(hunit_BF.unit⁻¹)) *
              algebraMap B B_F (φ a) := by rw [map_mul, IsLocalization.Away.lift_eq, hinv_BF]
      _ = algebraMap B B_F b *
            ((algebraMap B B_F (φ a) * algebraMap B B_F (φ hdvd.choose)) * ↑(hunit_BF.unit⁻¹)) := by
          rw [map_mul]; ring
      _ = algebraMap B B_F b := by
          rw [← map_mul, ← map_mul, ← hdvd.choose_spec]
          change algebraMap B B_F b * (↑hunit_BF.unit * ↑(hunit_BF.unit⁻¹)) = algebraMap B B_F b
          rw [Units.mul_inv, mul_one]
  let g_dvd (k : Fin d) : g_den k ∣ c := (Finset.dvd_prod_of_mem g_den (Finset.mem_univ k)).trans
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_right c_g c_P) v_den) c_q₀) _)
  let g' : MvPolynomial (Fin d) A' →ₐ[A'] B' :=
    MvPolynomial.aeval fun k ↦ lift_BF (g_num k) (g_den_sub k) (hg_den_mem k).2 (g_dvd k)
  have hg'_comm (q : MvPolynomial (Fin d) A') : ι_B' (g' q) = g (q.map ι_A') := by
    induction q using MvPolynomial.induction_on with
    | C a' =>
      rw [MvPolynomial.map_C]
      change ι_B' (g' (MvPolynomial.C a')) = g (MvPolynomial.C (ι_A' a'))
      rw [MvPolynomial.aeval_C, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]
      exact hι_comm a'
    | add p₁ p₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
    | mul_X p₁ k ih₁ =>
      simp only [g', map_mul, MvPolynomial.aeval_X, MvPolynomial.map_X, ih₁,
        h_lift_BF _ _ (hg_den_mem k).2 (g_dvd k), ← hg_spec k]
  have hg'_inj : Function.Injective g' := fun q₁ q₂ heq ↦
    MvPolynomial.map_injective _ hι_A'_inj (hg_inj (by rw [← hg'_comm, ← hg'_comm, heq]))
  have hg'_int : g'.toRingHom.IsIntegral := by
    let _ : Algebra (MvPolynomial (Fin d) A') B' := g'.toRingHom.toAlgebra
    have hgen_int (s : Fin nB) : IsIntegral (MvPolynomial (Fin d) A')
        (algebraMap B B' (fB (MvPolynomial.X s))) := by
      have hdvd_P (m : ℕ) (hm : m ∈ (P_int s).support) (α : Fin d →₀ ℕ)
          (hα : α ∈ ((P_int s).coeff m).support) : denA (((P_int s).coeff m).coeff α) ∣ c :=
        (Finset.dvd_prod_of_mem _ hα).trans ((Finset.dvd_prod_of_mem _ hm).trans
          ((Finset.dvd_prod_of_mem _ (Finset.mem_univ s)).trans
            (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
              (dvd_mul_left c_P c_g) v_den) c_q₀) _)))
      let coeff' (m : ℕ) : MvPolynomial (Fin d) A' :=
        if hm : m ∈ (P_int s).support then liftCoeff ((P_int s).coeff m) (hdvd_P m hm) else 0
      have hcoeff' (m : ℕ) : (coeff' m).map ι_A' = (P_int s).coeff m := by
        by_cases hm : m ∈ (P_int s).support
        · simp only [coeff', dite_eq_left hm]
          exact h_liftCoeff _ _
        · simp only [coeff', dite_eq_right hm, map_zero]
          exact (Polynomial.notMem_support_iff.1 hm).symm
      let N := (P_int s).natDegree
      let P_s' : Polynomial (MvPolynomial (Fin d) A') :=
        Polynomial.X ^ N + ∑ m ∈ Finset.range N, Polynomial.C (coeff' m) * Polynomial.X ^ m
      have hP_s'_monic : P_s'.Monic := by
        apply Polynomial.monic_X_pow_add
        refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
        exact (Finset.sup_lt_iff (WithBot.bot_lt_coe N)).2 fun m hm ↦
          lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le _ _)
            (WithBot.coe_lt_coe.2 (Nat.cast_lt.2 (Finset.mem_range.1 hm)))
      have hP_s'_map : P_s'.map (MvPolynomial.map ι_A') = P_int s := by
        apply AddMonoidAlgebra.ext
        apply Finsupp.ext
        intro m
        rw [Polynomial.coeff_map]
        dsimp only [P_s']
        rw [Polynomial.coeff_add, Polynomial.coeff_X_pow]
        have hsum_coeff :
            (∑ x ∈ Finset.range N, Polynomial.C (coeff' x) * Polynomial.X ^ x).coeff m =
              ∑ x ∈ Finset.range N, (Polynomial.C (coeff' x) * Polynomial.X ^ x).coeff m :=
          map_sum (Polynomial.lcoeff (MvPolynomial (Fin d) A') m)
            (fun x ↦ Polynomial.C (coeff' x) * Polynomial.X ^ x) (Finset.range N)
        rw [hsum_coeff]
        simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
        by_cases hmN : m = N
        · have h0 : ∑ x ∈ Finset.range N, (if m = x then coeff' x else 0) = 0 :=
            Finset.sum_eq_zero fun x hx ↦ ite_eq_right (hmN ▸ (Finset.mem_range.1 hx).ne')
          rw [ite_eq_left hmN, h0, add_zero, map_one, hmN, (hP_monic s).coeff_natDegree]
        · by_cases hltN : m < N
          · rw [ite_eq_right hmN, zero_add,
              Finset.sum_ite_eq (Finset.range N) m coeff', ite_eq_left (Finset.mem_range.2 hltN)]
            exact hcoeff' m
          · have hgtN : N < m := lt_of_le_of_ne (not_lt.1 hltN) (Ne.symm hmN)
            rw [ite_eq_right hmN, zero_add, Finset.sum_ite_eq (Finset.range N) m coeff',
              ite_eq_right (Finset.mem_range.not.2 (not_lt.2 hgtN.le)), map_zero,
              Polynomial.coeff_eq_zero_of_natDegree_lt hgtN]
      refine ⟨P_s', hP_s'_monic, hι_B'_inj ?_⟩
      rw [map_zero]
      have heval : ι_B' (P_s'.eval₂ (algebraMap (MvPolynomial (Fin d) A') B')
          (algebraMap B B' (fB (MvPolynomial.X s)))) =
          (P_int s).eval₂ g.toRingHom (algebraMap B B_F (fB (MvPolynomial.X s))) := by
        rw [← hP_s'_map, Polynomial.eval₂_map]
        have hcomp : ι_B'.comp (algebraMap (MvPolynomial (Fin d) A') B') =
            g.toRingHom.comp (MvPolynomial.map ι_A') :=
          RingHom.ext fun q ↦ hg'_comm q
        rw [Polynomial.hom_eval₂, hcomp]
        congr 1
        exact IsLocalization.Away.lift_eq (S := B') (φ c) hunit_BF (fB (MvPolynomial.X s))
      rw [heval, hP_eval s]
    have hB_int (b : B) : IsIntegral (MvPolynomial (Fin d) A') (algebraMap B B' b) := by
      obtain ⟨P, rfl⟩ := hfB b
      induction P using MvPolynomial.induction_on with
      | C r =>
        rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, ← IsScalarTower.algebraMap_apply K B B']
        have halg : algebraMap K B' r = algebraMap (MvPolynomial (Fin d) A') B'
            (MvPolynomial.C (algebraMap K A' r)) := by
          change algebraMap K B' r = g' (MvPolynomial.C (algebraMap K A' r))
          rw [MvPolynomial.aeval_C]
          exact (φ'.commutes r).symm
        exact halg ▸ isIntegral_algebraMap
      | add P₁ P₂ ih₁ ih₂ => rw [map_add, map_add]; exact ih₁.add ih₂
      | mul_X P₁ s ih =>
        have hm : algebraMap B B' (fB (P₁ * MvPolynomial.X s)) =
            algebraMap B B' (fB P₁) * algebraMap B B' (fB (MvPolynomial.X s)) :=
          (congrArg (algebraMap B B') (map_mul fB P₁ (MvPolynomial.X s))).trans
            (map_mul (algebraMap B B') (fB P₁) (fB (MvPolynomial.X s)))
        exact hm ▸ ih.mul (hgen_int s)
    have hinv_int :
        IsIntegral (MvPolynomial (Fin d) A') (IsLocalization.Away.invSelf (S := B') (φ c)) := by
      have heq : IsLocalization.Away.invSelf (φ c) =
          algebraMap (MvPolynomial (Fin d) A') B'
            (MvPolynomial.C (IsLocalization.Away.invSelf c)) := by
        change IsLocalization.Away.invSelf (φ c) =
          g' (MvPolynomial.C (IsLocalization.Away.invSelf c))
        rw [MvPolynomial.aeval_C]
        apply (IsLocalization.Away.algebraMap_isUnit (S := B') (φ c)).mul_left_cancel
        rw [IsLocalization.Away.mul_invSelf]
        change 1 = algebraMap B B' (φ c) * φ' (IsLocalization.Away.invSelf c)
        rw [← hφ'_mk, ← map_mul, IsLocalization.Away.mul_invSelf, map_one]
      exact heq ▸ isIntegral_algebraMap
    intro z
    obtain ⟨⟨b, m⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers (φ c)) z
    obtain ⟨n, hn⟩ := m.2
    have hn' : φ c ^ n = m.1 := hn
    have hz_eq : IsLocalization.mk' B' b m =
        algebraMap B B' b * IsLocalization.Away.invSelf (S := B') (φ c) ^ n := by
      apply ((IsLocalization.Away.algebraMap_isUnit (S := B') (φ c)).pow n).mul_right_cancel
      rw [← map_pow, hn', IsLocalization.mk'_spec, mul_assoc, ← hn', map_pow, ← mul_pow,
        mul_comm (IsLocalization.Away.invSelf (S := B') (φ c)), IsLocalization.Away.mul_invSelf,
        one_pow, mul_one]
    change IsIntegral (MvPolynomial (Fin d) A') (IsLocalization.mk' B' b m)
    exact hz_eq.symm ▸ (hB_int b).mul (hinv_int.pow n)
  let hv_dvd : v_den ∣ c :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left v_den (c_g * c_P)) c_q₀) _
  let v' : B' := lift_BF v_num v_den_sub hv_den_mem.2 hv_dvd
  have hq₀_dvd : ∀ α ∈ q₀.support, denA (q₀.coeff α) ∣ c := fun α hα ↦
    (Finset.dvd_prod_of_mem _ hα).trans (dvd_mul_of_dvd_left (dvd_mul_left c_q₀ _) _)
  let q₁ : MvPolynomial (Fin d) A' := liftCoeff q₀ hq₀_dvd
  have hu₀_B' : algebraMap B B' u₀_bar * v' = g' q₁ := by
    apply hι_B'_inj
    have hv_eq' : IsLocalization.mk' B_F v_num v_den_sub = v₀ := hv_eq
    rw [map_mul, show ι_B' (algebraMap B B' _) = algebraMap B B_F _ from
      IsLocalization.Away.lift_eq _ _ _, h_lift_BF _ _ hv_den_mem.2 hv_dvd, hv_eq', hg'_comm,
      h_liftCoeff]
    exact hu₀_eq
  have hden_mul : algebraMap A A' (denA (q₀.coeff α₀)) * q₁.coeff α₀ =
      algebraMap A A' (numA (q₀.coeff α₀)) := by
    apply hι_A'_inj
    rw [map_mul, IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq]
    have hq₁_map : ι_A' (q₁.coeff α₀) = q₀.coeff α₀ := by
      have h := congrArg (fun P : MvPolynomial (Fin d) F ↦ P.coeff α₀) (h_liftCoeff q₀ hq₀_dvd)
      simpa [MvPolynomial.coeff_map] using h
    rw [hq₁_map]
    exact (congrArg (algebraMap A F (denA (q₀.coeff α₀)) * ·) (hr_eq (q₀.coeff α₀))).trans
      (IsLocalization.mk'_spec' F (numA (q₀.coeff α₀)) ⟨denA (q₀.coeff α₀), hdenA_mem _⟩)
  refine ⟨d, c, α₀, numA (q₀.coeff α₀), denA (q₀.coeff α₀), v', q₁, g'.toRingHom, hd_pos, hc_ne,
    dvd_mul_left _ _, hg'_inj, hg'_int, fun a ↦ ?_, fun k ↦ ?_, hu₀_B', hden_mul⟩
  · change g' (MvPolynomial.C (algebraMap A A' a)) = algebraMap B B' (φ a)
    rw [MvPolynomial.aeval_C]
    exact hφ'_mk a
  · change g' (MvPolynomial.C (algebraMap K A' k)) = algebraMap K B' k
    rw [MvPolynomial.aeval_C]
    exact φ'.commutes k

/-- Over an algebraically closed field `K` and finite coordinate index types `σ, τ`, if `C ⊆ σ → K`
is Zariski-closed and irreducible, `U₀ = C ∩ D(u₀)` is nonempty, and a polynomial map
`f x j := MvPolynomial.aeval x (p j)` has finite fibers on `U₀`, then the coordinate ring of `C`
has Krull dimension at most that of `f '' U₀`. -/
theorem ringKrullDim_le_of_finite_fibers_irreducible
    {K σ τ : Type*} [Field K] [IsAlgClosed K] [Finite σ] [Finite τ]
    (p : τ → MvPolynomial σ K) {C : Set (σ → K)} {u₀ : MvPolynomial σ K}
    (hC_closed : @IsClosed (σ → K) (affineZariskiTopology K σ) C)
    (hC_irr : @IsIrreducible (σ → K) (affineZariskiTopology K σ) C)
    (hU₀_ne : (C ∩ {x : σ → K | MvPolynomial.aeval x u₀ ≠ 0}).Nonempty)
    (hfin : ∀ y : τ → K, ((C ∩ {x : σ → K | MvPolynomial.aeval x u₀ ≠ 0}) ∩
      (fun x j ↦ MvPolynomial.aeval x (p j)) ⁻¹' {y}).Finite) :
    ringKrullDim (MvPolynomial σ K ⧸ MvPolynomial.vanishingIdeal K C) ≤
      ringKrullDim (MvPolynomial τ K ⧸ MvPolynomial.vanishingIdeal K
        ((fun x j ↦ MvPolynomial.aeval x (p j)) ''
          (C ∩ {x : σ → K | MvPolynomial.aeval x u₀ ≠ 0}))) := by
  classical
  let _ : TopologicalSpace (σ → K) := affineZariskiTopology K σ
  let _ : TopologicalSpace (τ → K) := affineZariskiTopology K τ
  let U₀ : Set (σ → K) := C ∩ {x : σ → K | MvPolynomial.aeval x u₀ ≠ 0}
  let f : (σ → K) → (τ → K) := fun x j ↦ MvPolynomial.aeval x (p j)
  let J : Ideal (MvPolynomial σ K) := MvPolynomial.vanishingIdeal K C
  let I : Ideal (MvPolynomial τ K) := MvPolynomial.vanishingIdeal K (f '' U₀)
  have hU₀_irr : IsIrreducible U₀ :=
    isIrreducible_affineZariski_inter_open hC_irr (isOpen_affineZariski_basicOpen u₀) hU₀_ne
  let A := MvPolynomial τ K ⧸ I
  let B := MvPolynomial σ K ⧸ J
  have _ : IsDomain A := (Ideal.Quotient.isDomain_iff_prime I).2
    (isIrreducible_affineZariski_iff_isPrime_vanishingIdeal.1
      (isIrreducible_affineZariski_image_poly p hU₀_irr))
  have _ : IsDomain B := (Ideal.Quotient.isDomain_iff_prime J).2
    (isIrreducible_affineZariski_iff_isPrime_vanishingIdeal.1 hC_irr)
  have hfg_A : Algebra.FiniteType K A :=
    Algebra.FiniteType.of_surjective _ (Ideal.Quotient.mkₐ_surjective K I)
  have hfg_B : Algebra.FiniteType K B :=
    Algebra.FiniteType.of_surjective _ (Ideal.Quotient.mkₐ_surjective K J)
  have hJ_eq_U₀ : J = MvPolynomial.vanishingIdeal K U₀ := by
    refine le_antisymm (MvPolynomial.vanishingIdeal_anti_mono Set.inter_subset_left) fun q hq ↦ ?_
    have hsub : U₀ ⊆ MvPolynomial.zeroLocus K (Ideal.span {q}) := fun x hx r hr ↦ by
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.1 hr; rw [map_mul, hq x hx, zero_mul]
    have hcl_U₀ : closure U₀ = C := by
      refine subset_antisymm (closure_minimal Set.inter_subset_left hC_closed) fun x hxC ↦ ?_
      by_contra hxcl
      obtain ⟨z, hzC, hzu, hzcl⟩ := hC_irr.isPreirreducible
        {x : σ → K | MvPolynomial.aeval x u₀ ≠ 0} (closure U₀)ᶜ
        (isOpen_affineZariski_basicOpen u₀) isClosed_closure.isOpen_compl hU₀_ne ⟨x, hxC, hxcl⟩
      exact hzcl (subset_closure ⟨hzC, hzu⟩)
    have hC_sub : C ⊆ MvPolynomial.zeroLocus K (Ideal.span {q}) := by
      rw [← hcl_U₀, closure_affineZariski_eq_zariskiClosure]
      exact MvPolynomial.zariskiClosure_le_zeroLocus_iff.2 hsub
    exact (MvPolynomial.le_zeroLocus_iff_le_vanishingIdeal.1 hC_sub) (Ideal.subset_span rfl)
  let φ : A →ₐ[K] B :=
    Ideal.Quotient.liftₐ I ((Ideal.Quotient.mkₐ K J).comp (MvPolynomial.aeval p)) fun q hq ↦ by
      change Ideal.Quotient.mk J (MvPolynomial.aeval p q) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, hJ_eq_U₀, MvPolynomial.mem_vanishingIdeal_iff]
      intro x hx
      have hcomp := DFunLike.congr_fun (MvPolynomial.comp_aeval (R := K) p (MvPolynomial.aeval x)) q
      change MvPolynomial.aeval x (MvPolynomial.aeval p q) = MvPolynomial.aeval (f x) q at hcomp
      exact hcomp ▸ hq (f x) ⟨x, hx, rfl⟩
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]; intro a ha; obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective a
    change Ideal.Quotient.mk J (MvPolynomial.aeval p q) = 0 at ha
    rw [Ideal.Quotient.eq_zero_iff_mem, hJ_eq_U₀, MvPolynomial.mem_vanishingIdeal_iff] at ha
    rw [Ideal.Quotient.eq_zero_iff_mem]; rintro _ ⟨x, hx, rfl⟩
    have hcomp := DFunLike.congr_fun (MvPolynomial.comp_aeval (R := K) p (MvPolynomial.aeval x)) q
    change MvPolynomial.aeval x (MvPolynomial.aeval p q) = MvPolynomial.aeval (f x) q at hcomp
    exact hcomp ▸ ha x hx
  have hu₀_ne : Ideal.Quotient.mk J u₀ ≠ 0 := by
    intro h0
    rw [Ideal.Quotient.eq_zero_iff_mem, hJ_eq_U₀, MvPolynomial.mem_vanishingIdeal_iff] at h0
    obtain ⟨x₀, hx₀C, hx₀u⟩ := hU₀_ne; exact hx₀u (h0 x₀ ⟨hx₀C, hx₀u⟩)
  by_contra hlt; push Not at hlt
  obtain ⟨d, c, α₀, num_α₀, den_α₀, v', q₁, g', hd_pos, hc_ne, hnum_dvd, hg'_inj, hg'_int,
    hg'_A, hg'_K, hu₀_B', hden_mul⟩ := exists_integral_noether_away φ hφ_inj hlt _ hu₀_ne
  obtain ⟨h_c, hh_c⟩ := Ideal.Quotient.mk_surjective c
  have hh_c_not_I : h_c ∉ I := fun hmem ↦ hc_ne (hh_c ▸ (Ideal.Quotient.eq_zero_iff_mem).2 hmem)
  rw [MvPolynomial.mem_vanishingIdeal_iff] at hh_c_not_I; push Not at hh_c_not_I
  obtain ⟨_, ⟨x_base, hx_base, rfl⟩, hy_hc⟩ := hh_c_not_I
  let ev_y : A →ₐ[K] K := Ideal.Quotient.liftₐ I (MvPolynomial.aeval (f x_base)) fun q hq ↦
    (MvPolynomial.mem_vanishingIdeal_iff.1 hq) (f x_base) (Set.mem_image_of_mem f hx_base)
  have hev_y_c : ev_y c ≠ 0 := by
    rw [← hh_c]
    change Ideal.Quotient.liftₐ I (MvPolynomial.aeval (f x_base)) _ (Ideal.Quotient.mk I h_c) ≠ 0
    rw [Ideal.Quotient.liftₐ_apply]
    exact hy_hc
  let A' := Localization.Away c
  let B' := Localization.Away (φ c)
  let ev_y' : A' →ₐ[K] K :=
    IsLocalization.Away.liftAlgHom (S := A') c (isUnit_iff_ne_zero.2 hev_y_c)
  let q_y : MvPolynomial (Fin d) K := q₁.map ev_y'.toRingHom
  have hq_y_ne : q_y ≠ 0 := by
    intro h0; have hcoeff0 : q_y.coeff α₀ = 0 := by rw [h0]; simp
    rw [MvPolynomial.coeff_map] at hcoeff0
    have hcoeff0' : ev_y' (q₁.coeff α₀) = 0 := hcoeff0
    have hev_mul := congrArg ev_y' hden_mul; rw [map_mul, hcoeff0', mul_zero] at hev_mul
    obtain ⟨r_num, hr_num⟩ := hnum_dvd
    have hev_c := congrArg ev_y hr_num
    have h1 : ev_y num_α₀ = ev_y' (algebraMap A A' num_α₀) :=
      (IsLocalization.Away.lift_eq (S := A') c (isUnit_iff_ne_zero.2 hev_y_c) num_α₀).symm
    rw [map_mul, h1, ← hev_mul, zero_mul] at hev_c
    exact hev_y_c hev_c
  have hinf_t : {t : Fin d → K | MvPolynomial.aeval t q_y ≠ 0}.Infinite :=
    infinite_nonvanishing_mvPolynomial hd_pos hq_y_ne
  let _ : Algebra (MvPolynomial (Fin d) A') B' := g'.toAlgebra
  have _ : Algebra.IsIntegral (MvPolynomial (Fin d) A') B' := ⟨hg'_int⟩
  have hB'_ft : Algebra.FiniteType K B' := by
    have _ : Algebra.FinitePresentation B B' :=
      (Algebra.Presentation.localizationAway B' (φ c)).finitePresentation_of_isFinite
    exact Algebra.FiniteType.trans (R := K) (S := B) (A := B') hfg_B inferInstance
  have hpoint (t : Fin d → K) (ht : MvPolynomial.aeval t q_y ≠ 0) :
      ∃ x ∈ U₀ ∩ f ⁻¹' {f x_base}, ∃ ψ : B' →ₐ[K] K,
        (∀ s : σ, x s = ψ (algebraMap B B' (Ideal.Quotient.mk J (MvPolynomial.X s)))) ∧
        (∀ k : Fin d, ψ (g' (MvPolynomial.X k)) = t k) := by
    let ev_yt : MvPolynomial (Fin d) A' →ₐ[K] K :=
      (MvPolynomial.aeval t).comp (MvPolynomial.mapAlgHom ev_y')
    let m_t : Ideal (MvPolynomial (Fin d) A') := RingHom.ker ev_yt.toRingHom
    have _ : m_t.IsMaximal := RingHom.ker_isMaximal_of_surjective _ fun r ↦
      ⟨MvPolynomial.C (algebraMap K A' r), by simp [ev_yt]⟩
    obtain ⟨M_t, hM_t_max, hM_t_under⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral m_t
      (by
        change RingHom.ker g' ≤ m_t
        rw [(RingHom.injective_iff_ker_eq_bot _).1 hg'_inj]
        exact bot_le)
    let _ : Field (B' ⧸ M_t) := Ideal.Quotient.field M_t
    have _ : Algebra.FiniteType K (B' ⧸ M_t) :=
      Algebra.FiniteType.trans (R := K) (S := B') (A := B' ⧸ M_t) hB'_ft inferInstance
    have _ : Module.Finite K (B' ⧸ M_t) := finite_of_finite_type_of_isJacobsonRing K (B' ⧸ M_t)
    have _ : Algebra.IsAlgebraic K (B' ⧸ M_t) := Algebra.IsAlgebraic.of_finite K (B' ⧸ M_t)
    let ψ_t : B' →ₐ[K] K := (IsAlgClosed.lift : (B' ⧸ M_t) →ₐ[K] K).comp (Ideal.Quotient.mkₐ K M_t)
    have hψ_ker : RingHom.ker ψ_t.toRingHom = M_t := (hM_t_max.eq_of_le (RingHom.ker_ne_top _)
      fun b hb ↦ by
        change (IsAlgClosed.lift : (B' ⧸ M_t) →ₐ[K] K) (Ideal.Quotient.mk M_t b) = 0
        simp [(Ideal.Quotient.eq_zero_iff_mem).2 hb]).symm
    have hψ_comp (r : MvPolynomial (Fin d) A') : ψ_t (g' r) = ev_yt r := by
      have hdiff : r - MvPolynomial.C (algebraMap K A' (ev_yt r)) ∈ m_t := by
        rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub,
          ← MvPolynomial.algebraMap_eq,
          ← IsScalarTower.algebraMap_apply K A' (MvPolynomial (Fin d) A'), AlgHom.commutes]
        simp
      rw [← hM_t_under] at hdiff
      have hdiff_ker : g' (r - MvPolynomial.C (algebraMap K A' (ev_yt r))) ∈
          RingHom.ker ψ_t.toRingHom := hψ_ker.symm ▸ hdiff
      rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, map_sub] at hdiff_ker
      dsimp only [A', B'] at hdiff_ker ⊢
      rw [hg'_K, AlgHom.commutes] at hdiff_ker
      exact sub_eq_zero.1 hdiff_ker
    let x : σ → K := fun s ↦ ψ_t (algebraMap B B' (Ideal.Quotient.mk J (MvPolynomial.X s)))
    have hx_aeval (P : MvPolynomial σ K) :
        MvPolynomial.aeval x P = ψ_t (algebraMap B B' (Ideal.Quotient.mk J P)) := by
      induction P using MvPolynomial.induction_on with
      | C r =>
        rw [MvPolynomial.aeval_C, ← MvPolynomial.algebraMap_eq]
        change r = ψ_t (algebraMap B B' (algebraMap K B r))
        rw [← IsScalarTower.algebraMap_apply K B B', AlgHom.commutes]
        rfl
      | add P₁ P₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
      | mul_X P₁ s ih => simp only [map_mul, MvPolynomial.aeval_X, ih, x]
    have hxC : x ∈ C := by
      have hC_eq : MvPolynomial.zeroLocus K J = C := by
        rw [← MvPolynomial.zariskiClosure_apply (K := K) C]
        exact isClosed_affineZariski_iff_zariskiClosure.1 hC_closed
      rw [← hC_eq, MvPolynomial.mem_zeroLocus_iff]
      intro P hPJ; rw [hx_aeval, (Ideal.Quotient.eq_zero_iff_mem).2 hPJ, map_zero, map_zero]
    have hxu₀ : MvPolynomial.aeval x u₀ ≠ 0 := fun h0 ↦ by
      have hmul := congrArg ψ_t hu₀_B'
      rw [map_mul, ← hx_aeval u₀, h0, zero_mul, hψ_comp] at hmul
      have hrhs : ev_yt q₁ = MvPolynomial.aeval t q_y := rfl
      exact ht (hrhs.symm.trans hmul.symm)
    have hfx : f x = f x_base := by
      ext j
      change MvPolynomial.aeval x (p j) = f x_base j
      rw [hx_aeval (p j)]
      have hφ_j : Ideal.Quotient.mk J (p j) = φ (Ideal.Quotient.mk I (MvPolynomial.X j)) := by
        change _ = Ideal.Quotient.liftₐ I _ _ (Ideal.Quotient.mk I (MvPolynomial.X j))
        rw [Ideal.Quotient.liftₐ_apply]
        simp
      rw [hφ_j]
      dsimp only [A', B'] at *
      rw [← hg'_A, hψ_comp]
      simp only [ev_yt, AlgHom.comp_apply, MvPolynomial.mapAlgHom_apply, MvPolynomial.map_C,
        MvPolynomial.aeval_C]
      change ev_y' (algebraMap A A' (Ideal.Quotient.mk I (MvPolynomial.X j))) = f x_base j
      rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
      change ev_y (Ideal.Quotient.mk I (MvPolynomial.X j)) = f x_base j
      exact (Ideal.Quotient.liftₐ_apply I (MvPolynomial.aeval (f x_base)) _ _).trans
        (MvPolynomial.aeval_X (f x_base) j)
    exact ⟨x, ⟨⟨hxC, hxu₀⟩, hfx⟩, ψ_t, fun _ ↦ rfl,
      fun k ↦ (hψ_comp (MvPolynomial.X k)).trans (by simp [ev_yt])⟩
  let F_set : Set (Fin d → K) := {t : Fin d → K | MvPolynomial.aeval t q_y ≠ 0}
  choose x_of hx_of ψ_of hψ_x hψ_g using hpoint
  have hfin_F : Finite F_set := by
    refine @Finite.of_injective F_set ↥(U₀ ∩ f ⁻¹' {f x_base}) (hfin (f x_base)).to_subtype
      (fun t ↦ ⟨x_of t.1 t.2, hx_of t.1 t.2⟩) ?_
    intro ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩ heq
    have hxeq : x_of t₁ ht₁ = x_of t₂ ht₂ :=
      congrArg (fun z : ↥(U₀ ∩ f ⁻¹' {f x_base}) ↦ z.1) heq
    have hψ_eq : ψ_of t₁ ht₁ = ψ_of t₂ ht₂ := by
      ext1
      refine Ideal.Quotient.algHom_ext K (MvPolynomial.algHom_ext fun s ↦ ?_)
      change ψ_of t₁ ht₁ (algebraMap B B' (Ideal.Quotient.mk J (MvPolynomial.X s))) =
        ψ_of t₂ ht₂ (algebraMap B B' (Ideal.Quotient.mk J (MvPolynomial.X s)))
      rw [← hψ_x t₁ ht₁ s, ← hψ_x t₂ ht₂ s, hxeq]
    exact Subtype.ext (funext fun k ↦ by
      change t₁ k = t₂ k
      rw [← hψ_g t₁ ht₁ k, ← hψ_g t₂ ht₂ k, hψ_eq])
  exact hinf_t (Set.toFinite F_set)

end AlgebraicGeometry
