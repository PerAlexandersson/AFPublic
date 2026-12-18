/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import all AFPublic.Shared.AlgebraicGeometry.AffineVariety.AffineDimensionFiber
import AFPublic.Shared.AlgebraicGeometry.AffineVariety.Constructible
import TauCeti.RingTheory.KrullDimension.FiniteType
import Mathlib.Tactic
import AFPublic.Shared.AlgebraicGeometry.AffineVariety.AffineDimension
public import AFPublic.Shared.AlgebraicGeometry.AffineVariety.AffineZariski
import AFPublic.Shared.AlgebraicGeometry.AffineVariety.FiberDimensionClosed
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.Topology.KrullDimension

/-!
# Generic lower bounds for affine fibre dimension

## Main declarations

* `exists_poly_forall_fiber_dimension_ge`: the generic lower fibre-dimension bound
  for a principal open of an irreducible closed affine variety.

We specialize an injective integral relative Noether normalization. Its nonvanishing
multiple of the source-open equation ensures that the specialized normalization remains
injective on the coordinate ring of the open fibre's closure. We use the normalization
helpers from `AffineDimensionFiber.lean`, ported from PaperLib
`PaperLib/AlgebraicGeometry/Variety/AffineDimensionFiber.lean`, commit `73c76b4`
(google-deepmind/formal-papers, Apache-2.0). This supplies the remaining geometric input
for the LR finiteness companion, `local-lemma-2`.
-/

public section

open Order Set Topology MvPolynomial

namespace AlgebraicGeometry

/-- Generic lower fibre-dimension bound on a nonempty principal open of an irreducible
closed affine variety. The image dimension is `d`; the source dimension is at least `d + h`.
No irreducibility of the individual fibres is required. -/
theorem exists_poly_forall_fiber_dimension_ge
    {K σ τ : Type*} [Field K] [IsAlgClosed K] [Finite σ] [Finite τ]
    (p : τ → MvPolynomial σ K) (C : Set (σ → K)) (u₀ : MvPolynomial σ K) (d h : ℕ)
    (hC_closed : @IsClosed _ (affineZariskiTopology K σ) C)
    (hC_irr : @IsIrreducible _ (affineZariskiTopology K σ) C)
    (hU₀_ne : (C ∩ {x | aeval x u₀ ≠ 0}).Nonempty)
    (hd : ringKrullDim (MvPolynomial τ K ⧸ vanishingIdeal K
      ((fun x j ↦ aeval x (p j)) '' (C ∩ {x | aeval x u₀ ≠ 0}))) =
        (d : WithBot ℕ∞))
    (hsource : ((d + h : ℕ) : WithBot ℕ∞) ≤
      ringKrullDim (MvPolynomial σ K ⧸ vanishingIdeal K C)) :
    ∃ g : MvPolynomial τ K,
      g ∉ vanishingIdeal K
        ((fun x j ↦ aeval x (p j)) '' (C ∩ {x | aeval x u₀ ≠ 0})) ∧
      ∀ y ∈ (fun x j ↦ aeval x (p j)) '' (C ∩ {x | aeval x u₀ ≠ 0}),
        aeval y g ≠ 0 → (h : WithBot ℕ∞) ≤ @topologicalKrullDim
          {x : σ → K // x ∈ C ∩ {x | aeval x u₀ ≠ 0} ∧
            (fun x j ↦ aeval x (p j)) x = y}
          (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K σ)) := by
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
        (isOpen_affineZariski_basicOpen u₀) isClosed_closure.isOpen_compl
        hU₀_ne ⟨x, hxC, hxcl⟩
      exact hzcl (subset_closure ⟨hzC, hzu⟩)
    have hC_sub : C ⊆ MvPolynomial.zeroLocus K (Ideal.span {q}) := by
      rw [← hcl_U₀, closure_affineZariski_eq_zariskiClosure]
      exact MvPolynomial.zariskiClosure_le_zeroLocus_iff.2 hsub
    exact (MvPolynomial.le_zeroLocus_iff_le_vanishingIdeal.1 hC_sub) (Ideal.subset_span rfl)
  let φ : A →ₐ[K] B :=
    Ideal.Quotient.liftₐ I ((Ideal.Quotient.mkₐ K J).comp (MvPolynomial.aeval p))
      fun q hq ↦ by
        change Ideal.Quotient.mk J (MvPolynomial.aeval p q) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem, hJ_eq_U₀, MvPolynomial.mem_vanishingIdeal_iff]
        intro x hx
        have hcomp := DFunLike.congr_fun
          (MvPolynomial.comp_aeval (R := K) p (MvPolynomial.aeval x)) q
        change MvPolynomial.aeval x (MvPolynomial.aeval p q) = MvPolynomial.aeval (f x) q at hcomp
        exact hcomp ▸ hq (f x) ⟨x, hx, rfl⟩
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective a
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
  by_cases hh : h = 0
  · subst h
    refine ⟨1, ?_, ?_⟩
    · intro hmem
      obtain ⟨x, hx⟩ := hU₀_ne
      have := hmem (f x) ⟨x, hx, rfl⟩
      simp at this
    · intro y hy _
      obtain ⟨x, hx, hxy⟩ := hy
      have : Nonempty {x : σ → K // x ∈ U₀ ∧ f x = y} := ⟨⟨x, hx, hxy⟩⟩
      apply Order.krullDim_nonneg_iff.mpr
      exact ⟨⟨closure {⟨x, hx, hxy⟩},
        isIrreducible_singleton.closure, isClosed_closure⟩⟩
  have hlt : ringKrullDim A < ringKrullDim B := by
    rw [show ringKrullDim A = (d : WithBot ℕ∞) from hd]
    exact (show (d : WithBot ℕ∞) < ((d + h : ℕ) : WithBot ℕ∞) by
      exact_mod_cast (Nat.lt_add_of_pos_right (Nat.pos_of_ne_zero hh))).trans_le hsource
  obtain ⟨n, c, α₀, num_α₀, den_α₀, v', q₁, g', hn_pos, hc_ne, hnum_dvd, hg'_inj,
    hg'_int, hg'_A, hg'_K, hu₀_B', hden_mul⟩ :=
    exists_integral_noether_away φ hφ_inj hlt _ hu₀_ne
  let A' := Localization.Away c
  let B' := Localization.Away (φ c)
  have hφc : φ c ≠ 0 := fun h0 ↦ hc_ne (hφ_inj (h0.trans (map_zero φ).symm))
  have hdim : ringKrullDim B = ringKrullDim A + (n : WithBot ℕ∞) := by
    let _ : Algebra (MvPolynomial (Fin n) A') B' := g'.toAlgebra
    have _ : Algebra.IsIntegral (MvPolynomial (Fin n) A') B' := ⟨hg'_int⟩
    have _ : FaithfulSMul (MvPolynomial (Fin n) A') B' :=
      (faithfulSMul_iff_algebraMap_injective _ _).2 hg'_inj
    have heq := TauCeti.ringKrullDim_eq_of_isIntegral_of_faithfulSMul
      (R := MvPolynomial (Fin n) A') (S := B')
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, Nat.card_fin,
      TauCeti.ringKrullDim_localization_away K hc_ne A',
      TauCeti.ringKrullDim_localization_away K hφc B'] at heq
    exact heq
  have hhn : h ≤ n := by
    rw [hdim, show ringKrullDim A = (d : WithBot ℕ∞) from hd, ← Nat.cast_add] at hsource
    have : d + h ≤ d + n := by exact_mod_cast hsource
    lia
  obtain ⟨g, hg⟩ := Ideal.Quotient.mk_surjective c
  refine ⟨g, fun hgI ↦ hc_ne (hg ▸ (Ideal.Quotient.eq_zero_iff_mem).2 hgI), ?_⟩
  intro y hy hyg
  let ev_y : A →ₐ[K] K := Ideal.Quotient.liftₐ I (aeval y) fun q hq ↦ hq y hy
  have hev_y_c : ev_y c ≠ 0 := by
    rw [← hg]
    exact hyg
  let ev_y' : A' →ₐ[K] K :=
    IsLocalization.Away.liftAlgHom (S := A') c (isUnit_iff_ne_zero.2 hev_y_c)
  let q_y : MvPolynomial (Fin n) K := q₁.map ev_y'.toRingHom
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
  let _ : Algebra (MvPolynomial (Fin n) A') B' := g'.toAlgebra
  have _ : Algebra.IsIntegral (MvPolynomial (Fin n) A') B' := ⟨hg'_int⟩
  have hB'_ft : Algebra.FiniteType K B' := by
    have _ : Algebra.FinitePresentation B B' :=
      (Algebra.Presentation.localizationAway B' (φ c)).finitePresentation_of_isFinite
    exact Algebra.FiniteType.trans (R := K) (S := B) (A := B') hfg_B inferInstance
  have hpoint (t : Fin n → K) (ht : MvPolynomial.aeval t q_y ≠ 0) :
      ∃ x ∈ U₀ ∩ f ⁻¹' {y}, ∃ ψ : B' →ₐ[K] K,
        (∀ s : σ, x s = ψ (algebraMap B B' (Ideal.Quotient.mk J (MvPolynomial.X s)))) ∧
        (∀ k : Fin n, ψ (g' (MvPolynomial.X k)) = t k) := by
    let ev_yt : MvPolynomial (Fin n) A' →ₐ[K] K :=
      (MvPolynomial.aeval t).comp (MvPolynomial.mapAlgHom ev_y')
    let m_t : Ideal (MvPolynomial (Fin n) A') := RingHom.ker ev_yt.toRingHom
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
    let ψ_t : B' →ₐ[K] K :=
      (IsAlgClosed.lift : (B' ⧸ M_t) →ₐ[K] K).comp (Ideal.Quotient.mkₐ K M_t)
    have hψ_ker : RingHom.ker ψ_t.toRingHom = M_t := (hM_t_max.eq_of_le (RingHom.ker_ne_top _)
      fun b hb ↦ by
        change (IsAlgClosed.lift : (B' ⧸ M_t) →ₐ[K] K) (Ideal.Quotient.mk M_t b) = 0
        simp [(Ideal.Quotient.eq_zero_iff_mem).2 hb]).symm
    have hψ_comp (r : MvPolynomial (Fin n) A') : ψ_t (g' r) = ev_yt r := by
      have hdiff : r - MvPolynomial.C (algebraMap K A' (ev_yt r)) ∈ m_t := by
        rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub,
          ← MvPolynomial.algebraMap_eq,
          ← IsScalarTower.algebraMap_apply K A' (MvPolynomial (Fin n) A'), AlgHom.commutes]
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
    have hfx : f x = y := by
      ext j
      change MvPolynomial.aeval x (p j) = y j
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
      change ev_y' (algebraMap A A' (Ideal.Quotient.mk I (MvPolynomial.X j))) = y j
      rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
      change ev_y (Ideal.Quotient.mk I (MvPolynomial.X j)) = y j
      exact (Ideal.Quotient.liftₐ_apply I (MvPolynomial.aeval y) _ _).trans
        (MvPolynomial.aeval_X y j)
    exact ⟨x, ⟨⟨hxC, hxu₀⟩, hfx⟩, ψ_t, fun _ ↦ rfl,
      fun k ↦ (hψ_comp (MvPolynomial.X k)).trans (by simp [ev_yt])⟩
  let F : Set (σ → K) := {x | x ∈ U₀ ∧ f x = y}
  let H := vanishingIdeal K F
  let R := MvPolynomial σ K ⧸ H
  let ρ₀ : B →ₐ[K] R := Ideal.Quotient.liftₐ J (Ideal.Quotient.mkₐ K H)
    (fun q hq ↦ (Ideal.Quotient.eq_zero_iff_mem).2 fun x hx ↦ hq x hx.1.1)
  have hρ₀ (q : MvPolynomial σ K) :
      ρ₀ (Ideal.Quotient.mk J q) = Ideal.Quotient.mk H q := rfl
  have hρ₀_surj : Function.Surjective ρ₀ := fun z ↦ by
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact ⟨Ideal.Quotient.mk J q, rfl⟩
  have hρφ (a : A) : ρ₀ (φ a) = algebraMap K R (ev_y a) := by
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective a
    change Ideal.Quotient.mk H (aeval p q) = Ideal.Quotient.mk H (MvPolynomial.C (aeval y q))
    rw [Ideal.Quotient.eq]
    intro x hx
    rw [map_sub, aeval_C, comp_aeval_apply]
    change aeval (f x) q - aeval y q = 0
    rw [hx.2, sub_self]
  have hunit : IsUnit (ρ₀ (φ c)) := by
    rw [hρφ]
    exact (isUnit_iff_ne_zero.2 hev_y_c).map (algebraMap K R)
  let ρ : B' →ₐ[K] R := IsLocalization.Away.liftAlgHom (φ c) hunit
  have hρ (b : B) : ρ (algebraMap B B' b) = ρ₀ b :=
    IsLocalization.Away.lift_eq (φ c) hunit b
  have hρ_surj : Function.Surjective ρ := fun z ↦ by
    obtain ⟨b, hb⟩ := hρ₀_surj z
    exact ⟨algebraMap B B' b, (hρ b).trans hb⟩
  have hcoeff (a : A') : ρ (g' (MvPolynomial.C a)) = algebraMap K R (ev_y' a) := by
    have heq : ρ.toRingHom.comp (g'.comp MvPolynomial.C) =
        (algebraMap K R).comp ev_y'.toRingHom := by
      apply IsLocalization.ringHom_ext (Submonoid.powers c)
      apply RingHom.ext
      intro b
      change ρ (g' (MvPolynomial.C (algebraMap A A' b))) =
        algebraMap K R (ev_y' (algebraMap A A' b))
      rw [hg'_A, hρ, hρφ]
      congr 1
      exact (IsLocalization.Away.lift_eq c (isUnit_iff_ne_zero.2 hev_y_c) b).symm
    exact DFunLike.congr_fun heq a
  let θ : MvPolynomial (Fin n) K →ₐ[K] R := aeval fun i ↦ ρ (g' (MvPolynomial.X i))
  let π : MvPolynomial (Fin n) A' →+* MvPolynomial (Fin n) K :=
    MvPolynomial.map ev_y'.toRingHom
  have hθ : θ.toRingHom.comp π = ρ.toRingHom.comp g' := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simpa only [RingHom.comp_apply, θ, π, MvPolynomial.map_C, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, aeval_C] using (hcoeff a).symm
    · intro i
      simp [θ, π]
  have hθ_int : θ.toRingHom.IsIntegral := by
    intro z
    obtain ⟨b, rfl⟩ := hρ_surj z
    obtain ⟨q, hq_monic, hq_eval⟩ := hg'_int b
    refine ⟨q.map π, hq_monic.map π, ?_⟩
    rw [Polynomial.eval₂_map, hθ]
    change Polynomial.eval₂ (ρ.toRingHom.comp g') (ρ.toRingHom b) q = 0
    rw [← Polynomial.hom_eval₂ q g' ρ.toRingHom, hq_eval, map_zero]
  let _ : TopologicalSpace (Fin n → K) := affineZariskiTopology K (Fin n)
  have hθ_inj : Function.Injective θ := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    have hvan : ∀ t : Fin n → K, aeval t q_y ≠ 0 → aeval t q = 0 := by
      intro t ht
      obtain ⟨x, hx, ψ, hψx, hψg⟩ := hpoint t ht
      let ev_x : R →ₐ[K] K := Ideal.Quotient.liftₐ H (aeval x) fun q hq ↦ hq x hx
      have hψ : ev_x.comp ρ = ψ := by
        ext1
        refine Ideal.Quotient.algHom_ext K (MvPolynomial.algHom_ext fun i ↦ ?_)
        change ev_x (ρ (algebraMap B B' (Ideal.Quotient.mk J (MvPolynomial.X i)))) = _
        rw [hρ, hρ₀]
        exact (aeval_X x i).trans (hψx i)
      have heval : ev_x.comp θ = aeval t := by
        ext i
        simp only [AlgHom.comp_apply, θ, aeval_X]
        exact (DFunLike.congr_fun hψ (g' (MvPolynomial.X i))).trans (hψg i)
      have hz := congrArg ev_x hq
      rw [map_zero] at hz
      exact (DFunLike.congr_fun heval q).symm.trans hz
    have hqmem : q ∈ vanishingIdeal K {t : Fin n → K | aeval t q_y ≠ 0} := hvan
    have hdense : @Dense _ (affineZariskiTopology K (Fin n))
        {t : Fin n → K | aeval t q_y ≠ 0} := by
      have _ : PreirreducibleSpace (Fin n → K) :=
        ⟨isIrreducible_affineZariski_univ.isPreirreducible⟩
      exact (isOpen_affineZariski_basicOpen q_y).dense
        (infinite_nonvanishing_mvPolynomial hn_pos hq_y_ne).nonempty
    rw [dense_affineZariski_iff_vanishingIdeal_eq_bot.1 hdense, Ideal.mem_bot] at hqmem
    exact hqmem
  have hRdim : ringKrullDim R = (n : WithBot ℕ∞) := by
    simpa only [Nat.card_fin] using
      TauCeti.ringKrullDim_eq_of_injective_of_isIntegral_mvPolynomial
        θ.toRingHom hθ_inj hθ_int
  have _ : T1Space (τ → K) := t1Space_affineZariski
  have hFlc : IsLocallyClosed F := by
    have heq : F = (C ∩ f ⁻¹' {y}) ∩ {x | aeval x u₀ ≠ 0} := by
      ext x
      simp only [F, U₀, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
        Set.mem_ofPred_eq]
      tauto
    rw [heq]
    exact (hC_closed.inter (isClosed_singleton.preimage
      (continuous_polynomialMap_affineZariski p))).isLocallyClosed.inter
        (isOpen_affineZariski_basicOpen u₀).isLocallyClosed
  have hFdim : @topologicalKrullDim {x // x ∈ F}
      (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K σ)) = ringKrullDim R := by
    rw [topologicalKrullDim_zariskiClosure_of_isLocallyClosed hFlc,
      topologicalKrullDim_eq_ringKrullDim_vanishingIdeal_of_isClosed
        (by rw [← closure_affineZariski_eq_zariskiClosure]; exact isClosed_closure),
      vanishingIdeal_zariskiClosure]
  change (h : WithBot ℕ∞) ≤ @topologicalKrullDim {x // x ∈ F}
    (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K σ))
  rw [hFdim, hRdim]
  exact_mod_cast hhn

end AlgebraicGeometry
