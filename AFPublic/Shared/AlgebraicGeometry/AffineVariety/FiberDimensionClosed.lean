/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.AlgebraicGeometry.AffineVariety.AffineZariski
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.Topology.KrullDimension

-- The general Noether-normalization and integral base-change helpers are proof-only APIs.
import all AFPublic.Shared.AlgebraicGeometry.AffineVariety.FiberDimension
import AFPublic.Shared.AlgebraicGeometry.AffineVariety.Constructible
import TauCeti.RingTheory.KrullDimension.FiniteType

/-!
# Fiber dimension on irreducible closed affine subvarieties

We extend the affine-space fiber dimension inequality to a basic open of an irreducible
closed subvariety. We apply relative Noether normalization to its coordinate domain, spread
integrality to a basic open of the image, and bound a specialized fiber by the resulting
integral polynomial model. The closed-point map embeds the fiber into the spectrum of that
model's specialized quotient.

The algebraic normalization helpers are reused from the port of PaperLib
`PaperLib/AlgebraicGeometry/Variety/FiberDimension.lean`, commit `73c76b4`
(google-deepmind/formal-papers, Apache-2.0). The coordinate-domain construction follows
`AffineDimensionFiber.lean` at the same commit. This supplies the dimension input for the
LR finiteness companion, `local-lemma-2`, paragraphs 2--3.

## Main declarations

* `ringKrullDim_quotient_image_add_le_of_fiber_ge`: image dimension plus a uniform lower
  bound on nonempty fibers is at most the dimension of the closed source.
-/

public section

open Set Topology

namespace AlgebraicGeometry

private lemma closed_fiber_topologicalKrullDim_le
    {K σ τ : Type*} [Field K] (P : τ → MvPolynomial σ K)
    {C S : Set (σ → K)} (hSC : S ⊆ C)
    {I : Ideal (MvPolynomial τ K)}
    (φ : (MvPolynomial τ K ⧸ I) →ₐ[K]
      (MvPolynomial σ K ⧸ MvPolynomial.vanishingIdeal K C))
    (hφ : ∀ q, φ (Ideal.Quotient.mk I q) =
      Ideal.Quotient.mk (MvPolynomial.vanishingIdeal K C) (MvPolynomial.aeval P q))
    (s : MvPolynomial τ K ⧸ I) {y : τ → K}
    (hyI : ∀ q ∈ I, MvPolynomial.aeval y q = 0)
    (hys : (Ideal.Quotient.liftₐ I (MvPolynomial.aeval y) hyI) s ≠ 0) :
    let B := MvPolynomial σ K ⧸ MvPolynomial.vanishingIdeal K C
    let B₁ := Localization.Away (φ s)
    let ev_y := Ideal.Quotient.liftₐ I (MvPolynomial.aeval y) hyI
    let J_y := (RingHom.ker ev_y.toRingHom).map ((algebraMap B B₁).comp φ.toRingHom)
    @topologicalKrullDim
      {x : σ → K // x ∈ S ∧ (fun x j ↦ MvPolynomial.aeval x (P j)) x = y}
      (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K σ)) ≤
      ringKrullDim (B₁ ⧸ J_y) := by
  let _ : TopologicalSpace (σ → K) := affineZariskiTopology K σ
  let J := MvPolynomial.vanishingIdeal K C
  let B := MvPolynomial σ K ⧸ J
  let B₁ := Localization.Away (φ s)
  let ev_y := Ideal.Quotient.liftₐ I (MvPolynomial.aeval y) hyI
  let J_y := (RingHom.ker ev_y.toRingHom).map ((algebraMap B B₁).comp φ.toRingHom)
  let F : Set (σ → K) := {x | x ∈ S ∧ (fun x j ↦ MvPolynomial.aeval x (P j)) x = y}
  let ev (x : F) : B →ₐ[K] K := Ideal.Quotient.liftₐ J (MvPolynomial.aeval x.1)
    (fun q hq ↦ hq x.1 (hSC x.2.1))
  have hev (x : F) (a : MvPolynomial τ K ⧸ I) : ev x (φ a) = ev_y a := by
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [hφ q]
    change MvPolynomial.aeval x.1 (MvPolynomial.aeval P q) = MvPolynomial.aeval y q
    rw [MvPolynomial.comp_aeval_apply]
    have hx : (fun i ↦ MvPolynomial.aeval x.1 (P i)) = y := x.2.2
    rw [hx]
  let ev₁ (x : F) : B₁ →+* K :=
    IsLocalization.Away.lift (φ s) (isUnit_iff_ne_zero.2 ((hev x s).trans_ne hys))
  have hev₁ (x : F) (a : B) : ev₁ x (algebraMap B B₁ a) = ev x a :=
    IsLocalization.Away.lift_eq _ _ a
  let ev₂ (x : F) : B₁ ⧸ J_y →+* K := Ideal.Quotient.lift J_y (ev₁ x) (by
    change J_y ≤ RingHom.ker (ev₁ x)
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    change ev₁ x (algebraMap B B₁ (φ a)) = 0
    rw [hev₁, hev]
    exact ha)
  let e : F → PrimeSpectrum (B₁ ⧸ J_y) := fun x ↦
    ⟨RingHom.ker (ev₂ x), RingHom.ker_isPrime (ev₂ x)⟩
  let g : PrimeSpectrum (B₁ ⧸ J_y) → PrimeSpectrum (MvPolynomial σ K) :=
    PrimeSpectrum.comap (Ideal.Quotient.mk J) ∘
      PrimeSpectrum.comap (algebraMap B B₁) ∘ PrimeSpectrum.comap (Ideal.Quotient.mk J_y)
  have hg : IsInducing g :=
    (PrimeSpectrum.isEmbedding_comap_of_surjective _ _ Ideal.Quotient.mk_surjective).isInducing.comp
      ((PrimeSpectrum.localization_comap_isEmbedding B₁ (Submonoid.powers (φ s))).isInducing.comp
        (PrimeSpectrum.isEmbedding_comap_of_surjective _ _ Ideal.Quotient.mk_surjective).isInducing)
  have hcomp : g ∘ e = MvPolynomial.pointToPoint (k := K) (K := K) ∘ Subtype.val := by
    funext x
    apply PrimeSpectrum.ext
    ext q
    change ev₂ x (Ideal.Quotient.mk J_y (algebraMap B B₁ (Ideal.Quotient.mk J q))) = 0 ↔
      q ∈ MvPolynomial.vanishingIdeal K {x.1}
    rw [Ideal.Quotient.lift_mk, hev₁, MvPolynomial.mem_vanishingIdeal_singleton_iff]
    rfl
  have he : IsInducing e := hg.of_comp_iff.mp (by
    rw [hcomp]
    exact isEmbedding_pointToPoint_affineZariski.isInducing.comp IsInducing.subtypeVal)
  exact he.topologicalKrullDim_le.trans_eq
    (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _)

private lemma exists_closed_fiber_bound
    {K σ τ : Type*} [Field K] [IsAlgClosed K] [Finite σ] [Finite τ]
    (P : τ → MvPolynomial σ K) {C : Set (σ → K)} {u₀ : MvPolynomial σ K}
    (hC : @IsClosed (σ → K) (affineZariskiTopology K σ) C)
    (hCi : @IsIrreducible (σ → K) (affineZariskiTopology K σ) C)
    (hU : (C ∩ {x : σ → K | MvPolynomial.aeval x u₀ ≠ 0}).Nonempty) :
    let U := C ∩ {x : σ → K | MvPolynomial.aeval x u₀ ≠ 0}
    let f : (σ → K) → (τ → K) := fun x j ↦ MvPolynomial.aeval x (P j)
    ∃ g : MvPolynomial τ K, g ∉ MvPolynomial.vanishingIdeal K (f '' U) ∧
      ∀ y ∈ f '' U, MvPolynomial.aeval y g ≠ 0 →
        @topologicalKrullDim {x : σ → K // x ∈ U ∧ f x = y}
          (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K σ)) +
          ringKrullDim (MvPolynomial τ K ⧸ MvPolynomial.vanishingIdeal K (f '' U)) ≤
        ringKrullDim (MvPolynomial σ K ⧸ MvPolynomial.vanishingIdeal K C) := by
  classical
  let _ : TopologicalSpace (σ → K) := affineZariskiTopology K σ
  let _ : TopologicalSpace (τ → K) := affineZariskiTopology K τ
  let U := C ∩ {x : σ → K | MvPolynomial.aeval x u₀ ≠ 0}
  let f : (σ → K) → (τ → K) := fun x j ↦ MvPolynomial.aeval x (P j)
  let J := MvPolynomial.vanishingIdeal K C
  let I := MvPolynomial.vanishingIdeal K (f '' U)
  have hUi : IsIrreducible U :=
    isIrreducible_affineZariski_inter_open hCi (isOpen_affineZariski_basicOpen u₀) hU
  let A := MvPolynomial τ K ⧸ I
  let B := MvPolynomial σ K ⧸ J
  have : IsDomain A := (Ideal.Quotient.isDomain_iff_prime I).2
    (isIrreducible_affineZariski_iff_isPrime_vanishingIdeal.1
      (isIrreducible_affineZariski_image_poly P hUi))
  have : IsDomain B := (Ideal.Quotient.isDomain_iff_prime J).2
    (isIrreducible_affineZariski_iff_isPrime_vanishingIdeal.1 hCi)
  have : Algebra.FiniteType K A :=
    Algebra.FiniteType.of_surjective _ (Ideal.Quotient.mkₐ_surjective K I)
  have : Algebra.FiniteType K B :=
    Algebra.FiniteType.of_surjective _ (Ideal.Quotient.mkₐ_surjective K J)
  have hclU : closure U = C := by
    refine subset_antisymm (closure_minimal Set.inter_subset_left hC) fun x hx ↦ ?_
    by_contra hxcl
    obtain ⟨z, hzC, hzu, hzcl⟩ := hCi.isPreirreducible
      {x : σ → K | MvPolynomial.aeval x u₀ ≠ 0} (closure U)ᶜ
      (isOpen_affineZariski_basicOpen u₀) isClosed_closure.isOpen_compl hU ⟨x, hx, hxcl⟩
    exact hzcl (subset_closure ⟨hzC, hzu⟩)
  have hJU : J = MvPolynomial.vanishingIdeal K U := by
    change MvPolynomial.vanishingIdeal K C = _
    rw [← hclU, closure_affineZariski_eq_zariskiClosure,
      MvPolynomial.vanishingIdeal_zariskiClosure]
  let φ : A →ₐ[K] B :=
    Ideal.Quotient.liftₐ I ((Ideal.Quotient.mkₐ K J).comp (MvPolynomial.aeval P)) fun q hq ↦ by
      change Ideal.Quotient.mk J (MvPolynomial.aeval P q) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, hJU, MvPolynomial.mem_vanishingIdeal_iff]
      intro x hx
      rw [MvPolynomial.comp_aeval_apply]
      exact hq (f x) ⟨x, hx, rfl⟩
  have hφ_mk (q : MvPolynomial τ K) :
      φ (Ideal.Quotient.mk I q) = Ideal.Quotient.mk J (MvPolynomial.aeval P q) := rfl
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [hφ_mk, Ideal.Quotient.eq_zero_iff_mem, hJU,
      MvPolynomial.mem_vanishingIdeal_iff] at ha
    rw [Ideal.Quotient.eq_zero_iff_mem]
    rintro _ ⟨x, hx, rfl⟩
    simpa only [MvPolynomial.comp_aeval_apply] using ha x hx
  let _ : Algebra A B := φ.toRingHom.toAlgebra
  have : IsScalarTower K A B := IsScalarTower.of_algebraMap_eq fun r ↦ (φ.commutes r).symm
  have : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective A B).2 hφ_inj
  let genB : σ → B := fun i ↦ Ideal.Quotient.mk J (MvPolynomial.X i)
  have hgenB : Algebra.adjoin K (Set.range genB) = ⊤ := by
    rw [eq_top_iff]
    intro b hb
    clear hb
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective b
    induction q using MvPolynomial.induction_on with
    | C r => exact Subalgebra.algebraMap_mem _ r
    | add q r hq hr => rw [map_add]; exact Subalgebra.add_mem _ hq hr
    | mul_X q i hq =>
      rw [map_mul]
      exact Subalgebra.mul_mem _ hq (Algebra.subset_adjoin ⟨i, rfl⟩)
  obtain ⟨d, u, ψ, hψ_int, hψ_X, hdim⟩ :=
    exists_scaled_noether_norm (K := K) (A := A) genB hgenB rfl
  obtain ⟨s, hs, θ, hθ_int, hθ_compat⟩ :=
    exists_away_integral_of_scaled (K := K) (A := A) genB hgenB u ψ hψ_int hψ_X
  have hdim' : (d : WithBot ℕ∞) + ringKrullDim A = ringKrullDim B := by
    rw [TauCeti.ringKrullDim_eq_toNat_trdeg K B]
    exact hdim
  obtain ⟨g, hg⟩ := Ideal.Quotient.mk_surjective s
  refine ⟨g, fun hgI ↦ hs (hg ▸ (Ideal.Quotient.eq_zero_iff_mem).2 hgI), fun y hy hyg ↦ ?_⟩
  have hyI : ∀ q ∈ I, MvPolynomial.aeval y q = 0 := fun q hq ↦ hq y hy
  have hys : (Ideal.Quotient.liftₐ I (MvPolynomial.aeval y) hyI) s ≠ 0 := by
    rw [← hg, Ideal.Quotient.liftₐ_apply]
    exact hyg
  have hfiber := closed_fiber_topologicalKrullDim_le P (C := C) (S := U) Set.inter_subset_left
    φ hφ_mk s hyI hys
  have hmodel := ringKrullDim_quotient_le_of_baseChange_integral θ hθ_int hθ_compat hyI hys
  exact (add_le_add_left (hfiber.trans hmodel) (ringKrullDim A)).trans hdim'.le

/-- On a basic open of an irreducible closed affine subvariety, a uniform lower bound `c`
on the dimensions of nonempty fibers gives `dim(image) + c ≤ dim(source)`.
The basic open is allowed to be empty; its image then has dimension `⊥`. -/
theorem ringKrullDim_quotient_image_add_le_of_fiber_ge
    {K σ τ : Type*} [Field K] [IsAlgClosed K] [Finite σ] [Finite τ]
    (P : τ → MvPolynomial σ K) {C : Set (σ → K)} {u₀ : MvPolynomial σ K}
    (hC : @IsClosed (σ → K) (affineZariskiTopology K σ) C)
    (hCi : @IsIrreducible (σ → K) (affineZariskiTopology K σ) C) {c : ℕ}
    (hc : ∀ y ∈ (fun x j ↦ MvPolynomial.aeval x (P j)) ''
        (C ∩ {x : σ → K | MvPolynomial.aeval x u₀ ≠ 0}),
      (c : WithBot ℕ∞) ≤
        @topologicalKrullDim
          {x : σ → K // x ∈ C ∩ {x : σ → K | MvPolynomial.aeval x u₀ ≠ 0} ∧
            (fun x j ↦ MvPolynomial.aeval x (P j)) x = y}
          (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K σ))) :
    ringKrullDim (MvPolynomial τ K ⧸ MvPolynomial.vanishingIdeal K
      ((fun x j ↦ MvPolynomial.aeval x (P j)) ''
        (C ∩ {x : σ → K | MvPolynomial.aeval x u₀ ≠ 0}))) + (c : WithBot ℕ∞) ≤
      ringKrullDim (MvPolynomial σ K ⧸ MvPolynomial.vanishingIdeal K C) := by
  classical
  by_cases hU : (C ∩ {x : σ → K | MvPolynomial.aeval x u₀ ≠ 0}).Nonempty
  · obtain ⟨g, hg, hbound⟩ := exists_closed_fiber_bound P hC hCi hU
    have hex : ∃ y ∈ (fun x j ↦ MvPolynomial.aeval x (P j)) ''
        (C ∩ {x : σ → K | MvPolynomial.aeval x u₀ ≠ 0}), MvPolynomial.aeval y g ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hg (MvPolynomial.mem_vanishingIdeal_iff.2 hall)
    obtain ⟨y, hy, hyg⟩ := hex
    rw [add_comm]
    exact (add_le_add_left (hc y hy) _).trans (hbound y hy hyg)
  · rw [Set.not_nonempty_iff_eq_empty] at hU
    rw [hU, Set.image_empty, MvPolynomial.vanishingIdeal_empty,
      ringKrullDim_eq_bot_of_subsingleton, WithBot.bot_add]
    exact bot_le

end AlgebraicGeometry
