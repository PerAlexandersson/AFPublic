/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.SemiInvariant.WeightSpaces
import AFPublic.Shared.RepresentationTheory.Quiver.SemiInvariant.PrimeFactor
import AFPublic.Shared.RingTheory.MvPolynomial.ProductDimension
import Mathlib.Tactic
import AFPublic.Shared.RepresentationTheory.Quiver.FixedDivisor.Persistence
import AFPublic.Shared.RepresentationTheory.Quiver.FixedDivisor
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.CharZero.Infinite

/-! # Equal-dimensional multiplication of semi-invariants -/

public section

noncomputable section

namespace Quiver.RepSpace

open MvPolynomial

universe u v w

variable {k : Type u} [Field k] {Q : Type v} [Quiver.{w} Q]
variable [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]
variable {α β : Q → ℕ} {θ η ε : Q → ℤ}

/-- An onto nonzero multiplier spans its weight space, by the polynomial product inequality. -/
theorem finrank_semiInvariants_eq_one_of_mul_eq (hDS : DeterminantalSpanning k α)
    {g : MvPolynomial (RepVar α) k} (hg : g ∈ semiInvariants k α η) (hg0 : g ≠ 0)
    (hθ : semiInvariants k α θ ≠ ⊥)
    (hmul : semiInvariants k α (θ + η) =
      (semiInvariants k α θ).map (LinearMap.mulLeft k g)) :
    Module.finrank k (semiInvariants k α η) = 1 := by
  let := hDS.finiteDimensional θ
  let := hDS.finiteDimensional η
  let := hDS.finiteDimensional (θ + η)
  have hη : semiInvariants k α η ≠ ⊥ :=
    (Submodule.ne_bot_iff _).mpr ⟨g, hg, hg0⟩
  have hprod : semiInvariants k α θ * semiInvariants k α η ≤
      semiInvariants k α (θ + η) :=
    Submodule.mul_le.mpr fun _ hs _ ht ↦ mul_mem_semiInvariants hs ht
  have hbound := finrank_add_finrank_le_finrank_mul_add_one
    (semiInvariants k α θ) (semiInvariants k α η) hθ hη
  have hle := Submodule.finrank_mono hprod
  have hmap := Submodule.finrank_map_le (LinearMap.mulLeft k g) (semiInvariants k α θ)
  rw [← hmul] at hmap
  have hpos : 0 < Module.finrank k (semiInvariants k α η) := by
    have : Nontrivial (semiInvariants k α η) := Submodule.nontrivial_iff_ne_bot.mpr hη
    exact Module.finrank_pos
  lia

section Infinite

variable [Infinite k]

private theorem exists_associated_schofield_of_factor
    (hDS : DeterminantalSpanning k α) {p a : MvPolynomial (RepVar α) k}
    (hp : p ≠ 0) (ha : a ≠ 0) (hpε : p ∈ semiInvariants k α ε)
    (haη : a ∈ semiInvariants k α (η - ε))
    (hdim : Module.finrank k (semiInvariants k α η) = 1) :
    ∃ (b : Q → ℕ) (τ : AIdx α b ≃ VIdx α b) (B : CoordRep k Q b),
      (∀ i, α i ≠ 0 → ε i = eulerWeightRight b i) ∧
      eulerForm Q (fun i ↦ (α i : ℤ)) (fun i ↦ (b i : ℤ)) = 0 ∧
      Associated p (schofieldPolyLeft τ B) := by
  have hε : semiInvariants k α ε ≠ ⊥ := (Submodule.ne_bot_iff _).mpr ⟨p, hpε, hp⟩
  obtain ⟨b, τ, hεb, he, _, hspan⟩ := hDS.exists_data hε
  obtain ⟨B, hB⟩ := exists_schofieldPolyLeft_ne_zero_of_span τ hspan hε
  have hdε : schofieldPolyLeft τ B ∈ semiInvariants k α ε := by
    rw [semiInvariants_eq_of_weight_eq_on_support α ε _ hεb]
    exact schofieldPolyLeft_mem_semiInvariants τ B
  have hpa : p * a ∈ semiInvariants k α η := by
    simpa using mul_mem_semiInvariants hpε haη
  have hda : schofieldPolyLeft τ B * a ∈ semiInvariants k α η := by
    simpa using mul_mem_semiInvariants hdε haη
  have hline := eq_span_singleton_of_mem_of_finrank_eq_one hdim hpa (mul_ne_zero hp ha)
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hline ▸ hda)
  have hcp : c • p = schofieldPolyLeft τ B := by
    apply mul_right_cancel₀ ha
    simpa only [smul_mul_assoc] using hc
  have hc0 : c ≠ 0 := by
    intro hc0
    apply hB
    rw [← hcp, hc0, zero_smul]
  refine ⟨b, τ, B, hεb, he, ?_⟩
  rw [← hcp, smul_eq_C_mul]
  exact associated_unit_mul_right p (C c) ((isUnit_iff_ne_zero.mpr hc0).map C)

private theorem map_semiInvariants_zero_mul_eq_span {h : Q → ℕ} (hQ : IsAcyclicBy h)
    (p : MvPolynomial (RepVar α) k) :
    (semiInvariants k α 0).map (LinearMap.mulLeft k p) = k ∙ p := by
  have hspan : semiInvariants k α 0 = k ∙ (1 : MvPolynomial (RepVar α) k) :=
    eq_span_singleton_of_mem_of_finrank_eq_one (finrank_semiInvariants_zero hQ)
      one_mem_semiInvariants one_ne_zero
  rw [hspan, Submodule.map_span]
  simp

end Infinite

section AlgebraicallyClosed

variable [IsAlgClosed k] [CharZero k]

/-- Companion `fixed-lemma-divisor`: a common prime of a nonzero weight space vanishes
only at unstable points, under determinantal spanning. -/
theorem not_isSemistable_of_dvd_semiInvariants (hDS : DeterminantalSpanning k α)
    {f : MvPolynomial (RepVar α) k} (hθ : semiInvariants k α θ ≠ ⊥)
    (hf : Irreducible f) (hdiv : ∀ s ∈ semiInvariants k α θ, f ∣ s)
    (A : CoordRep k Q α) (hA : eval (arrowCoords α α k A) f = 0) :
    ¬ IsSemistable θ A := by
  obtain ⟨b, τ, hθb, he, hh, _⟩ := hDS.exists_data hθ
  have hs := semiInvariants_eq_of_weight_eq_on_support (k := k) α θ _ hθb
  rw [hs] at hdiv
  intro hsem
  exact not_isSemistable_of_dvd_schofieldPolyLeft τ he hh hf
    (fun B ↦ hdiv _ (schofieldPolyLeft_mem_semiInvariants τ B)) A hA
    ((isSemistable_iff_of_weight_eq_on_support θ _ hθb A).mp hsem)

/-- A common prime of a nonzero weight space divides every positive multiple space. -/
theorem dvd_of_mem_semiInvariants_nsmul_of_spanning (hDS : DeterminantalSpanning k α)
    {f s : MvPolynomial (RepVar α) k} (hθ : semiInvariants k α θ ≠ ⊥)
    (hf : Irreducible f) (hdiv : ∀ t ∈ semiInvariants k α θ, f ∣ t)
    {N : ℕ} (hN : 0 < N) (hs : s ∈ semiInvariants k α (N • θ)) : f ∣ s := by
  obtain ⟨b, τ, hθb, he, hh, _⟩ := hDS.exists_data hθ
  rw [semiInvariants_eq_of_weight_eq_on_support α θ _ hθb] at hdiv
  rw [semiInvariants_eq_of_weight_eq_on_support α (N • θ) (N • eulerWeightRight b)
    (fun i hi ↦ by simp only [Pi.smul_apply, hθb i hi])] at hs
  exact dvd_of_mem_semiInvariants_nsmul τ he hh hf
    (fun B ↦ hdiv _ (schofieldPolyLeft_mem_semiInvariants τ B)) hN hs

private theorem exists_division_of_associated_schofield
    (hDS : DeterminantalSpanning k α) {p : MvPolynomial (RepVar α) k}
    (hp : Irreducible p) (hpε : p ∈ semiInvariants k α ε)
    (hθ : semiInvariants k α θ ≠ ⊥) (hdiv : ∀ s ∈ semiInvariants k α θ, p ∣ s)
    {b : Q → ℕ} (τ : AIdx α b ≃ VIdx α b) (B : CoordRep k Q b)
    (hεb : ∀ i, α i ≠ 0 → ε i = eulerWeightRight b i)
    (he : eulerForm Q (fun i ↦ (α i : ℤ)) (fun i ↦ (b i : ℤ)) = 0)
    (hassoc : Associated p (schofieldPolyLeft τ B)) (N : ℕ)
    {s : MvPolynomial (RepVar α) k} (hs : s ∈ semiInvariants k α (N • θ)) :
    ∃ t ∈ semiInvariants k α (N • (θ - ε)), s = p ^ N * t := by
  have hinst : ∀ A : CoordRep k Q α, eval (arrowCoords α α k A) p = 0 →
      ∃ J : Subrep A, 1 ≤ weight θ (fun i ↦ Module.finrank k (J.carrier i)) := by
    intro A hA
    have hn := not_isSemistable_of_dvd_semiInvariants hDS hθ hp hdiv A hA
    change ¬ ∀ J : Subrep A, weight θ (fun i ↦ Module.finrank k (J.carrier i)) ≤ 0 at hn
    push Not at hn
    obtain ⟨J, hJ⟩ := hn
    exact ⟨J, by lia⟩
  have hbound : GenericallyOnZeros p fun y ↦
      ∀ J : Subrep ((arrowCoords α α k).symm y),
        weight ε (fun i ↦ Module.finrank k (J.carrier i)) ≤ 1 := by
    obtain ⟨q, hq, hbound⟩ := generallyOnZeros_weight_le_one τ he B (hassoc.irreducible hp)
    refine ⟨q, fun h ↦ hq (hassoc.dvd'.trans h), ?_⟩
    intro y hy hqy
    have hd : eval y (schofieldPolyLeft τ B) = 0 := by
      obtain ⟨r, hr⟩ := hassoc.dvd
      rw [hr, map_mul, hy, zero_mul]
    intro J
    rw [weight_eq_of_weight_eq_on_support α _ ε _ hεb (fun i ↦ by
      simpa using Submodule.finrank_le (J.carrier i))]
    exact hbound y hd hqy J
  obtain ⟨t, ht, hst⟩ := exists_eq_pow_mul_of_mem_semiInvariants_nsmul hp hpε
    hinst hbound N hs
  exact ⟨t, by simpa only [nsmul_sub] using ht, hst⟩

/-- Companion `fixed-persistence-and-equal-dimensional-multiplication`: if multiplication
by `g` identifies `R_θ` with `R_{θ+η}`, multiplication by `g^N` does so at every dilation. -/
theorem semiInvariants_nsmul_add_eq_pow_smul (hDS : DeterminantalSpanning k α)
    {g : MvPolynomial (RepVar α) k} (hg : g ∈ semiInvariants k α η) (hg0 : g ≠ 0)
    (hθ : semiInvariants k α θ ≠ ⊥)
    (hmul : semiInvariants k α (θ + η) =
      (semiInvariants k α θ).map (LinearMap.mulLeft k g)) (N : ℕ) :
    semiInvariants k α (N • (θ + η)) =
      (semiInvariants k α (N • θ)).map (LinearMap.mulLeft k (g ^ N)) := by
  have divide : ∀ (g : MvPolynomial (RepVar α) k) (η : Q → ℤ),
      g ∈ semiInvariants k α η → g ≠ 0 →
      semiInvariants k α (θ + η) =
        (semiInvariants k α θ).map (LinearMap.mulLeft k g) →
      ∀ (N : ℕ) (s : MvPolynomial (RepVar α) k),
        s ∈ semiInvariants k α (N • (θ + η)) →
        ∃ t ∈ semiInvariants k α (N • θ), s = g ^ N * t := by
    intro g
    induction g using WfDvdMonoid.induction_on_irreducible with
    | zero => intro η _ hg0; exact (hg0 rfl).elim
    | unit g hu =>
      intro η hg _ _ N s hs
      obtain ⟨t, ht⟩ := (show g ^ N ∣ s from (hu.pow N).dvd)
      refine ⟨t, ?_, ht⟩
      have hst : g ^ N * t ∈ semiInvariants k α (N • (θ + η)) := ht ▸ hs
      have hm : g ^ N * t ∈ semiInvariants k α (N • η + N • θ) := by
        simpa only [nsmul_add, add_comm] using hst
      exact semiInvariants_of_mul_mem (pow_mem_semiInvariants hg N)
        (hu.pow N).ne_zero hm
    | mul a p ha hp ih =>
      intro η hg hg0 hmul N s hs
      obtain ⟨ε, hpε⟩ := exists_weight_of_irreducible_dvd hg hg0 hp (dvd_mul_right p a)
      have haη : a ∈ semiInvariants k α (η - ε) := by
        apply semiInvariants_of_mul_mem hpε hp.ne_zero
        simpa using hg
      have hdim := finrank_semiInvariants_eq_one_of_mul_eq hDS hg hg0 hθ hmul
      obtain ⟨b, τ, B, hεb, he, hassoc⟩ := exists_associated_schofield_of_factor
        hDS hp.ne_zero ha hpε haη hdim
      have hnonzero : semiInvariants k α (θ + η) ≠ ⊥ := by
        obtain ⟨u, hu, hu0⟩ := (Submodule.ne_bot_iff _).mp hθ
        exact (Submodule.ne_bot_iff _).mpr ⟨(p * a) * u,
          by simpa only [add_comm] using mul_mem_semiInvariants hg hu,
          mul_ne_zero hg0 hu0⟩
      have hdiv : ∀ t ∈ semiInvariants k α (θ + η), p ∣ t := by
        intro t ht
        rw [hmul] at ht
        obtain ⟨u, _, rfl⟩ := Submodule.mem_map.mp ht
        exact ⟨a * u, mul_assoc p a u⟩
      have hmul' : semiInvariants k α (θ + (η - ε)) =
          (semiInvariants k α θ).map (LinearMap.mulLeft k a) := by
        apply le_antisymm
        · intro t ht
          have hpt : p * t ∈ semiInvariants k α (θ + η) := by
            convert mul_mem_semiInvariants hpε ht using 1
            abel_nf
          rw [hmul] at hpt
          obtain ⟨u, hu, hpu⟩ := Submodule.mem_map.mp hpt
          refine Submodule.mem_map.mpr ⟨u, hu, ?_⟩
          apply mul_left_cancel₀ hp.ne_zero
          simpa only [LinearMap.mulLeft_apply, mul_assoc] using hpu
        · intro t ht
          obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp ht
          simpa only [LinearMap.mulLeft_apply, add_comm] using mul_mem_semiInvariants haη hu
      obtain ⟨t, ht, hst⟩ := exists_division_of_associated_schofield hDS hp hpε
        hnonzero hdiv τ B hεb he hassoc N hs
      have ht' : t ∈ semiInvariants k α (N • (θ + (η - ε))) := by
        convert ht using 1
        abel_nf
      obtain ⟨u, hu, htu⟩ := ih (η - ε) haη ha hmul' N t ht'
      refine ⟨u, hu, ?_⟩
      rw [hst, htu, mul_pow, mul_assoc]
  apply le_antisymm
  · intro s hs
    obtain ⟨t, ht, hst⟩ := divide g η hg hg0 hmul N s hs
    exact Submodule.mem_map.mpr ⟨t, ht, hst.symm⟩
  · intro s hs
    obtain ⟨t, ht, rfl⟩ := Submodule.mem_map.mp hs
    simpa only [LinearMap.mulLeft_apply, nsmul_add, add_comm] using
      mul_mem_semiInvariants (pow_mem_semiInvariants hg N) ht

/-- DW Theorem 2.23, source-side stretch, conditional on determinantal spanning. -/
theorem circ_nsmul_eq_one {h : Q → ℕ} (hQ : IsAcyclicBy h)
    (hDS : DeterminantalSpanning k α) (h1 : circ k α β = 1)
    {N : ℕ} (hN : 0 < N) : circ k α (N • β) = 1 := by
  cases N with
  | zero => lia
  | succ M =>
    let N := M + 1
    have hdim : Module.finrank k (semiInvariants k α (eulerWeightRight β)) = 1 := h1
    have hne : semiInvariants k α (eulerWeightRight β) ≠ ⊥ := by
      intro hz
      rw [hz, finrank_bot] at hdim
      lia
    obtain ⟨g, hg, hg0⟩ := (Submodule.ne_bot_iff _).mp hne
    have hline := eq_span_singleton_of_mem_of_finrank_eq_one hdim hg hg0
    have hzero : semiInvariants k α (0 : Q → ℤ) ≠ ⊥ :=
      (Submodule.ne_bot_iff _).mpr ⟨1, one_mem_semiInvariants, one_ne_zero⟩
    have hmul : semiInvariants k α (0 + eulerWeightRight β) =
        (semiInvariants k α 0).map (LinearMap.mulLeft k g) := by
      rw [zero_add, map_semiInvariants_zero_mul_eq_span hQ, hline]
    have heq := semiInvariants_nsmul_add_eq_pow_smul hDS hg hg0 hzero hmul N
    simp only [zero_add, nsmul_zero] at heq
    have hw : eulerWeightRight (N • β) = N • eulerWeightRight β := by
      ext i
      simp only [eulerWeightRight_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_mul]
      simp [Finset.mul_sum, mul_add, mul_neg, mul_left_comm]
    have hfinal : semiInvariants k α (eulerWeightRight (N • β)) = k ∙ (g ^ N) := by
      rw [hw, heq, map_semiInvariants_zero_mul_eq_span hQ]
    change Module.finrank k (semiInvariants k α (eulerWeightRight (N • β))) = 1
    rw [hfinal]
    exact finrank_span_singleton (pow_ne_zero N hg0)

end AlgebraicallyClosed

end Quiver.RepSpace
