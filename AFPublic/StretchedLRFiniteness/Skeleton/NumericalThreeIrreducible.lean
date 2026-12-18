/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.AlgebraicGeometry.AffineVariety.AffineZariski
import AFPublic.Shared.AlgebraicGeometry.AffineVariety.Generically
public import AFPublic.StretchedLRFiniteness.Skeleton.MixedPrimeSimplicity
public import AFPublic.StretchedLRFiniteness.Skeleton.NumericalThreeFactorPairs
public import AFPublic.StretchedLRFiniteness.Skeleton.NumericalThreeFourProducts
import AFPublic.Shared.RepresentationTheory.Quiver.SemiInvariant.PrimeOrder
import AFPublic.StretchedLRFiniteness.Skeleton.NumericalThreeInterior
import AFPublic.StretchedLRFiniteness.Skeleton.FactorGroupDecomposition
import AFPublic.StretchedLRFiniteness.Skeleton.FactorSplitRank
import AFPublic.StretchedLRFiniteness.Skeleton.GlobalSpanningAdapters
import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.SincereSpanningProof
import AFPublic.Shared.RepresentationTheory.Quiver.FixedDivisor.ChartClosure
public import AFPublic.Shared.RepresentationTheory.Quiver.FixedDivisor.Reduction
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.GeneralSub
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.ExtVanishing
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-! # The joint determinant in the absence of interior mixed components -/

public section

noncomputable section

namespace StretchedLRFiniteness.Skeleton

open Quiver.RepSpace MvPolynomial AlgebraicGeometry

variable {Q : FiniteAcyclicQuiver} {s t b : Q.Vertex → ℕ}

/-- An irreducible mixed component whose general kernel, image and cokernel dimensions
are all nonzero. Its rank stratum has the given component as its closure. -/
@[expose] def InteriorMixedComponent (p : Pair) : Prop :=
  ∃ (τ : AIdx p.source p.target ≃ VIdx p.source p.target)
    (f : MvPolynomial (RepVar p.source ⊕ RepVar p.target) ℂ) (b : p.quiver.Vertex → ℕ),
    Irreducible f ∧ JointMixed f ∧ f ∣ determinantPolynomial τ ∧
      b ≤ p.source ∧ b ≤ p.target ∧
      (p.source - b) ≠ 0 ∧ b ≠ 0 ∧ (p.target - b) ≠ 0 ∧
      genericExt (p.source - b) b ℂ = 0 ∧ genericExt b (p.target - b) ℂ = 0 ∧
      @closure _ (affineZariskiTopology ℂ _) (rankLocus (k := ℂ) p.source p.target b) =
        {x | eval x f = 0}

/-- A reduced pair of coefficient at most three has no interior mixed component. -/
theorem no_interiorMixedComponent_of_le_three (p : Pair) (hp : p.IsReduced)
    (hk : p.coeff ≤ 3) : ¬ InteriorMixedComponent p := by
  rintro ⟨_, _, b, _, _, _, hs, ht, ha, hb, hc, hab, hbc, _⟩
  have hs' : p.source = p.source - b + b := funext fun i => (Nat.sub_add_cancel (hs i)).symm
  have ht' : p.target = b + (p.target - b) := (add_sub_dim_eq ht).symm
  exact (no_interior_of_reduced_small_coefficient p hp hk _ _ _ hs' ht' hb hab hbc).elim ha hc

private theorem mixed_rank_closure {a c : Q.Vertex → ℕ}
    {f : MvPolynomial (RepVar (a + b) ⊕ RepVar (b + c)) ℂ}
    (hf : Irreducible f) (hb : b ≠ 0) (hHom : genericHom (a + b) (b + c) ℂ = 0)
    {h : ℕ} (hgen : GenericallyOnZeros f fun x =>
      let R := (pairCoordsEquiv (a + b) (b + c) ℂ).symm x
      Module.finrank ℂ (homSpace R.1 R.2) = h ∧
        (∀ φ : homSpace R.1 R.2, vertexRank φ ≤ b) ∧
        ∃ φ : homSpace R.1 R.2, vertexRank φ = b)
    (hbal : eulerForm Q.Vertex (fun i => ((a + b) i : ℤ)) (fun i => ((b + c) i : ℤ)) = 0)
    (he : 0 ≤ eulerForm Q.Vertex (fun i => (a i : ℤ)) (fun i => (c i : ℤ))) :
    h ≤ 1 ∧ @closure _ (affineZariskiTopology ℂ _)
      (rankLocus (k := ℂ) (a + b) (b + c) b) = {x | eval x f = 0} := by
  let _ : TopologicalSpace (RepVar (a + b) ⊕ RepVar (b + c) → ℂ) :=
    affineZariskiTopology ℂ _
  let _ : TopologicalSpace (MarkedVar a b c → ℂ) := affineZariskiTopology ℂ _
  obtain ⟨q, hq, hm, hs, hp, hcl⟩ := exists_saturated_mixedChart hf hb hHom hgen
  refine ⟨homDimension_le_one_of_saturated_mixedChart hf q hq hm hs
    (fun x hx => (hp x hx).2.2) (fun x hx => (hp x hx).2.1) hcl hbal he, ?_⟩
  let T := {x | eval x q ≠ 0}
  have hd : Dense T := dense_affineZariski_of_isOpen_nonempty
    (isOpen_affineZariski_eval_ne_zero q)
    (show Generically ℂ (fun x => eval x q ≠ 0) from ⟨q, hq, fun _ h => h⟩).exists_point
  have heval : (fun x j => aeval x (markedPoly a b c ℂ j)) = markedMap :=
    funext fun x => funext (eval_markedPoly x)
  have hc : Continuous (markedMap (e := a) (γ := b) (c := c) (R := ℂ)) := by
    rw [← heval]
    exact continuous_affineZariski_poly _
  rw [rankChartClosure (k := ℂ) (Q := Q.Vertex) a b c, ← hcl]
  apply le_antisymm
  · apply closure_minimal _ isClosed_closure
    rintro _ ⟨x, _, rfl⟩
    exact image_closure_subset_closure_image hc
      ⟨x, hd.closure_eq.symm ▸ Set.mem_univ x, rfl⟩
  · exact closure_mono (Set.image_mono fun x hx => hm x hx)

/-- A mixed component has one-dimensional general Hom. Its general rank
occurs in both marginal subdimension problems, and determines its closure. -/
theorem mixed_component_rank (τ : AIdx s t ≃ VIdx s t) (hp : IsPositivePair s t)
    {f : MvPolynomial (RepVar s ⊕ RepVar t) ℂ} (hf : Irreducible f)
    (hmix : JointMixed f) (hd : f ∣ determinantPolynomial τ) :
    ∃ b : Q.Vertex → ℕ, b ≤ s ∧ b ≤ t ∧ b ≠ 0 ∧
      genericExt (s - b) b ℂ = 0 ∧ genericExt b (t - b) ℂ = 0 ∧
      @closure _ (affineZariskiTopology ℂ _) (rankLocus (k := ℂ) s t b) =
        {x | eval x f = 0} ∧
      GenericallyOnZeros f fun x =>
        let R := (pairCoordsEquiv s t ℂ).symm x
        Module.finrank ℂ (homSpace R.1 R.2) = 1 ∧
          ∃ φ : homSpace R.1 R.2, vertexRank φ = b := by
  obtain ⟨h, r, hrs, hrt, hgen⟩ := genericallyOnZeros_maximalHomRank hf
  obtain ⟨x, hx, hdim, hmax, _⟩ := hgen.exists hf
  let R := (pairCoordsEquiv s t ℂ).symm x
  have hn : homSpace R.1 R.2 ≠ ⊥ := by
    intro hz
    apply (schofieldDet_ne_zero_iff τ _ _).mpr hz
    have he : eval (coords R.1 R.2) (determinantPolynomial τ) = schofieldDet τ R.1 R.2 := by
      rw [schofieldDet_eq_aeval, determinantPolynomial, eval_map]
      rfl
    rw [← he, show coords R.1 R.2 = x from coords_pairCoordsEquiv_symm x]
    obtain ⟨g, hg⟩ := hd
    rw [hg, map_mul, hx, zero_mul]
  have hh : h ≠ 0 := fun hz => hn (Submodule.finrank_eq_zero.mp (hdim.trans hz))
  have hr : r ≠ 0 := by
    obtain ⟨φ, hφ, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
    intro hz
    apply hne
    have he := (vertexRank_eq_zero_iff (⟨φ, hφ⟩ : homSpace R.1 R.2)).mp
      (le_antisymm ((hmax ⟨φ, hφ⟩).trans_eq hz) bot_le)
    exact congrArg Subtype.val he
  have hExt : genericExt s t ℂ = 0 := by
    have he := genericHom_sub_genericExt s t ℂ
    rw [hp.2, hp.1] at he
    lia
  obtain ⟨hs, ht⟩ := generalSub_of_relativeHomRank hf hmix (hgen.mono fun _ hx => hx.2.2)
  have he := (residual_genericExt_eq_zero_of_relativeHomRank hf hmix
    (hgen.mono fun _ hx => hx.2.2) hExt).2
  have ha : s = (s - r) + r := funext fun i => (Nat.sub_add_cancel (hrs i)).symm
  have hc : t = r + (t - r) := (add_sub_dim_eq hrt).symm
  refine ⟨r, hrs, hrt, hr, ?_, ?_, ?_⟩
  · exact (generalSubrep_iff_genericExt_eq_zero (s - r) r ℂ).mp
      ((generalSub_cast rfl ha).mp hs)
  · exact (generalSubrep_iff_genericExt_eq_zero r (t - r) ℂ).mp
      ((generalSub_cast rfl hc).mp ht)
  suffices hcl : h ≤ 1 ∧ @closure _ (affineZariskiTopology ℂ _)
      (rankLocus (k := ℂ) s t r) = {x | eval x f = 0} by
    exact ⟨hcl.2, hgen.mono fun _ hx => ⟨hx.1.trans (by have := hcl.1; lia), hx.2.2⟩⟩
  obtain ⟨a, ha⟩ : ∃ a, s = a + r := ⟨_, ha⟩
  obtain ⟨c, hc⟩ : ∃ c, t = r + c := ⟨_, hc⟩
  subst s t
  rw [show a + r - r = a by ext i; simp, show r + c - r = c by ext i; simp] at he
  exact mixed_rank_closure hf hr hp.2 hgen hp.1 he

/-- In the absence of interior mixed components, each mixed component of a reduced pair has
the rank locus closure for the componentwise minimum. The selected rank is an endpoint. -/
theorem mixed_component_endpoint_of_no_interior (p : Pair) (hp : p.IsReduced)
    (hi : ¬ InteriorMixedComponent p)
    (τ : AIdx p.source p.target ≃ VIdx p.source p.target)
    {f : MvPolynomial (RepVar p.source ⊕ RepVar p.target) ℂ} (hf : Irreducible f)
    (hmix : JointMixed f) (hd : f ∣ determinantPolynomial τ) :
    (p.source ≤ p.target ∨ p.target ≤ p.source) ∧
      @closure _ (affineZariskiTopology ℂ _)
        (rankLocus (k := ℂ) p.source p.target (p.source ⊓ p.target)) =
          {x | eval x f = 0} ∧
      GenericallyOnZeros f fun x =>
        let R := (pairCoordsEquiv p.source p.target ℂ).symm x
        Module.finrank ℂ (homSpace R.1 R.2) = 1 ∧
          ∃ φ : homSpace R.1 R.2, vertexRank φ = p.source ⊓ p.target := by
  obtain ⟨r, hs, ht, hr, h₁, h₂, hcl, hgen⟩ := mixed_component_rank τ hp.1.1 hf hmix hd
  have ha : p.source = p.source - r + r := funext fun i => (Nat.sub_add_cancel (hs i)).symm
  have hc : p.target = r + (p.target - r) := (add_sub_dim_eq ht).symm
  have hcase : p.source - r = 0 ∨ p.target - r = 0 := by
    by_contra h
    push Not at h
    exact hi ⟨τ, f, r, hf, hmix, hd, hs, ht, h.1, hr, h.2, h₁, h₂, hcl⟩
  have hend : (p.source ≤ p.target ∨ p.target ≤ p.source) ∧ p.source ⊓ p.target = r := by
    rcases hcase with h | h
    · rw [h, zero_add] at ha
      rw [ha]
      exact ⟨Or.inl ht, inf_eq_left.mpr ht⟩
    · rw [h, add_zero] at hc
      rw [hc]
      exact ⟨Or.inr hs, inf_eq_right.mpr hs⟩
  rw [hend.2]
  exact ⟨hend.1, hcl, hgen⟩

/-- For a reduced pair of coefficient at most three, every mixed component has
the rank locus closure for the componentwise minimum, which is an endpoint. -/
theorem mixed_component_endpoint (p : Pair) (hp : p.IsReduced) (hk : p.coeff ≤ 3)
    (τ : AIdx p.source p.target ≃ VIdx p.source p.target)
    {f : MvPolynomial (RepVar p.source ⊕ RepVar p.target) ℂ} (hf : Irreducible f)
    (hmix : JointMixed f) (hd : f ∣ determinantPolynomial τ) :
    (p.source ≤ p.target ∨ p.target ≤ p.source) ∧
      @closure _ (affineZariskiTopology ℂ _)
        (rankLocus (k := ℂ) p.source p.target (p.source ⊓ p.target)) =
          {x | eval x f = 0} ∧
      GenericallyOnZeros f fun x =>
        let R := (pairCoordsEquiv p.source p.target ℂ).symm x
        Module.finrank ℂ (homSpace R.1 R.2) = 1 ∧
          ∃ φ : homSpace R.1 R.2, vertexRank φ = p.source ⊓ p.target := by
  exact mixed_component_endpoint_of_no_interior p hp
    (no_interiorMixedComponent_of_le_three p hp hk) τ hf hmix hd

/-- If a reduced pair has no interior mixed component, its complete joint determinant is
irreducible and its dimension vectors are comparable. -/
theorem detIrreducible_and_comparable_of_no_interior (p : Pair) (hp : p.IsReduced)
    (hi : ¬ InteriorMixedComponent p) :
    p.DetIrreducible ∧ (p.source ≤ p.target ∨ p.target ≤ p.source) := by
  have hDW := globalFactorDeterminantalSpanningInput_of_algebraicallyClosedSincere_input
    Spanning.algebraicallyClosedSincereSpanningInput
  obtain ⟨D⟩ := exists_factorEulerDecomposition
    (factorDeterminantalSpanningInput_of_globalSpanning hDW) p hp
  let F := D.primes
  have hpos : 0 < F.count := by
    by_contra! h
    have hz : F.count = 0 := by lia
    let _ : IsEmpty (Fin F.count) := ⟨fun i => by have := i.isLt; lia⟩
    apply hp.2.2.2.1.1
    funext v
    exact (D.source_sum v).symm.trans (Finset.sum_of_isEmpty _)
  have hend (i : Fin F.count) :=
    mixed_component_endpoint_of_no_interior p hp hi D.indexing (F.irreducible i)
      ⟨(F.generic_irreducible i).not_isUnit, (F.flip_generic_irreducible i).not_isUnit⟩
      ((Finset.dvd_prod_of_mem F.factor (Finset.mem_univ i)).trans F.factorization.symm.dvd)
  refine ⟨?_, (hend ⟨0, hpos⟩).1⟩
  have he (i : Fin F.count) := (hend i).2.1
  have hu (i j : Fin F.count) : i = j := by
    apply F.distinct
    apply (F.irreducible i).associated_of_dvd (F.irreducible j)
    apply dvd_of_forall_eval_eq_zero (F.irreducible i)
    intro x hx
    exact (Set.ext_iff.mp ((he i).symm.trans (he j)) x).mp hx
  let _ : Unique (Fin F.count) := ⟨⟨⟨0, hpos⟩⟩, fun i => hu i _⟩
  refine ⟨D.indexing, F.factorization.irreducible_iff.mpr ?_⟩
  rw [Fintype.prod_unique]
  exact F.irreducible _

/-- A reduced pair of coefficient at most three has irreducible joint determinant and
comparable dimension vectors. -/
theorem detIrreducible_and_comparable_of_reduced_small_coefficient (p : Pair) (hp : p.IsReduced)
    (hk : p.coeff ≤ 3) :
    p.DetIrreducible ∧ (p.source ≤ p.target ∨ p.target ≤ p.source) := by
  exact detIrreducible_and_comparable_of_no_interior p hp
    (no_interiorMixedComponent_of_le_three p hp hk)

/-- Multiplication by every remaining nonzero factor section retains the second
independent pair, so the four products have the full original unit character. -/
theorem CharacterPrimeFactorization.count_le_one_of_small_coefficient
    (p : Pair) (hp : p.IsReduced) (hk : p.coeff ≤ 3)
    {τ : AIdx p.source p.target ≃ VIdx p.source p.target}
    (F : CharacterPrimeFactorization τ) : F.count ≤ 1 := by
  classical
  by_contra hn
  have hn₂ : 2 ≤ F.count := by lia
  let i : Fin F.count := ⟨0, by lia⟩
  let j : Fin F.count := ⟨1, by lia⟩
  have hji : j ≠ i := by intro he; have hh := congrArg Fin.val he; simp [i, j] at hh
  choose f g hf hg hli using fun l =>
    F.exists_source_independent_pair p.quiver.increasing hp.2.1 l
  let J := Finset.univ.erase i
  let T := J.erase j
  let H := ∏ l ∈ T, f l
  let η := ∑ l ∈ J, F.sourceWeight l
  have hj : j ∈ J := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩
  have hH₀ : H ≠ 0 := Finset.prod_ne_zero_iff.mpr fun l _ => by
    simpa only [Matrix.cons_val_zero] using (hli l).ne_zero 0
  have hprod (S : Finset (Fin F.count)) :
      (∏ l ∈ S, f l) ∈ semiInvariants ℂ p.source (∑ l ∈ S, F.sourceWeight l) := by
    induction S using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty, Finset.sum_empty] using one_mem_semiInvariants
    | @insert l S hl ih =>
      rw [Finset.prod_insert hl, Finset.sum_insert hl]
      exact mul_mem_semiInvariants (hf l) ih
  have hη : F.sourceWeight j + ∑ l ∈ T, F.sourceWeight l = η :=
    Finset.add_sum_erase J F.sourceWeight hj
  have hs : f j * H ∈ semiInvariants ℂ p.source η := by
    rw [← hη]
    exact mul_mem_semiInvariants (hf j) (hprod T)
  have ht : g j * H ∈ semiInvariants ℂ p.source η := by
    rw [← hη]
    exact mul_mem_semiInvariants (hg j) (hprod T)
  have hsecond : LinearIndependent ℂ ![f j * H, g j * H] := by
    have he := (hli j).map' (multiplyLeft H)
      (LinearMap.ker_eq_bot.mpr (fun x y hxy => mul_left_cancel₀ hH₀ hxy))
    convert he using 1
    funext l
    fin_cases l <;> simp [multiplyLeft, mul_comm]
  have hw : F.sourceWeight i + η = eulerWeightRight p.target := by
    rw [show F.sourceWeight i + η = ∑ l, F.sourceWeight l from
      Finset.add_sum_erase Finset.univ F.sourceWeight (Finset.mem_univ i)]
    exact F.sourceWeight_sum hp.2.1 (determinantPolynomial_ne_zero_of_positive τ hp.1.1)
  exact no_four_factor_sections_of_reduced_small_coefficient p hp hk (F.sourceWeight i) η hw
    (f i) (g i) (f j * H) (g j * H) (hf i) (hg i) hs ht (hli i) hsecond

/-- The irreducibility input of the affine coefficient-three pilot is proved,
not retained as a generic rank-type premise. -/
theorem detIrreducible_of_reduced_small_coefficient (p : Pair)
    (hp : p.IsReduced) (hk : p.coeff ≤ 3) : p.DetIrreducible := by
  classical
  have hDW := globalFactorDeterminantalSpanningInput_of_algebraicallyClosedSincere_input
    Spanning.algebraicallyClosedSincereSpanningInput
  obtain ⟨G⟩ := exists_factorEulerDecomposition
    (factorDeterminantalSpanningInput_of_globalSpanning hDW) p hp
  let F := G.primes
  have hcount := F.count_le_one_of_small_coefficient p hp hk
  have hpos : 0 < F.count := by
    by_contra hn
    have hz : F.count = 0 := by lia
    have hw := F.sourceWeight_sum hp.2.1
      (determinantPolynomial_ne_zero_of_positive G.indexing hp.1.1)
    have he : eulerWeightRight p.target = 0 := by
      rw [← hw]
      apply Finset.sum_eq_zero
      intro i _
      have hi : (i : ℕ) < 0 := by simpa only [hz] using i.isLt
      lia
    exact (eulerWeightRight_ne_zero_of_ne_zero p.quiver.increasing hp.2.2.2.2.1.1) he
  let i : Fin F.count := ⟨0, hpos⟩
  have hsub : Subsingleton (Fin F.count) :=
    Fintype.card_le_one_iff_subsingleton.mp (by simpa only [Fintype.card_fin] using hcount)
  let _ := hsub
  have hprod : (∏ j, F.factor j) = F.factor i := by
    apply Finset.prod_eq_single i
    · intro j _ hji
      exact (hji (Subsingleton.elim j i)).elim
    · simp
  have he := F.factorization
  rw [hprod] at he
  exact ⟨G.indexing, he.irreducible_iff.mpr (F.irreducible i)⟩

end StretchedLRFiniteness.Skeleton
