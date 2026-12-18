/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Tactic

/-!
# Variation of a kernel with simultaneous rank constraints

For a linear pencil of minimal nullity, choose a vector in its kernel
maximizing the sum of ranks of a finite family of linear observations.
Its variation stays tangent to each observed rank stratum. We use this
for morphisms into a fixed stable target in the Euler case of King’s
criterion (Derksen–Weyman, Theorem 2.41).
-/

public section

namespace LinearMap

open Filter Topology Module

section Normed

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

private theorem variation (D : E →ₗ[ℂ] F) (P : ℂ → E →L[ℂ] F)
    (hp : ContinuousAt P 0) (x : E) (hx : D x = 0) :
    ∃ g : ℂ → E, ContinuousAt g 0 ∧ ∀ᶠ t in 𝓝 (0 : ℂ),
      finrank ℂ (ker (D + t • (P t).toLinearMap)) ≤ finrank ℂ (ker D) ∧
      (finrank ℂ (ker D) ≤ finrank ℂ (ker (D + t • (P t).toLinearMap)) →
        D (g t) + P t (x + t • g t) = 0 ∨ t = 0) := by
  let := FiniteDimensional.completeSpace ℂ E
  obtain ⟨s, hs⟩ := D.rangeRestrict.exists_rightInverse_of_surjective D.range_rangeRestrict
  obtain ⟨r, hr⟩ := s.exists_extend
  have hre (z : E) : D (r (D z)) = D z := by
    have h := LinearMap.congr_fun hr (D.rangeRestrict z)
    change r (D z) = _ at h
    rw [h]
    exact congrArg Subtype.val (LinearMap.congr_fun hs (D.rangeRestrict z))
  let L : ℂ → E →L[ℂ] E := fun t => 1 + t • r.toContinuousLinearMap.comp (P t)
  have hc : ContinuousAt L 0 := continuousAt_const.add
    (continuousAt_id.smul (continuousAt_const.clm_comp hp))
  have hz : L 0 = 1 := by simp [L]
  have hi : ContinuousAt (fun t => Ring.inverse (L t)) 0 := by
    refine ContinuousAt.comp (f := L) (g := Ring.inverse) ?_ hc
    rw [hz]
    exact NormedRing.inverse_continuousAt (1 : (E →L[ℂ] E)ˣ)
  let v : ℂ → E := fun t => Ring.inverse (L t) x
  let g : ℂ → E := fun t => -r (P t (v t))
  have hv : ContinuousAt v 0 := hi.clm_apply continuousAt_const
  refine ⟨g, (r.continuous_of_finiteDimensional.continuousAt.comp
    (hp.clm_apply hv)).neg, ?_⟩
  have hu : ∀ᶠ t in 𝓝 (0 : ℂ), IsUnit (L t) :=
    hc.eventually (Units.isOpen.eventually_mem (by rw [Set.mem_ofPred, hz]; exact isUnit_one))
  filter_upwards [hu] with t ht
  let K := ker (D + t • (P t).toLinearMap)
  have hinj : Function.Injective (L t).toLinearMap :=
    (show Function.LeftInverse (fun z => Ring.inverse (L t) z) (L t) from fun z =>
      DFunLike.congr_fun (Ring.inverse_mul_cancel _ ht) z).injective
  have hle : K.map (L t).toLinearMap ≤ ker D := by
    rintro _ ⟨z, hz', rfl⟩
    have h : t • P t z = -(D z) := eq_neg_of_add_eq_zero_right hz'
    change D (z + t • r (P t z)) = 0
    rw [← map_smul, h, map_neg, map_add, map_neg, hre, add_neg_cancel]
  have hd := (Submodule.equivMapOfInjective _ hinj K).finrank_eq
  refine ⟨hd.le.trans (Submodule.finrank_mono hle), fun hge => ?_⟩
  have he := Submodule.eq_of_le_of_finrank_le hle (hge.trans hd.le)
  obtain ⟨y, hy, hyx⟩ := (show x ∈ K.map (L t).toLinearMap by rw [he]; exact hx)
  have hvt : L t (v t) = x := DFunLike.congr_fun (Ring.mul_inverse_cancel (L t) ht) x
  have hyv : y = v t := hinj (hyx.trans hvt.symm)
  subst y
  have hvx : x + t • g t = v t := by
    change v t + t • r (P t (v t)) = x at hvt
    unfold g
    rw [smul_neg, ← sub_eq_add_neg]
    exact sub_eq_of_eq_add hvt.symm
  refine or_iff_not_imp_right.mpr fun ht0 ↦ ?_
  apply smul_right_injective F ht0
  change t • (D (g t) + P t (x + t • g t)) = t • (0 : F)
  rw [smul_add, ← map_smul,
    ← show D (x + t • g t) = D (t • g t) by rw [map_add, hx, zero_add],
    hvx, smul_zero]
  exact hy

private theorem lift_kernel (D : E →ₗ[ℂ] F) (P : ℂ → E →L[ℂ] F)
    (hp : ContinuousAt P 0) (x : E) (hx : D x = 0)
    (hmin : ∀ᶠ t in 𝓝[≠] (0 : ℂ),
      finrank ℂ (ker D) ≤ finrank ℂ (ker (D + t • (P t).toLinearMap))) :
    ∃ g : ℂ → E, ContinuousAt g 0 ∧ D (g 0) + P 0 x = 0 ∧
      ∀ᶠ t in 𝓝[≠] (0 : ℂ),
        finrank ℂ (ker (D + t • (P t).toLinearMap)) = finrank ℂ (ker D) ∧
        (D + t • (P t).toLinearMap) (x + t • g t) = 0 := by
  obtain ⟨g, hg, he⟩ := variation D P hp x hx
  have hn : ∀ᶠ t in 𝓝[≠] (0 : ℂ),
      finrank ℂ (ker (D + t • (P t).toLinearMap)) = finrank ℂ (ker D) ∧
      D (g t) + P t (x + t • g t) = 0 := by
    filter_upwards [he.filter_mono nhdsWithin_le_nhds, hmin, self_mem_nhdsWithin]
      with t ht ht' ht0
    exact ⟨le_antisymm ht.1 ht', (ht.2 ht').resolve_right ht0⟩
  refine ⟨g, hg, ?_, ?_⟩
  · have hcont : ContinuousAt (fun t => D (g t) + P t (x + t • g t)) 0 :=
      (D.continuous_of_finiteDimensional.continuousAt.comp hg).add
        (hp.clm_apply (continuousAt_const.add (continuousAt_id.smul hg)))
    have h := tendsto_nhds_unique_of_eventuallyEq
      (hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ)))
      (tendsto_const_nhds (x := (0 : F))) (hn.mono fun _ h => h.2)
    simpa using h
  · filter_upwards [hn] with t ht
    refine ⟨ht.1, ?_⟩
    change D (x + t • g t) + t • P t (x + t • g t) = 0
    rw [map_add, hx, zero_add, map_smul, ← smul_add, ht.2, smul_zero]

end Normed

variable {E F ι : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
  [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F] [Fintype ι]
  {X Y : ι → Type} [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℂ (X i)]
  [∀ i, FiniteDimensional ℂ (X i)] [∀ i, NormedAddCommGroup (Y i)]
  [∀ i, NormedSpace ℂ (Y i)] [∀ i, FiniteDimensional ℂ (Y i)]

/-- A kernel vector of maximal total observed rank admits a first variation
that carries each observed kernel into its corresponding image. The rank
maximum is taken among pencil members with the same minimal nullity. -/
theorem exists_kernel_variation (D P : E →ₗ[ℂ] F) (x : E) (hx : D x = 0)
    (M : ∀ i, E →ₗ[ℂ] X i →ₗ[ℂ] Y i)
    (hmin : ∀ t : ℂ, finrank ℂ (ker D) ≤ finrank ℂ (ker (D + t • P)))
    (hopt : ∀ (t : ℂ) (z : E), finrank ℂ (ker (D + t • P)) = finrank ℂ (ker D) →
      (D + t • P) z = 0 →
      ∑ i, finrank ℂ (ker (M i x)) ≤ ∑ i, finrank ℂ (ker (M i z))) :
    ∃ y : E, D y + P x = 0 ∧ ∀ i, ∀ u ∈ ker (M i x), M i y u ∈ range (M i x) := by
  let e := (Module.finBasis ℂ E).equivFun
  let f := (Module.finBasis ℂ F).equivFun
  let : NormedAddCommGroup E := NormedAddCommGroup.induced _ _ e e.injective
  let : NormedSpace ℂ E := NormedSpace.induced ℂ E _ e
  let : NormedAddCommGroup F := NormedAddCommGroup.induced _ _ f f.injective
  let : NormedSpace ℂ F := NormedSpace.induced ℂ F _ f
  obtain ⟨g, hg, hz, he⟩ := lift_kernel D (fun _ => P.toContinuousLinearMap)
    continuousAt_const x hx (Eventually.of_forall hmin)
  let N := fun i => toContinuousLinearMap.toLinearMap.comp (M i)
  have hc (i) : ContinuousAt (fun t => N i (g t)) 0 :=
    (N i).continuous_of_finiteDimensional.continuousAt.comp hg
  have hle : ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ i,
      finrank ℂ (ker (M i (x + t • g t))) ≤ finrank ℂ (ker (M i x)) := by
    refine eventually_all.mpr fun i ↦ ?_
    obtain ⟨_, _, hi⟩ := variation (M i x) _ (hc i) 0 (map_zero _)
    filter_upwards [hi.filter_mono nhdsWithin_le_nhds] with t ht
    rw [map_add, map_smul]
    exact ht.1
  refine ⟨g 0, hz, fun i u hu => ?_⟩
  have hi : ∀ᶠ t in 𝓝[≠] (0 : ℂ),
      finrank ℂ (ker (M i x)) ≤ finrank ℂ (ker (M i x + t • (N i (g t)).toLinearMap)) := by
    filter_upwards [hle, he] with t ht ht'
    have hsum := hopt t (x + t • g t) ht'.1 ht'.2
    have hrev := Finset.sum_le_sum (s := Finset.univ) (fun j _ => ht j)
    have h := (Finset.sum_eq_sum_iff_of_le (fun j _ => ht j)).mp
      (hrev.antisymm hsum) i (Finset.mem_univ _)
    rw [map_add, map_smul] at h
    exact h.ge
  obtain ⟨v, _, h, _⟩ := lift_kernel (M i x) _ (hc i) u hu hi
  refine ⟨-v 0, ?_⟩
  rw [map_neg]
  exact (eq_neg_of_add_eq_zero_right h).symm

end LinearMap
