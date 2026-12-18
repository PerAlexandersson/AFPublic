/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.RingTheory.Ideal.Cotangent
import AFPublic.Shared.RingTheory.PairCotangent

/-! # Extending a nonzero cotangent class to a generating pair -/

public section

namespace IsLocalRing

/-- In cotangent dimension at most two, an element with nonzero cotangent class
extends to a generating pair of the maximal ideal. -/
theorem exists_pair_of_notMem_sq {S : Type} [CommRing S] [IsLocalRing S] [IsNoetherianRing S]
    {f : S} (hf : f ∈ maximalIdeal S) (hn : f ∉ maximalIdeal S ^ 2)
    (hd : Module.finrank (ResidueField S) (CotangentSpace S) ≤ 2) :
    ∃ b : S, maximalIdeal S = Ideal.span {f, b} := by
  let J := Ideal.span ({f} : Set S)
  have hJ : J ≤ maximalIdeal S := (Ideal.span_singleton_le_iff_mem _).mpr hf
  by_cases h : maximalIdeal S = J
  · exact ⟨0, by simpa only [Ideal.span_pair_zero] using h⟩
  have hnot : ¬ maximalIdeal S ≤ J ⊔ maximalIdeal S ^ 2 := by
    intro hle
    apply h
    refine le_antisymm (Submodule.le_of_le_smul_of_le_jacobson
      (maximalIdeal S).fg_of_isNoetherianRing (ringJacobson_eq_maximalIdeal S).ge ?_) hJ
    rwa [Ideal.smul_eq_mul, ← pow_two]
  obtain ⟨b, hb, hbnot⟩ := IsConcreteLE.not_le_iff_exists.mp hnot
  refine ⟨b, maximalIdeal_eq_span_pair_of_cotangent hf hb hd ?_⟩
  intro u v huv
  have hv : v ∈ maximalIdeal S := by
    by_contra hv
    apply hbnot
    apply (Ideal.unit_mul_mem_iff_mem _ (notMem_maximalIdeal.mp hv)).mp
    have huf : u * f ∈ J := J.mul_mem_left u (Ideal.subset_span (Set.mem_singleton f))
    have hsub := (J ⊔ maximalIdeal S ^ 2).sub_mem
      (Ideal.mem_sup_right huv) (Ideal.mem_sup_left huf)
    simpa only [add_sub_cancel_left] using hsub
  have hvb : v * b ∈ maximalIdeal S ^ 2 := by
    rw [pow_two]
    exact Ideal.mul_mem_mul hv hb
  have huf : u * f ∈ maximalIdeal S ^ 2 := by
    simpa only [add_sub_cancel_right] using (maximalIdeal S ^ 2).sub_mem huv hvb
  have hu : u ∈ maximalIdeal S := by
    by_contra hu
    exact hn ((Ideal.unit_mul_mem_iff_mem _ (notMem_maximalIdeal.mp hu)).mp huf)
  exact ⟨hu, hv⟩

end IsLocalRing
