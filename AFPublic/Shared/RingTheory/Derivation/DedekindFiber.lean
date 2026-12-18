/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.Derivation.FrameContraction
public import Mathlib.RingTheory.DedekindDomain.Basic
public import Mathlib.RingTheory.Ideal.Maps
import AFPublic.Shared.RingTheory.DedekindComparison

/-! # Comparability inherited from Dedekind fibers -/

public section

namespace Derivation.LineFrame

/-- Dedekind models of the fibers give the principal ideal comparisons needed for contraction. -/
theorem comparableFibers_of_dedekind {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    (hf : ∀ m : Ideal S, m.IsMaximal →
      ∃ (D : Type) (_ : CommRing D) (_ : IsDedekindDomain D) (f : S →+* D),
        RingHom.ker f = Ideal.map (algebraMap R S) (m.comap (algebraMap R S)) ∧
        ∀ z : D, ∃ s ∉ m, ∃ a : S, f a = f s * z) : ComparableFibers R S := by
  intro m hm x y p
  obtain ⟨D, hD, hDedekind, f, hker, hfrac⟩ := hf m hm
  let : CommRing D := hD
  let : IsDedekindDomain D := hDedekind
  have hker' : RingHom.ker f = p := hker
  have hp : p ≤ m := Ideal.map_comap_le
  have compare {a c : D} {s A w v : S} (ha : f A = f s * a) (hA : A ∉ m)
      (h : a * f w = c * f v) : ∃ r ∉ m, r * w ∈ Ideal.span {v} ⊔ p := by
    obtain ⟨q, hq, C, hc⟩ := hfrac c
    have he : f ((q * A) * w) = f ((s * C) * v) := by
      simp only [map_mul, ha, hc]
      calc
        _ = (f q * f s) * (a * f w) := by ac_rfl
        _ = (f q * f s) * (c * f v) := by rw [h]
        _ = _ := by ac_rfl
    have hk : (q * A) * w - (s * C) * v ∈ p := by
      rw [← hker', RingHom.mem_ker, map_sub, he, sub_self]
    have hn : (s * C) * v ∈ Ideal.span ({v} : Set S) :=
      (Ideal.span {v}).mul_mem_left _ (Ideal.mem_span_singleton_self v)
    have ht := (Ideal.span ({v} : Set S) ⊔ p).add_mem
      (Ideal.mem_sup_right hk) (Ideal.mem_sup_left hn)
    exact ⟨q * A, hm.isPrime.mul_notMem hq hA, by simpa only [sub_add_cancel] using ht⟩
  obtain ⟨a, b, c, d, hab, hay, hbx⟩ := Ideal.bezout_comparison (f x) (f y)
  obtain ⟨s, hs, A, ha⟩ := hfrac a
  obtain ⟨t, ht, B, hb⟩ := hfrac b
  by_cases hA : A ∈ m
  · refine Or.inr (compare hb ?_ hbx)
    intro hB
    have he : f (t * A + s * B) = f (s * t) := by
      simp only [map_add, map_mul, ha, hb]
      calc
        _ = (f s * f t) * a + (f s * f t) * b := by ac_rfl
        _ = _ := by rw [← mul_add, hab, mul_one]
    have hk : t * A + s * B - s * t ∈ p := by
      rw [← hker', RingHom.mem_ker, map_sub, he, sub_self]
    have hst : s * t ∈ m := by
      simpa only [sub_sub_cancel] using
        m.sub_mem (m.add_mem (m.mul_mem_left t hA) (m.mul_mem_left s hB)) (hp hk)
    exact hm.isPrime.mul_notMem hs ht hst
  · exact Or.inl (compare ha hA hay)

end Derivation.LineFrame
