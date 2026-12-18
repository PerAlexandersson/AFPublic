/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.Ideal.Maximal

/-! # A single generator from comparability modulo an ideal -/

public section

namespace Ideal

/-- If principal ideals are comparable after localizing at a maximal ideal
and reducing modulo a fixed ideal, one generator suffices for a finitely generated ideal. -/
theorem exists_generator_mod_of_comparable {S : Type} [CommRing S] (I : Ideal S)
    (hfg : I.FG) (m : Ideal S) [m.IsMaximal] (p : Ideal S)
    (hc : ∀ x y : S, (∃ s ∉ m, s * y ∈ Ideal.span {x} ⊔ p) ∨
      (∃ s ∉ m, s * x ∈ Ideal.span {y} ⊔ p)) :
    ∃ x ∈ I, ∀ y ∈ I, ∃ s ∉ m, s * y ∈ Ideal.span {x} ⊔ p := by
  classical
  have hm : m.IsPrime := ‹m.IsMaximal›.isPrime
  let J (x : S) : Ideal S :=
    { carrier := {y | ∃ s ∉ m, s * y ∈ Ideal.span {x} ⊔ p}
      zero_mem' := ⟨1, hm.one_notMem, by rw [mul_zero]; exact Submodule.zero_mem _⟩
      add_mem' := by
        rintro y z ⟨s, hs, hy⟩ ⟨t, ht, hz⟩
        refine ⟨s * t, hm.mul_notMem hs ht, ?_⟩
        rw [mul_add]
        have hy' : (s * t) * y ∈ Ideal.span {x} ⊔ p := by
          rw [mul_comm s t, mul_assoc]
          exact (Ideal.span {x} ⊔ p).mul_mem_left t hy
        have hz' : (s * t) * z ∈ Ideal.span {x} ⊔ p := by
          rw [mul_assoc]
          exact (Ideal.span {x} ⊔ p).mul_mem_left s hz
        exact Submodule.add_mem _ hy' hz'
      smul_mem' := by
        rintro r y ⟨s, hs, hy⟩
        refine ⟨s, hs, ?_⟩
        change s * (r * y) ∈ Ideal.span {x} ⊔ p
        rw [mul_left_comm s r]
        exact (Ideal.span {x} ⊔ p).mul_mem_left r hy }
  have hrefl (x : S) : x ∈ J x :=
    ⟨1, hm.one_notMem, by rw [one_mul]; exact Ideal.mem_sup_left (Ideal.mem_span_singleton_self x)⟩
  have htrans {x y z : S} (hy : y ∈ J x) (hz : z ∈ J y) : z ∈ J x := by
    obtain ⟨s, hs, hx⟩ := hy
    obtain ⟨t, ht, hz⟩ := hz
    obtain ⟨c, b, hb, he⟩ := Ideal.mem_span_singleton_sup.mp hz
    refine ⟨s * t, hm.mul_notMem hs ht, ?_⟩
    rw [mul_assoc, ← he, mul_add, mul_left_comm s c]
    exact Submodule.add_mem _ ((Ideal.span {x} ⊔ p).mul_mem_left c hx)
      (Ideal.mem_sup_right (p.mul_mem_left s hb))
  have hchoose (s : Finset S) :
      (∀ y ∈ s, y ∈ I) → ∃ x ∈ I, ∀ y ∈ s, y ∈ J x := by
    induction s using Finset.induction_on with
    | empty => exact fun _ ↦ ⟨0, I.zero_mem, fun y hy ↦ (Finset.notMem_empty y hy).elim⟩
    | insert a s _ ih =>
      intro hs
      obtain ⟨x, hx, hg⟩ := ih (fun y hy ↦ hs y (Finset.mem_insert_of_mem hy))
      rcases hc x a with hxa | hax
      · refine ⟨x, hx, fun y hy ↦ ?_⟩
        rcases Finset.mem_insert.mp hy with hya | hy
        · subst y
          exact hxa
        · exact hg y hy
      · refine ⟨a, hs a (Finset.mem_insert_self _ _), fun y hy ↦ ?_⟩
        rcases Finset.mem_insert.mp hy with hya | hy
        · subst y
          exact hrefl a
        · exact htrans hax (hg y hy)
  obtain ⟨s, hs⟩ := hfg
  change Ideal.span (s : Set S) = I at hs
  have hmem (y : S) (hy : y ∈ s) : y ∈ I := by
    rw [← hs]
    exact Ideal.subset_span hy
  obtain ⟨x, hx, hxs⟩ := hchoose s hmem
  have hle : I ≤ J x := by
    rw [← hs, Ideal.span_le]
    exact fun y hy ↦ hxs y hy
  exact ⟨x, hx, fun y hy ↦ hle hy⟩

end Ideal
