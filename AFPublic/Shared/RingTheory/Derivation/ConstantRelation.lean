/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Basic.Finite.Defs
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.ByContra

/-!
# Constant rows in a differential relation

Normalize a minimally supported row at one nonzero entry. Differentiating
annihilates that entry and cannot create any new nonzero entry.
-/

public section

namespace Derivation

/-- A nonzero family of rows closed under normalization and differentiation
contains a nonzero row over the common constants. -/
theorem exists_constant_relation {K σ : Type*} [Field K] [Finite σ]
    (U : Set (Derivation ℤ K K)) (P : (σ → K) → Prop)
    (hs : ∀ c, P c → ∀ i, P ((c i)⁻¹ • c))
    (hd : ∀ Y ∈ U, ∀ c, P c → P (fun i ↦ Y (c i))) (h : ∃ c, P c ∧ c ≠ 0) :
    ∃ c, P c ∧ c ≠ 0 ∧ ∀ Y ∈ U, ∀ i, Y (c i) = 0 := by
  classical
  let : Fintype σ := Fintype.ofFinite σ
  let s (c : σ → K) := Finset.univ.filter (fun i ↦ c i ≠ 0)
  have hsize : ∃ n, ∃ c, P c ∧ c ≠ 0 ∧ (s c).card = n := by
    obtain ⟨c, hc, hne⟩ := h
    exact ⟨(s c).card, c, hc, hne, rfl⟩
  obtain ⟨c, hc, hne, hmin⟩ := Nat.find_spec hsize
  have hentry : ∃ i, c i ≠ 0 := by
    by_contra! hz
    exact hne (funext hz)
  obtain ⟨i, hi⟩ := hentry
  let c' := (c i)⁻¹ • c
  have hc' : P c' := hs c hc i
  have hone : c' i = 1 := inv_mul_cancel₀ hi
  have hc'ne : c' ≠ 0 := by
    exact fun he ↦ one_ne_zero (hone.symm.trans (congrFun he i))
  refine ⟨c', hc', hc'ne, ?_⟩
  intro Y hY j
  by_contra hj
  let u (l : σ) := Y (c' l)
  have hu : P u := hd Y hY c' hc'
  have hune : u ≠ 0 := fun he ↦ hj (congrFun he j)
  have hsub : s u ⊆ s c := by
    intro l hl
    have hne' : u l ≠ 0 := (Finset.mem_filter.mp hl).2
    have hcl : c l ≠ 0 := by
      intro hz
      apply hne'
      change Y ((c i)⁻¹ * c l) = 0
      rw [hz, mul_zero, map_zero]
    simp [s, hcl]
  have hproper : s u ⊂ s c := (Finset.ssubset_iff_of_subset hsub).mpr
    ⟨i, by simp [s, hi], by simp [s, u, hone]⟩
  have hlt : (s u).card < Nat.find hsize := hmin ▸ Finset.card_lt_card hproper
  exact Nat.find_min hsize hlt ⟨u, hu, hune, rfl⟩

/-- A proper space of rows stable under entrywise derivations admits a nonzero
relation over their common constants. We need only one row of the annihilator. -/
theorem exists_constant_annihilator {k K σ ι : Type*} [CommRing k] [Field K]
    [Algebra k K] [Fintype σ] (D : ι → Derivation k K K) (W : Submodule K (σ → K))
    (hW : W ≠ ⊤) (hs : ∀ a v, v ∈ W → (fun i ↦ D a (v i)) ∈ W) :
    ∃ c : σ → K, c ≠ 0 ∧ (∀ a i, D a (c i) = 0) ∧ ∀ v ∈ W, ∑ i, v i * c i = 0 := by
  classical
  let P (c : σ → K) := ∀ v ∈ W, ∑ i, v i * c i = 0
  have hex : ∃ c, P c ∧ c ≠ 0 := by
    obtain ⟨φ, hφ, hzero⟩ := W.exists_dual_map_eq_bot_of_lt_top hW.lt_top inferInstance
    obtain ⟨c, rfl⟩ := (dotProductEquiv K σ).surjective φ
    refine ⟨c, fun v hv ↦ ?_, fun h ↦ hφ (by rw [h, map_zero])⟩
    have hz : dotProductEquiv K σ c v ∈ W.map (dotProductEquiv K σ c) := ⟨v, hv, rfl⟩
    rw [hzero, Submodule.mem_bot] at hz
    simpa only [mul_comm] using (show ∑ i, c i * v i = 0 from hz)
  let d (a : ι) := (D a).restrictScalars ℤ
  have hp (c) (hc : P c) (i) : P ((c i)⁻¹ • c) := by
    intro v hv
    simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm (v _) (c i)⁻¹, ← Finset.mul_sum,
      hc v hv, mul_zero]
  have hd : ∀ Y ∈ Set.range d, ∀ c, P c → P (fun i ↦ Y (c i)) := by
    rintro _ ⟨a, rfl⟩ c hc v hv
    have he := congrArg (D a) (hc v hv)
    simp only [map_sum, map_zero, leibniz, smul_eq_mul, Finset.sum_add_distrib] at he
    simpa only [d, restrictScalars_apply, mul_comm (c _), hc _ (hs a v hv), add_zero] using he
  obtain ⟨c, hc, hne, h⟩ := exists_constant_relation (Set.range d) P hp hd hex
  exact ⟨c, hne, fun a ↦ h _ (Set.mem_range_self a), hc⟩

end Derivation
