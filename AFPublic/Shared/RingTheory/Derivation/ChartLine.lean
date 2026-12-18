/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.Derivation.MixedKernel
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental

/-! # A one-variable presentation along a coordinate line -/

public section

namespace Derivation

/-- The other chart coordinates generate a ground field preserved by every coordinate
derivation and annihilated by the derivation in the chosen coordinate direction. -/
theorem chart_line {k K J : Type} [Field k] [Field K] [Algebra k K] [DecidableEq J]
    {x : J → K} (hx : AlgebraicIndependent k x)
    [FiniteDimensional (IntermediateField.adjoin k (Set.range x)) K]
    {Y : J → Derivation ℤ K K} (hY : ∀ j, Y j ∈ relative k K)
    (hv : ∀ j l, Y j (x l) = if l = j then 1 else 0) (i : J) :
    ∃ E : IntermediateField k K,
      Transcendental E (x i) ∧ FiniteDimensional (IntermediateField.adjoin E ({x i} : Set K)) K ∧
      (IntermediateField.adjoin E ({x i} : Set K)).restrictScalars k =
        IntermediateField.adjoin k (Set.range x) ∧
      (∀ a ∈ E, Y i a = 0) ∧ ∀ j, ∀ a ∈ E, Y j a ∈ E := by
  let s := x '' ({i} : Set J)ᶜ
  let E := IntermediateField.adjoin k s
  let F := IntermediateField.adjoin E ({x i} : Set K)
  have htr : Transcendental E (x i) :=
    (IntermediateField.transcendental_adjoin_iff (s := s)).mpr
      (hx.transcendental_adjoin (i := i) (s := ({i} : Set J)ᶜ) (by simp))
  have hs : s ∪ {x i} = Set.range x := by
    change x '' ({i} : Set J)ᶜ ∪ {x i} = Set.range x
    rw [← Set.image_singleton, Set.union_comm, Set.image_union_image_compl_eq_range]
  have hF : F.restrictScalars k = IntermediateField.adjoin k (Set.range x) := by
    change (IntermediateField.adjoin (IntermediateField.adjoin k s) {x i}).restrictScalars k = _
    rw [IntermediateField.adjoin_adjoin_left, hs]
  have hfin : FiniteDimensional (F.restrictScalars k) K := by
    rw [hF]
    infer_instance
  have hy (a : K) (ha : a ∈ E) : Y i a = 0 ∧ ∀ j, Y j a ∈ E := by
    refine IntermediateField.adjoin_induction k
      (motive := fun a _ ↦ Y i a = 0 ∧ ∀ j, Y j a ∈ E) ?_ ?_ ?_ ?_ ?_ ha
    · rintro _ ⟨l, hl, rfl⟩
      have hli : l ≠ i := by simpa using hl
      refine ⟨by simp [hv, hli], fun j ↦ ?_⟩
      by_cases hlj : l = j <;> simp [hv, hlj]
    · intro a
      refine ⟨(mem_relative _).mp (hY i) a, fun j ↦ ?_⟩
      rw [(mem_relative _).mp (hY j) a]
      exact E.zero_mem
    · intro a b _ _ ha hb
      refine ⟨by simp [ha.1, hb.1], fun j ↦ ?_⟩
      rw [map_add]
      exact E.add_mem (ha.2 j) (hb.2 j)
    · intro a ha hda
      refine ⟨by simp [leibniz_inv, hda.1], fun j ↦ ?_⟩
      rw [leibniz_inv, smul_eq_mul]
      exact E.mul_mem (E.neg_mem (E.toSubalgebra.pow_mem (E.inv_mem ha) 2)) (hda.2 j)
    · intro a b ha hb hda hdb
      refine ⟨by simp [leibniz, hda.1, hdb.1], fun j ↦ ?_⟩
      rw [leibniz, smul_eq_mul, smul_eq_mul]
      exact E.add_mem (E.mul_mem ha (hdb.2 j)) (E.mul_mem hb (hda.2 j))
  exact ⟨E, htr, hfin, hF, fun a ha ↦ (hy a ha).1, fun j a ha ↦ (hy a ha).2 j⟩

end Derivation
