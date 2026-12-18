/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Tactic

/-! # Affine lifts from local denominators -/

public section

namespace CechCube

/-- If the differences from one of the vectors have simultaneous denominators
outside each maximal ideal, an affine combination of the vectors agrees
with the given vector modulo the image of the base ring. -/
theorem exists_affine_lift {n : ℕ} {R K : Type*} [CommRing R] [CommRing K] [Algebra R K]
    (h : Fin n → K) (t : Fin n → Fin n → K)
    (hloc : ∀ m : Ideal R, m.IsMaximal → ∃ a : Fin n, ∀ j, ∃ d : R, d ∉ m ∧
      ∃ b : R, algebraMap R K d * (t a j - h j) = algebraMap R K b) :
    ∃ w : Fin n → R, (∑ a, w a) = 1 ∧ ∀ j, ∃ b : R,
      (∑ a, algebraMap R K (w a) * t a j) - h j = algebraMap R K b := by
  classical
  let I (a : Fin n) : Ideal R :=
    { carrier := {d | ∀ j, ∃ b : R, algebraMap R K d * (t a j - h j) = algebraMap R K b}
      zero_mem' := fun j ↦ ⟨0, by rw [map_zero, zero_mul]⟩
      add_mem' := by
        intro x y hx hy j
        obtain ⟨p, hp⟩ := hx j
        obtain ⟨q, hq⟩ := hy j
        exact ⟨p + q, by rw [map_add, add_mul, hp, hq, map_add]⟩
      smul_mem' := by
        intro r x hx j
        obtain ⟨b, hb⟩ := hx j
        refine ⟨r * b, ?_⟩
        change algebraMap R K (r * x) * (t a j - h j) = algebraMap R K (r * b)
        rw [map_mul, mul_assoc, hb, map_mul] }
  have ht : (⨆ a, I a) = ⊤ := by
    by_contra hn
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hn
    let : m.IsPrime := hm.isPrime
    obtain ⟨a, ha⟩ := hloc m hm
    choose d hd b hb using ha
    have hD : (∏ j, d j) ∈ I a := by
      intro j
      let p := ∏ l ∈ Finset.univ.erase j, d l
      have hp : p * d j = ∏ l, d l := Finset.prod_erase_mul _ d (Finset.mem_univ j)
      exact ⟨p * b j, by rw [← hp, map_mul, mul_assoc, hb j, map_mul]⟩
    obtain ⟨j, _, hj⟩ := (Ideal.IsPrime.prod_mem_iff (s := Finset.univ) (x := d)).mp
      (hle ((le_iSup I a) hD))
    exact hd j hj
  have h1 : (1 : R) ∈ ⨆ a, I a := by rw [ht]; exact Submodule.mem_top
  obtain ⟨w, hw, hsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp I 1).mp h1
  rw [Finsupp.sum_fintype w (fun _ x ↦ x) (fun _ ↦ rfl)] at hsum
  refine ⟨fun a ↦ w a, hsum, ?_⟩
  intro j
  have hmap : (∑ a, algebraMap R K (w a)) = 1 := by rw [← map_sum, hsum, map_one]
  have hw' (a : Fin n) : ∃ b : R,
      algebraMap R K (w a) * (t a j - h j) = algebraMap R K b := hw a j
  choose b hb using hw'
  refine ⟨∑ a, b a, ?_⟩
  calc
    (∑ a, algebraMap R K (w a) * t a j) - h j =
        (∑ a, algebraMap R K (w a) * t a j) - ∑ a, algebraMap R K (w a) * h j := by
          rw [← Finset.sum_mul, hmap, one_mul]
    _ = algebraMap R K (∑ a, b a) := by
      rw [← Finset.sum_sub_distrib, map_sum]
      exact Finset.sum_congr rfl fun a _ ↦ (mul_sub _ _ _).symm.trans (hb a)

end CechCube
