/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.Derivation.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import AFPublic.Shared.RingTheory.Derivation.ConstantRelation

/-!
# Nonvanishing of a Wronskian over the common constants

Choose independent derivative rows one at a time. If we cannot add a row of order
at most m after choosing m rows, their span contains the original row and is stable
under all derivations. A shortest relation would then have constant coefficients.
The derivations need not commute.
-/

public section

namespace Derivation

variable {k L δ : Type*} [Field k] [Field L] [Algebra k L] {n : ℕ}

/-- Row i of the Wronskian needs at most i differentiations, starting at zero. -/
theorem exists_det_iterated_ne_zero_of_order_le (D : δ → Derivation k L L) (x : Fin n → L)
    (hi : ∀ c : Fin n → L,
      (∀ j i, D j (c i) = 0) → ∑ i, x i * c i = 0 → ∀ i, c i = 0) :
    ∃ t : Fin n → List δ, (∀ i, (t i).length ≤ i.val) ∧
      (Matrix.of fun i j : Fin n ↦ (t i).foldr (fun a z ↦ D a z) (x j)).det ≠ 0 := by
  classical
  let row (l : List δ) := fun i ↦ l.foldr (fun a z ↦ D a z) (x i)
  have pick (m : ℕ) (hm : m ≤ n) : ∃ t : Fin m → List δ,
      (∀ i, (t i).length ≤ i.val) ∧ LinearIndependent L (fun i ↦ row (t i)) := by
    induction m with
    | zero => exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, linearIndependent_empty_type⟩
    | succ m ih =>
      obtain ⟨t, ht, hli⟩ := ih (Nat.le_of_succ_le hm)
      let W := Submodule.span L (Set.range fun i ↦ row (t i))
      have hW : W ≠ ⊤ := by
        intro he
        have hdim : Module.finrank L W = m := (finrank_span_eq_card hli).trans (Fintype.card_fin m)
        rw [he, finrank_top, Module.finrank_fin_fun] at hdim
        exact (Nat.ne_of_lt hm) hdim.symm
      have hex : ∃ l : List δ, l.length ≤ m ∧ row l ∉ W := by
        by_contra h
        have hmem (l : List δ) (hl : l.length ≤ m) : row l ∈ W :=
          of_not_not fun hn ↦ h ⟨l, hl, hn⟩
        have hs (a : δ) (v) (hv : v ∈ W) : (fun i ↦ D a (v i)) ∈ W := by
          induction hv using Submodule.span_induction with
          | mem v hv =>
            obtain ⟨i, rfl⟩ := hv
            exact hmem (a :: t i) (Nat.succ_le_of_lt ((ht i).trans_lt i.isLt))
          | zero =>
            rw [show (fun i ↦ D a ((0 : Fin n → L) i)) = 0 by ext i; simp]
            exact W.zero_mem
          | add u v _ _ hu hv =>
            rw [show (fun i ↦ D a ((u + v) i)) =
              (fun i ↦ D a (u i)) + (fun i ↦ D a (v i)) by ext i; simp]
            exact W.add_mem hu hv
          | smul b v hv ih =>
            have hd : (fun i ↦ D a ((b • v) i)) = b • (fun i ↦ D a (v i)) + D a b • v := by
              ext i
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Derivation.leibniz, mul_comm]
            rw [hd]
            exact W.add_mem (W.smul_mem _ ih) (W.smul_mem _ hv)
        obtain ⟨c, hne, hc, hz⟩ := exists_constant_annihilator D W hW hs
        exact hne (funext (hi c hc (hz x (hmem [] (Nat.zero_le m)))))
      obtain ⟨l, hl, hnew⟩ := hex
      refine ⟨Fin.snoc t l, fun i ↦ ?_, ?_⟩
      · cases i using Fin.lastCases with
        | last => simpa using hl
        | cast i => simpa using ht i
      · have he : (fun i ↦ row ((Fin.snoc t l : Fin (m + 1) → List δ) i)) =
            (Fin.snoc (fun i ↦ row (t i)) (row l) : Fin (m + 1) → Fin n → L) := by
          funext i
          cases i using Fin.lastCases <;> simp
        rw [he]
        exact hli.finSnoc hnew
  obtain ⟨t, ht, hli⟩ := pick n le_rfl
  let M := Matrix.of fun i j : Fin n ↦ (t i).foldr (fun a z ↦ D a z) (x j)
  have hu : IsUnit M := Matrix.linearIndependent_row_iff_isUnit.mp hli
  exact ⟨t, ht, ((Matrix.isUnit_iff_isUnit_det M).mp hu).ne_zero⟩

/-- Linear independence over the common constants gives an invertible matrix of iterated
derivatives of order at most the number of entries. -/
theorem exists_det_iterated_ne_zero (D : δ → Derivation k L L) (x : Fin n → L)
    (hi : ∀ c : Fin n → L,
      (∀ j i, D j (c i) = 0) → ∑ i, x i * c i = 0 → ∀ i, c i = 0) :
    ∃ t : Fin n → List δ, (∀ i, (t i).length ≤ n) ∧
      (Matrix.of fun i j : Fin n ↦ (t i).foldr (fun a z ↦ D a z) (x j)).det ≠ 0 := by
  obtain ⟨t, ht, hd⟩ := exists_det_iterated_ne_zero_of_order_le D x hi
  exact ⟨t, fun i ↦ (ht i).trans i.isLt.le, hd⟩

end Derivation
