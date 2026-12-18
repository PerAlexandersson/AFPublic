/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.TraceModule
import Mathlib.Tactic.Abel

/-!
# Differential vectors with a prescribed trace relation

Closed coordinate data extend the coefficient connection to a product space.
The centered coordinate vectors have the prescribed derivatives and sum to zero.
-/

public section

namespace DifferentialModule

open scoped BigOperators

variable {K ρ : Type*} [Field K] [CharZero K] {n m : ℕ}

local notation "E" => (Fin n → K) × (ρ → K)

/-- Closed component forms with sum zero give commuting additive
connections with a zero-sum family of vectors having these derivatives. -/
theorem exists_trace_vectors (δ : Fin m → Derivation ℤ K K)
    (hδ : ∀ i j x, δ i (δ j x) = δ j (δ i x))
    (b : Fin n → (Fin m → K) →ₗ[K] (ρ → K))
    (hc : ∀ j i l r, δ i (b j (Pi.single l 1) r) = δ l (b j (Pi.single i 1) r))
    (ht : ∀ i, ∑ j, b j (Pi.single i 1) = 0) :
    ∃ (D : Fin m → E →+ E) (v : Fin n → E),
      (∀ i j x, D i (D j x) = D j (D i x)) ∧
      (∀ i (a : K) (x : E), D i (a • x) = δ i a • x + a • D i x) ∧
      (∑ j, v j) = 0 ∧ (∀ j i, D i (v j) = (0, b j (Pi.single i 1))) ∧
      ∀ i (w : ρ → K), D i (0, w) = (0, fun r ↦ δ i (w r)) := by
  let B (j : Fin n) (i : Fin m) := b j (Pi.single i 1)
  have hB (i : Fin m) (r : ρ) : ∑ j, B j i r = 0 := by
    simpa only [B, Finset.sum_apply, Pi.zero_apply] using congrFun (ht i) r
  let D (i : Fin m) : E →+ E := {
    toFun x := (fun j ↦ δ i (x.1 j), fun r ↦ δ i (x.2 r) + ∑ j, x.1 j * B j i r)
    map_zero' := by
      refine Prod.ext (funext fun j ↦ ?_) (funext fun r ↦ ?_) <;> simp
    map_add' x y := by
      refine Prod.ext (funext fun j ↦ ?_) (funext fun r ↦ ?_)
      · simp
      · simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add, add_mul,
          Finset.sum_add_distrib]
        abel }
  let c : K := (n : K)⁻¹
  have hc₀ (i : Fin m) : δ i c = 0 := by simp [c, Derivation.leibniz_inv]
  let v (j : Fin n) : E := (Pi.single j 1 - fun _ ↦ c, 0)
  have hsingle (j : Fin n) (f : Fin n → K) :
      ∑ l, (Pi.single j 1 : Fin n → K) l * f l = f j := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro l _ hl
      rw [Pi.single_eq_of_ne hl, zero_mul]
    · simp
  refine ⟨D, v, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j x
    refine Prod.ext (funext fun l ↦ hδ i j (x.1 l)) (funext fun r ↦ ?_)
    change (δ i (δ j (x.2 r) + ∑ l, x.1 l * B l j r) + ∑ l, δ j (x.1 l) * B l i r) =
      δ j (δ i (x.2 r) + ∑ l, x.1 l * B l i r) + ∑ l, δ i (x.1 l) * B l j r
    have he (l : Fin n) : δ i (B l j r) = δ j (B l i r) := hc l i j r
    simp only [map_add, map_sum, Derivation.leibniz, smul_eq_mul, he, hδ i j,
      Finset.sum_add_distrib]
    simp only [mul_comm]
    abel
  · intro i a x
    refine Prod.ext (funext fun j ↦ ?_) (funext fun r ↦ ?_)
    · change δ i (a * x.1 j) = δ i a * x.1 j + a * δ i (x.1 j)
      simp only [Derivation.leibniz, smul_eq_mul, mul_comm, add_comm]
    · change δ i (a * x.2 r) + (∑ j, (a * x.1 j) * B j i r) =
        δ i a * x.2 r + a * (δ i (x.2 r) + ∑ j, x.1 j * B j i r)
      simp only [Derivation.leibniz, smul_eq_mul, mul_add, Finset.mul_sum, mul_assoc,
        mul_comm (x.2 r) (δ i a)]
      abel
  · refine Prod.ext (funext fun j ↦ ?_) ?_
    · rw [Prod.fst_sum, Finset.sum_apply]
      change (∑ l, ((Pi.single l 1 : Fin n → K) j - c)) = 0
      have hsum : ∑ l, (Pi.single l 1 : Fin n → K) j = 1 := by
        simpa only [mul_one, Pi.single_apply, eq_comm] using hsingle j (fun _ ↦ 1)
      have hn : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr j.pos.ne'
      rw [Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        ← Nat.cast_smul_eq_nsmul K, smul_eq_mul]
      simp only [c, mul_inv_cancel₀ hn, sub_self]
    · simp [v, Prod.snd_sum]
  · intro j i
    refine Prod.ext (funext fun l ↦ ?_) (funext fun r ↦ ?_)
    · change δ i ((Pi.single j 1 : Fin n → K) l - c) = 0
      have hz : δ i ((Pi.single j 1 : Fin n → K) l) = 0 := by
        by_cases h : l = j
        · subst l
          simp
        · rw [Pi.single_eq_of_ne h, map_zero]
      rw [map_sub, hz, hc₀, sub_self]
    · change δ i 0 + (∑ l, ((Pi.single j 1 : Fin n → K) l - c) * B l i r) = B j i r
      simp only [map_zero, zero_add, sub_mul, Finset.sum_sub_distrib]
      rw [hsingle, ← Finset.mul_sum, hB, mul_zero, sub_zero]
  · intro i w
    refine Prod.ext (funext fun j ↦ map_zero (δ i)) (funext fun r ↦ ?_)
    change δ i (w r) + (∑ j : Fin n, 0 * B j i r) = δ i (w r)
    simp

end DifferentialModule
