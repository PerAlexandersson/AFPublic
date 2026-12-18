/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.Combinatorics.TriangularGrid.Defs
import Mathlib.Tactic

/-! # The triangular grid: basic identities -/

public section

namespace TriGrid

/-- Offsets in `ZMod 6` normalize to `k + c` with `c ∈ {1, …, 5}`. -/
theorem sub_one_eq (k : ZMod 6) : k - 1 = k + 5 := by
  fin_cases k <;> decide

theorem u_add (k : ZMod 6) : u k + u (k + 2) = u (k + 1) := by
  fin_cases k <;> decide

theorem u_neg (k : ZMod 6) : u (k + 3) = -u k := by
  fin_cases k <;> decide

theorem u_add_u_add_four (k : ZMod 6) : u k + u (k + 4) = u (k + 5) := by
  fin_cases k <;> decide

theorem u_bounds (j : ZMod 6) : -1 ≤ (u j).1 ∧ (u j).1 ≤ 1 ∧ -1 ≤ (u j).2 ∧ (u j).2 ≤ 1 := by
  fin_cases j <;> decide

theorem add_u_add_u_three (p : Vtx) (k : ZMod 6) : p + u k + u (k + 3) = p := by
  rw [u_neg]; abel

theorem add_u_add_u_four (p : Vtx) (k : ZMod 6) : p + u k + u (k + 4) = p + u (k + 5) := by
  rw [add_assoc, u_add_u_add_four]

theorem add_u_add_u_two (p : Vtx) (k : ZMod 6) : p + u k + u (k + 2) = p + u (k + 1) := by
  rw [add_assoc, u_add]

theorem slack_swap {R : Type*} [AddCommGroup R] (h : Vtx → R) (p : Vtx) (k : ZMod 6) :
    slack h (p + u k) (k + 3) = slack h p k := by
  simp only [slack]
  rw [show k + 3 + 1 = k + 4 by ring, show k + 3 - 1 = k + 2 by ring,
    add_u_add_u_three, add_u_add_u_four, add_u_add_u_two, sub_one_eq]
  abel

theorem slack_add_slack_hexagon {R : Type*} [AddCommGroup R] (h : Vtx → R) (p : Vtx)
    (k : ZMod 6) :
    slack h p k + slack h p (k + 1) = slack h p (k + 3) + slack h p (k + 4) := by
  unfold slack
  rw [show k + 1 + 1 = k + 2 by ring, show k + 1 - 1 = k by ring,
    show k + 3 + 1 = k + 4 by ring, show k + 3 - 1 = k + 2 by ring,
    show k + 4 + 1 = k + 5 by ring, show k + 4 - 1 = k + 3 by ring, sub_one_eq k]
  abel

theorem RhombIn.swap {n : ℕ} {p : Vtx} {k : ZMod 6} (h : RhombIn n p k) :
    RhombIn n (p + u k) (k + 3) := by
  obtain ⟨a, b, c, d⟩ := h
  rw [sub_one_eq] at d
  unfold RhombIn
  rw [show k + 3 + 1 = k + 4 by ring, show k + 3 - 1 = k + 2 by ring,
    add_u_add_u_three, add_u_add_u_four, add_u_add_u_two]
  exact ⟨b, a, d, c⟩

theorem Flat.swap {n : ℕ} {f : Vtx → ℚ} {p : Vtx} {k : ZMod 6} (h : Flat n f p k) :
    Flat n f (p + u k) (k + 3) :=
  ⟨h.1.swap, by rw [slack_swap]; exact h.2⟩

theorem Dart.cw_ccw (D : Dart) : D.cw.ccw = ⟨D.p + u (D.k + 1), D.k⟩ := by
  simp [Dart.cw, Dart.ccw]

theorem slack_sub {R : Type*} [AddCommGroup R] (g h : Vtx → R) (p : Vtx) (k : ZMod 6) :
    slack (fun v => g v - h v) p k = slack g p k - slack h p k := by
  simp only [slack]; abel

theorem slack_intCast (d : Vtx → ℤ) (p : Vtx) (k : ZMod 6) :
    slack (fun v => (d v : ℚ)) p k = ((slack d p k : ℤ) : ℚ) := by
  simp [slack]

/-- B–I `cor:BZ2`: two adjacent flat rhombi at `p` force the two opposite ones to be flat. -/
theorem Flat.hexagon {n : ℕ} {f : Vtx → ℚ} (hf : IsHive n f) {p : Vtx} {k : ZMod 6}
    (h₁ : Flat n f p k) (h₂ : Flat n f p (k + 1))
    (hin₁ : RhombIn n p (k + 3)) (hin₂ : RhombIn n p (k + 4)) :
    Flat n f p (k + 3) ∧ Flat n f p (k + 4) := by
  have e := slack_add_slack_hexagon f p k
  rw [h₁.2, h₂.2, zero_add] at e
  have a := hf p _ hin₁
  have b := hf p _ hin₂
  exact ⟨⟨hin₁, by linarith⟩, ⟨hin₂, by linarith⟩⟩

private lemma finite_supp_edge (n : ℕ) (d : Vtx → ℤ) (hd : ∀ v, v ∉ Inner n → d v = 0) :
    (Function.support fun p : Vtx => ∑ k : Fin 3, |d (p + u (k : ℕ)) - d p|).Finite := by
  refine (Set.finite_Icc ((-1 : ℤ), (-1 : ℤ)) ((n : ℤ), (n : ℤ))).subset ?_
  intro p hp
  simp only [Function.mem_support] at hp
  by_contra hnot
  refine hp (Finset.sum_eq_zero fun k _ ↦ ?_)
  have h0 : d p = 0 := by
    apply hd; intro hi; apply hnot
    simp only [Inner, Set.mem_ofPred_eq] at hi
    simp only [Set.mem_Icc, Prod.le_def]; lia
  have h1 : d (p + u (k : ℕ)) = 0 := by
    apply hd; intro hi; apply hnot
    simp only [Inner, Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add] at hi
    have hb := u_bounds ((k : ℕ) : ZMod 6)
    simp only [Set.mem_Icc, Prod.le_def]; lia
  rw [h0, h1]; simp

theorem edgeNorm_nonneg (d : Vtx → ℤ) : 0 ≤ edgeNorm d :=
  finsum_nonneg fun _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem edgeNorm_eq_zero_iff {n : ℕ} (d : Vtx → ℤ) (hd : ∀ v, v ∉ Inner n → d v = 0) :
    edgeNorm d = 0 ↔ d = 0 := by
  constructor
  · intro h
    by_contra hne
    have hex : ∃ (p : Vtx) (k : Fin 3), d (p + u (k : ℕ)) ≠ d p := by
      by_contra hall
      push Not at hall
      apply hne
      have hx : ∀ a b : ℤ, d (a + 1, b) = d (a, b) := fun a b => by
        simpa [u] using hall (a, b) 2
      have hy : ∀ a b : ℤ, d (a, b + 1) = d (a, b) := fun a b => by
        simpa [u] using hall (a, b) 0
      have hx' : ∀ a b : ℤ, d (a, b) = d (0, b) := fun a b => by
        induction a using Int.induction_on with
        | zero => rfl
        | succ i ih => rw [hx, ih]
        | pred i ih => rw [← ih, ← hx]; simp
      have hy' : ∀ b : ℤ, d (0, b) = d (0, 0) := fun b => by
        induction b using Int.induction_on with
        | zero => rfl
        | succ i ih => rw [hy, ih]
        | pred i ih => rw [← ih, ← hy]; simp
      have h00 : d (0, 0) = 0 := hd _ (by simp [Inner])
      funext v
      rw [hx', hy', h00]; rfl
    obtain ⟨p, k, hk⟩ := hex
    have hpos : 0 < edgeNorm d := by
      unfold edgeNorm
      refine finsum_pos (fun _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) ?_
        (finite_supp_edge n d hd)
      refine ⟨p, ?_⟩
      refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun k : Fin 3 =>
        |d (p + u (k : ℕ)) - d p|) (fun _ _ => abs_nonneg _) (Finset.mem_univ k))
      exact abs_pos.2 (sub_ne_zero.2 hk)
    lia
  · rintro rfl
    simp [edgeNorm]

end TriGrid
