/- Adapted for Lean 4.36 and the AFPublic module hierarchy. -/
/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.Order.Ring.Nat
public import Mathlib.Order.Fin.Basic
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Tactic.Push
public import AFPublic.Shared.LatticePaths.Basic
import Mathlib.Tactic
import Mathlib.Data.List.GetD

/-!
# Non-crossing paths and column-strict rows

Row `i` of a skew tableau of shape `λ/μ` corresponds to a lattice path from `(μ_i + s_i, a_i)` to
`(λ_i + s_i, b_i)`, `s_i = m - 1 - i`, whose east step for the cell in column `c` starts at
`x = c + s_i` and has the height of the entry.

* `LatticePath.LPath.disjoint_iff`: the paths of two consecutive rows share no lattice point iff
  the columns are strict;
* `LatticePath.LPath.pairwise_disjoint`: disjointness of consecutive paths implies disjointness
  of all pairs.

The proofs were found by Aristotle (Harmonic) and ported to Lean 4.35.
-/

@[expose] public section

namespace LatticePath

namespace LPath

lemma lo_succ_eq_hi {P : LPath} {x : ℕ} (h0 : P.x0 ≤ x) (h1 : x < P.x1) :
    P.lo (x + 1) = P.hi x := by
  unfold lo hi
  rw [ite_eq_right (by lia), ite_eq_right (by lia)]
  congr 1
  lia

lemma lo_le_hi {P : LPath} (hP : P.Valid) {x : ℕ} (h0 : P.x0 ≤ x) (h1 : x ≤ P.x1) :
    P.lo x ≤ P.hi x := by
  obtain ⟨_, hy, hlen, hsort, hb⟩ := hP
  unfold lo hi
  split_ifs with ha hc
  · exact hy
  · rw [List.getD_eq_getElem _ _ (by lia)]
    exact (hb _ (List.getElem_mem _)).1
  · rw [List.getD_eq_getElem _ _ (by lia)]
    exact (hb _ (List.getElem_mem _)).2
  · rw [List.getD_eq_getElem _ _ (by lia), List.getD_eq_getElem _ _ (by lia)]
    exact List.pairwise_iff_getElem.mp hsort _ _ (by lia) (by lia) (by lia)

lemma y0_le_lo {P : LPath} (hP : P.Valid) {x : ℕ} (h0 : P.x0 ≤ x) (h1 : x ≤ P.x1) :
    P.y0 ≤ P.lo x := by
  obtain ⟨_, hy, hlen, hsort, hb⟩ := hP
  unfold lo
  split_ifs with ha
  · exact le_rfl
  · rw [List.getD_eq_getElem _ _ (by lia)]
    exact (hb _ (List.getElem_mem _)).1

/-- Strict ordering: in every common column, all heights of `Q` exceed all heights of `P`. -/
def SO (P Q : LPath) : Prop :=
  ∀ x, P.x0 ≤ x → Q.x0 ≤ x → x ≤ P.x1 → x ≤ Q.x1 → P.hi x < Q.lo x

lemma disj_symm {P Q : LPath} (h : Disj P Q) : Disj Q P := fun x y hxy => h x y ⟨hxy.2, hxy.1⟩

lemma disj_of_so {P Q : LPath} (h : SO P Q) : Disj P Q := by
  rintro x y ⟨⟨a1, a2, a3, a4⟩, ⟨b1, b2, b3, b4⟩⟩
  have := h x a1 b1 a2 b2
  lia

lemma so_trans {P R Q : LPath} (hR : R.Valid) (h1 : SO P R) (h2 : SO R Q)
    (hx0 : R.x0 ≤ P.x0) (hx1 : Q.x1 ≤ R.x1) : SO P Q := by
  intro x a1 a2 a3 a4
  have e1 := h1 x a1 (by lia) a3 (by lia)
  have e2 := h2 x (by lia) a2 (by lia) a4
  have e3 := lo_le_hi hR (x := x) (by lia) (by lia)
  lia

lemma disj_step {P Q : LPath} (hQ : Q.Valid) (hd : Disj P Q) {x : ℕ} (a1 : P.x0 ≤ x)
    (a2 : x ≤ P.x1) (b1 : Q.x0 ≤ x) (b2 : x ≤ Q.x1) (hlo : P.lo x ≤ Q.lo x) :
    P.hi x < Q.lo x := by
  by_contra hc
  push Not at hc
  exact hd x (Q.lo x) ⟨⟨a1, a2, hlo, hc⟩, ⟨b1, b2, le_rfl, lo_le_hi hQ b1 b2⟩⟩

lemma so_of_disj {P Q : LPath} (hQ : Q.Valid) (hx : Q.x0 ≤ P.x0)
    (hy : P.y0 ≤ Q.y0) (hd : Disj P Q) : SO P Q := by
  intro x h1 h2 h3 h4
  obtain ⟨k, rfl⟩ : ∃ k, x = P.x0 + k := ⟨x - P.x0, by lia⟩
  induction k with
  | zero =>
    apply disj_step hQ hd h1 h3 h2 h4
    have : P.lo (P.x0 + 0) = P.y0 := by simp [lo]
    have := y0_le_lo hQ (x := P.x0 + 0) h2 h4
    lia
  | succ k ih =>
    have ih' := ih (by lia) (by lia) (by lia) (by lia)
    apply disj_step hQ hd h1 h3 h2 h4
    rw [← add_assoc, lo_succ_eq_hi (by lia) (by lia), lo_succ_eq_hi (by lia) (by lia)]
    have := lo_le_hi hQ (x := P.x0 + k) (by lia) (by lia)
    lia

theorem disjoint_iff (P Q : LPath) (hQ : Q.Valid) (s μ lam μ' lam' : ℕ)
    (hPx0 : P.x0 = μ + s + 1) (hPx1 : P.x1 = lam + s + 1) (hQx0 : Q.x0 = μ' + s)
    (hQx1 : Q.x1 = lam' + s) (hμ : μ' ≤ μ) (hlam : lam' ≤ lam)
    (hy0 : P.y0 ≤ Q.y0) :
    Disj P Q ↔ ∀ c, μ ≤ c → c < lam → μ' ≤ c → c < lam' →
      P.L.getD (c - μ) 0 < Q.L.getD (c - μ') 0 := by
  constructor
  · intro hd c h1 h2 h3 h4
    have so := so_of_disj hQ (by lia) hy0 hd
    have := so (c + s + 1) (by lia) (by lia) (by lia) (by lia)
    unfold hi lo at this
    rw [ite_eq_right (by lia), ite_eq_right (by lia)] at this
    convert this using 2 <;> lia
  · intro h
    apply disj_of_so
    intro x a1 a2 a3 a4
    have := h (x - s - 1) (by lia) (by lia) (by lia) (by lia)
    unfold hi lo
    rw [ite_eq_right (by lia), ite_eq_right (by lia)]
    convert this using 2 <;> lia

theorem pairwise_disjoint {m : ℕ} (P : Fin m → LPath) (hP : ∀ i, (P i).Valid)
    (μ lam a : Fin m → ℕ) (hμ : Antitone μ) (hlam : Antitone lam) (ha : Monotone a)
    (hx0 : ∀ i, (P i).x0 = μ i + (m - 1 - i)) (hx1 : ∀ i, (P i).x1 = lam i + (m - 1 - i))
    (hy0 : ∀ i, (P i).y0 = a i)
    (hcons : ∀ i j : Fin m, (j : ℕ) = i + 1 → Disj (P i) (P j)) :
    ∀ i j : Fin m, i ≠ j → Disj (P i) (P j) := by
  have base : ∀ i j : Fin m, (j : ℕ) = i + 1 → SO (P i) (P j) := by
    intro i j h
    have hij : i ≤ j := by rw [Fin.le_iff_val_le_val]; lia
    refine so_of_disj (hP j) ?_ ?_ (hcons i j h)
    · rw [hx0, hx0]; have := hμ hij; lia
    · rw [hy0, hy0]; exact ha hij
  have key : ∀ d (i j : Fin m), (j : ℕ) = i + d + 1 → SO (P i) (P j) := by
    intro d
    induction d with
    | zero => intro i j h; exact base i j (by lia)
    | succ d ih =>
      intro i j h
      let k : Fin m := ⟨i + d + 1, by lia⟩
      have hik : i ≤ k := by rw [Fin.le_iff_val_le_val]; simp [k]; lia
      have hkj : k ≤ j := by rw [Fin.le_iff_val_le_val]; simp [k]; lia
      refine so_trans (hP k) (ih i k rfl) (base k j (by simp [k]; lia)) ?_ ?_
      · rw [hx0, hx0]; have := hμ hik; simp only [k] at this ⊢; lia
      · rw [hx1, hx1]; have := hlam hkj; simp only [k] at this ⊢; lia
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact disj_of_so (key (j - i - 1) i j (by rw [Fin.lt_def] at h; lia))
  · exact disj_symm (disj_of_so (key (i - j - 1) j i (by rw [Fin.lt_def] at h; lia)))

end LPath

end LatticePath
