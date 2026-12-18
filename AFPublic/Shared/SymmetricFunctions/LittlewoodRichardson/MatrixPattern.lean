/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.SymmetricFunctions.LittlewoodRichardson.MatrixBallot
public import AFPublic.Shared.SymmetricFunctions.LittlewoodRichardson.ConeRemainder
import AFPublic.Shared.Combinatorics.LatticePoints.EhrhartDegree
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

/-! # From matrix leading terms to integral LR patterns -/

public section

noncomputable section

namespace LittlewoodRichardson.MatrixPair

open Finset SkewGT

variable {r n : ℕ} {lam μ ν : YoungDiagram}
  {a : Var r →₀ ℕ} {x : Fin (r + 1) × Fin r → ℤ}

/-- The column sums and joint row sums are the torus weights. -/
structure Weight (a : Var r →₀ ℕ) (lam μ ν : YoungDiagram) (n : ℕ) : Prop where
  first : ∀ i, ∑ j, a (entry (left i) j) = n * lam.rowLen i
  second : ∀ i, ∑ j, a (entry (right i) j) = n * μ.rowLen i
  rows : ∀ i, ∑ j, a (entry j i) = n * ν.rowLen i

theorem mem_level_iff (hn : 0 < n) :
    x ∈ lrLevel r lam μ ν n ↔ x ∈ lrPolytope (shapeVec r (ν.stretch n))
      (shapeVec r (lam.stretch n)) (shapeVec r (μ.stretch n)) := by
  rw [lrLevel, LatticeCount.mem_intPoints, lrPolytopeAt, toSet_lrRationalPolytope,
    natCast_smul_lrPolytope _ _ _ hn.ne', ← mem_lrPolytope_intCast (K := ℚ)]
  have hf (D : YoungDiagram) : n • (fun j => (shapeVec r D j : ℚ)) =
      fun j => (shapeVec r (D.stretch n) j : ℚ) := by funext; simp
  rw [hf, hf, hf]

/-- Prefix sums of the multiplicities, starting with the diagonal. -/
@[expose] def pattern (a : Var r →₀ ℕ) (z : Fin (r + 1) × Fin r) : ℤ :=
  (a (entry (left z.2) z.2) : ℤ) +
    ∑ i : Fin r with i.val < z.1.val, (a (entry (right i) z.2) : ℤ)

theorem pattern_castSucc (i j : Fin r) :
    pattern a (i.castSucc, j) = (a (entry (left j) j) : ℤ) +
      ∑ z : Fin r with z < i, (a (entry (right z) j) : ℤ) := rfl

theorem pattern_succ (i j : Fin r) :
    pattern a (i.succ, j) = pattern a (i.castSucc, j) + a (entry (right i) j) := by
  have he : univ.filter (fun z : Fin r => z.val < i.succ.val) =
      insert i (univ.filter fun z : Fin r => z.val < i.castSucc.val) := by
    grind
  unfold pattern
  dsimp only
  rw [he, sum_insert (by simp)]
  abel

theorem pattern_count (i j : Fin r) :
    rowCount (pattern a) i j = a (entry (right i) j) := by
  rw [rowCount, pattern_succ, add_sub_cancel_left]

theorem Ballot.mem_level (h : Ballot a) (hw : Weight a lam μ ν n) (hn : 0 < n) :
    pattern a ∈ lrLevel r lam μ ν n := by
  rw [mem_level_iff hn]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro j
    have H := hw.first j
    rw [h.col_sum] at H
    simp [pattern, shapeVec, H]
  · intro j
    have H := hw.rows j
    rw [sum_col, h.row_sum] at H
    have ht : (univ.filter fun i : Fin r => i.val < (Fin.last r).val) = univ :=
      filter_true_of_mem fun i _ => i.isLt
    unfold pattern
    dsimp only
    rw [ht, shapeVec, YoungDiagram.rowLen_stretch]
    exact_mod_cast H
  · intro i j
    rw [pattern_succ]
    simp
  · intro i j j' hj
    rw [pattern_succ, pattern_castSucc, pattern_castSucc]
    exact_mod_cast h.interlace (show j < j' by lia) i
  · funext i
    change ∑ j, rowCount (pattern a) i j = _
    simp only [pattern_count, shapeVec, YoungDiagram.rowLen_stretch]
    exact_mod_cast hw.second i
  intro i i' hi t
  have he : Iic t = insert t (univ.filter (fun z => z < t)) := by
    grind
  have he' : Iio t = univ.filter (fun z => z < t) := by ext; simp
  rw [he, he', sum_insert (by simp)]
  simp only [pattern_count]
  exact_mod_cast h.second i i' (by lia) t

/-- Encode the initial shape on the first diagonal and the differences
between consecutive levels in the second matrix. -/
@[expose] def code (x : Fin (r + 1) × Fin r → ℤ) : Var r →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun z =>
    let j := (ofLex z).2
    Sum.elim (fun i => if i = j then (x (0, j)).toNat else 0)
      (fun i => (rowCount x i j).toNat) (ofLex (ofLex z).1)

theorem code_left (i j : Fin r) :
    code x (entry (left i) j) = if i = j then (x (0, j)).toNat else 0 := rfl

theorem code_right (i j : Fin r) :
    code x (entry (right i) j) = (rowCount x i j).toNat := rfl

theorem Ballot.code_pattern (h : Ballot a) : code (pattern a) = a := by
  ext z
  obtain ⟨⟨c, j⟩, rfl⟩ := toLex.surjective z
  obtain ⟨i | i, rfl⟩ := toLex.surjective c
  · rw [code_left]
    by_cases he : i = j
    · simp [he, pattern, entry, left]
    exact (ite_eq_right he).trans (h.diagonal he).symm
  rw [code_right, pattern_count, Int.toNat_natCast]

private theorem nonneg (hn : 0 < n) (hx : x ∈ lrLevel r lam μ ν n) (j : Fin r) :
    0 ≤ x (0, j) ∧ ∀ i, 0 ≤ rowCount x i j := by
  have H := ((mem_level_iff hn).mp hx).1
  refine ⟨?_, fun i => sub_nonneg.mpr (H.le_succ i j)⟩
  rw [H.zero_level]
  exact Int.natCast_nonneg _

theorem code_injOn (hn : 0 < n) : Set.InjOn code (lrLevel r lam μ ν n) := by
  intro x hx y hy he
  funext ⟨i, j⟩
  induction i using Fin.induction with
  | zero =>
    have H := DFunLike.congr_fun he (entry (left j) j)
    simp only [code_left, ite_true] at H
    have := (nonneg hn hx j).1
    have := (nonneg hn hy j).1
    lia
  | succ i ih =>
    have H := DFunLike.congr_fun he (entry (right i) j)
    rw [code_right, code_right] at H
    have h1 := (nonneg hn hx j).2 i
    have h2 := (nonneg hn hy j).2 i
    unfold rowCount at *
    lia

theorem code_add {m : ℕ} {y : Fin (r + 1) × Fin r → ℤ} (hn : 0 < n) (hm : 0 < m)
    (hx : x ∈ lrLevel r lam μ ν n) (hy : y ∈ lrLevel r lam μ ν m) :
    code (x + y) = code x + code y := by
  ext z
  obtain ⟨⟨c, j⟩, rfl⟩ := toLex.surjective z
  rw [Finsupp.add_apply]
  obtain ⟨i | i, rfl⟩ := toLex.surjective c
  · rw [code_left, code_left, code_left, Pi.add_apply,
      Int.toNat_add (nonneg hn hx j).1 (nonneg hm hy j).1]
    split <;> simp
  rw [code_right, code_right, code_right, show rowCount (x + y) i j =
      rowCount x i j + rowCount y i j from add_sub_add_comm _ _ _ _,
    Int.toNat_add ((nonneg hn hx j).2 i) ((nonneg hm hy j).2 i)]

open MvPolynomial

/-- An injective restriction of the correct dimension realizes every
pattern. Projection onto the encoded coefficients detects every nonzero
section by its leading term, so it is an isomorphism. -/
theorem exists_leading_of_triangular {K V : Type} [Field K] [CharZero K] [Infinite K]
    [AddCommGroup V] [Module K V] [Module.Finite K V]
    (φ : V →ₗ[K] MvPolynomial (Var r) K) (hn : 0 < n)
    (hc : (lrLevel r lam μ ν n).ncard = Module.finrank K V)
    (hφ : ∀ f, f ≠ 0 → φ f ≠ 0 ∧ Triangular (φ f) ∧
      Weight (MonomialOrder.lex.degree (φ f)) lam μ ν n)
    (hx : x ∈ lrLevel r lam μ ν n) :
    ∃ f, φ f ≠ 0 ∧ MonomialOrder.lex.degree (φ f) = code x := by
  classical
  let I := lrLevel r lam μ ν n
  let _ : Fintype I := ((lrPolytopeAt r lam μ ν).finite_intPoints (n := n) hn).fintype
  let π : V →ₗ[K] I → K := LinearMap.pi fun i => (lcoeff K (code i.val)).comp φ
  have detect (f : V) (hf : f ≠ 0) :
      ∃ i : I, π f i ≠ 0 ∧ MonomialOrder.lex.degree (φ f) = code i.val := by
    obtain ⟨hne, ht, hw⟩ := hφ f hf
    have H := ht.ballot hne
    refine ⟨⟨_, H.mem_level hw hn⟩, ?_, H.code_pattern.symm⟩
    change (φ f).coeff (code (pattern (MonomialOrder.lex.degree (φ f)))) ≠ 0
    rw [H.code_pattern]
    exact mem_support_iff.mp (MonomialOrder.lex.degree_mem_support hne)
  have hi : Function.Injective π := by
    refine (injective_iff_map_eq_zero π).mpr fun f he ↦ ?_
    by_contra hf
    obtain ⟨i, h, -⟩ := detect f hf
    exact h (by rw [he]; rfl)
  have hdim : Module.finrank K V = Module.finrank K (I → K) := by
    rw [Module.finrank_pi, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hc]
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hi
  let j : I := ⟨x, hx⟩
  obtain ⟨f, he⟩ := hs (Pi.single j 1)
  have hf : f ≠ 0 := fun h ↦ by simpa [h] using congrFun he j
  obtain ⟨i, h, hd⟩ := detect f hf
  have hij : i = j := by
    simp_all
  exact ⟨f, (hφ f hf).1, hd.trans (by rw [hij])⟩

end LittlewoodRichardson.MatrixPair
