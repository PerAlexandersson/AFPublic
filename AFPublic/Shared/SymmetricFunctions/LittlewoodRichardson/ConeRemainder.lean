/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.SymmetricFunctions.LittlewoodRichardson.StretchDefs
public import AFPublic.Shared.Combinatorics.LatticePoints.Ehrhart
import AFPublic.Shared.Combinatorics.LatticePoints.Compression
import AFPublic.Shared.Combinatorics.LatticePoints.ConeRemainder
import AFPublic.Shared.SymmetricFunctions.LittlewoodRichardson.Stretch
import AFPublic.Shared.SymmetricFunctions.LittlewoodRichardson.Moves
import AFPublic.Shared.SymmetricFunctions.LittlewoodRichardson.MoveSpanningProof
import Mathlib.Tactic

/-! # Uniform subtraction in the Littlewood–Richardson cone -/

public section

namespace LittlewoodRichardson

open LatticeCount
open scoped Pointwise

/-- Integral LR patterns at a fixed positive stretch, with zero padding
to the specified number of rows. -/
@[expose] noncomputable def lrLevel (r : ℕ) (lam μ ν : YoungDiagram) (n : ℕ) :=
  intPoints ((n : ℚ) • (lrPolytopeAt r lam μ ν).toSet)

/-- A common level for all positive LR polytopes of dimension at most `D`.
The compressed normal entries have absolute value at most two. -/
@[expose] def lrSubtractionLevel (D : ℕ) : ℕ := ((4 * D + 1) ^ D).factorial

theorem lrSubtractionLevel_pos (D : ℕ) : 0 < lrSubtractionLevel D :=
  Nat.factorial_pos _

/-- At twice the common level we can already subtract one copy. See `lem:subtract`. -/
theorem lrLevel_subtraction_of_dim_le (D : ℕ) {lam μ ν : YoungDiagram} {r : ℕ}
    (hlam : lam.colLen 0 ≤ r) (hμ : μ.colLen 0 ≤ r) (hν : ν.colLen 0 ≤ r)
    (hval : 1 ≤ lrStretch lam μ ν 1) (hd : lrDim lam μ ν ≤ D)
    (n : ℕ) (hn : 2 * lrSubtractionLevel D ≤ n) (x) (hx : x ∈ lrLevel r lam μ ν n) :
    ∃ y ∈ lrLevel r lam μ ν (lrSubtractionLevel D),
      x - y ∈ lrLevel r lam μ ν (n - lrSubtractionLevel D) := by
  let e := lrSubtractionLevel D
  have he : 0 < e := lrSubtractionLevel_pos D
  change 2 * e ≤ n at hn
  let d := lrDim lam μ ν
  have hdiv (q : ℕ) (hq : 0 < q) (hb : q ≤ (2 * d * 2 + 1) ^ d) : q ∣ e := by
    change d ≤ D at hd
    apply Nat.dvd_factorial hq
    exact hb.trans ((Nat.pow_le_pow_left (show 2 * d * 2 + 1 ≤ 4 * D + 1 by lia) d).trans
      (Nat.pow_le_pow_right (by lia) hd))
  let P := lrPolytopeAt r lam μ ν
  let C := {c : Fin (r + 1) × Fin r → ℤ |
    SkewGT.IsLRStep c ∧ (fun j => (c j : ℚ)) ∈ vectorSpan ℚ P.toSet}
  obtain ⟨z, hz⟩ := nonempty_intPoints_lrPolytopeAt hlam hμ hν hval
  obtain ⟨T, S, hT, _, _, F, hcount⟩ := P.exists_compression_image (L := 2)
    (lrDim_eq_finrank hlam hμ hν hval).symm hz C
    (fun c hc => hc.1.1) (fun c hc => SkewGT.abs_sum_A_mul_le_two hc.1 hc.2)
    (fun c hc => hc.2) (SkewGT.lrMoveSpanning _ lam μ ν hlam hμ hν)
  let castVec := fun a : Fin (r + 1) × Fin r → ℤ => fun j => (a j : ℚ)
  let A := fun (m : ℕ) y => (m : ℚ) • castVec z + F y
  have him (m : ℕ) (hm : 1 ≤ m) : A m '' modSet (cutSet T) S m =
      castVec '' lrLevel r lam μ ν m := (hcount m hm).2.2
  obtain ⟨u, hu, hxu⟩ := (show castVec x ∈ A n '' modSet (cutSet T) S n by
    rw [him n (by lia)]; exact ⟨x, hx, rfl⟩)
  obtain ⟨v, hv, huv⟩ :=
    modSet_subtract_of_bounded_normals T hT S he hdiv hn u hu
  obtain ⟨y, hy, hyv⟩ := (show A e v ∈ castVec '' lrLevel r lam μ ν e by
    rw [← him e he]; exact ⟨v, hv, rfl⟩)
  refine ⟨y, hy, ?_⟩
  have hxy : castVec (x - y) = A (n - e) (u - v) := by
    rw [show castVec (x - y) = castVec x - castVec y by funext i; simp [castVec],
      ← hxu, hyv]
    simp only [A, Nat.cast_sub (show e ≤ n by lia), sub_smul, map_sub]
    abel
  have ht : castVec (x - y) ∈ castVec '' lrLevel r lam μ ν (n - e) := by
    grind
  obtain ⟨w, hw, heq⟩ := ht
  have hw' : w = x - y := by
    funext j
    exact Int.cast_injective (α := ℚ) (congrFun heq j)
  exact hw' ▸ hw

/-- In every rank, every sufficiently high LR pattern splits off a
pattern at the same positive level `e`. -/
theorem exists_uniform_lrLevel_subtraction {k : ℕ} (hk : 1 ≤ k) (d : ℕ) :
    ∃ e B : ℕ, 0 < e ∧ e ≤ B ∧
      ∀ (lam μ ν : YoungDiagram) (r : ℕ), lam.colLen 0 ≤ r → μ.colLen 0 ≤ r → ν.colLen 0 ≤ r →
        lrStretch lam μ ν 1 = k → lrDim lam μ ν = d →
        ∀ n : ℕ, B < n → ∀ x ∈ lrLevel r lam μ ν n,
          ∃ y ∈ lrLevel r lam μ ν e, x - y ∈ lrLevel r lam μ ν (n - e) := by
  refine ⟨lrSubtractionLevel d, 2 * lrSubtractionLevel d, lrSubtractionLevel_pos d,
    by lia, fun _ _ _ _ hl hm hn hv hd n hn' ↦ ?_⟩
  exact lrLevel_subtraction_of_dim_le d hl hm hn (hk.trans_eq hv.symm) hd.le n hn'.le

end LittlewoodRichardson
