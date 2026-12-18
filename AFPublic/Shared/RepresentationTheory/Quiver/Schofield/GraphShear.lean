/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.UpperTranslation
public import Mathlib.Algebra.Field.Defs
import Mathlib.Data.Matrix.Basis
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.Differential
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.GraphDifference

/-!
# Rank-one upper shears and graph coordinates

A rank-one upper shear preserves the first graph and acts by a fractional
linear transformation on a chosen entry of the difference from a second graph.
-/

public section

namespace Quiver.RepSpace

open Matrix

/-- Moving a second graph by a rank-one shear sends its selected difference
coordinate `z` to `z / (1 + t * z)`. -/
theorem exists_chart_shiftUpper_graph_entry {Q k N : Type} [Quiver.{0} Q]
    [Field k] [Field N] [Algebra k N] {a b : Q → ℕ} (x y : ChartPt a b N)
    (he : chartMap (chartPtEquiv.symm x) = chartMap (chartPtEquiv.symm y))
    (e : VIdx a b) (t : k) :
    let z := chartPtEquiv.symm y (.inl e) - chartPtEquiv.symm x (.inl e)
    1 + algebraMap k N t * z ≠ 0 →
      ∃ (U : ∀ i, Matrix (Fin (a i)) (Fin (b i)) k) (y' : ChartPt a b N),
        chartMap (chartPtEquiv.symm (x.shiftUpper (fun i ↦ (U i).map (algebraMap k N)))) =
          chartMap (chartPtEquiv.symm y') ∧
        chartPtEquiv.symm y' (.inl e) =
          chartPtEquiv.symm x (.inl e) + z / (1 + algebraMap k N t * z) := by
  classical
  obtain ⟨v, r, s⟩ := e
  let M (i : Q) := y.C i - x.C i
  let d : N := algebraMap k N t * M v r s
  change 1 + d ≠ 0 → _
  intro hd
  let c := (1 + d)⁻¹
  have hc : c + c * d = 1 := by
    calc
      c + c * d = c * (1 + d) := by rw [mul_add, mul_one]
      _ = 1 := inv_mul_cancel₀ hd
  let U (i : Q) : Matrix (Fin (a i)) (Fin (b i)) k :=
    if h : i = v then h.symm ▸ single s r t else 0
  let V (i : Q) := (U i).map (algebraMap k N)
  have hV : V v = single s r (algebraMap k N t) := by
    simp [V, U]
  have hquad (i : Q) : V i * M i * V i = d • V i := by
    by_cases hi : i = v
    · subst i
      rw [hV, single_mul_mul_single, smul_single]
      rfl
    · have hzero : V i = 0 := by simp [V, U, hi]
      rw [hzero, Matrix.zero_mul, Matrix.zero_mul, smul_zero]
  let L (i : Q) := V i * M i
  let E (i : Q) := 1 + L i
  let F (i : Q) := 1 - c • L i
  have hL (i : Q) : L i * L i = d • L i := by
    change (V i * M i) * (V i * M i) = _
    rw [← Matrix.mul_assoc (V i * M i), hquad, Matrix.smul_mul]
  have hsc (i : Q) : c • L i + (c * d) • L i = L i := by
    rw [← add_smul, hc, one_smul]
  have hEF (i : Q) : E i * F i = 1 := by
    change (1 + L i) * (1 - c • L i) = 1
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, Matrix.add_mul, Matrix.one_mul, hL,
      smul_add, smul_smul, hsc, add_sub_cancel_right]
  have hFE (i : Q) : F i * E i = 1 := by
    change (1 - c • L i) * (1 + L i) = 1
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_add, Matrix.mul_one, hL,
      smul_add, smul_smul, hsc, add_sub_cancel_right]
  let M' (i : Q) := M i * F i
  have hM' (i : Q) : M' i * E i = M i := by
    change (M i * F i) * E i = M i
    rw [Matrix.mul_assoc, hFE, Matrix.mul_one]
  have hentryMul : ((M v * V v) * M v) r s = d * M v r s := by
    rw [hV, Matrix.mul_apply, Finset.sum_eq_single r]
    · rw [mul_single_apply_same]
      change M v r s * algebraMap k N t * M v r s = (algebraMap k N t * M v r s) * M v r s
      rw [mul_comm (M v r s) (algebraMap k N t)]
    · intro j _ hj
      rw [mul_single_apply_of_ne _ _ _ _ _ hj, zero_mul]
    · simp
  have hentry : M' v r s = M v r s / (1 + d) := by
    change ((M v * (1 - c • (V v * M v))) : Matrix (Fin (b v)) (Fin (a v)) N) r s = _
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, ← Matrix.mul_assoc, hentryMul, div_eq_mul_inv]
    calc
      _ = (1 - c * d) * M v r s := by ring
      _ = c * M v r s := by rw [← hc, add_sub_cancel_right]
      _ = _ := mul_comm _ _
  have hb : chartBlock x = chartBlock y := flattenBlocks_injective he
  let p := x.shiftUpper V
  have hgraph (i j : Q) (h : i ⟶ j) :
      M' j * (p.A i j h + p.X i j h * M' i) = p.B i j h * M' i := by
    let A := x.A i j h
    let B := x.B i j h
    let X := x.X i j h
    let X' := X + (V j * B - A * V i)
    obtain ⟨_, hA, _, hG⟩ := (chartBlock_eq_iff_graphDifference x y i j h).mp
      (congrFun (congrFun (congrFun hb i) j) h)
    have hG' : M j * (A + X * M i) = B * M i := by
      simpa only [hA] using hG
    have hAB : (A + X' * M' i) * E i = E j * (A + X * M i) := by
      calc
        _ = A * E i + X' * M i := by rw [Matrix.add_mul, Matrix.mul_assoc, hM']
        _ = A + X * M i + V j * (B * M i) := by
          simp only [E, L, X', Matrix.mul_add, Matrix.add_mul, Matrix.sub_mul,
            Matrix.mul_one, Matrix.mul_assoc]
          abel
        _ = _ := by
          rw [← hG']
          simp only [E, L, Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc]
    have hmul : (M' j * (A + X' * M' i)) * E i = (B * M' i) * E i := by
      calc
        _ = M' j * (E j * (A + X * M i)) := by rw [Matrix.mul_assoc, hAB]
        _ = B * M i := by rw [← Matrix.mul_assoc, hM', hG']
        _ = _ := by rw [Matrix.mul_assoc, hM']
    change M' j * (A + X' * M' i) = B * M' i
    simpa only [Matrix.mul_assoc, hEF, Matrix.mul_one] using
      congrArg (fun T ↦ T * F i) hmul
  let y' : ChartPt a b N :=
    ⟨fun i ↦ x.C i + M' i, fun i j h ↦ p.A i j h + p.X i j h * M' i,
      fun i j h ↦ p.B i j h - M' j * p.X i j h, p.X⟩
  have hdiff (i : Q) : y'.C i - p.C i = M' i := by
    change x.C i + M' i - x.C i = M' i
    rw [add_sub_cancel_left]
  have hblock : chartBlock p = chartBlock y' := by
    funext i j h
    apply (chartBlock_eq_iff_graphDifference p y' i j h).mpr
    dsimp only
    exact ⟨rfl, by rw [hdiff], by rw [hdiff], by simpa only [hdiff] using hgraph i j h⟩
  refine ⟨U, y', ?_, ?_⟩
  · simpa only [chartMap, Equiv.apply_symm_apply] using
      congrArg (flattenBlocks (α := a) (β := b) (R := N)) hblock
  · change x.C v r s + M' v r s = x.C v r s + M v r s / (1 + d)
    rw [hentry]

end Quiver.RepSpace
