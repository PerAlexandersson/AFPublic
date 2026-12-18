/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.Combinatorics.LatticePoints.Ehrhart
public import AFPublic.Shared.SymmetricFunctions.LittlewoodRichardson.StretchDefs
import AFPublic.Shared.Combinatorics.LatticePoints.EhrhartDimension
import Mathlib.Tactic
import AFPublic.Shared.Combinatorics.LatticePoints.RoundingCount

/-!
# Stretched Littlewood–Richardson coefficients and polytope dimension

The Ehrhart function of the Littlewood–Richardson polytope in `r` rows is the stretched
coefficient `lrStretch`, so the dimension `lrDim` does not depend on the number of rows.

## Main declarations

* `LittlewoodRichardson.lrStretch_one`: stretching by `1` changes nothing.
* `LittlewoodRichardson.ehrhart_lrPolytopeAt`: the Ehrhart function is `lrStretch`.
* `LittlewoodRichardson.nonempty_intPoints_lrPolytopeAt`: nonvanishing gives an integral point.
* `LittlewoodRichardson.lrDim_eq_finrank`: `lrDim` is the dimension in any number of rows.
-/

public section

namespace LittlewoodRichardson

variable {lam μ ν : YoungDiagram} {r : ℕ}

private theorem stretch_one (D : YoungDiagram) : D.stretch 1 = D :=
  YoungDiagram.rowLen_injective (funext fun i => by simp)

theorem lrStretch_one : lrStretch lam μ ν 1 = Nat.card (TauCeti.LRTableau lam ν μ) := by
  rw [lrStretch, stretch_one, stretch_one, stretch_one]

theorem ehrhart_lrPolytopeAt (hlam : lam.colLen 0 ≤ r) (hμ : μ.colLen 0 ≤ r)
    (hν : ν.colLen 0 ≤ r) {N : ℕ} (hN : 1 ≤ N) :
    (lrPolytopeAt r lam μ ν).ehrhart N = lrStretch lam μ ν N := by
  rw [lrStretch, ← SkewGT.card_intPoints_nsmul_lrPolytope hν hlam hμ hN, RationalPolytope.ehrhart,
    LatticeCount.ehrhart, lrPolytopeAt, SkewGT.toSet_lrRationalPolytope, ← Nat.card_coe_set_eq]
  rfl

theorem nonempty_intPoints_lrPolytopeAt (hlam : lam.colLen 0 ≤ r) (hμ : μ.colLen 0 ≤ r)
    (hν : ν.colLen 0 ≤ r) (hpos : 0 < lrStretch lam μ ν 1) :
    (LatticeCount.intPoints (lrPolytopeAt r lam μ ν).toSet).Nonempty := by
  have h := ehrhart_lrPolytopeAt hlam hμ hν (N := 1) le_rfl
  rw [← h] at hpos
  obtain ⟨z, hz⟩ := Set.nonempty_of_ncard_ne_zero hpos.ne'
  rw [LatticeCount.mem_intPoints_smul_iff (by norm_num)] at hz
  exact ⟨z, LatticeCount.mem_intPoints.2 (by simpa using hz)⟩

theorem lrDim_eq_finrank (hlam : lam.colLen 0 ≤ r) (hμ : μ.colLen 0 ≤ r)
    (hν : ν.colLen 0 ≤ r) (hpos : 0 < lrStretch lam μ ν 1) :
    lrDim lam μ ν = Module.finrank ℚ (vectorSpan ℚ (lrPolytopeAt r lam μ ν).toSet) := by
  have h₁ : lam.colLen 0 ≤ lrRank lam μ ν := le_max_left _ _
  have h₂ : μ.colLen 0 ≤ lrRank lam μ ν := (le_max_left _ _).trans (le_max_right _ _)
  have h₃ : ν.colLen 0 ≤ lrRank lam μ ν := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨z, hz⟩ := nonempty_intPoints_lrPolytopeAt h₁ h₂ h₃ hpos
  obtain ⟨z', hz'⟩ := nonempty_intPoints_lrPolytopeAt hlam hμ hν hpos
  exact RationalPolytope.finrank_vectorSpan_eq_of_ehrhart_eq _ _ ⟨_, hz⟩ ⟨_, hz'⟩ fun n hn => by
    rw [ehrhart_lrPolytopeAt h₁ h₂ h₃ hn, ehrhart_lrPolytopeAt hlam hμ hν hn]

end LittlewoodRichardson

end
