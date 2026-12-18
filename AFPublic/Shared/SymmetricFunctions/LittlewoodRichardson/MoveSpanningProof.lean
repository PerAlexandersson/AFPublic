/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.SymmetricFunctions.LittlewoodRichardson.MoveDefs
import AFPublic.Shared.Combinatorics.LatticePoints.DirectionSpace
import AFPublic.Shared.Combinatorics.TriangularGrid.Basic
import AFPublic.Shared.Combinatorics.TriangularGrid.Descent
import AFPublic.Shared.SymmetricFunctions.LittlewoodRichardson.HiveChart
import Mathlib.LinearAlgebra.Matrix.Integer
import Mathlib.Tactic

/-!
# LR moves span the direction space

We choose a rational point strict on every nonconstant defining inequality. Grid descent
and the tangent lemma express every integral direction as a combination of LR moves by
strong induction on the edge norm of its hive height. Clearing denominators then gives
all rational directions. This proves move spanning directly; `LRConnected` remains unproved.

## Main declarations

* `SkewGT.lrMoveSpanning`: unconditional move spanning for LR polytopes.
-/

namespace SkewGT

private theorem exists_nat_mul_int {ι : Type*} [Finite ι] (q : ι → ℚ) :
    ∃ N : ℕ, 0 < N ∧ ∀ i, ∃ z : ℤ, (N : ℚ) * q i = z := by
  have := Fintype.ofFinite ι
  let A : Matrix Unit ι ℚ := fun _ => q
  refine ⟨A.den, Nat.pos_of_ne_zero A.den_ne_zero, fun i => ⟨A.num () i, ?_⟩⟩
  simpa only [mul_comm] using
    ((div_eq_iff (Nat.cast_ne_zero.mpr A.den_ne_zero)).mp (A.num_div_den () i)).symm

private theorem integral_mem_moveSpan {r : ℕ} (outer inner μ : Fin r → ℤ)
    {x : Fin (r + 1) × Fin r → ℚ}
    (hx : x ∈ (lrRationalPolytope outer inner μ).toSet)
    (hgeneric : ∀ k, (∃ y ∈ (lrRationalPolytope outer inner μ).toSet,
      RationalPolytope.linForm y ((lrRationalPolytope outer inner μ).A k) <
        (lrRationalPolytope outer inner μ).b k) →
      RationalPolytope.linForm x ((lrRationalPolytope outer inner μ).A k) <
        (lrRationalPolytope outer inner μ).b k)
    (c : Fin (r + 1) × Fin r → ℤ)
    (hc : (fun γ => (c γ : ℚ)) ∈
      vectorSpan ℚ (lrRationalPolytope outer inner μ).toSet) :
    (fun γ => (c γ : ℚ)) ∈ Submodule.span ℚ
      ((fun (a : Fin (r + 1) × Fin r → ℤ) γ => (a γ : ℚ)) ''
        {a | IsLRStep a ∧ (fun γ => (a γ : ℚ)) ∈
          vectorSpan ℚ (lrRationalPolytope outer inner μ).toSet}) := by
  let P := lrRationalPolytope outer inner μ
  let V := vectorSpan ℚ P.toSet
  let T := Submodule.span ℚ
    ((fun (a : Fin (r + 1) × Fin r → ℤ) γ => (a γ : ℚ)) ''
      {a | IsLRStep a ∧ (fun γ => (a γ : ℚ)) ∈ V})
  have main : ∀ m : ℕ, ∀ a : Fin (r + 1) × Fin r → ℤ,
      (fun γ => (a γ : ℚ)) ∈ V → (TriGrid.edgeNorm (hiveHeight a)).toNat = m →
      (fun γ => (a γ : ℚ)) ∈ T := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro a ha hm
      by_cases hz : a = 0
      · subst a
        convert T.zero_mem using 1
      have hfrozen : ∀ (i : Fin (r + 1)) (j : Fin r), j.val < i.val → a (i, j) = 0 :=
        fun i j hji ↦ by exact_mod_cast (frozen_of_mem_vectorSpan ha).1 i j hji
      have hne : hiveHeight a ≠ 0 := by
        intro hh
        have he := ofHive_hiveHeight hfrozen
        rw [hh] at he
        apply hz
        funext γ
        simpa [ofHive] using congrFun he.symm γ
      have hhive : TriGrid.IsHive r (hiveHeight x) :=
        isHive_hiveHeight ((toSet_lrRationalPolytope outer inner μ) ▸ hx)
      obtain ⟨d, hd, hunit, hflat, hlt⟩ := TriGrid.exists_move hhive
        (hiveHeight_zero_boundary ha)
        (fun _ _ h => slack_hiveHeight_eq_zero_of_flat hgeneric ha h) hne
      have hdV : (fun γ => (ofHive (R := ℤ) (r := r) d γ : ℚ)) ∈ V :=
        ofHive_mem_vectorSpan (RationalPolytope.mem_vectorSpan_of_tangent P) hx hd hflat
      have hdT : (fun γ => (ofHive (R := ℤ) (r := r) d γ : ℚ)) ∈ T :=
        Submodule.subset_span ⟨ofHive d, ⟨isLRStep_ofHive hd hunit, hdV⟩, rfl⟩
      have hrem : (fun γ => ((a - ofHive (r := r) d) γ : ℚ)) ∈ V := by
        convert V.sub_mem ha hdV using 1
        ext γ
        simp
      have hsmaller : (TriGrid.edgeNorm (hiveHeight (a - ofHive (r := r) d))).toNat < m := by
        rw [edgeNorm_hiveHeight_sub, hiveHeight_ofHive hd, ← hm]
        have := TriGrid.edgeNorm_nonneg (hiveHeight a - d)
        have := TriGrid.edgeNorm_nonneg (hiveHeight a)
        lia
      have hir := ih _ hsmaller (a - ofHive (r := r) d) hrem rfl
      have he : (fun γ => (a γ : ℚ)) =
          (fun γ => ((a - ofHive (r := r) d) γ : ℚ)) +
            (fun γ => (ofHive (R := ℤ) (r := r) d γ : ℚ)) := by
        funext γ
        simp
      exact he ▸ T.add_mem hir hdT
  exact main _ c hc rfl

public section

/-- Integral hive descent and the rational tangent lemma imply that LR moves span every
LR direction space. No connectedness hypothesis is required. -/
theorem lrMoveSpanning : LRMoveSpanning := by
  intro r lam μ ν _ _ _
  let P := lrRationalPolytope (shapeVec r ν) (shapeVec r lam) (shapeVec r μ)
  let V := vectorSpan ℚ P.toSet
  let T := Submodule.span ℚ
    ((fun (c : Fin (r + 1) × Fin r → ℤ) γ => (c γ : ℚ)) ''
      {c | IsLRStep c ∧ (fun γ => (c γ : ℚ)) ∈ V})
  by_cases hne : P.toSet.Nonempty
  · obtain ⟨x, hx, hgeneric⟩ := P.exists_mem_forall_lt hne
    intro q hq
    obtain ⟨N, hN, hz⟩ := exists_nat_mul_int q
    choose z hz using hz
    have he : (fun γ => (z γ : ℚ)) = (N : ℚ) • q := by
      funext γ
      simpa using (hz γ).symm
    have hzV : (fun γ => (z γ : ℚ)) ∈ V := by
      rw [he]
      exact V.smul_mem _ hq
    have hzT : (fun γ => (z γ : ℚ)) ∈ T :=
      integral_mem_moveSpan _ _ _ hx hgeneric z hzV
    rw [he] at hzT
    have hqT := T.smul_mem (N : ℚ)⁻¹ hzT
    rwa [smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hN.ne'), one_smul] at hqT
  · change V ≤ T
    simp [V, Set.not_nonempty_iff_eq_empty.mp hne]

end
end SkewGT
