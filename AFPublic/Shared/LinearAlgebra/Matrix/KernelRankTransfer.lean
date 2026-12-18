/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Rank
import AFPublic.Shared.LinearAlgebra.Matrix.AdjugateResidue
import AFPublic.Shared.LinearAlgebra.Matrix.CorankOneDetection
import AFPublic.Shared.LinearAlgebra.Matrix.RankMinors

/-! # Kernel coordinate ranks under specialization -/

namespace Matrix

private theorem rank_of_kernel_coords_eq_adjugate {F I : Type} [Field F] [Fintype I]
    [DecidableEq I] (B : Matrix I I F) (hd : B.det = 0) {i j : I}
    (ha : B.adjugate i j ≠ 0) {v : I → F} (hv : v ≠ 0) (hk : B.mulVec v = 0)
    {m n : ℕ} (u : Fin m → Fin n → I) :
    (Matrix.of fun r s ↦ v (u r s)).rank =
      (Matrix.of fun r s ↦ B.adjugate (u r s) j).rank := by
  let w := B.adjugate.col j
  have hw : w ≠ 0 := fun h ↦ ha (congrFun h i)
  have hr := rank_add_one_eq_card_of_det_eq_zero_adjugate_ne_zero B hd
    (fun h ↦ ha (congrArg (fun M : Matrix I I F ↦ M i j) h))
  have hwk : w ∈ LinearMap.ker B.mulVecLin := by
    rw [← range_adjugate_eq_ker_of_corank_one B hd hr]
    exact ⟨Pi.single j 1, by rw [mulVecLin_apply, mulVec_single_one]⟩
  have he : Submodule.span F ({w} : Set (I → F)) = LinearMap.ker B.mulVecLin := by
    apply Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hwk)
    rw [finrank_ker_mulVecLin_of_corank_one B hr, finrank_span_singleton hw]
  have hvspan : v ∈ Submodule.span F {w} := by
    rw [he]
    exact hk
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hvspan
  have hc₀ : c ≠ 0 := by
    intro hz
    exact hv (by simpa only [hz, zero_smul] using hc.symm)
  rw [← hc]
  change (c • (Matrix.of fun r s ↦ B.adjugate (u r s) j)).rank = _
  exact rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hc₀)

/-- Two field specializations with the same kernel give the same ranks for matrices
formed from corresponding coordinates of their one-dimensional matrix kernels. -/
public theorem kernel_rank_transfer {R K L I : Type} [CommRing R] [Field K] [Field L]
    [Fintype I] [DecidableEq I] (A : Matrix I I R) (p : R →+* K) (q : R →+* L)
    (he : ∀ a, p a = 0 ↔ q a = 0) (hd : p A.det = 0)
    (ha : ∃ i j, p (A.adjugate i j) ≠ 0) {x : I → K} {y : I → L}
    (hx : x ≠ 0) (hy : y ≠ 0) (hp : (A.map p).mulVec x = 0) (hq : (A.map q).mulVec y = 0)
    {m n : ℕ} (u : Fin m → Fin n → I) :
    (Matrix.of fun i j ↦ x (u i j)).rank = (Matrix.of fun i j ↦ y (u i j)).rank := by
  obtain ⟨i, j, hij⟩ := ha
  have hdetP : (A.map p).det = 0 := (p.map_det A).symm.trans hd
  have hdetQ : (A.map q).det = 0 := (q.map_det A).symm.trans ((he A.det).mp hd)
  have hmapP : A.adjugate.map p = (A.map p).adjugate := p.map_adjugate A
  have hmapQ : A.adjugate.map q = (A.map q).adjugate := q.map_adjugate A
  have haP : (A.map p).adjugate i j ≠ 0 := by
    rw [← hmapP]
    exact hij
  have haQ : (A.map q).adjugate i j ≠ 0 := by
    rw [← hmapQ]
    exact fun hz ↦ hij ((he _).mpr hz)
  rw [rank_of_kernel_coords_eq_adjugate (A.map p) hdetP haP hx hp u,
    rank_of_kernel_coords_eq_adjugate (A.map q) hdetQ haQ hy hq u,
    ← hmapP, ← hmapQ]
  let B : Matrix (Fin m) (Fin n) R := Matrix.of fun r s ↦ A.adjugate (u r s) j
  change (B.map p).rank = (B.map q).rank
  have hminor (d : ℕ) (r : Fin d ↪ Fin m) (s : Fin d ↪ Fin n) :
      ((B.map p).submatrix r s).det ≠ 0 ↔ ((B.map q).submatrix r s).det ≠ 0 := by
    rw [← p.map_det_submatrix, ← q.map_det_submatrix]
    exact not_congr (he _)
  have hle (d : ℕ) : d ≤ (B.map p).rank ↔ d ≤ (B.map q).rank := by
    simp only [le_rank_iff_exists_det_submatrix_ne_zero, hminor]
  exact le_antisymm ((hle _).mp le_rfl) ((hle _).mpr le_rfl)

end Matrix
