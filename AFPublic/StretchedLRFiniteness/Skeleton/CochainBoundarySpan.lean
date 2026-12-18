/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableRaySchofieldLocalization
public import AFPublic.StretchedLRFiniteness.Skeleton.ResidueCycleCochains
import AFPublic.StretchedLRFiniteness.Skeleton.ResidueCycleConnectingMap
import Mathlib.Tactic.Abel

/-!
# A standard nonboundary cochain

On a principal chart, the cochains which become boundaries after clearing
denominators form a subspace. Thus a surviving cochain gives a surviving
standard arrow cochain.
-/

public section

namespace StretchedLRFiniteness.Skeleton.TestDecomposition

open Quiver Quiver.RepSpace Quiver.RepSpace.Reduction MvPolynomial

variable {p : Pair} (D : TestDecomposition p)
  {F : Type} [Field F] {i j : Fin D.count}
  (U : CoordRep F p.quiver.Vertex (D.dimension i))
  (V : CoordRep F p.quiver.Vertex (D.dimension j))
  (η : ArrowMaps F p.quiver.Vertex (fun v ↦ Fin (D.dimension i v) → F)
    (fun v ↦ Fin (D.dimension j v) → F))

open scoped Classical in
/-- If a source cochain survives on a principal chart, one of the standard arrow
cochains also survives there. -/
theorem exists_standard_nonboundary (s : MvPolynomial (RepVar p.target) F)
    (hn : ¬ ∃ (n : ℕ) (S T : Matrix (AIdx (D.dimension i) p.target)
      (AIdx (D.dimension j) p.target) (MvPolynomial (RepVar p.target) F)),
        s ^ n • ((extensionMatrix η).submatrix id (D.test j).indexing).map C =
          rightSchofieldMatrix (D.test i).indexing U * S +
          T * rightSchofieldMatrix (D.test j).indexing V) :
    ∃ ξ : AIdx (D.dimension i) (D.dimension j),
      ¬ ∃ (n : ℕ) (S T : Matrix (AIdx (D.dimension i) p.target)
        (AIdx (D.dimension j) p.target) (MvPolynomial (RepVar p.target) F)),
          s ^ n • ((extensionMatrix ((arrowCoords (D.dimension i) (D.dimension j) F).symm
            (Pi.single ξ 1))).submatrix id (D.test j).indexing).map C =
            rightSchofieldMatrix (D.test i).indexing U * S +
            T * rightSchofieldMatrix (D.test j).indexing V := by
  classical
  let ι := AIdx (D.dimension i) (D.dimension j)
  let R := MvPolynomial (RepVar p.target) F
  let W := Matrix (AIdx (D.dimension i) p.target) (AIdx (D.dimension j) p.target) R
  let M := rightSchofieldMatrix (D.test i).indexing U
  let N := rightSchofieldMatrix (D.test j).indexing V
  let e := arrowCoords (D.dimension i) (D.dimension j) F
  let L := (extensionMatrixLinear (d := D.dimension i) (e := D.dimension j)
    (b := p.target)).comp e.symm.toLinearMap
  let B (x : ι → F) := ((L x).submatrix id (D.test j).indexing).map
    (C (σ := RepVar p.target))
  have hB (x : ι → F) : B x =
      ((extensionMatrix (e.symm x)).submatrix id (D.test j).indexing).map C := rfl
  have hzero : B 0 = 0 := by
    apply Matrix.ext
    intro a b
    simp [B, Matrix.zero_apply]
  have hadd (x y : ι → F) : B (x + y) = B x + B y := by
    apply Matrix.ext
    intro a b
    simp only [B, map_add, Matrix.submatrix_apply, Matrix.map_apply, Matrix.add_apply]
  have hsmul (c : F) (x : ι → F) : B (c • x) = C (σ := RepVar p.target) c • B x := by
    apply Matrix.ext
    intro a b
    simp only [B, map_smul, Matrix.map_apply, Matrix.submatrix_apply, Matrix.smul_apply,
      smul_eq_mul, map_mul]
  let Z : Submodule F (ι → F) := {
    carrier := {x | ∃ (n : ℕ) (S T : W), s ^ n • B x = M * S + T * N}
    zero_mem' := ⟨0, 0, 0, by
      rw [hzero, smul_zero, Matrix.mul_zero, Matrix.zero_mul, zero_add]⟩
    add_mem' := by
      rintro x y ⟨m, S, T, hx⟩ ⟨n, S', T', hy⟩
      refine ⟨m + n, s ^ n • S + s ^ m • S', s ^ n • T + s ^ m • T', ?_⟩
      calc
        s ^ (m + n) • B (x + y) =
            s ^ n • (s ^ m • B x) + s ^ m • (s ^ n • B y) := by
          simp only [hadd, smul_add, pow_add, smul_smul, mul_comm (s ^ n) (s ^ m)]
        _ = M * (s ^ n • S + s ^ m • S') + (s ^ n • T + s ^ m • T') * N := by
          rw [hx, hy, Matrix.mul_add, Matrix.add_mul]
          simp only [smul_add]
          rw [Matrix.mul_smul M (s ^ n) S, Matrix.mul_smul M (s ^ m) S',
            Matrix.smul_mul (s ^ n) T N, Matrix.smul_mul (s ^ m) T' N]
          abel
    smul_mem' := by
      rintro c x ⟨n, S, T, hx⟩
      refine ⟨n, (C c : R) • S, (C c : R) • T, ?_⟩
      rw [hsmul, smul_comm (s ^ n) (C c : R), hx, smul_add, Matrix.mul_smul, Matrix.smul_mul] }
  by_contra h
  have hsingle (ξ : ι) : Pi.single ξ 1 ∈ Z := by
    by_contra hx
    apply h
    refine ⟨ξ, ?_⟩
    change ¬ ∃ (n : ℕ) (S T : W), s ^ n • B (Pi.single ξ 1) = M * S + T * N at hx
    rw [hB] at hx
    exact hx
  have hspan : e η = ∑ ξ, (e η ξ) • Pi.single ξ 1 := by
    funext ξ
    simp [Pi.single_apply]
  have hη : e η ∈ Z := by
    rw [hspan]
    exact Z.sum_mem fun ξ _ ↦ Z.smul_mem _ (hsingle ξ)
  change ∃ (n : ℕ) (S T : W), s ^ n • B (e η) = M * S + T * N at hη
  rw [hB, LinearEquiv.symm_apply_apply] at hη
  exact hn hη

end StretchedLRFiniteness.Skeleton.TestDecomposition
