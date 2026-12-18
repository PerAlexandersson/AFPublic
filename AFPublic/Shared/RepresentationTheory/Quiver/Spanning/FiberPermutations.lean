/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.BlockContractionCoefficient
import TauCeti.LinearAlgebra.Matrix.Block
import Mathlib.Tactic

/-!
The sign proof reuses `Matrix.det_blockDiagonal'` from upstream Tau Ceti d91980bd,
`TauCeti/LinearAlgebra/Matrix/Block.lean`. No source is vendored here.
-/

/-!
# Independent fiber permutations and their exact signs

## Main declarations

* `fiberPermEquiv`
* `sign_sigmaCongrRight`
* `sign_liftFiberPerms`
* `sum_fiberPreservingPerms`

Worksheet A4, issue144-7597811277.md. Reference: Schofield--Van den Bergh,
arXiv:math/9907174v1, Section 2, the determinant-coefficient and path-composition steps.
The explicit identity and its indexing follow the supplied implementation blueprint.
-/

@[expose] public section

noncomputable section

namespace Quiver.RepSpace.Spanning

/-- Lift independent permutations of the fibers to a permutation of their total label set. -/
def liftFiberPerms {S I : Type*} (f : S → I)
    (σ : ∀ i, Equiv.Perm {s : S // f s = i}) : Equiv.Perm S :=
  (Equiv.sigmaFiberEquiv f).permCongr (Equiv.sigmaCongrRight σ)

/-- Independent fiber permutations are exactly the permutations preserving all block labels. -/
def fiberPermEquiv {S I : Type*} (f : S → I) :
    (∀ i, Equiv.Perm {s : S // f s = i}) ≃
      {σ : Equiv.Perm S // ∀ s, f (σ s) = f s} where
  toFun σ := ⟨liftFiberPerms f σ, fun s ↦ (σ (f s) ⟨s, rfl⟩).property⟩
  invFun σ i := σ.val.subtypePerm (fun s ↦ by rw [σ.property s])
  left_inv σ := by
    funext i
    apply Equiv.ext
    intro s
    apply Subtype.ext
    rcases s with ⟨s, hs⟩
    subst i
    rfl
  right_inv σ := by
    apply Subtype.ext
    apply Equiv.ext
    intro s
    rfl

/-- The sign of a dependent block permutation is the product of its local signs.
This follows from the integer determinant of its block-diagonal permutation matrix. -/
theorem sign_sigmaCongrRight {I : Type*} {M : I → Type*} [Fintype I] [DecidableEq I]
    [∀ i, Fintype (M i)] [∀ i, DecidableEq (M i)]
    (σ : ∀ i, Equiv.Perm (M i)) :
    Equiv.Perm.sign (Equiv.sigmaCongrRight σ) = ∏ i, Equiv.Perm.sign (σ i) := by
  have hM : (1 : Matrix (Σ i, M i) (Σ i, M i) ℤ).submatrix (Equiv.sigmaCongrRight σ) id =
      Matrix.blockDiagonal' (fun i ↦ (1 : Matrix (M i) (M i) ℤ).submatrix (σ i) id) := by
    funext ⟨i, x⟩ ⟨j, y⟩
    by_cases hij : i = j
    · subst j
      simp [Matrix.submatrix_apply, Matrix.one_apply]
    · simp [Matrix.submatrix_apply, Matrix.blockDiagonal'_apply_ne, hij]
  apply Units.ext
  simpa only [Matrix.det_permute, Matrix.det_one, mul_one, Matrix.det_blockDiagonal',
    Units.coe_prod, Int.cast_id] using congrArg Matrix.det hM

/-- Passing between a total label set and its fibers introduces no additional sign. -/
theorem sign_liftFiberPerms {S I : Type*} [Fintype S] [DecidableEq S]
    [Fintype I] [DecidableEq I] (f : S → I)
    (σ : ∀ i, Equiv.Perm {s : S // f s = i}) :
    Equiv.Perm.sign (liftFiberPerms f σ) = ∏ i, Equiv.Perm.sign (σ i) := by
  rw [liftFiberPerms, Equiv.Perm.sign_permCongr, sign_sigmaCongrRight]

/-- Replace a block-preserving sum by a sum over independent local permutations. -/
theorem sum_fiberPreservingPerms {S I R : Type*} [Fintype S] [DecidableEq S]
    [Fintype I] [DecidableEq I] [AddCommMonoid R] (f : S → I) (F : Equiv.Perm S → R) :
    (∑ σ ∈ fiberPreservingPerms f, F σ) =
      ∑ σ : ∀ i, Equiv.Perm {s : S // f s = i}, F (liftFiberPerms f σ) := by
  classical
  calc
    _ = ∑ σ : {σ : Equiv.Perm S // ∀ s, f (σ s) = f s}, F σ.val := by
      exact Finset.sum_subtype _ (fun σ ↦ by simp [fiberPreservingPerms]) F
    _ = _ := (Equiv.sum_comp (fiberPermEquiv f) (fun σ ↦ F σ.val)).symm

end Quiver.RepSpace.Spanning
