/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.KernelSchofieldCoordinates
import Mathlib.Tactic
import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.PathInjectiveSurjectivity
public import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.PathInjectiveSums
public import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.PathDeterminantCoefficient
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.SupportVanishing

/-!
# The actual path kernel and its square Schofield index

## Main declarations

* `pathKernel_euler_eq_zero`
* `pathKernelSchofieldIndex`
* `pathKernelCoordinateRep`

Worksheet A7, issue144-7597811277.md. Reference: Schofield--Van den Bergh,
arXiv:math/9907174v1, Section 2, the path-dual injective and determinant-comparison steps.
All previously committed Spanning modules remain frozen.
-/

@[expose] public section

noncomputable section

namespace Quiver.RepSpace.Spanning

open Reduction

variable {k Q S I J : Type} [Field k] [Quiver.{0} Q] (a : Q → ℕ)
  (D : PathStrandData a S I J) [Fintype S] [DecidableEq S]

omit [DecidableEq S] in
/-- The total coordinate order computes the exact Hom dimension of either injective term. -/
theorem pathInjectiveSum_hom_finrank (v : I → Q) (e : S ≃ Σ b, Fin (a (v b)))
    (A : CoordRep k Q a) : Module.finrank k (homSpace A (pathInjectiveSum v)) =
      Fintype.card S := by
  calc
    _ = Module.finrank k (S → k) := (pathInjectiveHomCoordinates a v e A).finrank_eq
    _ = Fintype.card S := Module.finrank_fintype_fun_eq_card k

variable [DecidableEq I] [Finite I] [Finite J]
  [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]

/-- The kernel of the actual fixed injective map is Euler orthogonal to the source dimension.
Both Hom dimensions equal the frozen strand count. -/
theorem pathKernel_euler_eq_zero [Infinite k] {height : Q → ℕ}
    (hQ : IsAcyclicBy height) (ha : ∀ i, 0 < a i) (c : S → k)
    (hn : Matrix.det (specializedPathMatrix a D c) ≠ 0) :
    eulerForm Q (fun i ↦ (a i : ℤ))
      (fun i ↦ (kernelDimension
        (pathInjectiveGamma D.sourceVertex D.targetVertex D.source D.target D.path c) i : ℤ)) =
      0 := by
  classical
  let _ : ∀ x b, Finite (Path x (D.sourceVertex b)) :=
    fun x b ↦ finite_paths_of_height hQ x (D.sourceVertex b)
  let _ : ∀ x b, Finite (Path x (D.targetVertex b)) :=
    by exact fun x b ↦ finite_paths_of_height hQ x (D.targetVertex b)
  apply kernel_euler_eq_zero_of_hom_balance (0 : CoordRep k Q a)
    (pathInjectiveGamma D.sourceVertex D.targetVertex D.source D.target D.path c)
    (pathInjectiveGamma_surjective_of_det_ne_zero a D hQ ha c hn)
  · exact pathInjectiveSum_ext_subsingleton D.targetVertex _
  · exact pathInjectiveSum_ext_subsingleton D.sourceVertex _
  · rw [pathInjectiveSum_hom_finrank a D.targetVertex
      (PathStrandData.targetCoordinateEquiv a D),
      pathInjectiveSum_hom_finrank a D.sourceVertex
        (PathStrandData.sourceCoordinateEquiv a D)]

/-- The square Schofield indexing for the actual path-kernel dimension. -/
def pathKernelSchofieldIndex [Infinite k] {height : Q → ℕ}
    (hQ : IsAcyclicBy height) (ha : ∀ i, 0 < a i) (c : S → k)
    (hn : Matrix.det (specializedPathMatrix a D c) ≠ 0) :
    AIdx a (kernelDimension
      (pathInjectiveGamma D.sourceVertex D.targetVertex D.source D.target D.path c)) ≃
    VIdx a (kernelDimension
      (pathInjectiveGamma D.sourceVertex D.targetVertex D.source D.target D.path c)) :=
  schofieldIndexOfEulerZero _ _ (pathKernel_euler_eq_zero a D hQ ha c hn)

/-- Schofield coordinates on the actual kernel representation, using path finiteness. -/
def pathKernelCoordinateRep {height : Q → ℕ} (hQ : IsAcyclicBy height) (c : S → k) :
    CoordRep k Q (kernelDimension
      (pathInjectiveGamma D.sourceVertex D.targetVertex D.source D.target D.path c)) := by
  let _ : ∀ x b, Finite (Path x (D.targetVertex b)) :=
    by exact fun x b ↦ finite_paths_of_height hQ x (D.targetVertex b)
  exact kernelCoordinateRep
    (pathInjectiveGamma D.sourceVertex D.targetVertex D.source D.target D.path c)

end Quiver.RepSpace.Spanning
