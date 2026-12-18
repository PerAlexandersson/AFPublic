/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.ScalarPathRoots
public import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.ScalarCoordinateComplex
public import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.PathKernelCokernels
import Mathlib.Tactic
import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.PathInjectiveSurjectivity
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.SupportVanishing
public import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.Algebra.CharZero.Infinite

/-!
# Unconditional determinantal spanning from polynomial path-kernel cokernels

## Main declarations

* `pathKernelCokernelEquivalence`
* `pathKernel_determinant_comparison_of_det_ne_zero`
* `algebraicallyClosedSincereSpanningInput`
* `determinantalSpanning_charZero_of_acyclic`

Worksheet A7, issue144-7597811277.md. Reference: Schofield--Van den Bergh,
arXiv:math/9907174v1, Section 2, the path-dual injective and determinant-comparison steps.
All previously committed Spanning modules remain frozen.
-/

@[expose] public section

noncomputable section

namespace Quiver.RepSpace.Spanning

open Reduction

variable {k Q S I J : Type} [Field k] [Infinite k] [Quiver.{0} Q]
  [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] (a : Q → ℕ)
  (D : PathStrandData a S I J) [Fintype S] [DecidableEq S]
  [DecidableEq I] [Finite I] [Finite J]

/-- A7.5: the actual polynomial path-matrix cokernel is the actual kernel representation's
Schofield cokernel. This is a linear equivalence over the universal polynomial ring. -/
def pathKernelCokernelEquivalence {height : Q → ℕ}
    (hQ : IsAcyclicBy height) (ha : ∀ i, 0 < a i) (c : S → k)
    (hn : Matrix.det (specializedPathMatrix a D c) ≠ 0) :
    PathKernelCokernelEquivalence a D hQ ha c hn := by
  classical
  let _ : ∀ x b, Finite (Path x (D.sourceVertex b)) :=
    by exact fun x b ↦ finite_paths_of_height hQ x (D.sourceVertex b)
  let _ : ∀ x b, Finite (Path x (D.targetVertex b)) :=
    by exact fun x b ↦ finite_paths_of_height hQ x (D.targetVertex b)
  let A := universalSourceMatrices (k := k) a
  let γ := pathInjectiveGamma D.sourceVertex D.targetVertex D.source D.target D.path c
  let B := kernelCoordinateRep γ
  let i := kernelCoordinateInclusion γ
  let τ := pathKernelSchofieldIndex a D hQ ha c hn
  let G := scalarPathGammaKernel a D.sourceVertex D.targetVertex D.source D.target D.path c A
  let eT := scalarPathKernelCoordinates (k := k) a D.targetVertex
    (PathStrandData.targetCoordinateEquiv a D) A
  let eS := scalarPathKernelCoordinates (k := k) a D.sourceVertex
    (PathStrandData.sourceCoordinateEquiv a D) A
  have hG : eS.toLinearMap.comp G = (specializedPathMatrix a D c).transpose.mulVecLin.comp
      eT.toLinearMap := by
    exact LinearMap.ext fun f ↦ scalarPathGammaKernel_coordinates a D c f
  let ePath := cokernelCongr G (specializedPathMatrix a D c).transpose.mulVecLin eT eS hG
  let eHom := scalarHomKernelCokernelComparison A i γ
    (kernelCoordinateInclusion_exact γ) (kernelCoordinateInclusion_injective γ)
    (by exact pathInjectiveGamma_surjective_of_det_ne_zero a D hQ ha c hn)
    (scalarPathDifferential_surjective a D.targetVertex A)
  exact ePath.symm.trans (eHom.trans (scalarCoordinateCokernelEquiv a _ B τ))

/-- A7.6: the exact determinant comparison for the actual kernel representation,
up to a constant unit and with every multiplicity retained. -/
theorem pathKernel_determinant_comparison_of_det_ne_zero {height : Q → ℕ}
    (hQ : IsAcyclicBy height) (ha : ∀ i, 0 < a i) (c : S → k)
    (hn : Matrix.det (specializedPathMatrix a D c) ≠ 0) :
    ∃ u : kˣ, Matrix.det (specializedPathMatrix a D c) = (u : k) •
      schofieldPolyLeft (pathKernelSchofieldIndex a D hQ ha c hn)
        (pathKernelCoordinateRep a D hQ c) :=
  pathKernel_determinant_comparison a D hQ ha c hn
    (pathKernelCokernelEquivalence a D hQ ha c hn)

end Quiver.RepSpace.Spanning

namespace Quiver.RepSpace.Spanning

/-- A7.6 and the fixed-dimension assembly: algebraically closed characteristic-zero sincere
spanning, with no external invariant-theory or homological premise remaining. -/
theorem algebraicallyClosedSincereSpanningInput :
    AlgebraicallyClosedSincereSpanningInput.{0, 0, 0} := by
  apply algebraicallyClosedSincereSpanning_of_pathKernelCokernelEquivalences
  intro F Q _ _ _ _ _ _ a height hQ ha S I J _ _ _ _ _ D c hn
  exact ⟨pathKernelCokernelEquivalence a D hQ ha c hn⟩

/-- Support reduction and algebraic-closure descent give DW spanning over every
characteristic-zero field, with arbitrary source dimension. -/
theorem determinantalSpanning_charZero_of_acyclic {k Q : Type} [Field k] [CharZero k]
    [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] (a : Q → ℕ)
    {height : Q → ℕ} (hQ : IsAcyclicBy height) : DeterminantalSpanning k a :=
  determinantalSpanning_of_algebraicallyClosedSincere_input
    algebraicallyClosedSincereSpanningInput a hQ

end Quiver.RepSpace.Spanning
