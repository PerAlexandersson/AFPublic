/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.PathKernelSchofield
public import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.SchofieldPolynomialMatrix
public import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.DescentAssembly
import Mathlib.Tactic
import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.FixedDimensionPathAssembly
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.CharZero.Infinite

/-!
# The precise remaining path-kernel cokernel equivalence

## Main declarations

* `PathKernelCokernelEquivalence`
* `pathKernel_determinant_comparison`
* `determinantalSpanning_of_pathKernelCokernelEquivalences`
* `algebraicallyClosedSincereSpanning_of_pathKernelCokernelEquivalences`

Worksheet A7, issue144-7597811277.md. Reference: Schofield--Van den Bergh,
arXiv:math/9907174v1, Section 2, the path-dual injective and determinant-comparison steps.
All previously committed Spanning modules remain frozen.
-/

@[expose] public section

noncomputable section

namespace Quiver.RepSpace.Spanning

open MvPolynomial

variable {k Q S I J : Type} [Field k] [Infinite k] [Quiver.{0} Q]
  [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] (a : Q → ℕ)
  (D : PathStrandData a S I J) [Fintype S] [DecidableEq S]
  [DecidableEq I] [Finite I] [Finite J]

/-- The precise concrete polynomial-cokernel comparison for A7.5.
This names a TYPE of linear equivalences, not an assumption or an assertion of existence.
The right side uses the actual kernel B of the already proved surjective fixed gamma,
with the actual square Schofield indexing proved from the hereditary Euler identity. -/
abbrev PathKernelCokernelEquivalence {height : Q → ℕ}
    (hQ : IsAcyclicBy height) (ha : ∀ i, 0 < a i) (c : S → k)
    (hn : Matrix.det (specializedPathMatrix a D c) ≠ 0) :=
  matrixCokernel (specializedPathMatrix a D c).transpose ≃ₗ[MvPolynomial (RepVar a) k]
    matrixCokernel (schofieldLeftMatrix a _ (pathKernelSchofieldIndex a D hQ ha c hn)
      (pathKernelCoordinateRep a D hQ c))

/-- A concrete polynomial-cokernel equivalence discharges the whole exact determinant step. -/
theorem pathKernel_determinant_comparison {height : Q → ℕ}
    (hQ : IsAcyclicBy height) (ha : ∀ i, 0 < a i) (c : S → k)
    (hn : Matrix.det (specializedPathMatrix a D c) ≠ 0)
    (e : PathKernelCokernelEquivalence a D hQ ha c hn) :
    ∃ u : kˣ, Matrix.det (specializedPathMatrix a D c) = (u : k) •
      schofieldPolyLeft (pathKernelSchofieldIndex a D hQ ha c hn)
        (pathKernelCoordinateRep a D hQ c) :=
  pathDeterminant_eq_schofield_of_cokernel_equiv a _ D c _ _ e

/-- Full fixed-dimension sincere assembly, with just the concrete A7.5 cokernel equivalences
as an explicit premise. No pointwise determinant comparison is substituted for this premise. -/
theorem determinantalSpanning_of_pathKernelCokernelEquivalences [CharZero k] [IsAlgClosed k]
    {height : Q → ℕ} (hQ : IsAcyclicBy height) (ha : ∀ i, 0 < a i)
    (hCoker : ∀ (S I J : Type) [Fintype S] [DecidableEq S] [DecidableEq I]
      [Finite I] [Finite J] (D : PathStrandData a S I J) (c : S → k)
      (hn : Matrix.det (specializedPathMatrix a D c) ≠ 0),
      Nonempty (PathKernelCokernelEquivalence a D hQ ha c hn)) :
    DeterminantalSpanning k a := by
  classical
  apply determinantalSpanning_of_pathDeterminant_conversion a hQ ha
  intro P hP hn
  obtain ⟨S, I, J, fS, dS, fI, fJ, D, c, rfl⟩ := hP
  let _ := fS
  let _ := dS
  let _ := fI
  let _ := fJ
  obtain ⟨e⟩ := hCoker S I J D c hn
  obtain ⟨u, hu⟩ := pathKernel_determinant_comparison a D hQ ha c hn e
  exact ⟨_, pathKernelSchofieldIndex a D hQ ha c hn,
    pathKernelCoordinateRep a D hQ c, u, hu⟩

end Quiver.RepSpace.Spanning

namespace Quiver.RepSpace.Spanning

/-- The final algebraically closed sincere assembly, conditional only on the explicit
polynomial cokernel equivalences for the actual path kernels. This is not an unconditional
proof of `AlgebraicallyClosedSincereSpanningInput`: construction of those equivalences remains. -/
theorem algebraicallyClosedSincereSpanning_of_pathKernelCokernelEquivalences
    (hCoker : ∀ (F Q : Type) [Field F] [CharZero F] [IsAlgClosed F] [Quiver.{0} Q]
      [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] (a : Q → ℕ) (height : Q → ℕ)
      (hQ : IsAcyclicBy height) (ha : ∀ i, 0 < a i)
      (S I J : Type) [Fintype S] [DecidableEq S] [DecidableEq I] [Finite I] [Finite J]
      (D : PathStrandData a S I J) (c : S → F)
      (hn : Matrix.det (specializedPathMatrix a D c) ≠ 0),
      Nonempty (PathKernelCokernelEquivalence a D hQ ha c hn)) :
    AlgebraicallyClosedSincereSpanningInput.{0, 0, 0} := by
  intro F _ _ _ Q _ _ _ a height hQ ha
  apply determinantalSpanning_of_pathKernelCokernelEquivalences a hQ
    (fun i ↦ Nat.pos_of_ne_zero (ha i))
  exact hCoker F Q a height hQ _

end Quiver.RepSpace.Spanning
