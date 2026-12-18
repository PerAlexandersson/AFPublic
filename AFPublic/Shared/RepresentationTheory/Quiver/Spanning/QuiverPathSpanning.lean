/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import Mathlib.Tactic
import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.QuiverContractionPaths
public import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.QuiverPathStrands
import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.QuiverCharacters
public import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.QuiverVertexFFT
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.CharZero.Infinite

/-!
# Actual multilinear semi-invariants are spanned by path determinants

## Main declarations

* `pathMatrixDeterminants`
* `quiverContractionGenerator_mem_pathMatrixSpan`
* `quiverMultilinear_mem_pathMatrixDeterminantSpan`

Worksheet A4, issue144-7597811277.md. Reference: Schofield--Van den Bergh,
arXiv:math/9907174v1, Section 2, the contraction and path-composition steps.
All previously committed Spanning modules remain frozen.
-/

@[expose] public section

noncomputable section

namespace Quiver.RepSpace.Spanning

open MvPolynomial
open scoped TensorProduct

variable {k Q : Type*} [Field k] [Quiver Q] [Fintype Q] [DecidableEq Q]
variable [∀ i j : Q, Fintype (i ⟶ j)] (a : Q → ℕ)

/-- A finite family of determinant blocks tagged by their vertex and copy number. -/
abbrev VertexBracket (s : Q → ℕ) := Σ i, Fin (s i)

/-- The ordered coordinate legs of a finite family of source determinant blocks. -/
abbrev VertexBracketLeg (s : Q → ℕ) := Σ i, Fin (s i) × Fin (a i)

/-- Genuine scalar path-matrix determinants, allowing arbitrary directed paths and block counts.
This definition stays on the ORIGINAL quiver and permits repeated arrow occurrences. -/
def pathMatrixDeterminants : Set (MvPolynomial (RepVar a) k) :=
  {P | ∃ (s t : Q → ℕ)
    (D : PathStrandData a (VertexBracketLeg a s) (VertexBracket s) (VertexBracket t))
    (c : VertexBracketLeg a s → k), Matrix.det (specializedPathMatrix a D c) = P}

/-- The span of all genuine scalar path-matrix determinants on the original quiver. -/
def pathMatrixDeterminantSpan : Submodule k (MvPolynomial (RepVar a) k) :=
  Submodule.span k (pathMatrixDeterminants (k := k) a)

variable (height : Q → ℕ) (hh : ∀ i j : Q, (i ⟶ j) → height i < height j)

/-- Each constructed family's specialization span lies in the span of all routed determinants. -/
theorem pathDeterminantSpan_le_pathMatrixSpan
    (D : ∀ i, MixedContraction (a i) (outgoingSlotCount i) (incomingSlotCount i))
    (hD : ∀ i, mixedContractionPolynomial (k := k) (D i) ≠ 0)
    (hdeg : ∀ i, (mixedContractionPolynomial (k := k) (D i)).IsWeightedHomogeneous
      mixedSlotWeight
        (squarefreeExponent (Fin (outgoingSlotCount i) ⊕ Fin (incomingSlotCount i)))) :
    pathDeterminantSpan a (quiverPathStrandData a D hD hdeg height hh) ≤
      pathMatrixDeterminantSpan (k := k) a := by
  apply Submodule.span_le.mpr
  rintro P ⟨c, rfl⟩
  exact Submodule.subset_span ⟨(fun i ↦ (D i).vectors.length),
    (fun i ↦ (D i).covectors.length), quiverPathStrandData a D hD hdeg height hh, c, rfl⟩

omit [DecidableEq Q] in
/-- Every frozen A3 generator has the literal original local contraction product as its image. -/
theorem quiverContractionGenerator_coordinates {f : MvPolynomial (RepVar a) k}
    (hf : f ∈ quiverContractionGenerators (k := k) a) :
    f.IsWeightedHomogeneous arrowWeight (squarefreeExponent (ArrowIndex Q)) ∧
      ∃ (D : ∀ i, MixedContraction (a i) (outgoingSlotCount i) (incomingSlotCount i)),
        (∀ i, (mixedContractionPolynomial (k := k) (D i)).IsWeightedHomogeneous mixedSlotWeight
          (squarefreeExponent (Fin (outgoingSlotCount i) ⊕ Fin (incomingSlotCount i)))) ∧
        quiverVertexSubstitution a f =
          ∏ i, rename (vertexMixedVarInclusion a outgoingSlotCount incomingSlotCount i)
            (mixedContractionPolynomial (D i)) := by
  classical
  obtain ⟨g, hg, rfl⟩ := hf
  choose D hD using hg
  let E := quiverVertexMultilinearEquiv (k := k) a
  let V := vertexMixedPolynomialEquiv k a outgoingSlotCount incomingSlotCount
  let H := E.symm (V (PiTensorProduct.tprod k g))
  refine ⟨H.property, D, ?_, ?_⟩
  · exact fun i ↦ hD i ▸ (g i).property
  · change quiverVertexSubstitution a H.val = _
    rw [← quiverVertexMultilinearEquiv_coe]
    change (E (E.symm (V (PiTensorProduct.tprod k g)))).val = _
    rw [LinearEquiv.apply_symm_apply, vertexMixedPolynomialEquiv_tprod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [hD i]

include height hh in
/-- The frozen ACTUAL contraction generators lie in the actual path-determinant span. -/
theorem quiverContractionGenerator_mem_pathMatrixSpan [Infinite k]
    {f : MvPolynomial (RepVar a) k} (hf : f ∈ quiverContractionGenerators (k := k) a) :
    f ∈ pathMatrixDeterminantSpan (k := k) a := by
  classical
  by_cases hf0 : f = 0
  · exact hf0 ▸ Submodule.zero_mem _
  obtain ⟨hml, D, hdeg, hPhi⟩ := quiverContractionGenerator_coordinates a hf
  have hD (i : Q) : mixedContractionPolynomial (k := k) (D i) ≠ 0 := by
    intro hi
    have hp : quiverVertexSubstitution a f = 0 := by
      rw [hPhi]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi, map_zero])
    exact hf0 (quiverVertexSubstitution_injective_multilinear a hml
      (isWeightedHomogeneous_zero k arrowWeight (squarefreeExponent (ArrowIndex Q)))
      (hp.trans (map_zero (quiverVertexSubstitution a)).symm))
  exact pathDeterminantSpan_le_pathMatrixSpan a height hh D hD hdeg
    (quiverContraction_mem_pathDeterminantSpan a D hD hdeg height hh hml hPhi)

include height hh in
/-- A4 and coefficient interpolation put the actual multilinear semi-invariants in a span
of genuine scalar path-matrix determinants. Character selection for these determinants is next. -/
theorem quiverMultilinear_mem_pathMatrixDeterminantSpan [CharZero k] [IsAlgClosed k]
    (ha : ∀ i, 0 < a i) {θ : Q → ℤ} {f : MvPolynomial (RepVar a) k}
    (hf : f ∈ semiInvariants k a θ)
    (hdeg : f.IsWeightedHomogeneous arrowWeight (squarefreeExponent (ArrowIndex Q))) :
    f ∈ pathMatrixDeterminantSpan (k := k) a := by
  have hs : Submodule.span k (quiverContractionGenerators (k := k) a) ≤
      pathMatrixDeterminantSpan (k := k) a :=
    Submodule.span_le.mpr (fun _ hg ↦ quiverContractionGenerator_mem_pathMatrixSpan a height hh hg)
  exact hs (quiverMultilinear_mem_contractionSpan a ha hf hdeg)

end Quiver.RepSpace.Spanning
