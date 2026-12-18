/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.QuiverVertexLabels
import Mathlib.Tactic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.CharZero.Infinite

/-!
# The mixed-tensor FFT in actual quiver coordinates

## Main declarations

* `quiverVertexSubstitution_gauge`
* `quiverVertexSubstitution_semiInvariant_SL`
* `quiverMultilinear_mem_contractionSpan`

Worksheet A3, issue144-7597811277.md and issue144-7599861785.md.
Reference: Schofield--Van den Bergh, arXiv:math/9907174v1, Section 2.
Related tensor regrouping: upstream Tau Ceti d91980bd,
`TauCeti/LinearAlgebra/PiTensorProduct/Sigma.lean`. No source is vendored here.
-/

@[expose] public section

noncomputable section

namespace Quiver.RepSpace.Spanning

open MvPolynomial
open scoped TensorProduct

universe u v w

variable {k : Type u} [Field k] {Q : Type v} [Quiver.{w} Q]
variable [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] (a : Q → ℕ)

/-- The actual AF gauge whose transpose is the chosen local mixed parameter. -/
def transposeSLGauge (U : ∀ i, Matrix.SpecialLinearGroup (Fin (a i)) k) :
    ∀ i, Matrix.GeneralLinearGroup (Fin (a i)) k :=
  fun i ↦ Matrix.SpecialLinearGroup.toGL (Matrix.SpecialLinearGroup.transpose (U i))

private theorem incomingVertexVarEquiv (i j : Q) (e : i ⟶ j) (r : Fin (a j)) :
    quiverVertexVarEquiv a ⟨Sum.inl ⟨i, j, e⟩, r⟩ =
      ⟨⟨j, Sum.inr (incomingSlotEquiv j ⟨i, e⟩)⟩, r⟩ := rfl

private theorem outgoingVertexVarEquiv (i j : Q) (e : i ⟶ j) (r : Fin (a i)) :
    quiverVertexVarEquiv a ⟨Sum.inr ⟨i, j, e⟩, r⟩ =
      ⟨⟨i, Sum.inl (outgoingSlotEquiv i ⟨j, e⟩)⟩, r⟩ := rfl

/-- Renaming half-arrow coordinates identifies the actual quiver inverse gauge with the
local mixed SL substitutions, with the transpose parameter exactly accounted for. -/
theorem quiverVertexRename_gauge
    (U : ∀ i, Matrix.SpecialLinearGroup (Fin (a i)) k)
    (f : MvPolynomial (QuiverRankOneVar a) k) :
    rename (quiverVertexVarEquiv a) (quiverRankOneGauge a (transposeSLGauge a U) f) =
      vertexMixedPullback k a outgoingSlotCount incomingSlotCount U
        (rename (quiverVertexVarEquiv a) f) := by
  have hinv (i : Q) (r s : Fin (a i)) : ((transposeSLGauge a U i)⁻¹).val r s =
      ((U i)⁻¹ : Matrix.SpecialLinearGroup (Fin (a i)) k) s r := by
    change Matrix.adjugate (U i : Matrix _ _ k).transpose r s =
      Matrix.adjugate (U i : Matrix _ _ k) s r
    rw [← Matrix.adjugate_transpose]
    rfl
  have he : (rename (quiverVertexVarEquiv a)).comp
      (quiverRankOneGauge a (transposeSLGauge a U)) =
      (vertexMixedPullback k a outgoingSlotCount incomingSlotCount U).comp
        (rename (quiverVertexVarEquiv a)) := by
    apply MvPolynomial.algHom_ext
    rintro ⟨(⟨i, j, e⟩ | ⟨i, j, e⟩), r⟩
    · simp only [AlgHom.comp_apply, quiverRankOneGauge, aeval_X, map_sum, map_mul,
        rename_C, rename_X, incomingVertexVarEquiv]
      simp only [vertexMixedPullback, aeval_X]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      congr 1
      exact congrArg C (hinv j r s)
    · simp only [AlgHom.comp_apply, quiverRankOneGauge, aeval_X, map_sum, map_mul,
        rename_C, rename_X, outgoingVertexVarEquiv]
      simp only [vertexMixedPullback, aeval_X]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      congr 1
  exact congrArg (fun F ↦ F f) he

/-- The actual regrouped rank-one map intertwines AF's inverse gauge and the mixed SL action. -/
theorem quiverVertexSubstitution_gauge
    (U : ∀ i, Matrix.SpecialLinearGroup (Fin (a i)) k) (f : MvPolynomial (RepVar a) k) :
    quiverVertexSubstitution a (matrixGaugePullback (transposeSLGauge a U) f) =
      vertexMixedPullback k a outgoingSlotCount incomingSlotCount U
        (quiverVertexSubstitution a f) := by
  change rename (quiverVertexVarEquiv a)
    (quiverRankOneSubstitution a (matrixGaugePullback (transposeSLGauge a U) f)) = _
  rw [quiverRankOneSubstitution_gauge, quiverVertexRename_gauge]
  rfl

/-- A quiver semi-invariant becomes invariant under the independent local SL substitutions. -/
theorem quiverVertexSubstitution_semiInvariant_SL [Infinite k] {θ : Q → ℤ}
    {f : MvPolynomial (RepVar a) k} (hf : f ∈ semiInvariants k a θ)
    (U : ∀ i, Matrix.SpecialLinearGroup (Fin (a i)) k) :
    vertexMixedPullback k a outgoingSlotCount incomingSlotCount U
      (quiverVertexSubstitution a f) = quiverVertexSubstitution a f := by
  rw [← quiverVertexSubstitution_gauge, matrixGaugePullback_eq_polynomialGaugePullback]
  have he := hf (linearGaugeOfMatrices (transposeSLGauge a U))
  have hd (i : Q) : LinearEquiv.det (linearGaugeOfMatrices (transposeSLGauge a U) i) = 1 := by
    rw [det_linearGaugeOfMatrices]
    exact Matrix.SpecialLinearGroup.coeToGL_det _
  have hc : weightCharacter θ (linearGaugeOfMatrices (transposeSLGauge a U)) = 1 := by
    simp only [weightCharacter, hd, one_zpow, Finset.prod_const_one]
  rw [hc, Units.val_one, one_smul] at he
  rw [he]

/-- Actual arrow-multilinear contraction polynomials obtained by the canonical inverse
coordinate map, with explicit local contraction data. -/
def quiverContractionGenerators : Set (MvPolynomial (RepVar a) k) :=
  {h | ∃ f : ∀ i, mixedMultilinearSpace k (a i) (outgoingSlotCount i) (incomingSlotCount i),
    (∀ i, ∃ D : MixedContraction (a i) (outgoingSlotCount i) (incomingSlotCount i),
      mixedContractionPolynomial D = (f i).val) ∧
      ((quiverVertexMultilinearEquiv (k := k) a).symm
        (vertexMixedPolynomialEquiv k a outgoingSlotCount incomingSlotCount
          (PiTensorProduct.tprod k f))).val = h}

/-- The actual multilinear quiver semi-invariants are spanned by local contraction products. -/
theorem quiverMultilinear_mem_contractionSpan [CharZero k] [IsAlgClosed k]
    (ha : ∀ i, 0 < a i) {θ : Q → ℤ} {f : MvPolynomial (RepVar a) k}
    (hf : f ∈ semiInvariants k a θ)
    (hdeg : f.IsWeightedHomogeneous arrowWeight (squarefreeExponent (ArrowIndex Q))) :
    f ∈ Submodule.span k (quiverContractionGenerators (k := k) a) := by
  classical
  let E := quiverVertexMultilinearEquiv (k := k) a
  let V := vertexMixedPolynomialEquiv k a outgoingSlotCount incomingSlotCount
  let z := V.symm (E ⟨f, hdeg⟩)
  have hz : z ∈ ⨅ i, operatorFixedSpace (fun U : Matrix.SpecialLinearGroup (Fin (a i)) k ↦
      tensorAxisMap i (mixedMultilinearOperator k (a i) (outgoingSlotCount i)
        (incomingSlotCount i) U)) := by
    refine (Submodule.mem_iInf _).mpr fun i U ↦ V.injective (Subtype.ext ?_)
    rw [vertexMixedPolynomialEquiv_axis]
    simpa only [V, z, LinearEquiv.apply_symm_apply, E, quiverVertexMultilinearEquiv_coe] using
      quiverVertexSubstitution_semiInvariant_SL a hf
        (Function.update (fun j ↦ (1 : Matrix.SpecialLinearGroup (Fin (a j)) k)) i U)
  rw [vertexMixedTensor_fixed_eq_span k a outgoingSlotCount incomingSlotCount ha] at hz
  let L := (weightedHomogeneousSubmodule k (arrowWeight (a := a))
    (squarefreeExponent (ArrowIndex Q))).subtype.comp (E.symm.toLinearMap.comp V.toLinearMap)
  have hL : Submodule.map L (Submodule.span k {z | ∃ g : ∀ i,
      mixedMultilinearSpace k (a i) (outgoingSlotCount i) (incomingSlotCount i),
      (∀ i, ∃ D : MixedContraction (a i) (outgoingSlotCount i) (incomingSlotCount i),
        mixedContractionPolynomial D = (g i).val) ∧ PiTensorProduct.tprod k g = z}) ≤
      Submodule.span k (quiverContractionGenerators (k := k) a) := by
    rw [Submodule.map_span]
    apply Submodule.span_le.mpr
    rintro h ⟨t, ⟨g, hg, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨g, hg, rfl⟩
  simpa only [L, E, V, z, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply, Submodule.subtype_apply] using
    hL (show L z ∈ Submodule.map L _ from ⟨z, hz, rfl⟩)

end Quiver.RepSpace.Spanning
