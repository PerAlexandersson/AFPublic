/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.QuiverVertexFFT
public import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.MixedGLContractions
import Mathlib.Tactic
import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.CharacterSelection
import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.CharZero.Infinite

/-!
# Character selection for the actual quiver contraction expansion

## Main declarations

* `quiverVertexSubstitution_GL`
* `quiverContractionGenerator_has_character`
* `quiverMultilinear_mem_selectedContractionSpan`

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

variable (k : Type*) [Field k] {I : Type*} [Fintype I] (d p q : I → ℕ)

/-- The full GL substitutions on the actual vertex mixed coordinates. -/
def vertexMixedGLPullback (U : ∀ i, Matrix.GeneralLinearGroup (Fin (d i)) k) :
    MvPolynomial (VertexMixedVar d p q) k →ₐ[k] MvPolynomial (VertexMixedVar d p q) k :=
  aeval fun x ↦ match x.1.2 with
    | Sum.inl v => ∑ s, C ((U x.1.1).val x.2 s) * X ⟨⟨x.1.1, Sum.inl v⟩, s⟩
    | Sum.inr c => ∑ s, C (((U x.1.1)⁻¹).val s x.2) * X ⟨⟨x.1.1, Sum.inr c⟩, s⟩

omit [Fintype I] in
/-- A local GL substitution commutes with inserting its vertex tag. -/
theorem vertexMixedGLPullback_rename
    (U : ∀ i, Matrix.GeneralLinearGroup (Fin (d i)) k) (i : I)
    (f : MvPolynomial (MixedVar (d i) (p i) (q i)) k) :
    vertexMixedGLPullback k d p q U (rename (vertexMixedVarInclusion d p q i) f) =
      rename (vertexMixedVarInclusion d p q i) (mixedGLPullback (U i) f) := by
  have he : (vertexMixedGLPullback k d p q U).comp
      (rename (vertexMixedVarInclusion d p q i)) =
        (rename (vertexMixedVarInclusion d p q i)).comp (mixedGLPullback (U i)) := by
    apply MvPolynomial.algHom_ext
    rintro ⟨s, r⟩
    cases s <;> simp [vertexMixedGLPullback, vertexMixedVarInclusion, mixedGLPullback]
  exact congrArg (fun F ↦ F f) he

/-- The actual global product has the product of its local determinant characters. -/
theorem vertexMixedGLPullback_contraction_product
    (U : ∀ i, Matrix.GeneralLinearGroup (Fin (d i)) k)
    (D : ∀ i, MixedContraction (d i) (p i) (q i)) :
    vertexMixedGLPullback k d p q U
      (∏ i, rename (vertexMixedVarInclusion d p q i) (mixedContractionPolynomial (D i))) =
      C ((∏ i, Matrix.GeneralLinearGroup.det (U i) ^ mixedContractionCharacter (D i) : kˣ) : k) *
        ∏ i, rename (vertexMixedVarInclusion d p q i) (mixedContractionPolynomial (D i)) := by
  simp only [map_prod, vertexMixedGLPullback_rename, mixedGLPullback_contraction,
    map_mul, rename_C, Finset.prod_mul_distrib]
  simp only [← map_prod, Units.coe_prod]

variable {k}
variable {Q : Type*} [Quiver Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] (a : Q → ℕ)

/-- The transpose of an actual matrix gauge, as invertible matrices. -/
def transposeGLGauge (U : ∀ i, Matrix.GeneralLinearGroup (Fin (a i)) k) :
    ∀ i, Matrix.GeneralLinearGroup (Fin (a i)) k :=
  fun i ↦ (Matrix.GeneralLinearGroup.transposeMulEquiv (Fin (a i)) (U i)).unop

private theorem charIncomingVertexVarEquiv (i j : Q) (e : i ⟶ j) (r : Fin (a j)) :
    quiverVertexVarEquiv a ⟨Sum.inl ⟨i, j, e⟩, r⟩ =
      ⟨⟨j, Sum.inr (incomingSlotEquiv j ⟨i, e⟩)⟩, r⟩ := rfl

private theorem charOutgoingVertexVarEquiv (i j : Q) (e : i ⟶ j) (r : Fin (a i)) :
    quiverVertexVarEquiv a ⟨Sum.inr ⟨i, j, e⟩, r⟩ =
      ⟨⟨i, Sum.inl (outgoingSlotEquiv i ⟨j, e⟩)⟩, r⟩ := rfl

/-- The full GL inverse quiver gauge becomes the mixed action of its transpose. -/
theorem quiverVertexRename_GL
    (U : ∀ i, Matrix.GeneralLinearGroup (Fin (a i)) k)
    (f : MvPolynomial (QuiverRankOneVar a) k) :
    rename (quiverVertexVarEquiv a) (quiverRankOneGauge a U f) =
      vertexMixedGLPullback k a outgoingSlotCount incomingSlotCount (transposeGLGauge a U)
        (rename (quiverVertexVarEquiv a) f) := by
  have he : (rename (quiverVertexVarEquiv a)).comp (quiverRankOneGauge a U) =
      (vertexMixedGLPullback k a outgoingSlotCount incomingSlotCount (transposeGLGauge a U)).comp
        (rename (quiverVertexVarEquiv a)) := by
    apply MvPolynomial.algHom_ext
    rintro ⟨(⟨i, j, e⟩ | ⟨i, j, e⟩), r⟩ <;>
      simp only [AlgHom.comp_apply, quiverRankOneGauge, aeval_X, map_sum, map_mul,
        rename_C, rename_X, charIncomingVertexVarEquiv, charOutgoingVertexVarEquiv,
        vertexMixedGLPullback] <;>
      rfl
  exact congrArg (fun F ↦ F f) he

/-- The actual arrow substitution intertwines full GL actions and their characters. -/
theorem quiverVertexSubstitution_GL
    (U : ∀ i, Matrix.GeneralLinearGroup (Fin (a i)) k) (f : MvPolynomial (RepVar a) k) :
    quiverVertexSubstitution a (matrixGaugePullback U f) =
      vertexMixedGLPullback k a outgoingSlotCount incomingSlotCount (transposeGLGauge a U)
        (quiverVertexSubstitution a f) := by
  change rename (quiverVertexVarEquiv a)
    (quiverRankOneSubstitution a (matrixGaugePullback U f)) = _
  rw [quiverRankOneSubstitution_gauge, quiverVertexRename_GL]
  rfl

/-- The actual regrouped rank-one map is injective on the arrow-multilinear subspace. -/
theorem quiverVertexSubstitution_injective_multilinear
    {f g : MvPolynomial (RepVar a) k}
    (hf : f.IsWeightedHomogeneous arrowWeight (squarefreeExponent (ArrowIndex Q)))
    (hg : g.IsWeightedHomogeneous arrowWeight (squarefreeExponent (ArrowIndex Q)))
    (he : quiverVertexSubstitution a f = quiverVertexSubstitution a g) : f = g := by
  have hE : quiverVertexMultilinearEquiv (k := k) a ⟨f, hf⟩ =
      quiverVertexMultilinearEquiv (k := k) a ⟨g, hg⟩ :=
    Subtype.ext (by simpa only [quiverVertexMultilinearEquiv_coe] using he)
  exact congrArg Subtype.val ((quiverVertexMultilinearEquiv (k := k) a).injective hE)

/-- Every actual multilinear contraction generator has a determinant character. -/
theorem quiverContractionGenerator_has_character [Infinite k] {h : MvPolynomial (RepVar a) k}
    (hh : h ∈ quiverContractionGenerators (k := k) a) :
    ∃ ν : Q → ℤ, h ∈ semiInvariants k a ν := by
  classical
  obtain ⟨f, hf, rfl⟩ := hh
  choose D hD using hf
  let ν : Q → ℤ := fun i ↦ mixedContractionCharacter (D i)
  let E := quiverVertexMultilinearEquiv (k := k) a
  let V := vertexMixedPolynomialEquiv k a outgoingSlotCount incomingSlotCount
  let H := E.symm (V (PiTensorProduct.tprod k f))
  have hPhi : quiverVertexSubstitution a H.val =
      ∏ i, rename (vertexMixedVarInclusion a outgoingSlotCount incomingSlotCount i)
        (mixedContractionPolynomial (D i)) := by
    rw [← quiverVertexMultilinearEquiv_coe]
    change (E (E.symm (V (PiTensorProduct.tprod k f)))).val = _
    rw [LinearEquiv.apply_symm_apply, vertexMixedPolynomialEquiv_tprod]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [hD i]
  have hmat (U : ∀ i, Matrix.GeneralLinearGroup (Fin (a i)) k) :
      matrixGaugePullback U H.val =
        (weightCharacter ν (linearGaugeOfMatrices U) : k) • H.val := by
    have hdeg : (matrixGaugePullback U H.val).IsWeightedHomogeneous arrowWeight
        (squarefreeExponent (ArrowIndex Q)) := by
      apply H.property.aeval
      intro x
      simpa only [matrixGaugePullback, aeval_X] using
        matrixGaugePullback_X_isWeightedHomogeneous U x
    have hscalar := (weightedHomogeneousSubmodule k (arrowWeight (a := a))
      (squarefreeExponent (ArrowIndex Q))).smul_mem
        (weightCharacter ν (linearGaugeOfMatrices U) : k) H.property
    apply quiverVertexSubstitution_injective_multilinear a hdeg hscalar
    rw [quiverVertexSubstitution_GL, map_smul, hPhi,
      vertexMixedGLPullback_contraction_product]
    have hc : (∏ i, Matrix.GeneralLinearGroup.det (transposeGLGauge a U i) ^
        mixedContractionCharacter (D i)) = weightCharacter ν (linearGaugeOfMatrices U) := by
      simp only [weightCharacter, det_linearGaugeOfMatrices, ν]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      congr 1
      exact Units.ext (Matrix.det_transpose (U i).val)
    rw [hc, smul_eq_C_mul]
  refine ⟨ν, fun g ↦ ?_⟩
  have he := hmat (matricesOfLinearGauge g)
  rwa [matrixGaugePullback_eq_polynomialGaugePullback,
    linearGaugeOfMatrices_matricesOfLinearGauge] at he

/-- The prescribed determinant character as a scalar-valued monoid homomorphism. -/
def gaugeWeightHom (θ : Q → ℤ) : GaugeGroup k Q (fun i ↦ Fin (a i) → k) →* k where
  toFun g := (weightCharacter θ g : k)
  map_one' := by simp [weightCharacter]
  map_mul' g h := by
    simp [weightCharacter, map_mul, mul_zpow, Finset.prod_mul_distrib]

/-- Character selection retains precisely the desired semi-invariant weight. -/
theorem quiverMultilinear_mem_selectedContractionSpan [CharZero k] [IsAlgClosed k]
    (ha : ∀ i, 0 < a i) {θ : Q → ℤ} {f : MvPolynomial (RepVar a) k}
    (hf : f ∈ semiInvariants k a θ)
    (hdeg : f.IsWeightedHomogeneous arrowWeight (squarefreeExponent (ArrowIndex Q))) :
    f ∈ Submodule.span k (quiverContractionGenerators (k := k) a ∩
      (semiInvariants k a θ : Set (MvPolynomial (RepVar a) k))) := by
  let T (g : GaugeGroup k Q (fun i ↦ Fin (a i) → k)) :=
    (polynomialGaugePullback a g).toLinearMap
  let S (χ : GaugeGroup k Q (fun i ↦ Fin (a i) → k) →* k) : Set (MvPolynomial (RepVar a) k) :=
    quiverContractionGenerators (k := k) a ∩ (characterSpace T χ : Set _)
  have hU : (⋃ χ, S χ) = quiverContractionGenerators (k := k) a := by
    ext h
    refine ⟨fun hh ↦ ?_, fun hh ↦ ?_⟩
    · obtain ⟨χ, hχ⟩ := Set.mem_iUnion.mp hh
      exact hχ.1
    · obtain ⟨ν, hν⟩ := quiverContractionGenerator_has_character a hh
      exact Set.mem_iUnion.mpr ⟨gaugeWeightHom a ν, hh, hν⟩
  have he := characterSpace_inf_span_iUnion T S (fun _ _ h ↦ h.2) (gaugeWeightHom a θ)
  rw [hU] at he
  have hmem : f ∈ characterSpace T (gaugeWeightHom a θ) ⊓
      Submodule.span k (quiverContractionGenerators (k := k) a) :=
    ⟨hf, quiverMultilinear_mem_contractionSpan a ha hf hdeg⟩
  rwa [he] at hmem

end Quiver.RepSpace.Spanning
