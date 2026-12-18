/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.QuiverPathSpanning
import Mathlib.Tactic
import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.PathGaugeMatrices
import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.QuiverCharacters
public import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.CharacterSelection
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.CharZero.Infinite

/-!
# Gauge characters and prescribed-weight path determinant spans

## Main declarations

* `specializedPathDeterminant_gauge`
* `quiverMultilinear_mem_selectedPathMatrixSpan`

Worksheet A5, issue144-7597811277.md. Reference: Schofield--Van den Bergh,
arXiv:math/9907174v1, Section 2, the contraction and path-composition steps.
All previously committed Spanning modules remain frozen.
-/

@[expose] public section

noncomputable section

namespace Quiver.RepSpace.Spanning

open MvPolynomial

variable {k Q S I J : Type*} [Field k] [Quiver Q] (a : Q → ℕ) (D : PathStrandData a S I J)
variable [Fintype I] [Fintype J]

/-- The actual scalar gauge character: one determinant per source block and its inverse
per target block. It is defined on AF's actual linear gauge group. -/
def pathMatrixCharacter : GaugeGroup k Q (fun i ↦ Fin (a i) → k) →* k where
  toFun g := (((∏ j, (LinearEquiv.det (g (D.targetVertex j)))⁻¹) *
    ∏ i, LinearEquiv.det (g (D.sourceVertex i)) : kˣ) : k)
  map_one' := by simp
  map_mul' g h := by
    simp only [Pi.mul_apply, map_mul, mul_inv, Finset.prod_mul_distrib, Units.val_mul]
    ring

variable [Fintype S] [DecidableEq S]

/-- The determinant of the actual specialized path matrix transforms by its precise character. -/
theorem specializedPathDeterminant_matrixGauge
    (U : ∀ i, Matrix.GeneralLinearGroup (Fin (a i)) k) (c : S → k) :
    matrixGaugePullback U (Matrix.det (specializedPathMatrix a D c)) =
      pathMatrixCharacter a D (linearGaugeOfMatrices U) •
        Matrix.det (specializedPathMatrix a D c) := by
  classical
  have hT : Matrix.det (pathTargetGauge a D (fun i ↦ (U i)⁻¹)) =
      C (∏ j, Matrix.det ((U (D.targetVertex j))⁻¹).val) :=
    coordinateBlockGauge_map_det C (fun j ↦ a (D.targetVertex j))
      (PathStrandData.targetCoordinateEquiv a D) (fun j ↦ ((U (D.targetVertex j))⁻¹).val)
  have hS : Matrix.det (pathSourceGauge a D U) =
      C (∏ i, Matrix.det (U (D.sourceVertex i)).val) :=
    coordinateBlockGauge_map_det C (fun i ↦ a (D.sourceVertex i))
      (PathStrandData.sourceCoordinateEquiv a D) (fun i ↦ (U (D.sourceVertex i)).val)
  have hchar : pathMatrixCharacter a D (linearGaugeOfMatrices U) =
      (∏ j, Matrix.det ((U (D.targetVertex j))⁻¹).val) *
        ∏ i, Matrix.det (U (D.sourceVertex i)).val := by
    change (((∏ j, (LinearEquiv.det (linearGaugeOfMatrices U (D.targetVertex j)))⁻¹) *
      ∏ i, LinearEquiv.det (linearGaugeOfMatrices U (D.sourceVertex i)) : kˣ) : k) = _
    simp only [det_linearGaugeOfMatrices, Units.val_mul, Units.coe_prod,
      ← map_inv, Matrix.GeneralLinearGroup.val_det_apply]
  rw [hchar, smul_eq_C_mul]
  refine (RingHom.map_det (matrixGaugePullback U).toRingHom _).trans
    ((congrArg Matrix.det (specializedPathMatrix_gauge a D U c)).trans ?_)
  rw [Matrix.det_mul, Matrix.det_mul, hT, hS]
  simp only [map_mul]
  ring

variable [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]

/-- The same character law holds for the actual polynomial inverse gauge used by semi-invariants. -/
theorem specializedPathDeterminant_gauge [Infinite k]
    (g : GaugeGroup k Q (fun i ↦ Fin (a i) → k)) (c : S → k) :
    polynomialGaugePullback a g (Matrix.det (specializedPathMatrix a D c)) =
      pathMatrixCharacter a D g • Matrix.det (specializedPathMatrix a D c) := by
  let U := matricesOfLinearGauge g
  have h := specializedPathDeterminant_matrixGauge a D U c
  rw [matrixGaugePullback_eq_polynomialGaugePullback,
    linearGaugeOfMatrices_matricesOfLinearGauge] at h
  exact h

variable [DecidableEq Q]

/-- Every genuine scalar path determinant has an actual gauge character,
including zero generators. -/
theorem pathMatrixDeterminant_has_character [Infinite k] {f : MvPolynomial (RepVar a) k}
    (hf : f ∈ pathMatrixDeterminants (k := k) a) :
    ∃ χ : GaugeGroup k Q (fun i ↦ Fin (a i) → k) →* k,
      f ∈ characterSpace (fun g ↦ (polynomialGaugePullback a g).toLinearMap) χ := by
  obtain ⟨s, t, E, c, rfl⟩ := hf
  exact ⟨pathMatrixCharacter a E, fun g ↦ specializedPathDeterminant_gauge a E g c⟩

/-- A5 selects the prescribed weight among the actual path determinants
spanning the multilinear space. -/
theorem quiverMultilinear_mem_selectedPathMatrixSpan [CharZero k] [IsAlgClosed k]
    (height : Q → ℕ) (hh : ∀ i j : Q, (i ⟶ j) → height i < height j)
    (ha : ∀ i, 0 < a i) {θ : Q → ℤ} {f : MvPolynomial (RepVar a) k}
    (hf : f ∈ semiInvariants k a θ)
    (hdeg : f.IsWeightedHomogeneous arrowWeight (squarefreeExponent (ArrowIndex Q))) :
    f ∈ Submodule.span k (pathMatrixDeterminants (k := k) a ∩
      (semiInvariants k a θ : Set (MvPolynomial (RepVar a) k))) := by
  let T (g : GaugeGroup k Q (fun i ↦ Fin (a i) → k)) :=
    (polynomialGaugePullback a g).toLinearMap
  let P (χ : GaugeGroup k Q (fun i ↦ Fin (a i) → k) →* k) : Set (MvPolynomial (RepVar a) k) :=
    pathMatrixDeterminants (k := k) a ∩ (characterSpace T χ : Set _)
  have hU : (⋃ χ, P χ) = pathMatrixDeterminants (k := k) a := by
    ext h
    refine ⟨fun hh ↦ ?_, fun hh ↦ ?_⟩
    · obtain ⟨χ, hχ⟩ := Set.mem_iUnion.mp hh
      exact hχ.1
    · obtain ⟨χ, hχ⟩ := pathMatrixDeterminant_has_character a hh
      exact Set.mem_iUnion.mpr ⟨χ, hh, hχ⟩
  have he := characterSpace_inf_span_iUnion T P (fun _ _ h ↦ h.2) (gaugeWeightHom a θ)
  rw [hU] at he
  have hm : f ∈ characterSpace T (gaugeWeightHom a θ) ⊓
      Submodule.span k (pathMatrixDeterminants (k := k) a) :=
    ⟨hf, quiverMultilinear_mem_pathMatrixDeterminantSpan a height hh ha hf hdeg⟩
  rwa [he] at hm

end Quiver.RepSpace.Spanning
