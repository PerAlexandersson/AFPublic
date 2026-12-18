/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.NaryTensorFixed
import Mathlib.Tactic
import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.VolumeImages
public import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.MixedTensorFFT
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.CharZero.Infinite

/-!
# The mixed-tensor FFT for independent vertex factors

## Main declarations

* `mixedMultilinear_fixed_eq_span`
* `vertexMixedTensor_fixed_eq_span`

Worksheet A3: issue144-7594089647.md, issue144-7599861785.md, and
issue144-7597811277.md.
Reference: Schofield--Van den Bergh, arXiv:math/9907174v1, Section 2.
-/

@[expose] public section

noncomputable section

namespace Quiver.RepSpace.Spanning

open MvPolynomial
open scoped TensorProduct

variable (k : Type*) [Field k] (n p q : ℕ)

/-- The actual multilinear submodule in the frozen mixed polynomial coordinates. -/
abbrev mixedMultilinearSpace :=
  weightedHomogeneousSubmodule k (mixedSlotWeight (n := n))
    (squarefreeExponent (Fin p ⊕ Fin q))

/-- The frozen SL substitution restricted to its multilinear submodule. -/
def mixedMultilinearOperator (U : Matrix.SpecialLinearGroup (Fin n) k) :
    mixedMultilinearSpace k n p q →ₗ[k] mixedMultilinearSpace k n p q where
  toFun f := ⟨mixedPullback U f, by
    rw [mixedPullback_eq_mixedLinearPullback]
    exact mixedLinearPullback_mem k n p q _ f.property⟩
  map_add' f g := by apply Subtype.ext; exact map_add _ _ _
  map_smul' c f := by apply Subtype.ext; exact map_smul _ _ _

/-- Contraction generators as elements of the actual multilinear submodule. -/
def mixedMultilinearContractions : Set (mixedMultilinearSpace k n p q) :=
  {f | ∃ D : MixedContraction n p q, mixedContractionPolynomial D = f.val}

variable [CharZero k] [IsAlgClosed k]

/-- The proved local FFT is also an equality inside the multilinear submodule itself. -/
theorem mixedMultilinear_fixed_eq_span (hn : 0 < n) :
    operatorFixedSpace (mixedMultilinearOperator k n p q) =
      Submodule.span k (mixedMultilinearContractions k n p q) := by
  let M := mixedMultilinearSpace k n p q
  apply Submodule.map_injective_of_injective M.subtype_injective
  have hL : Submodule.map M.subtype
      (operatorFixedSpace (mixedMultilinearOperator k n p q)) =
        mixedInvariantSpace n p q ⊓ M := by
    ext f
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨?_, x.property⟩
      exact fun U ↦ congrArg Subtype.val (hx U)
    · rintro ⟨hf, hd⟩
      refine ⟨⟨f, hd⟩, ?_, rfl⟩
      intro U
      apply Subtype.ext
      exact hf U
  have hR : Set.image M.subtype (mixedMultilinearContractions k n p q) =
      {f | ∃ D : MixedContraction n p q, mixedContractionPolynomial D = f ∧
        f.IsWeightedHomogeneous mixedSlotWeight (squarefreeExponent (Fin p ⊕ Fin q))} := by
    ext f
    constructor
    · rintro ⟨x, ⟨D, hD⟩, rfl⟩
      exact ⟨D, hD, x.property⟩
    · rintro ⟨D, hD, hd⟩
      exact ⟨⟨f, hd⟩, ⟨D, hD⟩, rfl⟩
  rw [hL, Submodule.map_span, hR]
  exact mixedTensorFFTInput k n hn p q

variable {I : Type*} [Finite I] [DecidableEq I]
variable (d outCount inCount : I → ℕ)

/-- Products of the actual local contraction polynomials span the tensor space fixed
independently at all vertices. Positivity is required only on the chosen vertex set. -/
theorem vertexMixedTensor_fixed_eq_span (hd : ∀ i, 0 < d i) :
    (⨅ i, operatorFixedSpace (fun U : Matrix.SpecialLinearGroup (Fin (d i)) k ↦
      tensorAxisMap i (mixedMultilinearOperator k (d i) (outCount i) (inCount i) U))) =
      Submodule.span k {z | ∃ f : ∀ i, mixedMultilinearSpace k (d i) (outCount i) (inCount i),
        (∀ i, ∃ D : MixedContraction (d i) (outCount i) (inCount i),
          mixedContractionPolynomial D = (f i).val) ∧ PiTensorProduct.tprod k f = z} := by
  exact piTensor_independentFixed_eq_span
    (fun i ↦ mixedMultilinearOperator k (d i) (outCount i) (inCount i))
    (fun i ↦ mixedMultilinearContractions k (d i) (outCount i) (inCount i))
    (fun i ↦ mixedMultilinear_fixed_eq_span k (d i) (outCount i) (inCount i) (hd i))

end Quiver.RepSpace.Spanning
