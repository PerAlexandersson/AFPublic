/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.PolarizationCoefficients
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Tactic
import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.TensorFixed

/-!
# The precise mixed-tensor invariant-theory input

## Main declarations

* `mixedPairing`, `mixedVectorDet`, `mixedCovectorDet`: the three classical contractions.
* `MixedContraction`, `mixedContractionPolynomial`: products of actual contraction polynomials.
* `MixedTensorFFTInput`: the classical multilinear SL invariant theorem, as an unproved Prop.

This is the external invariant-theory step in worksheet A3. Reference: H. Weyl,
*The classical groups*, Princeton University Press, 1946; the precise multilinear
statement and its contraction indexing are reproduced in Schofield--Van den Bergh,
arXiv:math/9907174v1, Section 2, pp. 4--5, before Theorem 2.1.

We use coordinate multilinear polynomials on covariant and contravariant slots. They
are the multilinear forms on the corresponding mixed tensor product. The generators
are explicit products of pairings and determinants, filtered by degree one in every
slot. The filter excludes repeated or missing slots except for zero polynomials.
No FFT witness, Schur--Weyl theorem, or quiver spanning theorem is asserted here.
The independent-factor fixed-space calculation is proved in `TensorFixed`.
-/

@[expose] public section

noncomputable section

namespace Quiver.RepSpace.Spanning

open MvPolynomial

variable {k : Type*} [Field k]

/-- The first coordinate labels a vector or covector slot; the second labels its entry. -/
abbrev MixedVar (n p q : ℕ) := (Fin p ⊕ Fin q) × Fin n

/-- Degree one in a vector or covector slot. -/
def mixedSlotWeight {n p q : ℕ} (x : MixedVar n p q) : (Fin p ⊕ Fin q) →₀ ℕ :=
  Finsupp.single x.1 1

/-- The standard action on vector slots and the inverse dual action on covector slots. -/
def mixedPullback {n p q : ℕ} (U : Matrix.SpecialLinearGroup (Fin n) k) :
    MvPolynomial (MixedVar n p q) k →ₐ[k] MvPolynomial (MixedVar n p q) k :=
  MvPolynomial.aeval (fun x ↦ match x.1 with
    | Sum.inl v => ∑ s, C ((U : Matrix (Fin n) (Fin n) k) x.2 s) * X (Sum.inl v, s)
    | Sum.inr c => ∑ s, C (((U⁻¹ : Matrix.SpecialLinearGroup (Fin n) k) :
        Matrix (Fin n) (Fin n) k) s x.2) * X (Sum.inr c, s))

/-- Invariants are actual polynomial identities for all special-linear gauges. -/
def mixedInvariantSpace (n p q : ℕ) : Submodule k (MvPolynomial (MixedVar n p q) k) where
  carrier := {f | ∀ U : Matrix.SpecialLinearGroup (Fin n) k, mixedPullback U f = f}
  zero_mem' := by simp
  add_mem' hf hg U := by simp only [map_add, hf U, hg U]
  smul_mem' c f hf U := by simp only [map_smul, hf U]

/-- The natural pairing of one vector and one covector. -/
def mixedPairing {n p q : ℕ} (v : Fin p) (c : Fin q) : MvPolynomial (MixedVar n p q) k :=
  ∑ r : Fin n, X (Sum.inl v, r) * X (Sum.inr c, r)

/-- A bracket of `n` covariant vector slots, with their order fixed. -/
def mixedVectorDet {n p q : ℕ} (v : Fin n → Fin p) : MvPolynomial (MixedVar n p q) k :=
  Matrix.det (fun r c : Fin n ↦ (X (Sum.inl (v c), r) : MvPolynomial (MixedVar n p q) k))

/-- A bracket of `n` contravariant covector slots, with their order fixed. -/
def mixedCovectorDet {n p q : ℕ} (c : Fin n → Fin q) : MvPolynomial (MixedVar n p q) k :=
  Matrix.det (fun r s : Fin n ↦ (X (Sum.inr (c r), s) : MvPolynomial (MixedVar n p q) k))

/-- An explicit finite product of the three classical contraction types. -/
structure MixedContraction (n p q : ℕ) where
  pairings : List (Fin p × Fin q)
  vectors : List (Fin n → Fin p)
  covectors : List (Fin n → Fin q)

/-- The contraction polynomial, including the empty product. -/
def mixedContractionPolynomial {n p q : ℕ} (D : MixedContraction n p q) :
    MvPolynomial (MixedVar n p q) k :=
  (D.pairings.map (fun x ↦ mixedPairing x.1 x.2)).prod *
    (D.vectors.map mixedVectorDet).prod * (D.covectors.map mixedCovectorDet).prod

/-- Products with total degree one in each slot are the multilinear contractions. -/
def mixedContractionSpan (n p q : ℕ) : Submodule k (MvPolynomial (MixedVar n p q) k) :=
  Submodule.span k {f | ∃ D : MixedContraction n p q, mixedContractionPolynomial D = f ∧
    f.IsWeightedHomogeneous mixedSlotWeight (squarefreeExponent (Fin p ⊕ Fin q))}

/-- Classical mixed-tensor FFT in coordinates. This is a named external input, not a
proved theorem or assumption. We require positive vector-space dimension and retain every
mixed multidegree. The intended application is over an algebraically closed char-0 field.
Reference: Weyl, *The classical groups*; SVdB Section 2, pp. 4--5. -/
def MixedTensorFFTInput (k : Type*) [Field k] : Prop :=
  ∀ n : ℕ, 0 < n → ∀ p q : ℕ,
    mixedInvariantSpace (k := k) n p q ⊓
      weightedHomogeneousSubmodule k mixedSlotWeight (squarefreeExponent (Fin p ⊕ Fin q)) =
        mixedContractionSpan (k := k) n p q

end Quiver.RepSpace.Spanning
