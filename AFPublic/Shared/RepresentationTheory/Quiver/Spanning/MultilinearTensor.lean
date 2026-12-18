/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.PolarizationCoefficients
public import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.Tactic

/-!
# Tensor coordinates for polynomials linear in each block

## Main declarations

* `multilinearExponentEquiv`: choose one entry in every block.
* `multilinearPolynomialBasis`: the corresponding polynomial monomial basis.
* `multilinearTensorEquiv`: actual multilinear polynomials and tensor products of coordinate spaces.

This is the coordinate-identification prerequisite for worksheet A3 and quiver assembly.
The entry type may depend on the block; thus actual arrow matrix blocks and parallel
arrow labels can be used without padding. Reference: SVdB arXiv:math/9907174v1, Section 2.
-/

@[expose] public section

noncomputable section

namespace Quiver.RepSpace.Spanning

open MvPolynomial
open scoped TensorProduct

variable {k I : Type*} [Field k] [Fintype I] {J : I → Type*} [∀ i, Fintype (J i)]

/-- The arrow or slot label of an individual coordinate. -/
def sigmaBlockWeight (x : Σ i, J i) : I →₀ ℕ := Finsupp.single x.1 1

/-- One exponent in every coordinate block. -/
def assignmentExponent (a : ∀ i, J i) : (Σ i, J i) →₀ ℕ :=
  sigmaExponent (fun i ↦ Finsupp.single (a i) 1)

omit [Fintype I] in
/-- The block degree is the sum of all exponents inside that block. -/
theorem sigmaBlockWeight_apply [Finite I] (e : (Σ i, J i) →₀ ℕ) (i : I) :
    Finsupp.weight sigmaBlockWeight e i = ∑ j : J i, e ⟨i, j⟩ := by
  classical
  let : Fintype I := Fintype.ofFinite I
  calc
    _ = (∑ x : Σ i, J i, e x • Finsupp.single x.1 1) i := by
      simpa only [Finsupp.weight_apply, sigmaBlockWeight] using
        congrArg (fun f : I →₀ ℕ ↦ f i)
          (Finsupp.sum_fintype e (fun x c ↦ c • Finsupp.single x.1 1) (by simp))
    _ = ∑ j : J i, e ⟨i, j⟩ := by
      simp [Finsupp.finsetSum_apply, Fintype.sum_sigma, Finsupp.single_apply]

omit [∀ i, Fintype (J i)] in
/-- An assignment has exactly one coordinate of exponent one in every block. -/
theorem assignmentExponent_degree [∀ i, Finite (J i)] (a : ∀ i, J i) :
    Finsupp.weight sigmaBlockWeight (assignmentExponent a) = squarefreeExponent I := by
  classical
  let : ∀ i, Fintype (J i) := fun i ↦ Fintype.ofFinite (J i)
  ext i
  rw [sigmaBlockWeight_apply]
  simp only [assignmentExponent, sigmaExponent_apply, squarefreeExponent_apply]
  simp

omit [∀ i, Fintype (J i)] in
/-- The one-entry-per-block exponent determines the entry assignment. -/
theorem assignmentExponent_injective :
    Function.Injective (assignmentExponent (I := I) (J := J)) := by
  intro a b hab
  have he := sigmaExponent_injective hab
  funext i
  exact Finsupp.single_left_injective (by decide : (1 : ℕ) ≠ 0)
    (congrFun he i)

omit [∀ i, Fintype (J i)] in
/-- Every squarefree block exponent chooses precisely one entry in each block. -/
theorem assignmentExponent_surjective [∀ i, Finite (J i)] : Function.Surjective
    (fun a : ∀ i, J i ↦ (⟨assignmentExponent a, assignmentExponent_degree a⟩ :
      {e : (Σ i, J i) →₀ ℕ | Finsupp.weight sigmaBlockWeight e = squarefreeExponent I})) := by
  classical
  intro e
  let : ∀ i, Fintype (J i) := fun i ↦ Fintype.ofFinite (J i)
  have hf (i : I) : ∃ j : J i, ∀ x : J i, e.val ⟨i, x⟩ = Finsupp.single j 1 x := by
    let d : J i →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun x ↦ e.val ⟨i, x⟩)
    have hd : d.sum (fun _ n ↦ n) = 1 := by
      rw [Finsupp.sum_fintype _ _ (by simp)]
      have hw := congrArg (fun w : I →₀ ℕ ↦ w i) e.property
      rw [sigmaBlockWeight_apply, squarefreeExponent_apply] at hw
      simpa only [d, Finsupp.coe_equivFunOnFinite_symm] using hw
    obtain ⟨j, hj⟩ := (Finsupp.sum_eq_one_iff d).mp hd
    refine ⟨j, fun x ↦ ?_⟩
    simpa only [d, Finsupp.coe_equivFunOnFinite_symm] using congrArg (fun v ↦ v x) hj
  choose a ha using hf
  refine ⟨a, Subtype.ext ?_⟩
  ext ⟨i, x⟩
  simpa only [assignmentExponent, sigmaExponent_apply] using (ha i x).symm

/-- The monomial indices of the multilinear block space are actual entry assignments. -/
def multilinearExponentEquiv : (∀ i, J i) ≃
    {e : (Σ i, J i) →₀ ℕ | Finsupp.weight sigmaBlockWeight e = squarefreeExponent I} :=
  Equiv.ofBijective (fun a ↦ ⟨assignmentExponent a, assignmentExponent_degree a⟩)
    ⟨fun _ _ h ↦ assignmentExponent_injective (congrArg Subtype.val h),
      assignmentExponent_surjective⟩

/-- A monomial basis of the actual multilinear polynomial submodule. -/
def multilinearPolynomialBasis : Module.Basis (∀ i, J i) k
    (weightedHomogeneousSubmodule k (sigmaBlockWeight (J := J)) (squarefreeExponent I)) :=
  ((basisRestrictSupport k {e : (Σ i, J i) →₀ ℕ |
      Finsupp.weight sigmaBlockWeight e = squarefreeExponent I}).reindex
    (multilinearExponentEquiv (I := I) (J := J)).symm).map
    (LinearEquiv.ofEq _ _
      (weightedHomogeneousSubmodule_eq_finsupp_supported k (sigmaBlockWeight (J := J))
        (squarefreeExponent I)).symm)

/-- A canonical linear equivalence from coordinate tensor products to multilinear polynomials. -/
def multilinearTensorEquiv : (⨂[k] i, J i → k) ≃ₗ[k]
    weightedHomogeneousSubmodule k (sigmaBlockWeight (J := J)) (squarefreeExponent I) :=
  (Basis.piTensorProduct (fun i ↦ Pi.basisFun k (J i))).repr.trans
    (multilinearPolynomialBasis (k := k) (I := I) (J := J)).repr.symm

end Quiver.RepSpace.Spanning
