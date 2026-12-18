/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.BoundaryCharacters
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Tactic
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! # Divisibility detected by scalar specializations -/

public section

noncomputable section

open scoped TensorProduct
open Module

namespace MvPolynomial

variable {k A J : Type*} [Field k] [CommRing A] [Algebra k A]

/-- Scalar evaluations which separate A also separate its tensor product with every
k-vector space. The coordinate argument only uses finite tensor sums. -/
theorem tensor_eq_zero_of_scalar_specializations {B : Type*} [AddCommGroup B] [Module k B]
    (ev : J → A →ₐ[k] k) (hsep : ∀ a : A, (∀ j, ev j a = 0) → a = 0)
    (t : A ⊗[k] B)
    (ht : ∀ j, TensorProduct.lid k B
      (TensorProduct.map (ev j).toLinearMap LinearMap.id t) = 0) : t = 0 := by
  classical
  let b := Basis.ofVectorSpace k B
  let C := TensorProduct.equivFinsuppOfBasisRight (M := A) b
  refine C.injective (Finsupp.ext fun i ↦ ?_)
  change C t i = 0
  refine hsep _ fun j ↦ ?_
  have hcomm (u : A ⊗[k] B) : ev j (C u i) = b.repr
      (TensorProduct.lid k B (TensorProduct.map (ev j).toLinearMap LinearMap.id u)) i := by
    induction u using TensorProduct.inductionOn with
    | tmul a x =>
      simp [C, Algebra.smul_def, mul_comm]
    | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]
  rw [hcomm, ht]
  simp

/-- Divisibility by a polynomial over the base field is detected after any family of
coefficient specializations which separates the coefficient algebra. -/
theorem dvd_of_scalar_specializations {σ : Type*}
    (ev : J → A →ₐ[k] k) (hsep : ∀ a : A, (∀ j, ev j a = 0) → a = 0)
    (p : MvPolynomial σ k) (F : MvPolynomial σ A)
    (hdiv : ∀ j, p ∣ F.map (ev j).toRingHom) : p.map (algebraMap k A) ∣ F := by
  classical
  let I : Ideal (MvPolynomial σ k) := Ideal.span {p}
  let B := MvPolynomial σ k ⧸ I
  let π : MvPolynomial σ k →ₐ[k] B := Ideal.Quotient.mkₐ k I
  let E := MvPolynomial.algebraTensorAlgEquiv (σ := σ) k A
  let y := E.symm F
  let f := Algebra.TensorProduct.map (AlgHom.id k A) π
  have hspec (j : J) (u : A ⊗[k] MvPolynomial σ k) :
      TensorProduct.lid k B (TensorProduct.map (ev j).toLinearMap LinearMap.id (f u)) =
        π ((E u).map (ev j).toRingHom) := by
    induction u using TensorProduct.inductionOn with
    | tmul a q =>
      simp [f, E, MvPolynomial.map_map, MvPolynomial.map_id, Algebra.smul_def]
    | add x y hx hy => simp only [map_add, hx, hy]
  have hzero : f y = 0 := by
    refine tensor_eq_zero_of_scalar_specializations ev hsep _ fun j ↦ ?_
    rw [hspec]
    have hmem : F.map (ev j).toRingHom ∈ I := Ideal.mem_span_singleton.mpr (hdiv j)
    have hq : π (F.map (ev j).toRingHom) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    simpa only [y, AlgEquiv.apply_symm_apply] using hq
  let L : Ideal (A ⊗[k] MvPolynomial σ k) :=
    I.map (Algebra.TensorProduct.includeRight (R := k) (A := A))
  let Q := Algebra.TensorProduct.tensorQuotientEquiv (R := k) k (MvPolynomial σ k) A I
  have hquot (u : A ⊗[k] MvPolynomial σ k) : Q (f u) = Ideal.Quotient.mk L u := by
    induction u using TensorProduct.inductionOn with
    | tmul a q => rfl
    | add x y hx hy => simp only [map_add, hx, hy]
  have hmem : y ∈ L :=
    Ideal.Quotient.eq_zero_iff_mem.mp (by rw [← hquot, hzero, map_zero])
  change y ∈ (Ideal.span {p}).map
    (Algebra.TensorProduct.includeRight (R := k) (A := A)) at hmem
  rw [Ideal.map_span, Set.image_singleton] at hmem
  have hd := map_dvd E (Ideal.mem_span_singleton.mp hmem)
  simpa [E, y] using hd

end MvPolynomial

namespace Quiver.RepSpace.Reduction

variable {k Q : Type} [Field k] [Infinite k] [Fintype Q] [Quiver.{0} Q]
variable [∀ i j : Q, Fintype (i ⟶ j)]

omit [∀ i j : Q, Fintype (i ⟶ j)] in
/-- The gauge-coordinate evaluations separate all scalar extensions of principal ideals. -/
theorem gaugeSpecializationDivisibilityInput (b : Q → ℕ) :
    GaugeSpecializationDivisibilityInput (k := k) b := by
  classical
  let _ : Algebra k (GaugeRing k b) := (gaugeBaseMap (k := k) b).toAlgebra
  let J := {x : GaugeVar b → k // MvPolynomial.eval x (genericGaugeDenom (k := k) b) ≠ 0}
  let ev (j : J) : GaugeRing k b →ₐ[k] k :=
    { toRingHom := gaugeRingEval j.val j.property
      commutes' c := by
        change gaugeRingEval j.val j.property (gaugeBaseMap b c) = c
        exact RingHom.congr_fun (gaugeRingEval_comp_C j.val j.property) c }
  have hsep : ∀ a : GaugeRing k b, (∀ j, ev j a = 0) → a = 0 := by
    intro a ha
    apply gaugeRing_ext
    intro x hx
    rw [map_zero]
    change ev ⟨x, hx⟩ a = 0
    exact ha ⟨x, hx⟩
  intro p F _ hF
  exact MvPolynomial.dvd_of_scalar_specializations ev hsep p F
    (fun j ↦ hF j.val j.property)

/-- The boundary-character input is now proved from the actual gauge-invariant open. -/
theorem boundarySemiInvariantCharacterInput [IsAlgClosed k]
    {b : Q → ℕ} {ψ : Q → ℤ} (O : EulerPresentingOpen (k := k) b ψ) :
    BoundarySemiInvariantCharacterInput b ψ O :=
  boundarySemiInvariantCharacterInput_of_specialization O (gaugeSpecializationDivisibilityInput b)

end Quiver.RepSpace.Reduction
