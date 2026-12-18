/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/

module

public import AFPublic.Shared.RepresentationTheory.GL.MatrixPolynomialCauchy
import TauCeti.RepresentationTheory.ClassicalGroups.UnitaryTrick
import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Rationality
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic
public import TauCeti.RepresentationTheory.ClassicalGroups.Rational

/-! # Inverse transpose and the actual contragredient representation -/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

open Matrix MvPolynomial

namespace TauCeti

open TauCeti.Matrix.GeneralLinearGroup

private theorem polynomial_comp_mem_rationalFunctions {n : ℕ}
    (f : GL (Fin n) ℂ → GL (Fin n) ℂ)
    (hf : ∀ i j, (fun g ↦ (f g : Matrix (Fin n) (Fin n) ℂ) i j) ∈ rationalFunctions ℂ n)
    (P : MvPolynomial (Fin n × Fin n) ℂ) :
    (fun g ↦ eval (fun p ↦ (f g : Matrix (Fin n) (Fin n) ℂ) p.1 p.2) P) ∈
      rationalFunctions ℂ n := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    simpa only [eval_C, Pi.algebraMap_def, Algebra.algebraMap_self, RingHom.id_apply] using
      (rationalFunctions ℂ n).algebraMap_mem c
  | add P Q hP hQ =>
    simpa only [eval_add, Pi.add_def] using (rationalFunctions ℂ n).add_mem hP hQ
  | mul_X P p hP =>
    simpa only [eval_mul, eval_X, Pi.mul_def] using
      (rationalFunctions ℂ n).mul_mem hP (hf p.1 p.2)

private theorem rational_comp_mem_rationalFunctions {n : ℕ}
    (f : GL (Fin n) ℂ → GL (Fin n) ℂ)
    (hf : ∀ i j, (fun g ↦ (f g : Matrix (Fin n) (Fin n) ℂ) i j) ∈ rationalFunctions ℂ n)
    (hd : (fun g ↦ (f g : Matrix (Fin n) (Fin n) ℂ).det⁻¹) ∈ rationalFunctions ℂ n)
    {F : GL (Fin n) ℂ → ℂ} (hF : F ∈ rationalFunctions ℂ n) :
    (fun g ↦ F (f g)) ∈ rationalFunctions ℂ n := by
  obtain ⟨P, m, hP⟩ := mem_rationalFunctions_iff_inv.mp hF
  have he : (fun g ↦ F (f g)) = (fun g ↦ (f g : Matrix (Fin n) (Fin n) ℂ).det⁻¹) ^ m *
      (fun g ↦ eval (fun p ↦ (f g : Matrix (Fin n) (Fin n) ℂ) p.1 p.2) P) := by
    funext g
    simp only [Pi.mul_apply, Pi.pow_apply, ← inv_pow, hP]
  rw [he]
  exact (rationalFunctions ℂ n).mul_mem ((rationalFunctions ℂ n).pow_mem hd m)
    (polynomial_comp_mem_rationalFunctions f hf P)

private theorem det_inv_GL {n : ℕ} (g : GL (Fin n) ℂ) :
    ((g⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ).det =
      (g : Matrix (Fin n) (Fin n) ℂ).det⁻¹ := by
  simp only [← GeneralLinearGroup.val_det_apply, map_inv, Units.val_inv_eq_inv_val]

private theorem rationalFunctions_comp_inv {n : ℕ} {F : GL (Fin n) ℂ → ℂ}
    (hF : F ∈ rationalFunctions ℂ n) : (fun g ↦ F g⁻¹) ∈ rationalFunctions ℂ n := by
  apply rational_comp_mem_rationalFunctions (fun g ↦ g⁻¹)
    (fun i j ↦ entry_inv_mem_rationalFunctions i j) ?_ hF
  simpa only [det_inv_GL, inv_inv] using
    (polynomialFunctions_le_rationalFunctions (k := ℂ) (n := n) det_mem_polynomialFunctions)

private theorem rationalFunctions_comp_inverseTranspose {n : ℕ} {F : GL (Fin n) ℂ → ℂ}
    (hF : F ∈ rationalFunctions ℂ n) :
    (fun g ↦ F (inverseTransposeGL n g)) ∈ rationalFunctions ℂ n := by
  apply rational_comp_mem_rationalFunctions (inverseTransposeGL n) ?_ ?_ hF
  · intro i j
    simpa only [coe_inverseTransposeGL, transpose_apply] using
      (entry_inv_mem_rationalFunctions (k := ℂ) j i)
  · simpa only [coe_inverseTransposeGL, det_transpose, det_inv_GL, inv_inv] using
      (polynomialFunctions_le_rationalFunctions (k := ℂ) (n := n) det_mem_polynomialFunctions)

variable {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
variable {ρ : Representation ℂ (GL (Fin n) ℂ) V}

/-- Inverse transpose preserves the rationality of the actual matrix coefficients. -/
theorem IsRationalRep.comp_inverseTransposeGL (hρ : IsRationalRep ρ) :
    IsRationalRep (ρ.comp (inverseTransposeGL n).toMonoidHom) := by
  have := hρ.finite
  let b := Module.finBasis ℂ V
  apply (isRationalRep_iff_forall_mem_rationalFunctions b).mpr
  intro i j
  exact rationalFunctions_comp_inverseTranspose
    ((isRationalRep_iff_forall_mem_rationalFunctions b).mp hρ i j)

/-- Matrix coefficients of the dual are original coefficients composed with inversion. -/
theorem IsRationalRep.dual (hρ : IsRationalRep ρ) : IsRationalRep ρ.dual := by
  have := hρ.finite
  apply isRationalRep_iff_forall_dual_apply_mem_rationalFunctions.mpr
  intro F f
  obtain ⟨v, rfl⟩ := (Module.evalEquiv ℂ V).surjective F
  change (fun g ↦ f (ρ g⁻¹ v)) ∈ rationalFunctions ℂ n
  exact rationalFunctions_comp_inv (hρ.dual_apply_mem_rationalFunctions f v)

/-- On diagonal matrices inverse transpose is just inversion. -/
theorem inverseTransposeGL_diagGL (t : Fin n → ℂˣ) :
    inverseTransposeGL n (diagGL t) = (diagGL t)⁻¹ := by
  apply Units.ext
  rw [coe_inverseTransposeGL, ← map_inv diagGL t]
  simp only [diagGL_coe, diagonal_transpose]

/-- Rational GL representations identify inverse-transpose restriction with the dual.
This includes zero-dimensional carriers and rank zero. -/
theorem nonempty_equiv_inverseTranspose_dual (hρ : IsRationalRep ρ) :
    Nonempty (Representation.Equiv (ρ.comp (inverseTransposeGL n).toMonoidHom) ρ.dual) := by
  have := hρ.finite
  apply IsRationalRep.nonempty_equiv_of_forall_character_diagGL_eq
    hρ.comp_inverseTransposeGL hρ.dual
  intro t
  change ρ.character (inverseTransposeGL n (diagGL t)) = ρ.dual.character (diagGL t)
  rw [inverseTransposeGL_diagGL, Representation.char_dual]

/-- The arrow Cauchy summand with the head's actual dual representation. -/
abbrev cauchyDualShapeRep (m n : ℕ) {d : ℕ} (lam : d.Partition) :=
  (weylRepOfShape ℂ m (YoungDiagram.ofPartition lam)).dual.externalTensor
    (weylRepOfShape ℂ n (YoungDiagram.ofPartition lam))

/-- The inverse-gauge Cauchy summand is equivariantly the head dual and the tail module. -/
theorem nonempty_equiv_cauchyShape_inverseGauge (m n : ℕ) {d : ℕ} (lam : d.Partition) :
    Nonempty (Representation.Equiv
      ((cauchyShapeRep m n lam).comp (matrixInverseGaugeHom m n))
      (cauchyDualShapeRep m n lam)) := by
  obtain ⟨E⟩ := nonempty_equiv_inverseTranspose_dual
    (isPolynomialRep_weylRepOfShape m (YoungDiagram.ofPartition lam)).isRationalRep
  let F := E.externalTensor
    (Representation.Equiv.refl (weylRepOfShape ℂ n (YoungDiagram.ofPartition lam)))
  refine ⟨.mk F.toLinearEquiv (fun g ↦ ?_)⟩
  have h := F.isIntertwining' g
  simpa only [cauchyShapeRep, matrixInverseGaugeHom, MonoidHom.comp_apply,
    MonoidHom.coe_prodMap, Prod.map_fst, Prod.map_snd, MonoidHom.id_apply,
    Representation.externalTensor_apply] using h

end TauCeti
