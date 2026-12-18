/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.LinearAlgebra.Matrix.AdjugateJet
public import Mathlib.RingTheory.Derivation.Basic
import TauCeti.Algebra.DualNumber.Polynomial

/-! # Derivations of determinants and adjugates -/

public section

namespace Matrix

open Polynomial

variable {R S I : Type*} [CommRing R] [CommRing S]

private def derivationDual (δ : Derivation ℤ R R) (φ : R →+* S) : R →+* DualNumber S where
  toFun x := ⟨φ x, φ (δ x)⟩
  map_zero' := by apply TrivSqZeroExt.ext <;> simp
  map_one' := by apply TrivSqZeroExt.ext <;> simp
  map_add' x y := by
    apply TrivSqZeroExt.ext
    · exact map_add φ x y
    · change φ (δ (x + y)) = φ (δ x) + φ (δ y)
      simp
  map_mul' x y := by
    apply TrivSqZeroExt.ext
    · exact map_mul φ x y
    · change φ (δ (x * y)) = φ x * φ (δ y) + φ (δ x) * φ y
      simp [smul_eq_mul, mul_comm]

private noncomputable def derivationLine (δ : Derivation ℤ R R) (A : Matrix I I R)
    (φ : R →+* S) : Matrix I I S[X] :=
  (A.map φ).map C + (X : S[X]) • ((A.map δ).map φ).map C

private theorem map_derivationLine_dual (δ : Derivation ℤ R R) (A : Matrix I I R)
    (φ : R →+* S) :
    (derivationLine δ A φ).map (aeval (DualNumber.eps : DualNumber S)) =
      A.map (derivationDual δ φ) := by
  refine Matrix.ext fun i j ↦ ?_
  apply TrivSqZeroExt.ext
  · change (aeval (DualNumber.eps : DualNumber S) (derivationLine δ A φ i j)).fst = φ (A i j)
    rw [DualNumber.fst_aeval_eps]
    change (derivationLine δ A φ i j).coeff 0 = φ (A i j)
    simp [derivationLine, smul_eq_mul]
  · change (aeval (DualNumber.eps : DualNumber S) (derivationLine δ A φ i j)).snd =
      φ (δ (A i j))
    rw [DualNumber.snd_aeval_eps]
    change (derivationLine δ A φ i j).coeff 1 = φ (δ (A i j))
    simp [derivationLine, smul_eq_mul]

private theorem snd_eval_eps (p : S[X]) :
    (aeval (DualNumber.eps : DualNumber S) p).snd = (derivative p).eval 0 := by
  simp [← coeff_zero_eq_eval_zero, coeff_derivative]

variable [Fintype I] [DecidableEq I]

/-- Jacobi's formula for a ring derivation, evaluated on the entries of a matrix. -/
theorem derivation_det (δ : Derivation ℤ R R) (A : Matrix I I R) :
    δ A.det = (A.adjugate * A.map δ).trace := by
  let M := derivationLine δ A (RingHom.id R)
  let ε := evalRingHom (0 : R)
  let η : R[X] →ₐ[R] DualNumber R := aeval (DualNumber.eps : DualNumber R)
  let ψ := derivationDual δ (RingHom.id R)
  have he : M.map η = A.map ψ := map_derivationLine_dual δ A (RingHom.id R)
  have hdet : η M.det = ψ A.det := by
    calc
      _ = (M.map η).det := η.map_det _
      _ = (A.map ψ).det := congrArg Matrix.det he
      _ = _ := (ψ.map_det _).symm
  have hd := congrArg (TrivSqZeroExt.snd : DualNumber R → R) hdet
  change (aeval (DualNumber.eps : DualNumber R) M.det).snd = δ A.det at hd
  rw [snd_eval_eps] at hd
  have hM : M.map ε = A := by
    refine Matrix.ext fun i j ↦ ?_
    simp [M, derivationLine, ε, smul_eq_mul]
  have hJ : (M.map derivative).map ε = A.map δ := by
    refine Matrix.ext fun i j ↦ ?_
    simp [M, derivationLine, ε, smul_eq_mul, derivative_mul]
  have hA : M.adjugate.map ε = A.adjugate := by
    rw [← hM]
    exact ε.map_adjugate M
  rw [← hd]
  change ε (derivative M.det) = _
  rw [PolynomialResolvent.derivative_det_eq_trace, AddMonoidHom.map_trace, Matrix.map_mul, hA, hJ]

/-- Specialization of the derivation of the adjugate is the adjugate jet
in the specialized direction. -/
theorem map_derivation_adjugate {F : Type*} [Field F] (δ : Derivation ℤ R R)
    (A : Matrix I I R) (φ : R →+* F) :
    (A.adjugate.map δ).map φ = adjugateJet (A.map φ) ((A.map δ).map φ) := by
  let M := derivationLine δ A φ
  let η : F[X] →ₐ[F] DualNumber F := aeval (DualNumber.eps : DualNumber F)
  let ψ := derivationDual δ φ
  have he : M.map η = A.map ψ := map_derivationLine_dual δ A φ
  have hmap : M.adjugate.map η = A.adjugate.map ψ := by
    calc
      _ = (M.map η).adjugate := η.map_adjugate _
      _ = (A.map ψ).adjugate := congrArg Matrix.adjugate he
      _ = _ := (ψ.map_adjugate _).symm
  refine Matrix.ext fun i j ↦ ?_
  have h := congrArg (fun N : Matrix I I (DualNumber F) ↦ (N i j).snd) hmap
  change (aeval (DualNumber.eps : DualNumber F) (M.adjugate i j)).snd =
    φ (δ (A.adjugate i j)) at h
  rw [snd_eval_eps] at h
  exact h.symm

end Matrix
