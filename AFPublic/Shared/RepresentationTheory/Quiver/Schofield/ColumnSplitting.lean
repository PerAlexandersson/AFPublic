/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.ResidueSplitting
public import AFPublic.Shared.LinearAlgebra.Matrix.AdjugateJet
import AFPublic.Shared.LinearAlgebra.Matrix.AdjugateJetFactor
import AFPublic.Shared.LinearAlgebra.Matrix.ColumnJet
import AFPublic.Shared.LinearAlgebra.Matrix.ColumnConductor
import AFPublic.Shared.LinearAlgebra.Matrix.DivisorAdjugate
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-!
# The infinitesimal column line on the determinant divisor

For `local-theorem-1` one scalar correction of the column velocity must
work at every prime in the test. The local generators themselves may
vary. At a node we can use the semilocal normalization for the subring
and its conductor for the submodule.
-/

public section

namespace Quiver.RepSpace

open MvPolynomial Reduction Matrix

variable {Q : Type} [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]
  {a b : Q → ℕ} {F : Type} [Field F]

local notation "Poly" => MvPolynomial (RepVar b) ℂ
local notation "PMat" => Matrix (AIdx a b) (AIdx a b) Poly

open Classical in
/-- The column line admits a first-order trivialization. For each
factorization we can add a single multiple of the column to its
velocity. At each prime an ordinary rescaling then gives a primitive
column and a regular velocity. The submodule controls descent. -/
@[expose] def TrivialColumn (a : Q → ℕ) {b : Q → ℕ}
    (φ : MvPolynomial (RepVar b) ℂ →+* F)
    (A J : Matrix (AIdx a b) (AIdx a b) (MvPolynomial (RepVar b) ℂ)) : Prop :=
  let B := (A.map φ).adjugate
  let D := adjugateJet (A.map φ) (J.map φ)
  ∀ w v l m : AIdx a b → F, w ≠ 0 → l ≠ 0 → B = vecMulVec w l →
    D = vecMulVec v l + vecMulVec w m →
    ∃ t : F, ∀ P : Ideal (MvPolynomial (RepVar b) ℂ), P.IsPrime → P.height ≤ 2 →
      A.det ∈ P →
      (∃ W : CoordRep ℂ Q b, IsSemistable (coordLeftEulerWeight a) W ∧
        P ≤ RingHom.ker (eval (arrowCoords b b ℂ W))) →
      ∃ (S : Subring F) (C : Submodule S F) (c : F), c ≠ 0 ∧
        (∀ y ∈ C, ∃ u ∉ P, ∃ x, φ u * y = φ x) ∧
        (∀ i j, B i j ∈ C) ∧ (∀ i j, D i j ∈ C) ∧
        (∀ i, (c • w) i ∈ S) ∧ (∀ i, (c • (v + t • w)) i ∈ S) ∧
        ∃ r : AIdx a b → S, ∑ i, (r i : F) * (c • w) i = 1

open Classical in
/-- A trivialized column variation supplies an entrywise regular
matrix by taking the product of the column with the row velocity. -/
theorem TrivialColumn.residue {A J : PMat} (hf : Irreducible A.det)
    (φ : Poly →+* F) (hker : ∀ r, φ r = 0 ↔ A.det ∣ r)
    (hφ : ∀ x : F, ∃ a b, φ b ≠ 0 ∧ φ b * x = φ a)
    (ht : ∃ c : ℂ, (A.adjugate * J).trace = c • A.det)
    (h : TrivialColumn a φ A J) : ResidueSplitting a A J := by
  let X := A.map φ
  let B := X.adjugate
  let D := adjugateJet X (J.map φ)
  have he : A.adjugate.map φ = B := φ.map_adjugate _
  have hx : X.det = 0 := (φ.map_det _).symm.trans ((hker _).mpr (dvd_refl _))
  have hz : (B * J.map φ).trace = 0 := by
    obtain ⟨c, hc⟩ := ht
    have hh := congrArg φ hc
    rw [AddMonoidHom.map_trace, Matrix.map_mul, he, smul_eq_C_mul, map_mul,
      (hker A.det).mpr (dvd_refl _), mul_zero] at hh
    exact hh
  have hd := adjugateJet_equations X (J.map φ) hz
  obtain ⟨w, v, l, m, hw, hl, hB, hD⟩ := exists_adjugate_jet_factor X (J.map φ) D hx
    (map_adjugate_ne_zero_of_irreducible A hf φ hker) hd.1
  obtain ⟨t, hreg⟩ := h w v l m hw hl hB hD
  let V := v + t • w
  let M := m - t • l
  have hD' : D = vecMulVec V l + vecMulVec w M := by
    rw [hD]
    ext i j
    simp only [V, M, Matrix.add_apply, vecMulVec_apply, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul]
    ring
  have ha : X * B = 0 := by rw [show B = X.adjugate from rfl, mul_adjugate, hx, zero_smul]
  have hb : B * X = 0 := by rw [show B = X.adjugate from rfl, adjugate_mul, hx, zero_smul]
  obtain ⟨h₁, h₂⟩ := columnJet_equations X (J.map φ) B D w V l M hw hl hB hD' ha hb hd.2
  apply ResidueSplitting.of_field hf φ hker hφ (vecMulVec w M) h₁ (by rw [he]; exact h₂)
  intro P hp hP hA hO i j
  obtain ⟨S, C, c, hc, hdes, hBC, hDC, hwS, hvS, hprim⟩ := hreg P hp hP hA hO
  apply hdes
  have hr (x y : AIdx a b → F) : vecMulVec (c • x) (c⁻¹ • y) = vecMulVec x y := by
    rw [smul_vecMulVec, vecMulVec_smul, smul_inv_smul₀ hc]
  have heB : B = vecMulVec (c • w) (c⁻¹ • l) := hB.trans (hr _ _).symm
  have heD : D = vecMulVec (c • V) (c⁻¹ • l) + vecMulVec (c • w) (c⁻¹ • M) := by
    rw [hr, hr, hD']
  rw [columnJet_rescale hc rfl rfl hB hD' heB heD]
  exact columnJet_conductor S C B D _ _ _ _ heB heD hBC hDC hwS hvS hprim i j

end Quiver.RepSpace
