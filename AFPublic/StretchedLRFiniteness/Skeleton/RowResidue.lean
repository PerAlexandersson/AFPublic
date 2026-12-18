/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.ColumnPlaces
public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.ResidueSplitting
public import AFPublic.Shared.RingTheory.Derivation.LogClass
import AFPublic.StretchedLRFiniteness.Skeleton.ColumnConductor
import AFPublic.Shared.LinearAlgebra.Matrix.RowResidue
import AFPublic.Shared.RingTheory.Branch.LocalVelocity
import AFPublic.Shared.RingTheory.DivisorSubring
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # A residue splitting from the logarithm of one column -/

public section

namespace StretchedLRFiniteness.Skeleton

open MvPolynomial Quiver Quiver.RepSpace Quiver.RepSpace.Reduction

variable {Q : Type} [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]
  {a b : Q → ℕ} {F : Type} [Field F]

local notation "Poly" => MvPolynomial (RepVar b) ℂ

open Classical in
/-- For `local-theorem-1` differentiate the kernel row in the divisor field.
The primitive column lets us descend the result using only the original cofactors. -/
theorem residue_of_log [Algebra ℂ F] (τ : AIdx a b ≃ VIdx a b)
    (U ξ : CoordRep ℂ Q a) (hu : AlgebraicIndependent ℚ (arrowCoords a a ℂ U))
    (φ : Poly →+* F) (hC : ∀ c : ℂ, φ (C c) = algebraMap ℂ F c)
    (D : Derivation ℤ Poly Poly) (δ : Derivation ℤ F F)
    (he : ∀ a, δ (φ a) = φ (D a))
    (hx : ∀ i, δ (φ (X i)) = 0) (d : Derivation ℤ ℂ ℂ)
    (hd : ∀ x, δ (algebraMap ℂ F x) = algebraMap ℂ F (d x)) :
    let A := rightSchofieldMatrix τ U
    let J := sourceExtensionBlock τ ξ
    let B := (A.map φ).adjugate
    Irreducible A.det →
    (∀ r, φ r = 0 ↔ A.det ∣ r) → (∀ x : F, ∃ a b, φ b ≠ 0 ∧ φ b * x = φ a) →
    A.map D = J → ∀ j, (fun i ↦ B i j) ≠ 0 →
    ∀ c : ColumnPlace a φ A.det → F, ColumnPlace.Primitive (fun i ↦ B i j) c →
    Derivation.logClass ℂ ColumnPlace.R (ColumnPlace.constants hC) c δ = 0 →
    ResidueSplitting a A J := by
  intro A J B hf hker hφ hD j hj c hc hzero
  obtain ⟨t, hreg⟩ := (Derivation.logClass_eq_zero_iff ℂ _ _ c δ).mp hzero
  have ha : (A.map φ).det = 0 := (φ.map_det _).symm.trans ((hker _).mpr (dvd_refl _))
  let w := B.col j
  obtain ⟨l, hb⟩ := Matrix.adjugate_row (A.map φ) ha j hj
  have hl : l ≠ 0 := fun h ↦ hj (by
    change B.col j = 0
    rw [show B = Matrix.vecMulVec w l from hb, h, Matrix.vecMulVec_zero]
    rfl)
  let M := Matrix.vecMulVec w (fun i ↦ δ (l i) - t * l i)
  have hB : A.adjugate.map φ = B := φ.map_adjugate _
  have hJ : (A.map φ).map δ = J.map φ := by
    rw [← hD]
    exact Matrix.ext fun i j ↦ he _
  obtain ⟨hm, hm'⟩ := Matrix.row_residue (A.map φ) ha w l hj hl hb δ t
  refine ResidueSplitting.of_field hf φ hker hφ M hm ?_ ?_
  · rw [hB, ← hJ]
    exact hm'
  intro P hp hh hP ho
  obtain ⟨R, _, _, _, _, hR, _, _⟩ := φ.exists_divisorSubring hker hφ hP
  let p : ColumnPlace a φ A.det := ⟨P, hp, hh, hP, ho, R, hR⟩
  obtain ⟨hn, hw, hr⟩ := hc p
  have hs := Derivation.local_coefficient_velocity φ hC hφ δ hx d hd P R hR
    (fun x h ↦ Ideal.mem_of_dvd P ((hker x).mp h) hP)
  have hentry (i k) : w i * l k = φ (A.adjugate i k) :=
    congrArg (fun N ↦ N i k) ((show B = Matrix.vecMulVec w l from hb).symm.trans hB.symm)
  intro i k
  apply (hR _).mp
  refine Matrix.row_residue_mem R w l δ (c p) t hn hw hr hs (hreg p) ?_ ?_ i k
  · intro a b z hz
    rw [hentry]
    exact cofactor_conductor τ U hu φ hf hker hφ P hp hh hP ho R hR _
      (fun h ↦ h a b) z hz
  · intro a b
    rw [hentry, he]
    exact (hR _).mpr ⟨1, Ideal.one_notMem P, D (A.adjugate a b), by rw [map_one, one_mul]⟩

end StretchedLRFiniteness.Skeleton
