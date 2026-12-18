/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.NumericalThreeDimensions
public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.ScalarHom
public import AFPublic.Shared.RepresentationTheory.Quiver.SemiInvariant.PrimeFactor
import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.GaugeBaseChange
import Mathlib.Algebra.CharZero.Infinite

/-!
# Source sections in a moving frame

Changing the frame multiplies every source section by the same character value.
-/

public section

namespace StretchedLRFiniteness.Skeleton

open Quiver Quiver.RepSpace MvPolynomial

variable {Q : FiniteAcyclicQuiver} {a c : Q.Vertex → ℕ}
  {L : Type} [Field L] [Algebra ℂ L]

local notation "R" => ChartDiagonalField ℂ a c
local notation "P" => MvPolynomial (AIdx c a) R
local notation "Ω" => FractionRing P
local notation "ρ" => algebraMap P Ω

/-- In a moving frame, source evaluations differ from the diagonal evaluations
by the common value of the source character. -/
theorem exists_frame_scalar [Algebra R L] (φ : Ω →ₐ[ℂ] L)
    (hφ : ∀ r : R, algebraMap R L r = φ (ρ (C r)))
    (U : ∀ i, Matrix.GeneralLinearGroup (Fin (a i)) L) :
    let A := extendRep L (diagonalSubrep a c)
    let x := inverseGaugeCoords a (linearGaugeOfMatrices U) (arrowCoords a a L A)
    ∃ u : L, ∀ f ∈ semiInvariants ℂ a (eulerWeightRight (a + c)),
      aeval x f = u * φ (ρ (C (aeval (diagonalSource ℂ a c) f))) := by
  intro A x
  let d := diagonalSource ℂ a c
  let y := arrowCoords a a L A
  let g := linearGaugeOfMatrices U
  have hy (i : RepVar a) : y i = algebraMap R L (d i) := by
    rcases i with ⟨⟨i, j, e⟩, r, s⟩
    change LinearMap.toMatrix' (extendRep L (diagonalSubrep a c) i j e) r s = _
    rw [toMatrix'_extendRep, Matrix.map_apply]
    change algebraMap R L (arrowCoords a a R (diagonalSubrep a c) ⟨⟨i, j, e⟩, r, s⟩) = _
    rw [diagonalSubrep, LinearEquiv.apply_symm_apply]
  have ht (z : ℂ) : algebraMap R L (algebraMap ℂ R z) = algebraMap ℂ L z := by
    rw [hφ, ← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply ℂ R P,
      ← IsScalarTower.algebraMap_apply ℂ P Ω, AlgHom.commutes]
  have he : (aeval y : MvPolynomial (RepVar a) ℂ →ₐ[ℂ] L).toRingHom =
      (algebraMap R L).comp (aeval d).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro z
      change aeval y (C z) = algebraMap R L (aeval d (C z))
      simpa only [aeval_C] using (ht z).symm
    · intro i
      change aeval y (X i : MvPolynomial (RepVar a) ℂ) =
        algebraMap R L (aeval d (X i : MvPolynomial (RepVar a) ℂ))
      simpa only [aeval_X] using hy i
  refine ⟨(weightCharacter (eulerWeightRight (a + c)) g : L), ?_⟩
  intro f hf
  have hsemi := Spanning.map_mem_semiInvariants (K := L) hf
  have h := congrArg (eval y) ((mem_semiInvariants _ _).mp hsemi g)
  rw [eval_polynomialGaugePullback, smul_eq_C_mul, map_mul, eval_C] at h
  have hg : aeval x f = (weightCharacter (eulerWeightRight (a + c)) g : L) * aeval y f := by
    simpa only [eval_map, ← aeval_def] using h
  rw [hg, show aeval y f = algebraMap R L (aeval d f) from DFunLike.congr_fun he f, hφ]

/-- A sincere source with negative self-Euler form has an arrow coordinate. -/
theorem nonempty_repVar_of_reduced (p : Pair) (hp : p.IsReduced) :
    Nonempty (RepVar p.source) := by
  by_contra hn
  have hc (i j : p.quiver.Vertex) : Fintype.card (i ⟶ j) = 0 := by
    apply Fintype.card_eq_zero_iff.mpr
    exact ⟨fun e => hn ⟨⟨⟨i, j, e⟩, ⟨0, hp.2.1 j⟩, ⟨0, hp.2.1 i⟩⟩⟩⟩
  have hnonneg : (0 : ℤ) ≤ ∑ i : p.quiver.Vertex, (p.source i : ℤ) * (p.source i : ℤ) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  have hneg := hp.1.2.2.2.1
  simp [srcDeg, eulerForm, hc] at hneg
  lia

end StretchedLRFiniteness.Skeleton
