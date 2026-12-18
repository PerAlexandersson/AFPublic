/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.SymmetricFunctions.LittlewoodRichardson.StretchDefs
public import Mathlib.Basic.Complex.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.NumericalReduction
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.Connectivity
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.EulerBookkeeping
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.GraphBounds
public import AFPublic.Shared.RepresentationTheory.Quiver.SemiInvariant.WeightSpaces
import AFPublic.Shared.RepresentationTheory.Quiver.SemiInvariant.PrimeOrder
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# The explicit local-quiver slice input and the large-degree obstruction

## Main declarations

* `localQuiver_cycleDimension_le_lrDim`: the unproved numerical Luna-slice proposition.
* `RepeatedFactorNumerics`: the data needed by the elementary reduction bound.
* `repeatedFactorNumerics_bound`: the conditional companion `reduction-theorem-2` bound.
* `SquaredFactorHasRepeatedNumerics`: the separate polystable-realization input.
* `no_squared_factor_of_large_degree`: the conditional squarefreeness consequence.

The slice proposition is not asserted. Neither is the passage from effective weights to
polystable decompositions, which is absent from the coordinate API. The latter is kept
separate: it must not be hidden in, or attributed to, Luna's theorem. The Fulton degree-zero
consequence and the multiplicity estimate are recorded in the numerical certificate.
Source: companion `reduction-theorem-2` and `reduction-squarefreeness-of-unit-sections`.
-/

@[expose] public section

noncomputable section

namespace Quiver.RepSpace.Reduction

open LittlewoodRichardson

variable {Q : Type} [Fintype Q] [Quiver Q] [∀ i j : Q, Fintype (i ⟶ j)]

/-- The positive Euler character on target representations. -/
def leftEulerWeight (a : Q → ℕ) (v : Q) : ℤ := by
  classical
  exact eulerForm Q (fun i ↦ (a i : ℤ)) (Pi.single v 1)

/-- Nonisomorphism is expressed by the absence of an intertwining vertexwise equivalence. -/
def FactorsPairwiseNonisomorphic {I : Type} (u : I → Q → ℕ)
    (U : ∀ i, CoordRep ℂ Q (u i)) : Prop :=
  ∀ i j, i ≠ j → ¬ ∃ e : ∀ v, (Fin (u i v) → ℂ) ≃ₗ[ℂ] (Fin (u j v) → ℂ),
    ∀ v w (a : v ⟶ w),
      (U j v w a).comp (e v).toLinearMap = (e w).toLinearMap.comp (U i v w a)

/-- The actual Ext-arrow multiplicities of a coordinate family. -/
def extArrows {I : Type} {u : I → Q → ℕ} (U : ∀ i, CoordRep ℂ Q (u i))
    (i j : I) : ℤ := Module.finrank ℂ (extSpace (U i) (U j))

/-- Realization of the reciprocal circle ray by an ordinary LR triple. -/
def ReciprocalLRRealization (a b : Q → ℕ) (lam mu nu : YoungDiagram) : Prop :=
  ∀ N : ℕ, 1 ≤ N → lrStretch lam.transpose mu.transpose nu.transpose N =
    circ ℂ (N • a) b

/-- The precise numerical consequence required from the étale local-quiver slice.
This definition supplies no proof of the proposition. -/
def localQuiver_cycleDimension_le_lrDim : Prop :=
  ∀ (I : Type) (inst : Fintype I), letI := inst
    ∀ (a : Q → ℕ) (u : I → Q → ℕ)
    (U : ∀ i, CoordRep ℂ Q (u i)) (lam mu nu : YoungDiagram),
    Nonempty I → (∀ i, u i ≠ 0) →
    FactorsPairwiseNonisomorphic u U →
    (∀ i, IsDimensionStable (leftEulerWeight a) (U i)) →
    (∀ i, weight (leftEulerWeight a) (u i) = 0) →
    CutStronglyConnected (fun i j ↦ 0 < extArrows U i j) →
    ReciprocalLRRealization a (fun v ↦ ∑ i, u i v) lam mu nu →
    cycleDimension (extArrows U) ≤ (lrDim lam.transpose mu.transpose nu.transpose : ℤ)

/-- All nongeneric data of a repeated-factor numerical reduction, with every input visible.
The Hom condition is Schur's lemma for the stable nonisomorphic factors. -/
structure RepeatedFactorNumerics (a b : Q → ℕ) where
  Index : Type
  indexFintype : Fintype Index
  index_nonempty : Nonempty Index
  u : Index → Q → ℕ
  U : ∀ i, CoordRep ℂ Q (u i)
  dim_nonzero : ∀ i, u i ≠ 0
  nonisomorphic : FactorsPairwiseNonisomorphic u U
  stable : ∀ i, IsDimensionStable (leftEulerWeight a) (U i)
  weight_zero : ∀ i, weight (leftEulerWeight a) (u i) = 0
  connected : letI := indexFintype
    CutStronglyConnected (fun i j ↦ 0 < extArrows U i j)
  hom_delta : letI : DecidableEq Index := Classical.decEq Index
    ∀ i j, (Module.finrank ℂ (homSpace (U i) (U j)) : ℤ) =
    if i = j then 1 else 0
  mult : Index → ℤ
  maxMult : ℤ
  mult_bound : ∀ i, 0 ≤ mult i ∧ mult i ≤ maxMult
  repeated : 2 ≤ maxMult
  max_attained : ∃ i, mult i = maxMult
  total : letI := indexFintype
    (fun v ↦ (b v : ℤ)) = fun v ↦ ∑ i, mult i * (u i v : ℤ)
  lam : YoungDiagram
  mu : YoungDiagram
  nu : YoungDiagram
  realization : letI := indexFintype
    ReciprocalLRRealization a (fun v ↦ ∑ i, u i v) lam mu nu
  coefficient_pos : 0 < lrStretch lam.transpose mu.transpose nu.transpose 1
  multiplicity_bound : maxMult ≤ (circ ℂ a b : ℤ) -
    lrStretch lam.transpose mu.transpose nu.transpose 1 + 1
  fulton : lrStretch lam.transpose mu.transpose nu.transpose 1 = 1 →
    lrDim lam.transpose mu.transpose nu.transpose = 0

/-- Every smaller positive ordinary LR coefficient has degree at most `D`. -/
def SmallerLRDegreeBound (k D : ℕ) : Prop :=
  ∀ lam mu nu : YoungDiagram, 0 < lrStretch lam mu nu 1 →
    lrStretch lam mu nu 1 < k → lrDim lam mu nu ≤ D

/-- The local-quiver bound, conditional only on the displayed certificate and slice proposition. -/
theorem repeatedFactorNumerics_bound {a b : Q → ℕ} (F : RepeatedFactorNumerics a b)
    (hslice : localQuiver_cycleDimension_le_lrDim (Q := Q)) {D : ℕ}
    (hsmall : SmallerLRDegreeBound (circ ℂ a b) D)
    (hq : eulerForm Q (fun v ↦ (b v : ℤ)) (fun v ↦ (b v : ℤ)) < 0) :
    1 - eulerForm Q (fun v ↦ (b v : ℤ)) (fun v ↦ (b v : ℤ)) ≤
      1 + ((circ ℂ a b : ℤ) - 1) ^ 2 * ((D : ℤ) - 1) := by
  classical
  let := F.indexFintype
  have he : ∀ i j, eulerForm Q (fun v ↦ (F.u i v : ℤ))
      (fun v ↦ (F.u j v : ℤ)) = (if i = j then 1 else 0) - extArrows F.U i j := by
    intro i j
    have h := finrank_homSpace_sub_finrank_extSpace (F.U i) (F.U j)
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, F.hom_delta] at h
    exact h.symm
  have hEuler := eulerForm_weighted_sum (fun i v ↦ (F.u i v : ℤ))
    (extArrows F.U) F.mult he
  rw [← F.total] at hEuler
  have hs := hslice F.Index F.indexFintype a F.u F.U F.lam F.mu F.nu
    F.index_nonempty F.dim_nonzero F.nonisomorphic F.stable F.weight_zero F.connected F.realization
  have hbound := repeated_factor_bound (extArrows F.U) F.mult F.maxMult
    (circ ℂ a b) (lrStretch F.lam.transpose F.mu.transpose F.nu.transpose 1)
    (lrDim F.lam.transpose F.mu.transpose F.nu.transpose) D
    (1 - localEuler (extArrows F.U) F.mult)
    (fun _ _ ↦ Int.natCast_nonneg _) F.mult_bound F.connected
    (by simpa only [← hEuler] using hq) rfl F.repeated F.multiplicity_bound
    (by exact_mod_cast F.coefficient_pos) hs
    (fun h ↦ by exact_mod_cast F.fulton (by exact_mod_cast h))
    (fun h ↦ by exact_mod_cast hsmall _ _ _ F.coefficient_pos (by exact_mod_cast h))
  simpa only [← hEuler] using hbound.2.2.2

/-- Explicit missing realization: a nonzero unit section with a squared nonunit factor
produces a repeated stable-factor certificate. This requires polystable decomposition theory,
not the local-quiver slice. -/
def SquaredFactorHasRepeatedNumerics (a b : Q → ℕ) : Prop :=
  ∀ s ∈ semiInvariants ℂ a (eulerWeightRight b), s ≠ 0 →
    ∀ f : MvPolynomial (RepVar a) ℂ, ¬ IsUnit f → f ^ 2 ∣ s →
      Nonempty (RepeatedFactorNumerics a b)

/-- At large reciprocal dimension, every nonzero unit section has no squared nonunit factor. -/
theorem no_squared_factor_of_large_degree {a b : Q → ℕ} {D : ℕ}
    (hslice : localQuiver_cycleDimension_le_lrDim (Q := Q))
    (hrealize : SquaredFactorHasRepeatedNumerics a b)
    (hsmall : SmallerLRDegreeBound (circ ℂ a b) D)
    (hq : eulerForm Q (fun v ↦ (b v : ℤ)) (fun v ↦ (b v : ℤ)) < 0)
    (hlarge : 1 + ((circ ℂ a b : ℤ) - 1) ^ 2 * ((D : ℤ) - 1) <
      1 - eulerForm Q (fun v ↦ (b v : ℤ)) (fun v ↦ (b v : ℤ))) :
    ∀ s ∈ semiInvariants ℂ a (eulerWeightRight b), s ≠ 0 →
      ∀ f : MvPolynomial (RepVar a) ℂ, ¬ IsUnit f → ¬ f ^ 2 ∣ s := by
  intro s hs hs0 f hf hdiv
  obtain ⟨F⟩ := hrealize s hs hs0 f hf hdiv
  linarith [repeatedFactorNumerics_bound F hslice hsmall hq]

end Quiver.RepSpace.Reduction
