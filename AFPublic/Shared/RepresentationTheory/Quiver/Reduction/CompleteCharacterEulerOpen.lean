/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.BoundaryMultiplicationPerturbation
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.CompleteCharacterBoundary
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.GaugeStability
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.TwoCharacterModel
import AFPublic.Shared.AlgebraicGeometry.AffineVariety.Generically
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.ExceptionalStability
import Mathlib.CategoryTheory.Types.Basic
import Mathlib.Tactic
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableDecomposition

/-! # Actual complete character opens as fresh Euler presenting opens -/

public section

noncomputable section

namespace Quiver.RepSpace.Reduction

variable {k Q : Type} [Field k] [Fintype Q] [Quiver.{0} Q]
variable [∀ i j : Q, Fintype (i ⟶ j)]

/-- Openness uses the full union of complete polynomial weight spaces. -/
theorem isOpen_characterNonvanishing (b : Q → ℕ) (χ : Q → ℤ) :
    @IsOpen (RepVar b → k) (AlgebraicGeometry.affineZariskiTopology k (RepVar b))
      {x | CharacterNonvanishing b χ ((arrowCoords b b k).symm x)} := by
  classical
  let _ : TopologicalSpace (RepVar b → k) :=
    AlgebraicGeometry.affineZariskiTopology k (RepVar b)
  have ho : IsOpen (⋃ (n : ℕ) (_ : 0 < n) (f : semiInvariants k b (n • χ)),
      {x | MvPolynomial.eval x (f : MvPolynomial (RepVar b) k) ≠ 0}) :=
    isOpen_iUnion fun n ↦ isOpen_iUnion fun _ ↦ isOpen_iUnion fun f ↦
      AlgebraicGeometry.isOpen_affineZariski_eval_ne_zero
        (f : MvPolynomial (RepVar b) k)
  convert ho using 1
  ext x
  simp [CharacterNonvanishing]

/-- A nonzero semi-invariant remains nonzero after any invertible gauge change. -/
theorem characterNonvanishing_gauge_smul (b : Q → ℕ) (χ : Q → ℤ)
    (g : GaugeGroup k Q (fun v ↦ Fin (b v) → k))
    (B : CoordRep k Q b) (hB : CharacterNonvanishing b χ B) :
    CharacterNonvanishing b χ (g • B) := by
  obtain ⟨N, hN, s, hs, hv⟩ := hB
  refine ⟨N, hN, s, hs, ?_⟩
  have he := congrArg (MvPolynomial.eval (arrowCoords b b k B)) (hs g⁻¹)
  rw [eval_polynomialGaugePullback, inverseGaugeCoords_apply, inv_inv,
    MvPolynomial.smul_eval] at he
  rw [he]
  exact smul_ne_zero (Units.ne_zero (weightCharacter (N • χ) g⁻¹)) hv

namespace EffectiveBoundaryCharacter

variable [IsAlgClosed k] {a b : Q → ℕ}
variable {F : SemiInvariantPrimePresentation (k := k) b}
variable (C : EffectiveBoundaryCharacter a b F)

omit [IsAlgClosed k] in
/-- All points of the complete character open satisfy the original weak Euler inequalities. -/
theorem euler_semistable (B : CoordRep k Q b)
    (hB : CharacterNonvanishing b C.character B) : IsSemistable (coordLeftEulerWeight a) B := by
  intro K
  apply C.euler_nonpos (fun v ↦ Module.finrank k (K.carrier v))
  · intro v
    simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using
      Submodule.finrank_le (K.carrier v)
  · exact (C.stable B hB).isSemistable K

omit [IsAlgClosed k] in
/-- One nonzero actual section supplies generic membership in the complete character open. -/
theorem generically_characterNonvanishing : MvPolynomial.Generically k
    fun x : RepVar b → k ↦ CharacterNonvanishing b C.character ((arrowCoords b b k).symm x) := by
  obtain ⟨B, N, hN, s, hs, hv⟩ := C.nonempty_open
  have hs0 : s ≠ 0 := by intro hz; rw [hz, map_zero] at hv; exact hv rfl
  refine ⟨s, hs0, fun x hx ↦ ⟨N, hN, s, hs, ?_⟩⟩
  simpa only [LinearEquiv.apply_symm_apply] using hx

/-- The original Euler-stable locus remains a separate generic open. -/
theorem generically_euler_stable
    (hstable : ∃ B : CoordRep k Q b, IsDimensionStable (coordLeftEulerWeight a) B) :
    MvPolynomial.Generically k fun x : RepVar b → k ↦
      IsDimensionStable (coordLeftEulerWeight a) ((arrowCoords b b k).symm x) :=
  generically_isDimensionStable_of_exists b _ hstable

/-- A fresh complete character open supplies the concrete Euler-open record. -/
@[expose] def presentingOpen
    (hstable : ∃ B : CoordRep k Q b, IsDimensionStable (coordLeftEulerWeight a) B) :
    EulerPresentingOpen (k := k) b (coordLeftEulerWeight a) where
  points := {B | CharacterNonvanishing b C.character B}
  isOpen := isOpen_characterNonvanishing b C.character
  generic_mem := C.generically_characterNonvanishing
  gauge_invariant := characterNonvanishing_gauge_smul b C.character
  balanced := hstable.choose_spec.2.1
  semistable := C.euler_semistable
  schur := fun B hB ↦ finrank_homSpace_stable_self (C.stable B hB)
  generically_euler_stable := generically_euler_stable hstable

/-- Boundary rigidity applies to this exact open, before any quotient construction. -/
theorem presentingOpen_rigidity {height : Q → ℕ} (hQ : IsAcyclicBy height)
    (hstable : ∃ B : CoordRep k Q b, IsDimensionStable (coordLeftEulerWeight a) B) :
    DivisorWeightRigidity (C.presentingOpen hstable).points :=
  divisorWeightRigidity_of_completeCharacterOpen hQ C.nonempty_open

end EffectiveBoundaryCharacter

end Quiver.RepSpace.Reduction
