/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.TwoCharacterModel
public import AFPublic.Shared.RepresentationTheory.Quiver.SemiInvariant.NumericalMultiplication
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.EffectiveCharacterPerturbation
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.FiniteCharacterPerturbation
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.FiniteWallPerturbation
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.EulerCharacterCoordinates
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.ExceptionalStability
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.GaugeStability
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableDecomposition
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableRaySchofield
import Mathlib.Tactic

/-! # Effective numerical presenting characters without weight cones -/

public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Quiver.RepSpace.Reduction

variable {k Q : Type} [Field k] [Fintype Q] [Quiver.{0} Q]
variable [∀ i j : Q, Fintype (i ⟶ j)]

/-- Precisely the numerical perturbation and one section; no character cone is retained. -/
structure NumericalEulerCharacter (a b : Q → ℕ) where
  character : Q → ℤ
  target_nonzero : b ≠ 0
  balanced : weight character b = 0
  generic_character : ∀ d : Q → ℕ, d ≤ b → d ≠ 0 → d ≠ b → weight character d ≠ 0
  negative : ∀ d : Q → ℕ, d ≤ b →
    weight (coordLeftEulerWeight a) d < 0 → weight character d < 0
  nonpositive : ∀ d : Q → ℕ, d ≤ b →
    weight character d ≤ 0 → weight (coordLeftEulerWeight a) d ≤ 0
  degree : ℕ
  degree_pos : 0 < degree
  sectionPoly : MvPolynomial (RepVar b) k
  section_mem : sectionPoly ∈ semiInvariants k b (degree • character)
  section_ne_zero : sectionPoly ≠ 0

/-- Finite subdimension perturbation, positive inverse Euler coordinates and Schofield
quotient inequalities produce the single section, without a prime-generator presentation. -/
theorem exists_numericalEulerCharacter [IsAlgClosed k] {height : Q → ℕ}
    (hQ : IsAcyclicBy height) (a b : Q → ℕ) (ha : ∀ i, 0 < a i)
    (hb : IsPrimitiveDimension b)
    (hstable : ∃ B : CoordRep k Q b, IsDimensionStable (coordLeftEulerWeight a) B) :
    Nonempty (NumericalEulerCharacter (k := k) a b) := by
  classical
  obtain ⟨B, hB⟩ := hstable
  let T := Finset.univ.image (fun i : Q ↦ eulerSourceCoordinate i)
  obtain ⟨χ, hχ, hgen, hneg, hnpos, hcoords⟩ :=
    exists_generic_integral_perturbation_preserving b hb (coordLeftEulerWeight a) hB.2.1 T
  have hpos (i : Q) : 0 < eulerSourceCoordinate i χ := by
    apply hcoords _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    rw [eulerSourceCoordinate_left hQ]
    exact_mod_cast ha i
  obtain ⟨A, _, hAχ⟩ := exists_sincere_euler_source_of_positive_coordinates hQ χ hpos
  have hBχ : IsDimensionStable χ B := by
    refine ⟨hB.1, hχ, fun d hd0 hdb hd ↦ ?_⟩
    have hle : d ≤ b := by
      obtain ⟨K, hK⟩ := hd
      intro i
      rw [← hK i]
      simpa using Submodule.finrank_le (K.carrier i)
    exact hneg d hle (hB.2.2 d hd0 hdb hd)
  have heff := completeCharacterOpen_nonempty_of_euler_semistable
    (a := A) (b := b) (by rwa [hAχ]) B (by rw [hAχ]; exact hBχ.isSemistable)
  obtain ⟨C, N, hN, s, hs, hv⟩ := heff
  refine ⟨⟨χ, hb.1, hχ, hgen, hneg, hnpos, N, hN, s, ?_, ?_⟩⟩
  · rwa [hAχ] at hs
  · intro hz
    rw [hz, map_zero] at hv
    exact hv rfl

namespace NumericalEulerCharacter

variable {a b : Q → ℕ} (C : NumericalEulerCharacter (k := k) a b)

theorem sign_condition (d : Q → ℕ) (hd : d ≤ b) (hχ : 0 < weight C.character d) :
    0 ≤ weight (coordLeftEulerWeight a) d := by
  by_contra hn
  have h := C.negative d hd (lt_of_not_ge hn)
  lia

theorem stable_iff_semistable (B : CoordRep k Q b) :
    IsDimensionStable C.character B ↔ IsSemistable C.character B :=
  stable_iff_semistable_of_generic_character C.target_nonzero C.character C.balanced
    C.generic_character B

variable [IsAlgClosed k]

/-- Membership is literally full numerical semistability, independent of polynomial charts. -/
@[expose] def presentingOpen
    (hstable : ∃ B : CoordRep k Q b, IsDimensionStable (coordLeftEulerWeight a) B) :
    EulerPresentingOpen (k := k) b (coordLeftEulerWeight a) where
  points := {B | IsSemistable C.character B}
  isOpen := by
    have he : {x : RepVar b → k | IsSemistable C.character ((arrowCoords b b k).symm x)} =
        {x | IsDimensionStable C.character ((arrowCoords b b k).symm x)} := by
      ext x
      exact (C.stable_iff_semistable _).symm
    change @IsOpen _ (AlgebraicGeometry.affineZariskiTopology k (RepVar b))
      {x | IsSemistable C.character ((arrowCoords b b k).symm x)}
    rw [he]
    exact isOpen_setOf_isDimensionStable b C.character
  generic_mem := ⟨C.sectionPoly, C.section_ne_zero, fun x hx ↦
    positive_ray_nonvanishing_numerical C.degree C.degree_pos C.section_mem x hx⟩
  gauge_invariant := by
    intro g B hB
    exact (((C.stable_iff_semistable B).mpr hB).gauge_smul g).isSemistable
  balanced := hstable.choose_spec.2.1
  semistable := by
    intro B hB K
    exact C.nonpositive _ (fun i ↦ by simpa using Submodule.finrank_le (K.carrier i)) (hB K)
  schur := by
    intro B hB
    exact finrank_homSpace_stable_self ((C.stable_iff_semistable B).mpr hB)
  generically_euler_stable := by
    exact generically_isDimensionStable_of_exists b _ hstable

/-- Numerical cancellation in degree zero gives the required boundary weight-space rigidity. -/
theorem presentingOpen_rigidity {height : Q → ℕ} (hQ : IsAcyclicBy height)
    (hstable : ∃ B : CoordRep k Q b, IsDimensionStable (coordLeftEulerWeight a) B) :
    DivisorWeightRigidity (C.presentingOpen hstable).points := by
  intro p ε hp hmiss hpε
  have h := numerical_boundary_ray_eq_span C.section_ne_zero hp.ne_zero 1 C.degree
    C.degree_pos C.section_mem hpε C.sign_condition
    (fun x hx ↦ by simpa using hmiss ((arrowCoords b b k).symm x) hx) hQ
  simpa only [one_nsmul, pow_one] using h

end NumericalEulerCharacter

end Quiver.RepSpace.Reduction
