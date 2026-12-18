/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PrimeWeightCones
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.EffectiveCharacterPerturbation
import Mathlib.Tactic
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.CharacterStabilityFrontier
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.ExceptionalLattice
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.TargetZeroProjection

/-! # Effective perturbation with exact multiplication at every boundary generator -/

public section

noncomputable section

namespace Quiver.RepSpace.Reduction

variable {k Q : Type} [Field k] [Fintype Q] [Quiver.{0} Q]
variable [∀ i j : Q, Fintype (i ⟶ j)]

namespace SemiInvariantPrimePresentation

variable {b : Q → ℕ} (F : SemiInvariantPrimePresentation (k := k) b)

/-- Choose the actual finite integral inequalities of one omitted-generator cone. -/
def primeConeFunctionals (i : Fin F.count) : Finset ((Q → ℤ) →+ ℤ) :=
  (F.exists_finite_cone_inequalities i).choose

theorem mem_withoutPrime_iff (i : Fin F.count) (x : Q → ℤ) :
    x ∈ (F.withoutPrimeMonoid i).nsmulSaturation ↔
      ∀ ell ∈ F.primeConeFunctionals i, 0 ≤ ell x :=
  (F.exists_finite_cone_inequalities i).choose_spec x

/-- The finite list includes equations of lower-dimensional cones with both signs. -/
def coneFunctionals : Finset ((Q → ℤ) →+ ℤ) := by
  classical
  exact Finset.univ.biUnion F.primeConeFunctionals

theorem mem_coneFunctionals (i : Fin F.count) {ell : (Q → ℤ) →+ ℤ}
    (hell : ell ∈ F.primeConeFunctionals i) : ell ∈ F.coneFunctionals := by
  classical
  exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hell⟩

/-- Positive facet signs at the Euler character suffice for every omitted prime at once. -/
def boundary_mul_pow_equiv (σ χ : Q → ℤ)
    (hsign : ∀ ell ∈ F.coneFunctionals, 0 < ell σ → 0 < ell χ)
    (heff : ∃ N : ℕ, 0 < N ∧ semiInvariants k b (N • χ) ≠ ⊥)
    (i : Fin F.count)
    (hdiv : ∀ N : ℕ, 0 < N → ∀ s ∈ semiInvariants k b (N • χ), F.generator i ∣ s)
    (M n : ℕ) :
    semiInvariants k b (M • σ) ≃ₗ[k]
      semiInvariants k b (M • σ + n • F.character i) := by
  classical
  let H := F.exists_boundary_separator i χ
    (F.primeConeFunctionals i) (F.mem_withoutPrime_iff i) heff hdiv
  let ell := H.choose
  have hell := H.choose_spec.1
  have hχ := H.choose_spec.2.1
  have hoff := H.choose_spec.2.2.1
  have hi := H.choose_spec.2.2.2
  have hσ : ell σ ≤ 0 := by
    by_contra hn
    exact (not_lt_of_ge (le_of_lt hχ))
      (hsign ell (F.mem_coneFunctionals i hell) (lt_of_not_ge hn))
  exact F.mul_pow_equiv i ell σ hoff hσ hi M n

end SemiInvariantPrimePresentation

/-- The polynomial data needed for a fresh presenting open and its boundary coefficient step. -/
structure EffectiveBoundaryCharacter (a b : Q → ℕ)
    (F : SemiInvariantPrimePresentation (k := k) b) where
  character : Q → ℤ
  sourceDimension : Q → ℕ
  source_sincere : ∀ v, 0 < sourceDimension v
  euler_character : coordLeftEulerWeight sourceDimension = character
  balanced : weight character b = 0
  generic_character : ∀ d : Q → ℕ, d ≤ b → d ≠ 0 → d ≠ b → weight character d ≠ 0
  euler_nonpos : ∀ d : Q → ℕ, d ≤ b → weight character d ≤ 0 →
    weight (coordLeftEulerWeight a) d ≤ 0
  cone_signs : ∀ ell ∈ F.coneFunctionals,
    0 < ell (coordLeftEulerWeight a) → 0 < ell character
  nonempty_open : {C : CoordRep k Q b | CharacterNonvanishing b character C}.Nonempty
  stable : ∀ C : CoordRep k Q b,
    CharacterNonvanishing b character C → IsDimensionStable character C

/-- No projective model, section comparison or King converse is used to choose this character. -/
theorem exists_effective_boundary_character [IsAlgClosed k] {height : Q → ℕ}
    (hQ : IsAcyclicBy height) (a b : Q → ℕ) (ha : ∀ v, 0 < a v)
    (hb : IsPrimitiveDimension b) (hbalance : weight (coordLeftEulerWeight a) b = 0)
    (B : CoordRep k Q b) (hB : IsDimensionStable (coordLeftEulerWeight a) B)
    (F : SemiInvariantPrimePresentation (k := k) b) :
    Nonempty (EffectiveBoundaryCharacter a b F) := by
  obtain ⟨χ, A, hA, hAχ, hχ, hg, hn, hs, ho, ht⟩ :=
    exists_effective_generic_character_preserving hQ a b ha hb hbalance B hB F.coneFunctionals
  exact ⟨⟨χ, A, hA, hAχ, hχ, hg, hn, hs, ho, ht⟩⟩

namespace EffectiveBoundaryCharacter

variable {a b : Q → ℕ} {F : SemiInvariantPrimePresentation (k := k) b}
variable (C : EffectiveBoundaryCharacter a b F)

/-- Nonemptiness of the actual open gives effectivity in its actual polynomial grading. -/
theorem effective : ∃ N : ℕ, 0 < N ∧ semiInvariants k b (N • C.character) ≠ ⊥ := by
  obtain ⟨B, N, hN, s, hs, hv⟩ := C.nonempty_open
  refine ⟨N, hN, fun hz ↦ ?_⟩
  rw [hz, Submodule.mem_bot] at hs
  exact hv (by rw [hs, map_zero])

/-- The resulting equivalence is multiplication by a power of the displayed actual generator. -/
def boundary_mul_pow_equiv (i : Fin F.count)
    (hdiv : ∀ N : ℕ, 0 < N →
      ∀ s ∈ semiInvariants k b (N • C.character), F.generator i ∣ s) (M n : ℕ) :
    semiInvariants k b (M • coordLeftEulerWeight a) ≃ₗ[k]
      semiInvariants k b (M • coordLeftEulerWeight a + n • F.character i) :=
  F.boundary_mul_pow_equiv _ _ C.cone_signs C.effective i hdiv M n

end EffectiveBoundaryCharacter

end Quiver.RepSpace.Reduction
