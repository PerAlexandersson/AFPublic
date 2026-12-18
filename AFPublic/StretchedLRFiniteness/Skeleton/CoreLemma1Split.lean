/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.CoreLemma1SupportedProof
public import AFPublic.StretchedLRFiniteness.Skeleton.FactorSplitRank
import AFPublic.StretchedLRFiniteness.Skeleton.CoreLemma1
import Mathlib.Tactic
import AFPublic.StretchedLRFiniteness.Skeleton.FactorGroupDecomposition
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.CharZero.Infinite

/-! # The geometric and algebraic halves of supported core lemma 1 -/

@[expose] public section

noncomputable section

namespace StretchedLRFiniteness.Skeleton

open Quiver Quiver.RepSpace

/-- The common global factor-spanning input supplies the supported complex DW input,
including the induced support quivers used by the residual construction. -/
theorem coreDeterminantalSpanningInput_of_globalSpanning
    (hDW : GlobalFactorDeterminantalSpanningInput) : CoreDeterminantalSpanningInput := by
  intro Q a
  exact hDW Q ℂ a

section PolynomialTargets

variable {σ τ ν : Type}

/-- Substitute target coordinates by polynomials in a new parameter block, retaining
the source coordinates as independent variables. -/
def substituteTargetPolynomials (y : τ → MvPolynomial ν ℂ) :
    MvPolynomial (σ ⊕ τ) ℂ →+* MvPolynomial (σ ⊕ ν) ℂ :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (Sum.elim (fun s ↦ MvPolynomial.X (Sum.inl s))
      (fun t ↦ MvPolynomial.rename Sum.inr (y t)))

/-- Polynomial target substitution commutes with the independent generic parameter
specialization. There is no rational-function evaluation at a pole. -/
theorem atGenericTarget_substituteTargetPolynomials (y : τ → MvPolynomial ν ℂ)
    (F : MvPolynomial (σ ⊕ τ) ℂ) :
    atGenericTarget (substituteTargetPolynomials y F) = atFieldTarget F
      (fun t ↦ algebraMap (MvPolynomial ν ℂ) (FractionRing (MvPolynomial ν ℂ)) (y t)) := by
  let K := FractionRing (MvPolynomial ν ℂ)
  have he : (MvPolynomial.genericRight (k := ℂ) (σ := σ) (τ := ν)).comp
      (substituteTargetPolynomials y) =
      MvPolynomial.eval₂Hom (algebraMap ℂ (MvPolynomial σ K))
        (Sum.elim MvPolynomial.X (fun t ↦ MvPolynomial.C
          (algebraMap (MvPolynomial ν ℂ) K (y t)))) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [substituteTargetPolynomials, MvPolynomial.genericRight_eq_eval₂, K]
    · rintro (s | t)
      · simp [substituteTargetPolynomials, MvPolynomial.genericRight_eq_eval₂, K]
      · simp [substituteTargetPolynomials, K]
  rw [← genericRight_eq_atGenericTarget, atFieldTarget_eq_eval₂Hom]
  exact DFunLike.congr_fun he F

end PolynomialTargets

section CharacterTransport

variable {Q : Type} [Quiver Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]
  {α : Q → ℕ} {τ : Type} {θ : Q → ℤ}

/-- A source character descends through the injective target fraction-field map and
then specializes along any polynomial coefficient evaluation. This retains its identity
under complex source gauges before promotion to all extension-field gauges. -/
theorem hasPolynomialCharacter_atFieldTarget_of_generic {K : Type} [Field K] [Algebra ℂ K]
    {F : MvPolynomial (RepVar α ⊕ τ) ℂ}
    (hF : atGenericTarget F ∈ semiInvariants (FractionRing (MvPolynomial τ ℂ)) α θ)
    (y : τ → K) :
    MvPolynomial.HasPolynomialCharacter (algebraMap ℂ K) (gaugeSubstitution α)
      (fun g ↦ (weightCharacter θ g : ℂ)) (atFieldTarget F y) := by
  let R := MvPolynomial τ ℂ
  let E := FractionRing R
  have hbase : (algebraMap R E).comp MvPolynomial.C = algebraMap ℂ E := by
    ext c
    exact (IsScalarTower.algebraMap_apply ℂ R E c).symm
  have hp : MvPolynomial.HasPolynomialCharacter MvPolynomial.C (gaugeSubstitution α)
      (fun g ↦ (weightCharacter θ g : ℂ)) (parameterPolynomial F) := by
    apply MvPolynomial.HasPolynomialCharacter.of_map (algebraMap R E)
      (IsFractionRing.injective R E)
    rw [hbase, map_parameterPolynomial]
    exact hasPolynomialCharacter_of_mem_semiInvariants (algebraMap ℂ E) hF
  have hspec := hp.map (MvPolynomial.eval₂Hom (algebraMap ℂ K) y)
  have heval : (MvPolynomial.eval₂Hom (algebraMap ℂ K) y).comp MvPolynomial.C =
      algebraMap ℂ K := by ext c; simp
  simpa only [heval, atFieldTarget] using hspec

end CharacterTransport

/-- The exact polynomial specialization/frame-change construction still needed for P6.
The coordinates must represent the actual residual-slot target, its determinant identity
must hold as a joint polynomial, and target-character divisors must retain their own
association class under slot permutations. These fields contain no prescribed source
character identity, primitivity premise, or intermediate multiplier. -/
structure PolynomialSplitSpecialization {Q : Type} [Quiver Q] [Fintype Q]
    [∀ i j : Q, Fintype (i ⟶ j)] {α β : Q → ℕ} {P : ReducedDeterminant α β}
    {γ χ : Q → ℤ} {M : ℕ} (S : P.ResidualSlotData γ χ M) where
  targetCoordinates : RepVar β → MvPolynomial (Fin M × RepVar S.primitiveDimension) ℂ
  coordinates_agree : ∀ (E : Fin M → CoordRep ℂ Q S.primitiveDimension) (v : RepVar β),
    MvPolynomial.eval
      (fun t ↦ arrowCoords S.primitiveDimension S.primitiveDimension ℂ (E t.1) t.2)
      (targetCoordinates v) = arrowCoords β β ℂ (S.splitTarget E) v
  determinant_product : Associated
    (substituteTargetPolynomials targetCoordinates P.polynomial)
    (∏ j : Fin M, MvPolynomial.slotPolynomial j (determinantPolynomial S.primitiveIndexing))
  frame_change : ∀ (F : MvPolynomial (RepVar α ⊕ RepVar β) ℂ) (η : Q → ℤ),
    F ∣ P.polynomial →
    atGenericTarget (MvPolynomial.rename Sum.swap F) ∈
      semiInvariants (TargetFunctionField α) β η →
    ∀ π : Equiv.Perm (Fin M), Associated
      (MvPolynomial.permuteSlots π (substituteTargetPolynomials targetCoordinates F))
      (substituteTargetPolynomials targetCoordinates F)

/-- A single explicitly isolated algebraic obligation. The canonical gcd character
comes from the proved bridge, and the residual-slot data are already constructed from DW.
This proposition is not an assumption and is not asserted from DW spanning here. -/
def SupportedSplitSlotFrameChangeInput : Prop :=
  ∀ (Q : FiniteAcyclicQuiver) (α β : Q.Vertex → ℕ) (P : ReducedDeterminant α β)
    (χ : Q.Vertex → ℤ) (M : ℕ) (S : P.ResidualSlotData P.gcdWeight χ M),
      Nonempty (PolynomialSplitSpecialization S)

section CharacterExclusion

variable {Q : Type} [Quiver Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]
  {α β : Q → ℕ} {P : ReducedDeterminant α β} {γ χ : Q → ℤ} {M : ℕ}
  (S : P.ResidualSlotData γ χ M)

private theorem primitive_determinant_ne_zero : determinantPolynomial S.primitiveIndexing ≠ 0 := by
  intro hz
  have he := specializeRight_determinantPolynomial S.primitiveIndexing S.primitiveTarget
  rw [hz, map_zero] at he
  exact S.primitive_nonzero he.symm

/-- A polynomial realization transports a genuine joint divisor into the primitive
slot product with its original source character. Source-character transport is proved;
it is not part of the frame-change input. -/
theorem PolynomialSplitSpecialization.transport_divisor (T : PolynomialSplitSpecialization S)
    {θ : Q → ℤ} {F : MvPolynomial (RepVar α ⊕ RepVar β) ℂ}
    (hF : F ∣ P.polynomial)
    (hchar : atGenericTarget F ∈ semiInvariants (TargetFunctionField β) α θ) :
    substituteTargetPolynomials T.targetCoordinates F ∣
        ∏ j : Fin M, MvPolynomial.slotPolynomial j (determinantPolynomial S.primitiveIndexing) ∧
      atGenericTarget (substituteTargetPolynomials T.targetCoordinates F) ∈
        semiInvariants (FractionRing (MvPolynomial (Fin M × RepVar S.primitiveDimension) ℂ))
          α θ := by
  let p := determinantPolynomial S.primitiveIndexing
  let K := FractionRing (MvPolynomial (Fin M × RepVar S.primitiveDimension) ℂ)
  have hd := (map_dvd (substituteTargetPolynomials T.targetCoordinates) hF).trans
    T.determinant_product.dvd
  refine ⟨hd, ?_⟩
  have hslot (j : Fin M) := generic_slot_determinant_mem_semiInvariants S.primitive_weight
    S.primitiveIndexing j
  have hprod : atGenericTarget (∏ j : Fin M, MvPolynomial.slotPolynomial j p) ∈
      semiInvariants K α (M • χ) := by
    have h (s : Finset (Fin M)) : (∏ j ∈ s,
        atGenericTarget (MvPolynomial.slotPolynomial j p)) ∈
        semiInvariants K α (∑ _j ∈ s, χ) := by
      classical
      induction s using Finset.induction_on with
      | empty => simpa only [Finset.prod_empty, Finset.sum_empty] using one_mem_semiInvariants
      | insert j s hj ih =>
        rw [Finset.prod_insert hj, Finset.sum_insert hj]
        exact mul_mem_semiInvariants (hslot j) ih
    simpa only [atGenericTarget, map_prod, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin] using h Finset.univ
  have hp : (∏ j : Fin M, MvPolynomial.slotPolynomial j p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun j _ ↦ MvPolynomial.slotPolynomial_ne_zero j
      (primitive_determinant_ne_zero S))
  have hprod0 : atGenericTarget (∏ j : Fin M, MvPolynomial.slotPolynomial j p) ≠ 0 := by
    intro hz
    exact hp (atGenericTarget_injective (hz.trans (map_zero _).symm))
  have hc := hasPolynomialCharacter_atFieldTarget_of_generic hchar
    (fun t ↦ algebraMap (MvPolynomial (Fin M × RepVar S.primitiveDimension) ℂ) K
      (T.targetCoordinates t))
  rw [← atGenericTarget_substituteTargetPolynomials] at hc
  exact mem_semiInvariants_of_dvd_hasPolynomialCharacter (algebraMap ℂ K)
    hprod hprod0 (map_dvd (MvPolynomial.eval₂Hom _ _) hd) hc

end CharacterExclusion

/-- The complete character-exclusion argument from the common global DW input and
the single polynomial/frame-change construction. The gcd character is supplied by
`Bridges`, and all saturation, supported dimensions, primitivity, and UFD steps are proved. -/
theorem supported_character_exclusion_of_globalDeterminantalSpanning
    (hDW : GlobalFactorDeterminantalSpanningInput) (hFrame : SupportedSplitSlotFrameChangeInput)
    (Q : FiniteAcyclicQuiver) {α β : Q.Vertex → ℕ} (P : ReducedDeterminant α β) :
    SupportedCharacterExclusion P := by
  intro γ χ M hγ hM hχ hw L hL hLM hf
  have hγeq := supported_weights_eq_of_associated hγ P.gcd_mem_gcdWeight
    P.isGcd.1 (Associated.refl P.gcd)
  have hw' : ∀ i, α i ≠ 0 →
      eulerWeightRight β i - P.gcdWeight i = (M : ℤ) * χ i := by
    intro i hi
    rw [← hγeq i hi]
    exact hw i hi
  obtain ⟨S⟩ := P.exists_residualSlotData
    (coreDeterminantalSpanningInput_of_globalSpanning hDW) Q hM P.gcd_mem_gcdWeight hw'
  obtain ⟨T⟩ := hFrame Q α β P χ M S
  obtain ⟨f, hdiv, hmem⟩ := hf
  obtain ⟨F, hF, hFchar, η, hη⟩ := P.exists_joint_character_divisor hdiv hmem
  obtain ⟨hslotdiv, hslotchar⟩ := T.transport_divisor S hF hFchar
  apply not_intermediate_character_of_slot_permutation_invariance hχ hL hLM
    (determinantPolynomial S.primitiveIndexing) (primitive_determinant_ne_zero S)
    ?_ (fun j ↦ generic_slot_determinant_mem_semiInvariants S.primitive_weight
      S.primitiveIndexing j) hslotdiv hslotchar (T.frame_change F η hF hη)
  intro r hr
  apply isUnit_of_dvd_all_schofield_of_characterGcdOne Q.increasing (hDW Q ℂ)
    (P.primitive_characterGcdOne_of_acyclic Q.increasing (hDW Q ℂ α) hM
      P.gcd_mem_gcdWeight hw') S.primitive_weight S.primitiveIndexing
    S.primitiveTarget S.primitive_nonzero
  intro B
  simpa only [specializeRight_determinantPolynomial] using hr (arrowCoords _ _ ℂ B)

end StretchedLRFiniteness.Skeleton
