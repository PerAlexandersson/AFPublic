/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.CoreLemma1Supported
public import AFPublic.StretchedLRFiniteness.Skeleton.SplitDiagonal
public import AFPublic.Shared.RingTheory.MvPolynomial.SplitSlotFactors
import AFPublic.StretchedLRFiniteness.Skeleton.CoreLemma1
import AFPublic.StretchedLRFiniteness.Skeleton.FactorGroupDecomposition
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.ResidualTarget
import Mathlib.Tactic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.CharZero.Infinite
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.InjectiveStabilization
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.ZeroSupportProjection

/-!
# Supported residual characters and determinant slots

Source: companion `core-lemma-1`, second and third proof paragraphs. The external input
is existential determinantal spanning (Derksen--Weyman, arXiv:math/0608288v2,
Theorem 2.3). Fixed-target spanning and arbitrary-character saturation are obtained from
`Reduction.InjectiveStabilization`. These declarations do not assert the remaining
mixed-prime squarefreeness or slot-permutation character exclusion.
-/

@[expose] public section

noncomputable section

namespace StretchedLRFiniteness.Skeleton

open Quiver Quiver.RepSpace

/-- The external DW spanning input, including induced finite acyclic quivers.
Fixed-target comparison and saturation are consequences, rather than extra hypotheses. -/
def CoreDeterminantalSpanningInput : Prop :=
  ∀ Q : FiniteAcyclicQuiver, ∀ a : Q.Vertex → ℕ, DeterminantalSpanning ℂ a

/-- The character-exclusion half of P6, without an unused squarefreeness premise. -/
def SupportedCharacterExclusion {Q : Type} [Quiver Q] [Fintype Q]
    [∀ i j : Q, Fintype (i ⟶ j)] {α β : Q → ℕ} (P : ReducedDeterminant α β) : Prop :=
  ∀ (γ χ : Q → ℤ) (M : ℕ),
    P.gcd ∈ semiInvariants ℂ α γ → 0 < M → PrimitiveWeight α χ →
    (∀ i, α i ≠ 0 → eulerWeightRight β i - γ i = (M : ℤ) * χ i) →
    ∀ L : ℕ, 0 < L → L < M →
      ¬ ∃ f : MvPolynomial (RepVar α) (TargetFunctionField β),
        f ∣ atGenericTarget P.polynomial ∧
          f ∈ semiInvariants (TargetFunctionField β) α (L • χ)

namespace ReducedDeterminant

variable {Q : Type} [Quiver Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]
  {α β : Q → ℕ} (P : ReducedDeterminant α β)

/-- The supported residual character is effective at its given positive multiple. -/
theorem residual_multiple_ne_bot {γ χ : Q → ℤ} {M : ℕ}
    (hγ : P.gcd ∈ semiInvariants ℂ α γ)
    (hw : ∀ i, α i ≠ 0 → eulerWeightRight β i - γ i = (M : ℤ) * χ i) :
    semiInvariants ℂ α (M • χ) ≠ ⊥ := by
  have he := semiInvariants_eq_of_weight_eq_on_support (k := ℂ) α
    (eulerWeightRight β - γ) (M • χ) (fun i hi ↦ by
      simpa only [Pi.sub_apply, Pi.smul_apply, nsmul_eq_mul] using hw i hi)
  exact he ▸ P.residual_space_ne_bot hγ

/-- Arbitrary-character saturation makes the primitive residual ray effective. -/
theorem primitive_residual_ne_bot {height : Q → ℕ} (hQ : IsAcyclicBy height)
    (hDS : DeterminantalSpanning ℂ α) {γ χ : Q → ℤ} {M : ℕ} (hM : 0 < M)
    (hγ : P.gcd ∈ semiInvariants ℂ α γ)
    (hw : ∀ i, α i ≠ 0 → eulerWeightRight β i - γ i = (M : ℤ) * χ i) :
    semiInvariants ℂ α χ ≠ ⊥ := by
  exact (Reduction.semiInvariants_nsmul_ne_bot_iff_general_weight hQ hDS hM).mp
    (P.residual_multiple_ne_bot hγ hw)

/-- Persistence and saturation discharge the former primitive-effectivity premise. -/
theorem primitive_characterGcdOne_of_acyclic {height : Q → ℕ}
    (hQ : IsAcyclicBy height) (hDS : DeterminantalSpanning ℂ α)
    {γ χ : Q → ℤ} {M : ℕ} (hM : 0 < M)
    (hγ : P.gcd ∈ semiInvariants ℂ α γ)
    (hw : ∀ i, α i ≠ 0 → eulerWeightRight β i - γ i = (M : ℤ) * χ i) :
    characterGcdOne α χ := by
  exact P.primitive_characterGcdOne_of_effective hDS hM hγ
    (P.primitive_residual_ne_bot hQ hDS hM hγ hw) hw

/-- The removed gcd spans its entire complete weight space on an acyclic quiver. -/
theorem finrank_gcd_weight_eq_one_of_acyclic {height : Q → ℕ}
    (hQ : IsAcyclicBy height) (hDS : ∀ a : Q → ℕ, DeterminantalSpanning ℂ a)
    {γ : Q → ℤ} (hγ : P.gcd ∈ semiInvariants ℂ α γ) :
    Module.finrank ℂ (semiInvariants ℂ α γ) = 1 := by
  exact P.finrank_gcd_weight_eq_one (hDS α) hγ
    (Reduction.sourceDeterminantalSpanningInput_of_acyclic hQ hDS α β P.indexing)

/-- A nonzero determinant of the gcd weight is associated to the actual removed gcd. -/
theorem associated_gcd_of_mem {height : Q → ℕ} (hQ : IsAcyclicBy height)
    (hDS : ∀ a : Q → ℕ, DeterminantalSpanning ℂ a)
    {γ : Q → ℤ} (hγ : P.gcd ∈ semiInvariants ℂ α γ)
    {s : MvPolynomial (RepVar α) ℂ} (hs : s ∈ semiInvariants ℂ α γ) (hs0 : s ≠ 0) :
    Associated s P.gcd := by
  let := (hDS α).finiteDimensional γ
  exact associated_of_mem_finrank_le_one (semiInvariants ℂ α γ)
    (Nat.le_of_eq (P.finrank_gcd_weight_eq_one_of_acyclic hQ hDS hγ))
    hs hγ hs0 P.isGcd.1

end ReducedDeterminant

/-- Deleting all zero source vertices before applying DW spanning supplies an effective
dimension extended by zero. Ambient existential spanning alone does not ensure this. -/
theorem exists_supported_effective_dimension (hDW : CoreDeterminantalSpanningInput)
    (Q : FiniteAcyclicQuiver) (a : Q.Vertex → ℕ) (θ : Q.Vertex → ℤ)
    (hθ : semiInvariants ℂ a θ ≠ ⊥) :
    ∃ b : Q.Vertex → ℕ, (∀ i, a i = 0 → b i = 0) ∧
      ∀ i, a i ≠ 0 → θ i = eulerWeightRight b i := by
  classical
  by_cases ha : ∀ i, a i ≠ 0
  · obtain ⟨b, _, hw, _, _, _⟩ := (hDW Q a).exists_data hθ
    exact ⟨b, fun i hi ↦ (ha i hi).elim, hw⟩
  · push Not at ha
    obtain ⟨v, hv⟩ := ha
    let Q' : FiniteAcyclicQuiver := {
      Vertex := Reduction.DeletedVertex v
      quiver := inferInstance
      vertices := inferInstance
      arrows := inferInstance
      height := fun i ↦ Q.height i.val
      increasing := fun i j hij ↦ Q.increasing i.val j.val hij }
    have hθ' : semiInvariants ℂ (fun i : Q'.Vertex ↦ a i.val)
        (fun i ↦ θ i.val) ≠ ⊥ := by
      obtain ⟨s, hs, hs0⟩ := (Submodule.ne_bot_iff _).mp hθ
      let e := Reduction.deleteSemiInvariantsEquiv (k := ℂ) v hv θ
      refine (Submodule.ne_bot_iff _).mpr ⟨e.symm ⟨s, hs⟩,
        (e.symm ⟨s, hs⟩).property, ?_⟩
      intro hz
      have hz' : e.symm ⟨s, hs⟩ = 0 := Subtype.ext hz
      have he := congrArg e hz'
      exact hs0 (by simpa using congrArg Subtype.val he)
    obtain ⟨b', hb', hw'⟩ := exists_supported_effective_dimension hDW Q'
      (fun i ↦ a i.val) (fun i ↦ θ i.val) hθ'
    let b : Q.Vertex → ℕ := fun i ↦ if hi : i ≠ v then b' ⟨i, hi⟩ else 0
    have hbv : b v = 0 := by simp [b]
    have hres : (fun i : Reduction.DeletedVertex v ↦ b i.val) = b' := by
      funext i
      simp [b, i.property]
    refine ⟨b, ?_, ?_⟩
    · intro i hi
      by_cases hiv : i = v
      · simpa only [hiv] using hbv
      · simpa only [b, dite_eq_left hiv] using hb' ⟨i, hiv⟩ hi
    · intro i hi
      have hiv : i ≠ v := by
        intro h
        subst i
        exact hi hv
      have he := Reduction.eulerWeightRight_deleteVertex v hbv ⟨i, hiv⟩
      rw [hres] at he
      exact (hw' ⟨i, hiv⟩ hi).trans he
termination_by Fintype.card Q.Vertex
decreasing_by
  classical
  have he := Reduction.deleteVertex_card v
  change Fintype.card (Reduction.DeletedVertex v) < Fintype.card Q.Vertex
  lia

section SupportedIndexing

variable {Q : Type} [Quiver Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]
  {a b : Q → ℕ} {θ : Q → ℤ}

/-- Every target representing an effective character on the source support has Euler
pairing zero with that source. This includes the supported lifts chosen above. -/
theorem eulerForm_eq_zero_of_supported_effective_weight
    (hDS : DeterminantalSpanning ℂ a) (hθ : semiInvariants ℂ a θ ≠ ⊥)
    (hw : ∀ i, a i ≠ 0 → θ i = eulerWeightRight b i) :
    eulerForm Q (fun i ↦ (a i : ℤ)) (fun i ↦ (b i : ℤ)) = 0 := by
  obtain ⟨d, _, hd, hE, _, _⟩ := hDS.exists_data hθ
  have he := weight_eq_of_weight_eq_on_support a a (eulerWeightRight b)
    (eulerWeightRight d) (fun i hi ↦ (hw i hi).symm.trans (hd i hi)) le_rfl
  rw [weight_eulerWeightRight, weight_eulerWeightRight, hE, neg_zero] at he
  exact neg_eq_zero.mp he

/-- Fixed-target spanning supplies a nonzero determinant for any supported dimension
representing an effective character. -/
theorem exists_nonzero_schofield_of_supported_effective_weight {height : Q → ℕ}
    (hQ : IsAcyclicBy height) (hDS : ∀ a : Q → ℕ, DeterminantalSpanning ℂ a)
    (hθ : semiInvariants ℂ a θ ≠ ⊥)
    (hw : ∀ i, a i ≠ 0 → θ i = eulerWeightRight b i) :
    ∃ (τ : AIdx a b ≃ VIdx a b) (B : CoordRep ℂ Q b),
      schofieldPolyLeft τ B ≠ 0 := by
  let τ := Reduction.schofieldIndexOfEulerZero a b
    (eulerForm_eq_zero_of_supported_effective_weight (hDS a) hθ hw)
  have hspace : semiInvariants ℂ a θ = semiInvariants ℂ a (eulerWeightRight b) :=
    semiInvariants_eq_of_weight_eq_on_support a _ _ hw
  obtain ⟨B, hB⟩ := exists_schofieldPolyLeft_ne_zero_of_span τ
    (Reduction.sourceDeterminantalSpanningInput_of_acyclic hQ hDS a b τ) (hspace ▸ hθ)
  exact ⟨τ, B, hB⟩

end SupportedIndexing

namespace ReducedDeterminant

variable {Q : Type} [Quiver Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]
  {α β : Q → ℕ} (P : ReducedDeterminant α β)

/-- The data constructed before specializing to the identical primitive slots.
All dimensions and representations are actual nonnegative coordinate objects. -/
structure ResidualSlotData (γ χ : Q → ℤ) (M : ℕ) where
  primitiveDimension : Q → ℕ
  gcdDimension : Q → ℕ
  residualDimension : Q → ℕ
  primitive_supported : ∀ i, α i = 0 → primitiveDimension i = 0
  gcd_supported : ∀ i, α i = 0 → gcdDimension i = 0
  primitive_weight : ∀ i, α i ≠ 0 → χ i = eulerWeightRight primitiveDimension i
  gcd_weight : ∀ i, α i ≠ 0 → γ i = eulerWeightRight gcdDimension i
  residual_weight : ∀ i, α i ≠ 0 → eulerWeightRight residualDimension i = 0
  target_sum : β = residualDimension + gcdDimension + M • primitiveDimension
  primitiveIndexing : AIdx α primitiveDimension ≃ VIdx α primitiveDimension
  gcdIndexing : AIdx α gcdDimension ≃ VIdx α gcdDimension
  residualIndexing : AIdx α residualDimension ≃ VIdx α residualDimension
  primitiveTarget : CoordRep ℂ Q primitiveDimension
  primitive_nonzero : schofieldPolyLeft primitiveIndexing primitiveTarget ≠ 0
  gcdTarget : CoordRep ℂ Q gcdDimension
  gcd_associated : Associated (schofieldPolyLeft gcdIndexing gcdTarget) P.gcd
  residualTarget : CoordRep ℂ Q residualDimension
  residualUnit : ℂˣ
  residual_constant : schofieldPolyLeft residualIndexing residualTarget =
    MvPolynomial.C (residualUnit : ℂ)

end ReducedDeterminant

/-- The supported dimension lifts, saturation, gcd line, and nonnegative residual target
give all the dimension and determinant data for the `M` identical slots. -/
theorem ReducedDeterminant.exists_residualSlotData
    (hDW : CoreDeterminantalSpanningInput) (Q : FiniteAcyclicQuiver)
    {α β : Q.Vertex → ℕ} (P : ReducedDeterminant α β)
    {γ χ : Q.Vertex → ℤ} {M : ℕ} (hM : 0 < M)
    (hγ : P.gcd ∈ semiInvariants ℂ α γ)
    (hw : ∀ i, α i ≠ 0 → eulerWeightRight β i - γ i = (M : ℤ) * χ i) :
    Nonempty (P.ResidualSlotData γ χ M) := by
  have hχ := P.primitive_residual_ne_bot Q.increasing (hDW Q α) hM hγ hw
  have hgne : semiInvariants ℂ α γ ≠ ⊥ :=
    (Submodule.ne_bot_iff _).mpr ⟨P.gcd, hγ, P.isGcd.1⟩
  obtain ⟨e, he, hew⟩ := exists_supported_effective_dimension hDW Q α χ hχ
  obtain ⟨f, hf, hfw⟩ := exists_supported_effective_dimension hDW Q α γ hgne
  obtain ⟨τe, E, hE⟩ := exists_nonzero_schofield_of_supported_effective_weight
    Q.increasing (hDW Q) hχ hew
  obtain ⟨τf, D, hD⟩ := exists_nonzero_schofield_of_supported_effective_weight
    Q.increasing (hDW Q) hgne hfw
  obtain ⟨b₀, hb₀, hb₀w⟩ := Reduction.exists_residual_target Q.increasing
    α β e f χ γ M he hf hew hfw hw
  have hE₀ : eulerForm Q.Vertex (fun i ↦ (α i : ℤ)) (fun i ↦ (b₀ i : ℤ)) = 0 := by
    have he := weight_eulerWeightRight b₀ α
    have hw₀ := weight_eq_of_weight_eq_on_support α α (eulerWeightRight b₀) 0 hb₀w le_rfl
    simp only [weight, Pi.zero_apply, zero_mul, Finset.sum_const_zero] at hw₀
    simp only [weight] at he
    rw [hw₀] at he
    exact neg_eq_zero.mp he.symm
  let τ₀ := Reduction.schofieldIndexOfEulerZero α b₀ hE₀
  obtain ⟨B₀, z, hz⟩ := Reduction.exists_constant_schofield_of_weight_zero_on_support
    Q.increasing (hDW Q) α b₀ hb₀w τ₀
  refine ⟨{
    primitiveDimension := e
    gcdDimension := f
    residualDimension := b₀
    primitive_supported := he
    gcd_supported := hf
    primitive_weight := hew
    gcd_weight := hfw
    residual_weight := hb₀w
    target_sum := hb₀
    primitiveIndexing := τe
    gcdIndexing := τf
    residualIndexing := τ₀
    primitiveTarget := E
    primitive_nonzero := hE
    gcdTarget := D
    gcd_associated := P.associated_gcd_of_mem Q.increasing (hDW Q) hγ ?_ hD
    residualTarget := B₀
    residualUnit := z
    residual_constant := hz }⟩
  have hm := schofieldPolyLeft_mem_semiInvariants τf D
  rwa [← semiInvariants_eq_of_weight_eq_on_support (k := ℂ) α γ
    (eulerWeightRight f) hfw] at hm

namespace ReducedDeterminant.ResidualSlotData

variable {Q : Type} [Quiver Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]
  {α β : Q → ℕ} {P : ReducedDeterminant α β} {γ χ : Q → ℤ} {M : ℕ}
  (S : P.ResidualSlotData γ χ M)

/-- Residual target, gcd target, and then the `M` identical primitive dimensions. -/
def dimensions : Fin (M + 2) → Q → ℕ :=
  Fin.cases S.residualDimension (Fin.cases S.gcdDimension (fun _ ↦ S.primitiveDimension))

/-- The slot dimensions sum to the original target dimension. -/
theorem dimensions_sum : (fun v ↦ ∑ j, S.dimensions j v) = β := by
  funext v
  have hv := congrFun S.target_sum v
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hv
  simpa [dimensions, Fin.sum_univ_succ, Nat.add_assoc, nsmul_eq_mul] using hv.symm

/-- The square index identifications of the residual, gcd, and primitive slots. -/
def indexings : ∀ j, AIdx α (S.dimensions j) ≃ VIdx α (S.dimensions j) :=
  Fin.cases S.residualIndexing (Fin.cases S.gcdIndexing (fun _ ↦ S.primitiveIndexing))

/-- Keep the residual and gcd targets fixed, and vary the primitive targets independently. -/
def targets (E : Fin M → CoordRep ℂ Q S.primitiveDimension) :
    ∀ j, CoordRep ℂ Q (S.dimensions j) :=
  Fin.cases S.residualTarget (Fin.cases S.gcdTarget E)

/-- The actual target representation used for the identical-slot specialization. -/
def splitTarget (E : Fin M → CoordRep ℂ Q S.primitiveDimension) : CoordRep ℂ Q β :=
  S.dimensions_sum ▸ coordinateDirectSum S.dimensions (S.targets E)

variable {K : Type} [Field K] [Algebra ℂ K]

end ReducedDeterminant.ResidualSlotData

namespace ReducedDeterminant

variable {Q : Type} [Quiver Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]
  {α β : Q → ℕ} (P : ReducedDeterminant α β)

/-- A source-character factor over the target function field lifts to a genuine joint
polynomial divisor with the same source character and some integral target character.
Because it divides the actual reduced polynomial, the lift survives every specialization
at which that reduced polynomial remains nonzero. -/
theorem exists_joint_character_divisor {θ : Q → ℤ}
    {f : MvPolynomial (RepVar α) (TargetFunctionField β)}
    (hf : f ∣ atGenericTarget P.polynomial)
    (hchar : f ∈ semiInvariants (TargetFunctionField β) α θ) :
    ∃ F : MvPolynomial (RepVar α ⊕ RepVar β) ℂ,
      F ∣ P.polynomial ∧
      atGenericTarget F ∈ semiInvariants (TargetFunctionField β) α θ ∧
      ∃ η : Q → ℤ, atGenericTarget (MvPolynomial.rename Sum.swap F) ∈
        semiInvariants (TargetFunctionField α) β η := by
  have hpoly : P.polynomial ≠ 0 := by
    intro hz
    exact P.generic_polynomial_ne_zero (by simp only [hz, atGenericTarget, map_zero])
  obtain ⟨F, hF, ha⟩ := MvPolynomial.exists_joint_divisor_of_dvd_genericRight hpoly
    (by simpa only [genericRight_eq_atGenericTarget] using hf)
  have ha' : Associated (atGenericTarget F) f := by
    simpa only [genericRight_eq_atGenericTarget] using ha
  obtain ⟨c, hc⟩ := exists_scalar_mul_of_associated ha'
  have hsrc : atGenericTarget F ∈ semiInvariants (TargetFunctionField β) α θ := by
    rw [hc, ← MvPolynomial.smul_eq_C_mul]
    exact (semiInvariants (TargetFunctionField β) α θ).smul_mem (c : TargetFunctionField β)
      hchar
  have hdet : P.polynomial ∣ determinantPolynomial P.indexing :=
    ⟨MvPolynomial.rename Sum.inl P.gcd, P.factorization.trans (mul_comm _ _)⟩
  have hflip : atGenericTarget
      (MvPolynomial.rename Sum.swap (determinantPolynomial P.indexing)) ≠ 0 := by
    intro hz
    have he := atGenericTarget_injective (hz.trans (map_zero _).symm)
    exact P.determinantPolynomial_ne_zero
      ((MvPolynomial.rename_injective _ (Equiv.sumComm _ _).injective)
        (he.trans (map_zero _).symm))
  obtain ⟨η, hη⟩ := exists_weight_of_dvd_semiInvariant
    (generic_flip_determinant_mem_semiInvariants P.indexing) hflip
    (map_dvd (MvPolynomial.eval₂Hom _ _) (map_dvd (MvPolynomial.rename Sum.swap)
      (hF.trans hdet)))
  exact ⟨F, hF, hsrc, η, hη⟩

end ReducedDeterminant

/-- Source character gcd one and prescribed-target spanning make the entire
determinant evaluation family primitive as a polynomial family. -/
theorem isUnit_of_dvd_all_schofield_of_characterGcdOne
    {Q : Type} [Quiver Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]
    {height : Q → ℕ} (hQ : IsAcyclicBy height)
    (hDS : ∀ a : Q → ℕ, DeterminantalSpanning ℂ a)
    {a e : Q → ℕ} {χ : Q → ℤ} (hχ : characterGcdOne a χ)
    (hw : ∀ i, a i ≠ 0 → χ i = eulerWeightRight e i)
    (τ : AIdx a e ≃ VIdx a e) (E : CoordRep ℂ Q e)
    (hE : schofieldPolyLeft τ E ≠ 0) {r : MvPolynomial (RepVar a) ℂ}
    (hr : ∀ B : CoordRep ℂ Q e, r ∣ schofieldPolyLeft τ B) : IsUnit r := by
  have hr0 : r ≠ 0 := by
    intro hz
    exact hE (by simpa only [hz, zero_dvd_iff] using hr E)
  by_contra hru
  obtain ⟨q, hq, hqr⟩ := WfDvdMonoid.exists_irreducible_factor hru hr0
  obtain ⟨s, hs, hqs⟩ := hχ q hq
  apply hqs
  have hspan : semiInvariants ℂ a χ = Submodule.span ℂ
      (Set.range fun B : CoordRep ℂ Q e ↦ schofieldPolyLeft τ B) := by
    rw [semiInvariants_eq_of_weight_eq_on_support a χ (eulerWeightRight e) hw]
    exact Reduction.sourceDeterminantalSpanningInput_of_acyclic hQ hDS a e τ
  rw [hspan] at hs
  exact dvd_of_mem_span_of_dvd q _ (fun B ↦ hqr.trans (hr B)) hs

section SlotCharacters

variable {Q : Type} [Quiver Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]
  {α : Q → ℕ}

/-- Associated nonzero polynomials have the same source weight on the actual support. -/
theorem supported_weights_eq_of_associated {K : Type*} [Field K] [Infinite K]
    {θ η : Q → ℤ} {s t : MvPolynomial (RepVar α) K}
    (hs : s ∈ semiInvariants K α θ) (ht : t ∈ semiInvariants K α η)
    (hs0 : s ≠ 0) (hst : Associated s t) : ∀ i, α i ≠ 0 → θ i = η i := by
  obtain ⟨c, hc⟩ := exists_scalar_mul_of_associated hst
  have hs' : s ∈ semiInvariants K α η := by
    rw [hc, ← MvPolynomial.smul_eq_C_mul]
    exact (semiInvariants K α η).smul_mem (c : K) ht
  apply support_eq_of_weightCharacter_eq (k := K)
  intro g
  apply Units.ext
  apply MvPolynomial.C_injective
  apply mul_right_cancel₀ hs0
  simpa only [MvPolynomial.smul_eq_C_mul] using (hs g).symm.trans (hs' g)

private theorem exists_nonzero_specializeRight {σ τ : Type}
    {p : MvPolynomial (σ ⊕ τ) ℂ} (hp : p ≠ 0) :
    ∃ y : τ → ℂ, MvPolynomial.specializeRight y p ≠ 0 := by
  obtain ⟨x, hx⟩ := (show MvPolynomial.Generically ℂ
    (fun x ↦ MvPolynomial.eval x p ≠ 0) from ⟨p, hp, fun _ h ↦ h⟩).exists_point
  refine ⟨x ∘ Sum.inr, ?_⟩
  intro hz
  have he := congrArg (MvPolynomial.eval (x ∘ Sum.inl)) hz
  rw [MvPolynomial.eval_specializeRight, map_zero] at he
  have hfun : Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) = x := by
    funext v
    cases v <;> rfl
  exact hx (hfun ▸ he)

/-- Each independent primitive determinant slot has the original supported character,
also over the common rational-function field of all slots. -/
theorem generic_slot_determinant_mem_semiInvariants {e : Q → ℕ} {χ : Q → ℤ}
    (hw : ∀ i, α i ≠ 0 → χ i = eulerWeightRight e i)
    (τ : AIdx α e ≃ VIdx α e) {M : ℕ} (j : Fin M) :
    atGenericTarget (MvPolynomial.slotPolynomial j (determinantPolynomial τ)) ∈
      semiInvariants (FractionRing (MvPolynomial (Fin M × RepVar e) ℂ)) α χ := by
  let K := FractionRing (MvPolynomial (Fin M × RepVar e) ℂ)
  let E : CoordRep K Q e := (arrowCoords e e K).symm
    (fun v ↦ algebraMap (MvPolynomial (Fin M × RepVar e) ℂ) K (MvPolynomial.X (j, v)))
  have he : atGenericTarget (MvPolynomial.slotPolynomial j (determinantPolynomial τ)) =
      schofieldPolyLeft τ E := by
    unfold atGenericTarget MvPolynomial.slotPolynomial determinantPolynomial schofieldPolyLeft
    rw [MvPolynomial.eval₂Hom_rename, MvPolynomial.eval₂Hom_map_hom]
    have hc : (algebraMap ℂ (MvPolynomial (RepVar α) K)).comp (Int.castRingHom ℂ) =
        Int.castRingHom (MvPolynomial (RepVar α) K) := by ext; simp
    rw [hc]
    apply congrArg (fun t : RepVar α ⊕ RepVar e → MvPolynomial (RepVar α) K ↦
      MvPolynomial.eval₂Hom (Int.castRingHom _) t (schofieldDetPoly α e τ))
    funext v
    cases v <;> simp [MvPolynomial.slotEmbedding, E, K]
  rw [semiInvariants_eq_of_weight_eq_on_support α χ (eulerWeightRight e) hw, he]
  exact schofieldPolyLeft_mem_semiInvariants τ E

/-- The UFD/permutation part of the character exclusion. Once a polynomial factor
of the slot product is itself invariant under every slot permutation, its source
character cannot be an intermediate positive multiple of a primitive character.
Constructing this invariant polynomial factor from a rational-function factor of the
original reduced determinant is a separate specialization step. -/
theorem not_intermediate_character_of_slot_permutation_invariance
    {ν : Type} {χ : Q → ℤ} (hχ : PrimitiveWeight α χ) {M L : ℕ}
    (hL : 0 < L) (hLM : L < M) (p : MvPolynomial (RepVar α ⊕ ν) ℂ) (hp : p ≠ 0)
    (hprimitive : ∀ r : MvPolynomial (RepVar α) ℂ,
      (∀ y : ν → ℂ, r ∣ MvPolynomial.specializeRight y p) → IsUnit r)
    (hslot : ∀ j : Fin M, atGenericTarget (MvPolynomial.slotPolynomial j p) ∈
      semiInvariants (FractionRing (MvPolynomial (Fin M × ν) ℂ)) α χ)
    {F : MvPolynomial (RepVar α ⊕ (Fin M × ν)) ℂ}
    (hF : F ∣ ∏ j : Fin M, MvPolynomial.slotPolynomial j p)
    (hchar : atGenericTarget F ∈
      semiInvariants (FractionRing (MvPolynomial (Fin M × ν) ℂ)) α (L • χ))
    (hperm : ∀ π : Equiv.Perm (Fin M), Associated (MvPolynomial.permuteSlots π F) F) :
    False := by
  classical
  let K := FractionRing (MvPolynomial (Fin M × ν) ℂ)
  obtain ⟨f, hf, hprod⟩ := MvPolynomial.exists_factors_of_dvd_product
    (fun j : Fin M ↦ MvPolynomial.slotPolynomial j p) hF
  have hf0 (j : Fin M) : f j ≠ 0 :=
    ne_zero_of_dvd_ne_zero (MvPolynomial.slotPolynomial_ne_zero j hp) (hf j)
  have hgen0 {s : MvPolynomial (RepVar α ⊕ (Fin M × ν)) ℂ} (hs : s ≠ 0) :
      atGenericTarget s ≠ 0 := by
    intro hz
    exact hs (atGenericTarget_injective (hz.trans (map_zero _).symm))
  have hw (j : Fin M) : ∃ η : Q → ℤ,
      atGenericTarget (f j) ∈ semiInvariants K α η := by
    apply exists_weight_of_dvd_semiInvariant (hslot j)
      (hgen0 (MvPolynomial.slotPolynomial_ne_zero j hp))
    exact map_dvd (MvPolynomial.eval₂Hom _ _) (hf j)
  choose η hη using hw
  have hηeq (i j : Fin M) : ∀ v, α v ≠ 0 → η i v = η j v := by
    let π : Equiv.Perm (Fin M) := Equiv.swap i j
    have ha := MvPolynomial.associated_slot_factors_of_permutation_invariance hp
      hprimitive f hf hprod π (hperm π) i
    have haj : Associated (MvPolynomial.permuteSlots π (f i)) (f j) := by
      simpa only [π, Equiv.swap_apply_left] using ha
    obtain ⟨y, hy⟩ := exists_nonzero_specializeRight (hf0 j)
    have hspec := haj.map (MvPolynomial.specializeRight y)
    have hspec0 : MvPolynomial.specializeRight y (MvPolynomial.permuteSlots π (f i)) ≠ 0 :=
      fun hz ↦ hy (hspec.eq_zero_iff.mp hz)
    have hi : MvPolynomial.specializeRight y (MvPolynomial.permuteSlots π (f i)) ∈
        semiInvariants ℂ α (η i) := by
      rw [MvPolynomial.specializeRight_permuteSlots]
      exact specializeRight_mem_semiInvariants_of_generic (hη i) _
    exact supported_weights_eq_of_associated hi
      (specializeRight_mem_semiInvariants_of_generic (hη j) y) hspec0 hspec
  have hsum : (∏ j, atGenericTarget (f j)) ∈ semiInvariants K α (∑ j, η j) := by
    have h (s : Finset (Fin M)) : (∏ j ∈ s, atGenericTarget (f j)) ∈
        semiInvariants K α (∑ j ∈ s, η j) := by
      induction s using Finset.induction_on with
      | empty => simpa only [Finset.prod_empty, Finset.sum_empty] using one_mem_semiInvariants
      | insert j s hj ih =>
        rw [Finset.prod_insert hj, Finset.sum_insert hj]
        exact mul_mem_semiInvariants (hη j) ih
    exact h Finset.univ
  have hF0 : F ≠ 0 :=
    ne_zero_of_dvd_ne_zero (Finset.prod_ne_zero_iff.mpr
      (fun j _ ↦ MvPolynomial.slotPolynomial_ne_zero j hp)) hF
  have htotal : ∀ v, α v ≠ 0 → (∑ j, η j) v = (L • χ) v := by
    have ha' : Associated (atGenericTarget F) (∏ j, atGenericTarget (f j)) := by
      simpa only [map_prod, genericRight_eq_atGenericTarget] using
        hprod.map MvPolynomial.genericRight
    exact supported_weights_eq_of_associated hsum hchar
      (fun hz ↦ hgen0 hF0 (ha'.eq_zero_iff.mpr hz)) ha'.symm
  let i₀ : Fin M := ⟨0, lt_trans hL hLM⟩
  apply hχ.not_exists_intermediate_slot_character hL hLM
  refine ⟨η i₀, ?_⟩
  intro v hv
  have ht := htotal v hv
  simp only [Finset.sum_apply, Pi.smul_apply, nsmul_eq_mul] at ht
  have he : (∑ j : Fin M, η j v) = (M : ℤ) * η i₀ v := by
    calc
      _ = ∑ _j : Fin M, η i₀ v :=
        Finset.sum_congr rfl (fun j _ ↦ hηeq j i₀ v hv)
      _ = _ := by simp
  exact he.symm.trans ht

end SlotCharacters

namespace TestRelation

variable {p : Pair} (T : TestRelation p)

/-- The row consumer uses the supported conclusion only for its actual diagonal.
It does not require the global P6 proposition on all reduced determinants. -/
theorem not_of_splitSpecialization_of_characterExclusion (S : T.SplitSpecialization)
    (hrow : SupportedCharacterExclusion S.diagonal) : False := by
  obtain ⟨q, χ, hq, hχ, hcharRow⟩ := exists_primitiveWeight_multiple T.character_nonzero
  obtain ⟨G, J, hfactor, _, _, hchar⟩ := T.exists_character_factor_of_splitSpecialization S
  have hdiag0 := S.row_diagonal.ne_zero_iff.mp S.row_nonzero
  have hGdiag : G ∣ atGenericTarget S.diagonal.polynomial :=
    (show G ∣ _ from ⟨J, hfactor⟩).trans S.row_diagonal.dvd
  obtain ⟨s, hs, hs0, hds⟩ := S.diagonal.exists_generic_weight_space hdiag0
  have hchar' : MvPolynomial.HasPolynomialCharacter (algebraMap ℂ _)
      (gaugeSubstitution (T.decomposition.dimension T.row))
      (fun g ↦ (weightCharacter (T.columnSize • T.rowCharacter) g : ℂ)) G := by
    simpa only [weightCharacter_nsmul, Units.val_pow_eq_pow_val] using hchar
  have hmem := mem_semiInvariants_of_dvd_hasPolynomialCharacter (algebraMap ℂ _)
    hs hs0 (hGdiag.trans hds) hchar'
  have hsupp : ∀ i, T.decomposition.dimension T.row i ≠ 0 →
      (T.columnSize • T.rowCharacter) i = ((T.columnSize * q) • χ) i := by
    intro i hi
    change (T.columnSize : ℤ) * T.rowCharacter i =
      ((T.columnSize * q : ℕ) : ℤ) * χ i
    rw [hcharRow i hi, Nat.cast_mul, mul_assoc]
  have hmem' : G ∈ semiInvariants
      (TargetFunctionField (T.decomposition.groupTarget (T.decomposition.group T.row)))
      (T.decomposition.dimension T.row) ((T.columnSize * q) • χ) := by
    intro g
    rw [hmem g, weightCharacter_eq_of_support_eq hsupp]
  have hm : 0 < T.rowLabels.count * q :=
    Nat.mul_pos (lt_trans T.positive T.proper) hq
  have hl : 0 < T.columnSize * q := Nat.mul_pos T.positive hq
  have hlm : T.columnSize * q < T.rowLabels.count * q :=
    Nat.mul_lt_mul_of_pos_right T.proper hq
  exact hrow _ _ _ S.diagonal.gcd_mem_gcdWeight hm hχ (by
    intro i hi
    rw [SplitSpecialization.diagonal_character T S i hi,
      hcharRow i hi, Nat.cast_mul, mul_assoc]) _ hl hlm ⟨G, hGdiag, hmem'⟩

end TestRelation

end StretchedLRFiniteness.Skeleton
