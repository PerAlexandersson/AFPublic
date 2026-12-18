/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.SplitSpecialization
import AFPublic.StretchedLRFiniteness.Skeleton.CoreLemma1
import AFPublic.Shared.RepresentationTheory.Quiver.FixedDivisor.EqualDimensional
import Mathlib.Tactic
import AFPublic.Shared.SymmetricFunctions.LittlewoodRichardson.FinitenessMain
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Core lemma 1 on supported test sources

## Main declarations

* `CoreLemma1Supported`: the two P6 conclusions for diagonal test pairs of reduced parents.
* `ReducedDeterminant.residual_characterGcdOne`: removing the genuine gcd leaves a
  complete residual character space with gcd one, without sincerity of the test source.
* `ReducedDeterminant.source_space_eq_gcd_mul`, `finrank_gcd_weight_eq_one`: the
  complete-space division step, under an explicit prescribed-target span.
* `PrimitiveWeight.not_exists_intermediate_slot_character`: the integral obstruction
  at the end of the split-slot argument.
* `reducibleBranchAt_of_core_inputs_supported` and the corresponding finiteness endpoints:
  the existing consumers only need supported P6 on the actual test diagonals.

Sources: companion `core-lemma-1`, `factors-proposition-1`, `factors-lemma-2`,
`local-extension-blocks-and-residues`, and `core-completion-of-the-argument`.
The supported P6 proposition remains an input: the polynomial split-slot construction
and diagonal mixed-prime squarefreeness are not fields of `TestDecomposition` or either
split structure. We do not infer them from the reducedness of the parent pair.
-/

@[expose] public section

noncomputable section

namespace StretchedLRFiniteness.Skeleton

open Quiver Quiver.RepSpace LittlewoodRichardson

/-- The two conclusions of P6, with all character equalities restricted to source support.
The source dimension is allowed to vanish at vertices and its removed gcd may be nonunit. -/
def SupportedCoreConclusion {Q : Type} [Quiver Q] [Fintype Q]
    [∀ i j : Q, Fintype (i ⟶ j)] {α β : Q → ℕ} (P : ReducedDeterminant α β) : Prop :=
  Squarefree (atGeometricGenericTarget P.polynomial) ∧
    ∀ (γ χ : Q → ℤ) (M : ℕ),
      P.gcd ∈ semiInvariants ℂ α γ → 0 < M → PrimitiveWeight α χ →
      (∀ i, α i ≠ 0 → eulerWeightRight β i - γ i = (M : ℤ) * χ i) →
      ∀ L : ℕ, 0 < L → L < M →
        ¬ ∃ f : MvPolynomial (RepVar α) (TargetFunctionField β),
          f ∣ atGenericTarget P.polynomial ∧
            f ∈ semiInvariants (TargetFunctionField β) α (L • χ)

/-- Faithful consumer-level P6: the source is one test dimension, and the target is that
same test's group target. Reducedness belongs to the parent pair, not to this diagonal.
No primitivity of the supported Euler character, unit test gcd, or test-unit
squarefreeness is built into this proposition as an unproved premise. -/
def CoreLemma1Supported : Prop :=
  ∀ (p : Pair), p.IsReduced → ∀ D : TestDecomposition p, ∀ i : Fin D.count,
    ∀ P : ReducedDeterminant (D.dimension i) (D.groupTarget (D.group i)),
      SupportedCoreConclusion P

namespace ReducedDeterminant

variable {Q : Type} [Quiver Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]
  {α β : Q → ℕ} (P : ReducedDeterminant α β)

/-- A genuine reduced determinant cannot vanish at the independent generic target. -/
theorem generic_polynomial_ne_zero : atGenericTarget P.polynomial ≠ 0 := by
  have hp0 : P.polynomial ≠ 0 := by
    intro h
    apply P.determinantPolynomial_ne_zero
    rw [P.factorization, h, mul_zero]
  intro h
  apply hp0
  apply atGenericTarget_injective
  simpa only [atGenericTarget, map_zero] using h

/-- The source gcd removal leaves gcd one in the complete residual character space.
Only determinant membership and maximality of the actual gcd are needed. In particular
this does not assert that the original test-unit gcd is one. -/
theorem residual_characterGcdOne {γ : Q → ℤ}
    (hγ : P.gcd ∈ semiInvariants ℂ α γ) :
    characterGcdOne α (eulerWeightRight β - γ) := by
  intro f hf
  by_contra hn
  push Not at hn
  have hcommon : ∀ B : CoordRep ℂ Q β, P.gcd * f ∣ schofieldPolyLeft P.indexing B := by
    intro B
    obtain ⟨r, hr⟩ := P.isGcd.2.1 B
    have hrmem : r ∈ semiInvariants ℂ α (eulerWeightRight β - γ) := by
      apply semiInvariants_of_mul_mem hγ P.isGcd.1
      have hs := schofieldPolyLeft_mem_semiInvariants P.indexing B
      rw [hr] at hs
      simpa only [add_sub_cancel] using hs
    obtain ⟨s, hs⟩ := hn r hrmem
    refine ⟨s, ?_⟩
    rw [hr, hs, mul_assoc]
  obtain ⟨r, hr⟩ := P.isGcd.2.2 (P.gcd * f) hcommon
  apply hf.not_isUnit
  apply isUnit_of_dvd_one
  refine ⟨r, ?_⟩
  apply mul_left_cancel₀ P.isGcd.1
  simpa only [mul_one, mul_assoc] using hr

/-- At least one nonzero determinant evaluation survives division by the source gcd. -/
theorem residual_space_ne_bot {γ : Q → ℤ}
    (hγ : P.gcd ∈ semiInvariants ℂ α γ) :
    semiInvariants ℂ α (eulerWeightRight β - γ) ≠ ⊥ := by
  obtain ⟨B, hB⟩ := P.exists_nonzero_evaluation
  obtain ⟨r, hr⟩ := P.isGcd.2.1 B
  have hr0 : r ≠ 0 := by
    intro h
    exact hB (by rw [hr, h, mul_zero])
  have hrmem : r ∈ semiInvariants ℂ α (eulerWeightRight β - γ) := by
    apply semiInvariants_of_mul_mem hγ P.isGcd.1
    have hs := schofieldPolyLeft_mem_semiInvariants P.indexing B
    rw [hr] at hs
    simpa only [add_sub_cancel] using hs
  exact (Submodule.ne_bot_iff _).mpr ⟨r, hrmem, hr0⟩

/-- Fixed-dimension source spanning gives the complete residual space after division.
For a nonsincere source this span equality is an explicit hypothesis, not a consequence
of merely prescribing a weight on the support. -/
theorem source_space_eq_gcd_mul {γ : Q → ℤ}
    (hγ : P.gcd ∈ semiInvariants ℂ α γ)
    (hspan : semiInvariants ℂ α (eulerWeightRight β) =
      Submodule.span ℂ (Set.range fun B : CoordRep ℂ Q β ↦
        schofieldPolyLeft P.indexing B)) :
    semiInvariants ℂ α (eulerWeightRight β) =
      (semiInvariants ℂ α (eulerWeightRight β - γ)).map
        (LinearMap.mulLeft ℂ P.gcd) := by
  have hdiv : ∀ s ∈ semiInvariants ℂ α (eulerWeightRight β), P.gcd ∣ s := by
    intro s hs
    rw [hspan] at hs
    induction hs using Submodule.span_induction with
    | mem s hs => obtain ⟨B, rfl⟩ := hs; exact P.isGcd.2.1 B
    | zero => exact dvd_zero P.gcd
    | add s t _ _ hs ht => exact dvd_add hs ht
    | smul c s _ hs =>
      rw [MvPolynomial.smul_eq_C_mul]
      exact dvd_mul_of_dvd_right hs _
  ext s
  constructor
  · intro hs
    obtain ⟨r, hr⟩ := hdiv s hs
    refine Submodule.mem_map.mpr ⟨r, ?_, hr.symm⟩
    apply semiInvariants_of_mul_mem hγ P.isGcd.1
    simpa only [add_sub_cancel] using (hr ▸ hs)
  · intro hs
    obtain ⟨r, hr, rfl⟩ := Submodule.mem_map.mp hs
    change P.gcd * r ∈ _
    simpa only [add_sub_cancel] using mul_mem_semiInvariants hγ hr

/-- The gcd's own complete character space is a line, under the explicit prescribed
source span. This is the second paragraph of the supported split-slot proof. -/
theorem finrank_gcd_weight_eq_one (hDS : DeterminantalSpanning ℂ α)
    {γ : Q → ℤ} (hγ : P.gcd ∈ semiInvariants ℂ α γ)
    (hspan : semiInvariants ℂ α (eulerWeightRight β) =
      Submodule.span ℂ (Set.range fun B : CoordRep ℂ Q β ↦
        schofieldPolyLeft P.indexing B)) :
    Module.finrank ℂ (semiInvariants ℂ α γ) = 1 := by
  apply finrank_semiInvariants_eq_one_of_mul_eq hDS hγ P.isGcd.1
    (P.residual_space_ne_bot hγ)
  simpa only [sub_add_cancel] using P.source_space_eq_gcd_mul hγ hspan

/-- If the primitive residual ray is effective, fixed-prime persistence transfers gcd
one from its positive multiple to the primitive space. Effectivity itself still needs
supported saturation; it is not inferred here. -/
theorem primitive_characterGcdOne_of_effective (hDS : DeterminantalSpanning ℂ α)
    {γ χ : Q → ℤ} {M : ℕ} (hM : 0 < M)
    (hγ : P.gcd ∈ semiInvariants ℂ α γ)
    (hχ : semiInvariants ℂ α χ ≠ ⊥)
    (hw : ∀ i, α i ≠ 0 → eulerWeightRight β i - γ i = (M : ℤ) * χ i) :
    characterGcdOne α χ := by
  intro f hf
  by_contra hn
  push Not at hn
  obtain ⟨s, hs, hfs⟩ := P.residual_characterGcdOne hγ f hf
  apply hfs
  apply dvd_of_mem_semiInvariants_nsmul_of_spanning hDS hχ hf hn hM
  rw [← semiInvariants_eq_of_weight_eq_on_support α (eulerWeightRight β - γ) (M • χ)
    (fun i hi ↦ by simpa only [Pi.sub_apply, Pi.smul_apply, nsmul_eq_mul] using hw i hi)]
  exact hs

end ReducedDeterminant

namespace PrimitiveWeight

/-- Equal integral characters from all `M` slots would give `M η = L χ` on the support.
Primitivity excludes this when `0 < L < M`. The proof uses the least positive multiple
of `χ` lying in the lattice `M ℤ`, rather than choosing a Bezout representation. -/
theorem not_exists_intermediate_slot_character {Q : Type} {α : Q → ℕ} {χ : Q → ℤ}
    (hχ : PrimitiveWeight α χ) {M L : ℕ} (hL : 0 < L) (hLM : L < M) :
    ¬ ∃ η : Q → ℤ, ∀ i, α i ≠ 0 → (M : ℤ) * η i = (L : ℤ) * χ i := by
  classical
  rintro ⟨η, hη⟩
  let D : ℕ → Prop := fun n ↦ 0 < n ∧
    ∃ ξ : Q → ℤ, ∀ i, α i ≠ 0 → (M : ℤ) * ξ i = (n : ℤ) * χ i
  have hex : ∃ n, D n := ⟨L, hL, η, hη⟩
  let l := Nat.find hex
  obtain ⟨hl, ξ, hξ⟩ := Nat.find_spec hex
  have hlL : l ≤ L := Nat.find_min' hex ⟨hL, η, hη⟩
  have hr0 : M % l = 0 := by
    by_contra hr
    have hrem : D (M % l) := by
      refine ⟨Nat.pos_of_ne_zero hr, fun i ↦ χ i - (M / l : ℕ) * ξ i, ?_⟩
      intro i hi
      have h := hξ i hi
      change (M : ℤ) * ξ i = (l : ℤ) * χ i at h
      have hdiv : ((M % l : ℕ) : ℤ) + (l : ℤ) * (M / l : ℕ) = M := by
        exact_mod_cast Nat.mod_add_div M l
      linear_combination -(χ i) * hdiv - ((M / l : ℕ) : ℤ) * h
    have hmin : l ≤ M % l := Nat.find_min' hex hrem
    exact (Nat.not_le_of_lt (Nat.mod_lt M hl)) hmin
  obtain ⟨n, hn⟩ := Nat.dvd_of_mod_eq_zero hr0
  have hn1 : n = 1 := hχ.2 n ⟨ξ, by
    intro i hi
    have h := hξ i hi
    change (M : ℤ) * ξ i = (l : ℤ) * χ i at h
    have he : (M : ℤ) = (l : ℤ) * n := by exact_mod_cast hn
    have hp : (0 : ℤ) < l := by exact_mod_cast hl
    apply mul_left_cancel₀ (ne_of_gt hp)
    rw [← mul_assoc, ← he]
    exact h.symm⟩
  lia

end PrimitiveWeight

namespace TestDecomposition

variable {p : Pair} (D : TestDecomposition p)

/-- The stored generic integrality supplies an independently chosen nonzero target
polynomial for each test. -/
theorem exists_nonzero_target_evaluations :
    ∃ A : ∀ i, CoordRep ℂ p.quiver.Vertex (D.dimension i),
      ∀ i, targetDeterminant (D.test i).indexing (A i) ≠ 0 := by
  have h (i : Fin D.count) := (D.target_integral i).exists_point
  choose x hx using h
  exact ⟨fun i ↦ (arrowCoords (D.dimension i) (D.dimension i) ℂ).symm (x i),
    fun i ↦ (hx i).ne_zero⟩

end TestDecomposition

namespace TestRelation

variable {p : Pair} (T : TestRelation p)

/-- P6 excludes the factor constructed by `core-lemma-2` after diagonal specialization. -/
theorem not_of_splitSpecialization_supported (h₁ : CoreLemma1Supported)
    (hp : p.IsReduced) (S : T.SplitSpecialization) : False := by
  obtain ⟨q, χ, hq, hχ, hrow⟩ := exists_primitiveWeight_multiple T.character_nonzero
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
      (T.columnSize • T.rowCharacter) i =
        ((T.columnSize * q) • χ) i := by
    intro i hi
    change (T.columnSize : ℤ) * T.rowCharacter i =
      ((T.columnSize * q : ℕ) : ℤ) * χ i
    rw [hrow i hi, Nat.cast_mul, mul_assoc]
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
  exact (h₁ p hp T.decomposition T.row S.diagonal).2 _ _ _
    S.diagonal.gcd_mem_gcdWeight hm hχ (by
      intro i hi
      rw [SplitSpecialization.diagonal_character T S i hi, hrow i hi, Nat.cast_mul, mul_assoc])
    _ hl hlm ⟨G, hGdiag, hmem'⟩

/-- P6 and the diagonal split family supply the entire specialization required by
`core-lemma-2`, including the transverse line and its simple rational root. -/
theorem SplitDiagonalFamily.exists_splitSpecialization_supported
    (S : T.SplitDiagonalFamily) (h₁ : CoreLemma1Supported) (hp : p.IsReduced) :
    Nonempty T.SplitSpecialization := by
  have hcol0 : atGenericTarget S.columnDiagonal.polynomial ≠ 0 := by
    intro hz
    have hdeg := S.column_nonconstant
    rw [hz, MvPolynomial.totalDegree_zero] at hdeg
    exact (lt_irrefl 0) hdeg
  have hsq := (h₁ p hp T.decomposition T.column S.columnDiagonal).1
  obtain ⟨y, x, s, hy, hx, hs⟩ := exists_smooth_specialization_on_open
    S.columnDiagonal.polynomial hsq
    (S.columnDiagonal.geometricGeneric_not_isUnit_of_totalDegree_pos S.column_nonconstant)
    S.openPolynomial S.open_nonzero
  have hx' : MvPolynomial.eval x (atComplexTarget S.columnDiagonal.polynomial y) = 0 := by
    rwa [eval_atComplexTarget]
  have hs' : MvPolynomial.eval x (MvPolynomial.pderiv s
      (atComplexTarget S.columnDiagonal.polynomial y)) ≠ 0 := by
    rwa [pderiv_atComplexTarget, eval_atComplexTarget]
  obtain ⟨line, h0, h1⟩ := exists_simple_root_line_of_associated_map
    (algebraMap ℂ _) (S.column_diagonal y hy) x s hx' hs'
  exact ⟨{
    diagonal := S.rowDiagonal
    point := S.point y
    row_nonzero := S.row_nonzero y hy
    row_diagonal := S.row_diagonal y hy
    line := line
    root := 0
    root_zero := h0
    root_simple := h1 }⟩

end TestRelation

/-- Completion of the reducible branch, retaining exactly P7's smaller-bound premise. -/
theorem reducibleBranchAt_of_core_inputs_supported
    (h₁ : CoreLemma1Supported) (h₃ : CoreLemma3) (hSplit : SplitSpecializationInput)
    {k D : ℕ} (hk : 1 ≤ k) (hD : SmallerLRBound k D) : ReducibleBranchAt k := by
  obtain ⟨B, hB⟩ := h₃ k D hk hD
  refine ⟨B, ?_⟩
  intro p hpk hp hLR hsrc htgt
  by_contra hirr
  obtain ⟨T⟩ := hB p hpk hp hLR hirr hsrc htgt
  obtain ⟨S⟩ := hSplit p hp hLR T
  exact T.not_of_splitSpecialization_supported h₁ hp S

/-- P3--P7 bound terminal degrees once smaller coefficients are bounded.
This is the completion step needed inside the least-failure induction. -/
theorem terminalSourceDegreeBound_of_core_inputs_supported
    (hTr : DegreeTransfer) (hRed : ReducedPairExists) (hIrr : IrreducibleBranch)
    (h₁ : CoreLemma1Supported) (h₃ : CoreLemma3) (hSplit : SplitSpecializationInput)
    {k D : ℕ} (hk : 1 ≤ k) (hD : SmallerLRBound k D) :
    ∃ E, TerminalSourceDegreeBound k E := by
  obtain ⟨R, hR⟩ := hRed k D hk hD
  obtain ⟨A, hA⟩ := hIrr k hk
  obtain ⟨B, hB⟩ := reducibleBranchAt_of_core_inputs_supported h₁ h₃ hSplit hk hD
  obtain ⟨E, hE⟩ := hTr.exists_terminal_source_bound k (max R (max A B))
  refine ⟨E, fun p hp hpk ↦ hE p hp hpk ?_⟩
  by_contra hmin
  obtain ⟨q, hqk, hq, hLR, hsq, htq⟩ := hR p hp hpk (by lia) (by lia)
  have hirq := hB q hqk hq hLR (by lia) (by lia)
  have hm := hA q hqk hq hLR hirq
  lia

/-- The concrete least-failure induction, with P6 and P7 replacing the old
`ReducibleBranch` hypothesis. The additional geometric input is explicitly named. -/
theorem exists_lrDim_bound_of_core_inputs_supported
    (hRec : ReciprocalReduction) (hTr : DegreeTransfer) (hRed : ReducedPairExists)
    (hIrr : IrreducibleBranch) (h₁ : CoreLemma1Supported) (h₃ : CoreLemma3)
    (hSplit : SplitSpecializationInput) :
    ∀ k, 1 ≤ k → ∃ D, ∀ T : LRTriple,
      lrStretch T.lam T.mu T.nu 1 = k → lrDim T.lam T.mu T.nu ≤ D := by
  exact exists_lrDim_bound_of_terminal_bounds hRec
    (fun _ _ hk hD ↦ terminalSourceDegreeBound_of_core_inputs_supported
      hTr hRed hIrr h₁ h₃ hSplit hk hD)

/-- Conditional LR finiteness with numerical reciprocal reduction and P3--P7,
together with the explicit outstanding split-target construction. -/
theorem finite_lrStretch_of_core_inputs_supported
    (hRec : ReciprocalReduction) (hTr : DegreeTransfer) (hRed : ReducedPairExists)
    (hIrr : IrreducibleBranch) (h₁ : CoreLemma1Supported) (h₃ : CoreLemma3)
    (hSplit : SplitSpecializationInput) {k : ℕ} (hk : 1 ≤ k) :
    {f : ℕ+ → ℕ | ∃ lam μ ν : YoungDiagram,
      (f = fun n : ℕ+ ↦ lrStretch lam μ ν n) ∧ f 1 = k}.Finite := by
  apply (finite_lrStretch_iff_exists_lrDim_le' hk).mpr
  obtain ⟨D, hD⟩ := exists_lrDim_bound_of_core_inputs_supported
    hRec hTr hRed hIrr h₁ h₃ hSplit k hk
  exact ⟨D, fun lam μ ν hcoeff ↦ hD ⟨lam, μ, ν⟩ hcoeff⟩

/-- P6 discharges the simple-root part of the old split-specialization input. -/
theorem splitSpecializationInput_of_splitDiagonalFamilyInput_supported
    (h₁ : CoreLemma1Supported) (hDiag : SplitDiagonalFamilyInput) : SplitSpecializationInput := by
  intro p hp hLR T
  obtain ⟨S⟩ := hDiag p hp hLR T
  exact S.exists_splitSpecialization_supported T h₁ hp

/-- Conditional finiteness with split-target diagonal geometry as the reduced input.
P6 supplies geometric squarefreeness, and the algebra above supplies the transverse line
and simple rational root required by the completion assembly. -/
theorem finite_lrStretch_of_core_inputs_and_splitDiagonalFamily_supported
    (hRec : ReciprocalReduction) (hTr : DegreeTransfer) (hRed : ReducedPairExists)
    (hIrr : IrreducibleBranch) (h₁ : CoreLemma1Supported) (h₃ : CoreLemma3)
    (hDiag : SplitDiagonalFamilyInput) {k : ℕ} (hk : 1 ≤ k) :
    {f : ℕ+ → ℕ | ∃ lam μ ν : YoungDiagram,
      (f = fun n : ℕ+ ↦ lrStretch lam μ ν n) ∧ f 1 = k}.Finite := by
  exact finite_lrStretch_of_core_inputs_supported hRec hTr hRed hIrr h₁ h₃
    (splitSpecializationInput_of_splitDiagonalFamilyInput_supported h₁ hDiag) hk

end StretchedLRFiniteness.Skeleton
