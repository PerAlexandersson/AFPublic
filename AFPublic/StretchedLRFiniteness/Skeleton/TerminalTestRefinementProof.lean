/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.FintypeOpposite

public import AFPublic.StretchedLRFiniteness.Skeleton.TerminalTestRefinement
import AFPublic.StretchedLRFiniteness.Skeleton.CoreLemma1
import AFPublic.StretchedLRFiniteness.Skeleton.ReducibleAssembly
import Mathlib.Tactic
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.InjectiveStabilization
import AFPublic.StretchedLRFiniteness.Skeleton.FactorGroupDecomposition
public import AFPublic.Shared.RingTheory.MvPolynomial.FactorEvaluationSpans
import AFPublic.StretchedLRFiniteness.Skeleton.CoreLemma3Relations
import AFPublic.Shared.RepresentationTheory.Quiver.SemiInvariant.CoreLemma1
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.MvPolynomial.Nilpotent

/-! # Algebraic steps in terminal test refinement -/

@[expose] public section

noncomputable section

namespace StretchedLRFiniteness.Skeleton

open Quiver Quiver.RepSpace

theorem leftWeight_eq_coordinate {Q : Type} [Quiver Q] [Fintype Q]
    [∀ i j : Q, Fintype (i ⟶ j)] (d : Q → ℕ) :
    eulerWeightLeft d = Reduction.coordLeftEulerWeight d := by
  classical
  funext v
  exact (Reduction.coordLeftEulerWeight_eq_eulerForm d v).symm

/-- A nonzero complete target space gives an actual positive pair at the prescribed
source dimension, using fixed-dimension target spanning. -/
theorem positive_of_target_space_ne_bot {p : Pair}
    (hSpan : Reduction.TargetDeterminantalSpanningInput ℂ p.quiver.Vertex)
    {d : p.quiver.Vertex → ℕ} (hne : testTargetSpace p d ≠ ⊥) :
    IsPositivePair d p.target := by
  classical
  have hE : eulerForm p.quiver.Vertex (fun v ↦ (d v : ℤ))
      (fun v ↦ (p.target v : ℤ)) = 0 := by
    by_contra h
    apply hne
    change semiInvariants ℂ p.target (eulerWeightLeft d) = ⊥
    rw [leftWeight_eq_coordinate]
    exact Reduction.semiInvariants_eq_bot_of_weight_ne_zero _
      (by rwa [Reduction.weight_coordLeftEulerWeight])
  let τ := Reduction.schofieldIndexOfEulerZero d p.target hE
  have hex : ∃ A : CoordRep ℂ p.quiver.Vertex d, targetDeterminant τ A ≠ 0 := by
    by_contra! h
    apply hne
    change semiInvariants ℂ p.target (eulerWeightLeft d) = ⊥
    rw [leftWeight_eq_coordinate, hSpan d p.target τ, Submodule.span_eq_bot]
    rintro _ ⟨A, rfl⟩
    exact h A
  obtain ⟨A, hA⟩ := hex
  obtain ⟨x, hx⟩ := (show MvPolynomial.Generically ℂ
    (fun x ↦ MvPolynomial.eval x (targetDeterminant τ A) ≠ 0) from
      ⟨_, hA, fun _ h ↦ h⟩).exists_point
  let B : CoordRep ℂ p.quiver.Vertex p.target := (arrowCoords p.target p.target ℂ).symm x
  have hdet : schofieldDet τ A B ≠ 0 := by
    rw [← Reduction.eval_schofieldPolyRight]
    simpa only [B, targetDeterminant, Reduction.schofieldPolyRight,
      LinearEquiv.apply_symm_apply] using hx
  exact ⟨hE, Nat.eq_zero_of_le_zero ((genericHom_le A B).trans_eq
    (Submodule.finrank_eq_zero.mpr ((schofieldDet_ne_zero_iff τ A B).mp hdet)))⟩

/-- The complete group spaces span the full target system. Factor evaluation gives
one inclusion; the dimension sum and character multiplication give the other. -/
theorem FactorGroupDecompositionData.target_space_product {p : Pair}
    (F : FactorGroupDecompositionData p) :
    (∏ g, testTargetSpace p (F.groupSource g)) = testTargetSpace p p.source := by
  classical
  apply le_antisymm
  · have hs : ∑ g, eulerWeightLeft (F.groupSource g) = eulerWeightLeft p.source := by
      rw [← eulerWeightLeft_sum]
      congr 1
      funext v
      simpa only [Finset.sum_apply] using F.source_sum v
    simpa only [testTargetSpace, hs] using
      (prod_semiInvariants_le (K := ℂ) (α := p.target)
        (fun g ↦ eulerWeightLeft (F.groupSource g)))
  · change semiInvariants ℂ p.target (eulerWeightLeft p.source) ≤ _
    rw [← F.full_unit, ← targetEvaluationSpan_determinantPolynomial]
    have he : Associated (MvPolynomial.rename Sum.swap (determinantPolynomial F.indexing))
        (∏ g, MvPolynomial.rename Sum.swap (F.polynomial g)) := by
      simpa only [map_prod] using F.factorization.map (MvPolynomial.rename (R := ℂ) Sum.swap)
    exact MvPolynomial.sourceEvaluationSpan_le_prod_of_associated_prod _
      (fun g ↦ MvPolynomial.rename Sum.swap (F.polynomial g)) _ he
      (fun g x ↦ specializeRight_mem_semiInvariants_of_generic (F.target_character g) x)

/-- Every group character is effective: a nonzero joint prime has a nonzero complex
specialization, which remains in the prescribed target character space. -/
theorem FactorGroupDecompositionData.target_space_ne_bot {p : Pair}
    (F : FactorGroupDecompositionData p) (g : Fin F.groupCount) :
    testTargetSpace p (F.groupSource g) ≠ ⊥ := by
  have hP : MvPolynomial.rename Sum.swap (F.polynomial g) ≠ 0 := by
    intro h
    apply (F.irreducible g).ne_zero
    exact (MvPolynomial.rename_injective _ (Equiv.sumComm _ _).injective)
      (h.trans (map_zero _).symm)
  obtain ⟨z, hz⟩ := (show MvPolynomial.Generically ℂ
    (fun z ↦ MvPolynomial.eval z (MvPolynomial.rename Sum.swap (F.polynomial g)) ≠ 0) from
      ⟨_, hP, fun _ h ↦ h⟩).exists_point
  let x := fun v ↦ z (Sum.inr v)
  let y := fun v ↦ z (Sum.inl v)
  refine (testTargetSpace p (F.groupSource g)).ne_bot_iff.mpr
    ⟨MvPolynomial.specializeRight x (MvPolynomial.rename Sum.swap (F.polynomial g)),
      specializeRight_mem_semiInvariants_of_generic (F.target_character g) x, ?_⟩
  intro h
  apply hz
  have he := MvPolynomial.eval_specializeRight
    (MvPolynomial.rename Sum.swap (F.polynomial g)) y x
  have helim : Sum.elim y x = z := by funext v; cases v <;> rfl
  rw [h, map_zero, helim] at he
  exact he.symm

/-- The first frozen obligation follows from the actual factor-group fields and
target determinantal spanning; no further root construction assumption is needed. -/
theorem factorGroupRefinementRootInput_of_target_spanning
    (hSpan : ∀ Q : FiniteAcyclicQuiver, Reduction.TargetDeterminantalSpanningInput ℂ Q.Vertex) :
    FactorGroupRefinementRootInput := by
  intro p _ F
  exact ⟨fun g ↦ positive_of_target_space_ne_bot (hSpan p.quiver) (F.target_space_ne_bot g),
    F.target_space_product⟩

namespace ReducedDeterminant

variable {p : Pair} {d : p.quiver.Vertex → ℕ} (P : ReducedDeterminant d p.target)

/-- Maximality of the actual source gcd excludes every residual pure source divisor. -/
theorem isUnit_of_rename_inl_dvd {r : MvPolynomial (RepVar d) ℂ}
    (hr : MvPolynomial.rename Sum.inl r ∣ P.polynomial) : IsUnit r := by
  have hdiv : MvPolynomial.rename Sum.inl (P.gcd * r) ∣ determinantPolynomial P.indexing := by
    rw [map_mul, P.factorization]
    exact mul_dvd_mul_left _ hr
  have heval (B : CoordRep ℂ p.quiver.Vertex p.target) :
      P.gcd * r ∣ schofieldPolyLeft P.indexing B := by
    have h := map_dvd (MvPolynomial.specializeRight (arrowCoords p.target p.target ℂ B)) hdiv
    simpa only [MvPolynomial.specializeRight_rename_inl,
      specializeRight_determinantPolynomial] using h
  obtain ⟨s, hs⟩ := P.isGcd.2.2 (P.gcd * r) heval
  apply isUnit_of_dvd_one
  refine ⟨s, ?_⟩
  apply mul_left_cancel₀ P.isGcd.1
  simpa only [mul_assoc, mul_one] using hs

/-- No nonunit residual factor becomes a unit when source coefficients are localized. -/
theorem not_isUnit_generic_flip_of_dvd {f : MvPolynomial (RepVar d ⊕ RepVar p.target) ℂ}
    (hf : ¬ IsUnit f) (hdiv : f ∣ P.polynomial) :
    ¬ IsUnit (MvPolynomial.genericRight (MvPolynomial.rename Sum.swap f)) := by
  intro hu
  obtain ⟨r, hr⟩ := MvPolynomial.exists_rename_inr_of_isUnit_genericRight hu
  have he : f = MvPolynomial.rename Sum.inl r := by
    have h := congrArg (MvPolynomial.rename (R := ℂ) Sum.swap) hr
    rw [MvPolynomial.rename_swap_rename_inr, MvPolynomial.rename_rename] at h
    have hswap : Sum.swap ∘ Sum.swap = (id : RepVar d ⊕ RepVar p.target → _) := by
      funext v
      cases v <;> rfl
    rw [hswap] at h
    simpa only [MvPolynomial.rename_id, AlgHom.id_apply] using h
  have hru := P.isUnit_of_rename_inl_dvd (he ▸ hdiv)
  exact hf (he ▸ hru.map (MvPolynomial.rename Sum.inl))

/-- The node complement excludes a pure target prime, in the exact form needed by
Gauss localization. The gcd here concerns the original determinant evaluation family. -/
theorem generic_irreducible_of_joint
    (hSpan : Reduction.TargetDeterminantalSpanningInput ℂ p.quiver.Vertex)
    (hp : p.IsReduced) (C : ParentTestContext p d) (hP : Irreducible P.polynomial) :
    Irreducible (atGenericTarget P.polynomial) := by
  rw [← genericRight_eq_atGenericTarget]
  apply MvPolynomial.irreducible_genericRight hP
  apply MvPolynomial.not_isUnit_genericRight_of_gcdOne_flip hP
    (show P.polynomial ∣ determinantPolynomial P.indexing from
      P.factorization ▸ dvd_mul_left _ _)
  exact target_evaluation_gcdOne_of_span P.indexing
    (target_test_span_of_spanning hSpan P) (fun f hf ↦ C.not_forall_dvd hp f hf)

theorem flip_determinant_ne_zero :
    atGenericTarget (MvPolynomial.rename Sum.swap (determinantPolynomial P.indexing)) ≠ 0 := by
  intro h
  apply P.determinantPolynomial_ne_zero
  exact (MvPolynomial.rename_injective _ (Equiv.sumComm _ _).injective)
    ((atGenericTarget_injective (h.trans (map_zero _).symm)).trans (map_zero _).symm)

/-- Every divisor has an integral target character over the source function field. -/
theorem exists_target_weight_of_dvd
    {f : MvPolynomial (RepVar d ⊕ RepVar p.target) ℂ} (hdiv : f ∣ P.polynomial) :
    ∃ χ : p.quiver.Vertex → ℤ,
      atGenericTarget (MvPolynomial.rename Sum.swap f) ∈
        semiInvariants (TargetFunctionField d) p.target χ := by
  apply exists_weight_of_dvd_semiInvariant
    (generic_flip_determinant_mem_semiInvariants P.indexing) P.flip_determinant_ne_zero
  exact map_dvd (MvPolynomial.eval₂Hom _ _) (map_dvd (MvPolynomial.rename Sum.swap)
    (hdiv.trans (P.factorization ▸ dvd_mul_left _ _)))

/-- A nonzero source dimension has nonzero target Euler character on an acyclic quiver. -/
theorem left_weight_ne_zero (hd0 : d ≠ 0) : eulerWeightLeft d ≠ 0 := by
  intro h
  apply hd0
  apply eulerWeightLeft_injective_of_acyclic p.quiver.increasing
  have hz : eulerWeightLeft (0 : p.quiver.Vertex → ℕ) = 0 := by
    ext v
    simp [eulerWeightLeft, eulerForm]
  rwa [hz]

/-- A residual determinant at a nonzero dimension cannot be a joint unit: the original
target character is nonzero, whereas a scalar target determinant has weight zero. -/
theorem not_isUnit_polynomial (hp : p.IsReduced) (hd0 : d ≠ 0) :
    ¬ IsUnit P.polynomial := by
  intro hu
  let φ : MvPolynomial (RepVar d ⊕ RepVar p.target) ℂ →+*
      MvPolynomial (RepVar p.target) (TargetFunctionField d) :=
    MvPolynomial.genericRight.comp (MvPolynomial.rename (R := ℂ) Sum.swap).toRingHom
  have hg : IsUnit (φ (MvPolynomial.rename Sum.inl P.gcd)) := by
    change IsUnit (MvPolynomial.genericRight
      (MvPolynomial.rename Sum.swap (MvPolynomial.rename Sum.inl P.gcd)))
    have he : MvPolynomial.rename Sum.swap (MvPolynomial.rename Sum.inl P.gcd :
          MvPolynomial (RepVar d ⊕ RepVar p.target) ℂ) =
        MvPolynomial.rename Sum.inr P.gcd := by
      rw [MvPolynomial.rename_rename]
      rfl
    rw [he, MvPolynomial.genericRight_rename_inr]
    apply IsUnit.map MvPolynomial.C
    apply isUnit_iff_ne_zero.mpr
    exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr P.isGcd.1
  have hunit : IsUnit (φ (determinantPolynomial P.indexing)) := by
    rw [P.factorization, map_mul]
    exact hg.mul (hu.map φ)
  have hm := generic_flip_determinant_mem_semiInvariants P.indexing
  change IsUnit (MvPolynomial.genericRight
    (MvPolynomial.rename Sum.swap (determinantPolynomial P.indexing))) at hunit
  rw [genericRight_eq_atGenericTarget] at hunit
  obtain ⟨c, hc, he⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp hunit
  apply left_weight_ne_zero hd0
  exact eq_zero_of_C_mem_semiInvariants hc.ne_zero (he ▸ hm) hp.2.2.1

end ReducedDeterminant

/-- A nonzero polynomial with a generic target character has an effective complex
target character. Evaluation remains in the character space even when it is zero. -/
theorem target_character_effective_of_generic {p : Pair} {d : p.quiver.Vertex → ℕ}
    {f : MvPolynomial (RepVar d ⊕ RepVar p.target) ℂ} {χ : p.quiver.Vertex → ℤ}
    (hf0 : f ≠ 0)
    (hf : atGenericTarget (MvPolynomial.rename Sum.swap f) ∈
      semiInvariants (TargetFunctionField d) p.target χ) : semiInvariants ℂ p.target χ ≠ ⊥ := by
  have hflip : MvPolynomial.rename Sum.swap f ≠ 0 := by
    intro h
    exact hf0 ((MvPolynomial.rename_injective _ (Equiv.sumComm _ _).injective)
      (h.trans (map_zero _).symm))
  obtain ⟨z, hz⟩ := (show MvPolynomial.Generically ℂ
    (fun z ↦ MvPolynomial.eval z (MvPolynomial.rename Sum.swap f) ≠ 0) from
      ⟨_, hflip, fun _ h ↦ h⟩).exists_point
  let x := fun v ↦ z (Sum.inr v)
  let y := fun v ↦ z (Sum.inl v)
  refine (semiInvariants ℂ p.target χ).ne_bot_iff.mpr
    ⟨MvPolynomial.specializeRight x (MvPolynomial.rename Sum.swap f),
      specializeRight_mem_semiInvariants_of_generic hf x, ?_⟩
  intro h
  apply hz
  have he := MvPolynomial.eval_specializeRight (MvPolynomial.rename Sum.swap f) y x
  have helim : Sum.elim y x = z := by funext v; cases v <;> rfl
  rw [h, map_zero, helim] at he
  exact he.symm

theorem eulerWeightLeft_add {Q : Type} [Quiver Q] [Fintype Q]
    [∀ i j : Q, Fintype (i ⟶ j)] (a b : Q → ℕ) :
    eulerWeightLeft (a + b) = eulerWeightLeft a + eulerWeightLeft b := by
  have h := eulerWeightLeft_sum (Finset.univ : Finset (Fin 2)) ![a, b]
  simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons] using h

/-- The local two-factor multiplication identity. The source gcd is retained as a
weight-zero scalar after localizing the source coefficients. -/
theorem target_space_product_of_factorization {p : Pair} {d a b : p.quiver.Vertex → ℕ}
    (P : ReducedDeterminant d p.target)
    (hSpan : Reduction.TargetDeterminantalSpanningInput ℂ p.quiver.Vertex)
    {f r : MvPolynomial (RepVar d ⊕ RepVar p.target) ℂ}
    (hfac : P.polynomial = f * r) (hsum : a + b = d)
    (hf : atGenericTarget (MvPolynomial.rename Sum.swap f) ∈
      semiInvariants (TargetFunctionField d) p.target (eulerWeightLeft a))
    (hr : atGenericTarget (MvPolynomial.rename Sum.swap r) ∈
      semiInvariants (TargetFunctionField d) p.target (eulerWeightLeft b)) :
    testTargetSpace p a * testTargetSpace p b = testTargetSpace p d := by
  classical
  apply le_antisymm
  · have hw : eulerWeightLeft a + eulerWeightLeft b = eulerWeightLeft d := by
      rw [← eulerWeightLeft_add, hsum]
    change testTargetSpace p a * testTargetSpace p b ≤
      semiInvariants ℂ p.target (eulerWeightLeft d)
    rw [← hw]
    exact Submodule.mul_le.mpr (fun _ hx _ hy ↦ mul_mem_semiInvariants hx hy)
  · rw [← target_test_span_of_spanning hSpan P,
      ← targetEvaluationSpan_determinantPolynomial]
    let U := MvPolynomial.rename Sum.inl P.gcd * f
    have hfac' : Associated (MvPolynomial.rename Sum.swap (determinantPolynomial P.indexing))
        (∏ i : Fin 2, ![MvPolynomial.rename Sum.swap U, MvPolynomial.rename Sum.swap r] i) := by
      apply Associated.of_eq
      simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        U, P.factorization, hfac, map_mul, mul_assoc]
    have hU : atGenericTarget (MvPolynomial.rename Sum.swap U) ∈
        semiInvariants (TargetFunctionField d) p.target (eulerWeightLeft a) := by
      have hscalar : IsUnit (atGenericTarget
          (MvPolynomial.rename Sum.swap (MvPolynomial.rename Sum.inl P.gcd :
            MvPolynomial (RepVar d ⊕ RepVar p.target) ℂ))) := by
        rw [← genericRight_eq_atGenericTarget, MvPolynomial.rename_rename]
        change IsUnit (MvPolynomial.genericRight (MvPolynomial.rename Sum.inr P.gcd))
        rw [MvPolynomial.genericRight_rename_inr]
        exact ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr P.isGcd.1).isUnit.map
          MvPolynomial.C
      have hm := mul_mem_semiInvariants (mem_semiInvariants_zero_of_isUnit hscalar) hf
      simpa only [U, map_mul, atGenericTarget, zero_add] using hm
    have hle := MvPolynomial.sourceEvaluationSpan_le_prod_of_associated_prod _
      ![MvPolynomial.rename Sum.swap U, MvPolynomial.rename Sum.swap r]
      ![testTargetSpace p a, testTargetSpace p b] hfac' (by
        intro i x
        fin_cases i
        · exact specializeRight_mem_semiInvariants_of_generic hU x
        · exact specializeRight_mem_semiInvariants_of_generic hr x)
    simpa only [MvPolynomial.targetEvaluationSpan, Fin.prod_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one] using hle

/-- A nonzero nonunit invariant cannot have zero weight on an acyclic quiver. -/
theorem dimension_ne_zero_of_generic_nonunit {p : Pair} {d a : p.quiver.Vertex → ℕ}
    {f : MvPolynomial (RepVar d ⊕ RepVar p.target) ℂ}
    (hf0 : atGenericTarget (MvPolynomial.rename Sum.swap f) ≠ 0)
    (hf : atGenericTarget (MvPolynomial.rename Sum.swap f) ∈
      semiInvariants (TargetFunctionField d) p.target (eulerWeightLeft a))
    (hfu : ¬ IsUnit (atGenericTarget (MvPolynomial.rename Sum.swap f))) : a ≠ 0 := by
  intro ha
  have hz : eulerWeightLeft a = 0 := by rw [ha]; ext v; simp [eulerWeightLeft, eulerForm]
  rw [hz] at hf
  change atGenericTarget (MvPolynomial.rename Sum.swap f) ∈
    (semiInvariants (TargetFunctionField d) p.target 0 :
      Set (MvPolynomial (RepVar p.target) (TargetFunctionField d))) at hf
  rw [semiInvariants_zero_eq_range_C p.quiver.increasing] at hf
  obtain ⟨c, hc⟩ := hf
  have hc0 : c ≠ 0 := by
    intro h
    apply hf0
    rw [← hc, h, map_zero]
  exact hfu (hc ▸ hc0.isUnit.map MvPolynomial.C)

/-- The proper split is an algebraic consequence of target spanning, supported
left-weight effectivity over the source function field, and genuine gcd removal. -/
theorem testRefinementSplitInput_of_spanning
    (hSpan : ∀ Q : FiniteAcyclicQuiver, Reduction.TargetDeterminantalSpanningInput ℂ Q.Vertex)
    (hLE : ∀ (p : Pair) (d : p.quiver.Vertex → ℕ),
      Reduction.LeftWeightEffectivityInput (TargetFunctionField d) p.target) :
    TestRefinementSplitInput := by
  intro p hp d _ hd0 _ P hred
  obtain ⟨f, r, hfu, hru, hfac⟩ := (irreducible_or_factor
    (P.not_isUnit_polynomial hp hd0)).resolve_left hred
  have hdf : f ∣ P.polynomial := hfac ▸ dvd_mul_right f r
  have hdr : r ∣ P.polynomial := hfac ▸ dvd_mul_left r f
  have hP0 : P.polynomial ≠ 0 := by
    intro h
    apply P.determinantPolynomial_ne_zero
    rw [P.factorization, h, mul_zero]
  have hf0 := ne_zero_of_dvd_ne_zero hP0 hdf
  have hr0 := ne_zero_of_dvd_ne_zero hP0 hdr
  obtain ⟨χf, hχf⟩ := P.exists_target_weight_of_dvd hdf
  obtain ⟨χr, hχr⟩ := P.exists_target_weight_of_dvd hdr
  have heff := target_character_effective_of_generic hf0 hχf
  have her := target_character_effective_of_generic hr0 hχr
  have hneKf : semiInvariants (TargetFunctionField d) p.target χf ≠ ⊥ := by
    apply (semiInvariants (TargetFunctionField d) p.target χf).ne_bot_iff.mpr
    refine ⟨_, hχf, ?_⟩
    intro h
    apply hf0
    exact (MvPolynomial.rename_injective _ (Equiv.sumComm _ _).injective)
      ((atGenericTarget_injective (h.trans (map_zero _).symm)).trans (map_zero _).symm)
  have hneKr : semiInvariants (TargetFunctionField d) p.target χr ≠ ⊥ := by
    apply (semiInvariants (TargetFunctionField d) p.target χr).ne_bot_iff.mpr
    refine ⟨_, hχr, ?_⟩
    intro h
    apply hr0
    exact (MvPolynomial.rename_injective _ (Equiv.sumComm _ _).injective)
      ((atGenericTarget_injective (h.trans (map_zero _).symm)).trans (map_zero _).symm)
  obtain ⟨a, ha⟩ := hLE p d χf hneKf
  obtain ⟨b, hb⟩ := hLE p d χr hneKr
  have haw : eulerWeightLeft a = χf := by
    rw [leftWeight_eq_coordinate]
    exact funext fun v ↦ ha v (hp.2.2.1 v).ne'
  have hbw : eulerWeightLeft b = χr := by
    rw [leftWeight_eq_coordinate]
    exact funext fun v ↦ hb v (hp.2.2.1 v).ne'
  rw [← haw] at hχf heff hneKf
  rw [← hbw] at hχr her hneKr
  let φ : MvPolynomial (RepVar d ⊕ RepVar p.target) ℂ →+*
      MvPolynomial (RepVar p.target) (TargetFunctionField d) :=
    MvPolynomial.genericRight.comp (MvPolynomial.rename (R := ℂ) Sum.swap).toRingHom
  have hφ (s : MvPolynomial (RepVar d ⊕ RepVar p.target) ℂ) :
      φ s = atGenericTarget (MvPolynomial.rename Sum.swap s) :=
    genericRight_eq_atGenericTarget _
  have hgunit : IsUnit (φ (MvPolynomial.rename Sum.inl P.gcd)) := by
    change IsUnit (MvPolynomial.genericRight
      (MvPolynomial.rename Sum.swap (MvPolynomial.rename Sum.inl P.gcd)))
    rw [MvPolynomial.rename_rename]
    change IsUnit (MvPolynomial.genericRight (MvPolynomial.rename Sum.inr P.gcd))
    rw [MvPolynomial.genericRight_rename_inr]
    exact ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr P.isGcd.1).isUnit.map
      MvPolynomial.C
  have hfull : φ (determinantPolynomial P.indexing) ∈
      semiInvariants (TargetFunctionField d) p.target (eulerWeightLeft a + eulerWeightLeft b) := by
    rw [P.factorization, hfac, map_mul, map_mul, hφ f, hφ r]
    simpa only [zero_add] using mul_mem_semiInvariants
      (mem_semiInvariants_zero_of_isUnit hgunit) (mul_mem_semiInvariants hχf hχr)
  rw [hφ] at hfull
  have hsum : a + b = d := by
    apply eulerWeightLeft_injective_of_acyclic p.quiver.increasing
    rw [eulerWeightLeft_add]
    exact weight_eq_of_mem_semiInvariants_of_sincere hp.2.2.1 hfull
      (generic_flip_determinant_mem_semiInvariants P.indexing) P.flip_determinant_ne_zero
  have hanu : ¬ IsUnit (atGenericTarget (MvPolynomial.rename Sum.swap f)) := by
    simpa only [genericRight_eq_atGenericTarget] using P.not_isUnit_generic_flip_of_dvd hfu hdf
  have hbnu : ¬ IsUnit (atGenericTarget (MvPolynomial.rename Sum.swap r)) := by
    simpa only [genericRight_eq_atGenericTarget] using P.not_isUnit_generic_flip_of_dvd hru hdr
  have han0 : a ≠ 0 := dimension_ne_zero_of_generic_nonunit
    (ne_zero_of_dvd_ne_zero P.flip_determinant_ne_zero
      (map_dvd (MvPolynomial.eval₂Hom _ _) (map_dvd (MvPolynomial.rename Sum.swap)
        (hdf.trans (P.factorization ▸ dvd_mul_left _ _))))) hχf hanu
  have hbn0 : b ≠ 0 := dimension_ne_zero_of_generic_nonunit
    (ne_zero_of_dvd_ne_zero P.flip_determinant_ne_zero
      (map_dvd (MvPolynomial.eval₂Hom _ _) (map_dvd (MvPolynomial.rename Sum.swap)
        (hdr.trans (P.factorization ▸ dvd_mul_left _ _))))) hχr hbnu
  exact ⟨{
    left := a
    right := b
    sum := hsum
    left_ne_zero := han0
    right_ne_zero := hbn0
    left_positive := positive_of_target_space_ne_bot (hSpan p.quiver) heff
    right_positive := positive_of_target_space_ne_bot (hSpan p.quiver) her
    span_mul := target_space_product_of_factorization P (hSpan p.quiver) hfac hsum hχf hχr }⟩

/-- Squarefree geometric polynomials have a finite set of distinct prime labels. -/
theorem exists_geometricFactorLabels {σ τ : Type} (P : MvPolynomial (σ ⊕ τ) ℂ)
    (hP : atGeometricGenericTarget P ≠ 0) (hsq : Squarefree (atGeometricGenericTarget P)) :
    Nonempty (GeometricFactorLabels P) := by
  classical
  let q := atGeometricGenericTarget P
  let : NormalizedGCDMonoid (MvPolynomial σ (AlgebraicClosure
      (FractionRing (MvPolynomial τ ℂ)))) := Classical.choice inferInstance
  let s := (UniqueFactorizationMonoid.normalizedFactors q).toFinset
  let e := (Fintype.equivFin s).symm
  let f (i : Fin (Fintype.card s)) := (e i).val
  have hmem (i) : f i ∈ UniqueFactorizationMonoid.normalizedFactors q :=
    Multiset.mem_toFinset.mp (e i).property
  have heq : ∏ i, f i = (UniqueFactorizationMonoid.normalizedFactors q).prod := by
    change (∏ i, (e i).val) = _
    rw [e.prod_comp]
    change (∏ i : s, id i.val) = _
    rw [Finset.prod_coe_sort]
    change (∏ i ∈ (UniqueFactorizationMonoid.normalizedFactors q).toFinset, id i) = _
    rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val,
      ((UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hP).mp hsq).dedup,
      Multiset.map_id]
  refine ⟨{
    count := Fintype.card s
    factor := f
    irreducible := fun i ↦ UniqueFactorizationMonoid.irreducible_of_normalized_factor _ (hmem i)
    distinct := ?_
    complete := ?_ }⟩
  · intro i j hij
    apply e.injective
    apply Subtype.ext
    exact UniqueFactorizationMonoid.mem_normalizedFactors_eq_of_associated
      (hmem i) (hmem j) hij
  · rw [heq]
    exact (UniqueFactorizationMonoid.prod_normalizedFactors hP).symm

namespace ReducedDeterminant

variable {p : Pair} {d : p.quiver.Vertex → ℕ} (P : ReducedDeterminant d p.target)

theorem generic_source_gcd_isUnit : IsUnit (atGenericTarget
    (MvPolynomial.rename Sum.swap (MvPolynomial.rename Sum.inl P.gcd :
      MvPolynomial (RepVar d ⊕ RepVar p.target) ℂ))) := by
  rw [← genericRight_eq_atGenericTarget, MvPolynomial.rename_rename]
  change IsUnit (MvPolynomial.genericRight (MvPolynomial.rename Sum.inr P.gcd))
  rw [MvPolynomial.genericRight_rename_inr]
  exact ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr P.isGcd.1).isUnit.map
    MvPolynomial.C

theorem geometric_flip_associated :
    Associated (atGeometricGenericTarget
      (MvPolynomial.rename Sum.swap (determinantPolynomial P.indexing)))
      (atGeometricGenericTarget (MvPolynomial.rename Sum.swap P.polynomial)) := by
  have hg := P.generic_source_gcd_isUnit.map
    (MvPolynomial.map (algebraMap (TargetFunctionField d) (TargetAlgebraicClosure d)))
  have he : atGeometricGenericTarget
        (MvPolynomial.rename Sum.swap (determinantPolynomial P.indexing)) =
      atGeometricGenericTarget (MvPolynomial.rename Sum.swap
        (MvPolynomial.rename Sum.inl P.gcd : MvPolynomial (RepVar d ⊕ RepVar p.target) ℂ)) *
      atGeometricGenericTarget (MvPolynomial.rename Sum.swap P.polynomial) := by
    simp only [P.factorization, map_mul, atGeometricGenericTarget, atGenericTarget]
  rw [he]
  exact associated_unit_mul_left _ _ hg

theorem geometric_flip_determinant_ne_zero : atGeometricGenericTarget
    (MvPolynomial.rename Sum.swap (determinantPolynomial P.indexing)) ≠ 0 := by
  intro h
  apply P.flip_determinant_ne_zero
  exact MvPolynomial.map_injective _ (algebraMap (TargetFunctionField d)
    (TargetAlgebraicClosure d)).injective (h.trans (map_zero _).symm)

theorem geometric_flip_determinant_character : atGeometricGenericTarget
    (MvPolynomial.rename Sum.swap (determinantPolynomial P.indexing)) ∈
    semiInvariants (TargetAlgebraicClosure d) p.target (eulerWeightLeft d) := by
  classical
  let K := TargetAlgebraicClosure d
  let A : CoordRep K p.quiver.Vertex d := (arrowCoords d d K).symm
    (fun j ↦ algebraMap (MvPolynomial (RepVar d) ℂ) K (MvPolynomial.X j))
  have he : atGeometricGenericTarget
        (MvPolynomial.rename Sum.swap (determinantPolynomial P.indexing)) =
      Reduction.schofieldPolyRight P.indexing A := by
    rw [atGeometricGenericTarget_eq_eval₂]
    unfold determinantPolynomial Reduction.schofieldPolyRight
    rw [MvPolynomial.eval₂Hom_rename, MvPolynomial.eval₂Hom_map_hom]
    have hc : (algebraMap ℂ (MvPolynomial (RepVar p.target) K)).comp
        (Int.castRingHom ℂ) = Int.castRingHom _ := by ext; simp
    rw [hc]
    congr 2
    funext i
    cases i with
    | inl i =>
      simp only [Function.comp_apply, Sum.swap_inl, Sum.elim_inr, A,
        LinearEquiv.apply_symm_apply]
      exact congrArg MvPolynomial.C
        (IsScalarTower.algebraMap_apply (MvPolynomial (RepVar d) ℂ)
          (TargetFunctionField d) K (MvPolynomial.X i))
    | inr i => simp
  rw [he, leftWeight_eq_coordinate]
  exact Reduction.schofieldPolyRight_mem_semiInvariants P.indexing A

theorem geometric_flip_squarefree
    (hSpan : Reduction.TargetDeterminantalSpanningInput ℂ p.quiver.Vertex)
    (hp : p.IsReduced) (C : ParentTestContext p d) :
    Squarefree (atGeometricGenericTarget (MvPolynomial.rename Sum.swap P.polynomial)) := by
  have hs : Squarefree (atGeometricGenericTarget
      (MvPolynomial.rename Sum.swap (determinantPolynomial P.indexing))) := by
    rw [atGeometricGenericTarget_eq_eval₂]
    apply MvPolynomial.squarefree_eval₂_of_squarefree_specializations
    · intro x hx
      let A : CoordRep ℂ p.quiver.Vertex d := (arrowCoords d d ℂ).symm x
      have he : MvPolynomial.specializeRight x
          (MvPolynomial.rename Sum.swap (determinantPolynomial P.indexing)) =
          targetDeterminant P.indexing A := by
        have he := specializeRight_flip_determinantPolynomial P.indexing A
        simpa only [A, LinearEquiv.apply_symm_apply] using he
      change MvPolynomial.specializeRight x
        (MvPolynomial.rename Sum.swap (determinantPolynomial P.indexing)) ≠ 0 at hx
      change Squarefree (MvPolynomial.specializeRight x
        (MvPolynomial.rename Sum.swap (determinantPolynomial P.indexing)))
      rw [he] at hx ⊢
      apply C.squarefree hp ?_ hx
      rw [← target_test_span_of_spanning hSpan P]
      exact Submodule.subset_span (Set.mem_range_self A)
    · simpa only [atGeometricGenericTarget_eq_eval₂] using P.geometric_flip_determinant_ne_zero
  exact hs.squarefree_of_dvd P.geometric_flip_associated.symm.dvd

/-- The rationally irreducible target polynomial has a nonempty geometric label set,
and connectedness plus Galois transitivity gives every label the same integral character. -/
theorem target_labels_common_character
    (hirr : Irreducible (atGenericTarget (MvPolynomial.rename Sum.swap P.polynomial)))
    (labels : GeometricFactorLabels (MvPolynomial.rename Sum.swap P.polynomial)) :
    0 < labels.count ∧ ∃ χ : p.quiver.Vertex → ℤ, χ ≠ 0 ∧
      ∀ i, labels.factor i ∈ semiInvariants (TargetAlgebraicClosure d) p.target χ := by
  classical
  let K := TargetAlgebraicClosure d
  let s := atGeometricGenericTarget
    (MvPolynomial.rename Sum.swap (determinantPolynomial P.indexing))
  have hs : s ∈ semiInvariants K p.target (eulerWeightLeft d) :=
    P.geometric_flip_determinant_character
  have hs0 : s ≠ 0 := P.geometric_flip_determinant_ne_zero
  have hcount : 0 < labels.count := by
    by_contra hn
    have hn0 : labels.count = 0 := by lia
    have hu : IsUnit (atGeometricGenericTarget
        (MvPolynomial.rename Sum.swap P.polynomial)) :=
      labels.complete.isUnit_iff.mpr (by simp [hn0])
    exact MvPolynomial.not_isUnit_map_of_irreducible _
      (algebraMap (TargetFunctionField d) K).injective hirr hu
  have hdvd (i : Fin labels.count) : labels.factor i ∣ s :=
    ((Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).trans
      labels.complete.symm.dvd).trans P.geometric_flip_associated.symm.dvd
  let i₀ : Fin labels.count := ⟨0, hcount⟩
  obtain ⟨χ, hχ⟩ := exists_weight_of_irreducible_dvd hs hs0
    (labels.irreducible i₀) (hdvd i₀)
  let : MulAction.IsPretransitive
      (K ≃ₐ[TargetFunctionField d] K) labels.Label :=
    labels.isPretransitive_galoisAction hirr
  have hall (i : Fin labels.count) : labels.factor i ∈ semiInvariants K p.target χ := by
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq
      (K ≃ₐ[TargetFunctionField d] K) (⟨i₀⟩ : labels.Label) (⟨i⟩ : labels.Label)
    have hc := (hasPolynomialCharacter_of_mem_semiInvariants (algebraMap ℂ K) hχ).map g.toRingHom
    have hb : g.toRingHom.comp (algebraMap ℂ K) = algebraMap ℂ K := by
      ext c
      exact g.commutes (algebraMap ℂ (TargetFunctionField d) c)
    rw [hb] at hc
    have ha := labels.smul_factor g (⟨i₀⟩ : labels.Label)
    rw [hg] at ha
    exact mem_semiInvariants_of_dvd_hasPolynomialCharacter (algebraMap ℂ K) hs hs0 (hdvd i)
      (hasPolynomialCharacter_of_associated ha hc)
  refine ⟨hcount, χ, ?_, hall⟩
  intro hzero
  rw [hzero] at hχ
  change labels.factor i₀ ∈ (semiInvariants K p.target 0 :
    Set (MvPolynomial (RepVar p.target) K)) at hχ
  rw [semiInvariants_zero_eq_range_C p.quiver.increasing] at hχ
  obtain ⟨c, hc⟩ := hχ
  have hc0 : c ≠ 0 := by
    intro h
    exact (labels.irreducible i₀).ne_zero (by rw [← hc, h, map_zero])
  exact (labels.irreducible i₀).not_isUnit (hc ▸ hc0.isUnit.map MvPolynomial.C)

/-- Saturation and full-system squarefreeness force the geometric target polynomial
of a joint terminal prime to remain irreducible over the algebraic closure. -/
theorem geometric_target_irreducible
    (hSpan : Reduction.TargetDeterminantalSpanningInput ℂ p.quiver.Vertex)
    (hDS : DeterminantalSpanning ℂ p.target)
    (hp : p.IsReduced) (hd : IsPositivePair d p.target) (C : ParentTestContext p d)
    (hP : Irreducible P.polynomial) :
    Irreducible (atGeometricGenericTarget (MvPolynomial.rename Sum.swap P.polynomial)) := by
  have hflip : Irreducible (MvPolynomial.rename Sum.swap P.polynomial) :=
    hP.map (MvPolynomial.renameEquiv ℂ (Equiv.sumComm _ _))
  have hnu := P.not_isUnit_generic_flip_of_dvd hP.not_isUnit dvd_rfl
  have hirr : Irreducible (atGenericTarget (MvPolynomial.rename Sum.swap P.polynomial)) := by
    rw [← genericRight_eq_atGenericTarget]
    exact MvPolynomial.irreducible_genericRight hflip hnu
  have hne : atGeometricGenericTarget (MvPolynomial.rename Sum.swap P.polynomial) ≠ 0 := by
    intro h
    apply hirr.ne_zero
    exact MvPolynomial.map_injective _ (algebraMap (TargetFunctionField d)
      (TargetAlgebraicClosure d)).injective (h.trans (map_zero _).symm)
  obtain ⟨labels⟩ := exists_geometricFactorLabels _ hne (P.geometric_flip_squarefree hSpan hp C)
  obtain ⟨hcount, χ, hχ, hall⟩ := P.target_labels_common_character hirr labels
  have hweight : labels.count • χ = eulerWeightLeft d := by
    have h := sum_weights_eq_of_associated_prod hp.2.2.1 P.geometric_flip_determinant_character
      P.geometric_flip_determinant_ne_zero labels.factor (fun _ ↦ χ) hall
      (P.geometric_flip_associated.trans labels.complete)
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin] using h
  have heff : semiInvariants ℂ p.target (labels.count • χ) ≠ ⊥ := by
    rw [hweight]
    exact testTargetSpace_ne_bot hd
  have heffective := (Reduction.semiInvariants_nsmul_ne_bot_iff_general_weight
    p.quiver.increasing hDS hcount).mp heff
  have hm := C.multiplicity_eq_one_of_effective_character hp hcount hχ hweight heffective
  let i₀ : Fin labels.count := ⟨0, hcount⟩
  let : Unique (Fin labels.count) := ⟨⟨i₀⟩, fun i ↦ by apply Fin.ext; dsimp [i₀]; lia⟩
  apply labels.complete.irreducible_iff.mpr
  simpa only [Fintype.prod_unique] using labels.irreducible (default : Fin labels.count)

end ReducedDeterminant

/-- The polynomial specialization form of Stacks Project, Lemma 37.27.4, Tag 0557:
an absolutely irreducible generic polynomial remains irreducible on a nonempty
principal open of the parameter space. This is a general external theorem, with
no quiver, reduced-pair, factor-character, or refinement assumptions.
Reference: https://stacks.math.columbia.edu/tag/0557 . -/
def AbsoluteIrreducibilitySpecializationInput : Prop :=
  ∀ (σ τ : Type) [Finite σ] [Finite τ] (f : MvPolynomial (σ ⊕ τ) ℂ),
    Irreducible (atGeometricGenericTarget f) →
      MvPolynomial.Generically ℂ fun y : τ → ℂ ↦
        Irreducible (MvPolynomial.specializeRight y f)

/-- The frozen terminal obligation follows from the proved geometric component-count
argument and the general specialization theorem. No component-character input remains. -/
theorem terminalMixedPrimeInput_of_spanning_and_specialization
    (hSpan : ∀ Q : FiniteAcyclicQuiver, Reduction.TargetDeterminantalSpanningInput ℂ Q.Vertex)
    (hDS : ∀ (p : Pair), DeterminantalSpanning ℂ p.target)
    (hSpec : AbsoluteIrreducibilitySpecializationInput) : TerminalMixedPrimeInput := by
  intro p hp d hd _ C P hP
  refine ⟨P.generic_irreducible_of_joint (hSpan p.quiver) hp C hP, ?_⟩
  have hgeo := P.geometric_target_irreducible (hSpan p.quiver) (hDS p) hp hd C hP
  have hgeoC := P.geometric_flip_associated.irreducible_iff.mpr hgeo
  have hgen := hSpec (RepVar p.target) (RepVar d)
    (MvPolynomial.rename Sum.swap (determinantPolynomial P.indexing)) hgeoC
  apply hgen.mono
  intro x hx
  let A : CoordRep ℂ p.quiver.Vertex d := (arrowCoords d d ℂ).symm x
  have he := specializeRight_flip_determinantPolynomial P.indexing A
  have hex : MvPolynomial.specializeRight x
      (MvPolynomial.rename Sum.swap (determinantPolynomial P.indexing)) =
      targetDeterminant P.indexing ((arrowCoords d d ℂ).symm x) := by
    simpa only [A, LinearEquiv.apply_symm_apply] using he
  exact hex ▸ hx

/-- The precise external DW Theorem 2.3 input for this proof: existential supported
spanning over the complex numbers in both orientations, and over each source rational
function field on the opposite quiver. Fixed-dimension comparison and arbitrary-weight
saturation are proved in `Reduction.InjectiveStabilization`, rather than assumed here.
Reference: Derksen--Weyman, arXiv:math/0608288v2, Theorem 2.3 and Remark 2.4;
opposite-quiver transport and extension of the complex determinant spans to these fields. -/
def RefinementDeterminantalSpanningInput : Prop :=
  ∀ Q : FiniteAcyclicQuiver,
    (∀ a : Q.Vertex → ℕ, DeterminantalSpanning ℂ a) ∧
    (∀ a : Q.Vertexᵒᵖ → ℕ, DeterminantalSpanning ℂ a) ∧
    ∀ (d : Q.Vertex → ℕ) (a : Q.Vertexᵒᵖ → ℕ),
      DeterminantalSpanning (TargetFunctionField d) a

/-- Complete refinement, conditional only on the two explicitly referenced external
theorems. All three internal obligations of the frozen recursion are discharged. -/
theorem terminalTestRefinementInput_of_determinantalSpanning_and_specialization
    (hDW : RefinementDeterminantalSpanningInput)
    (hSpec : AbsoluteIrreducibilitySpecializationInput) : TerminalTestRefinementInput := by
  have hSpan (Q : FiniteAcyclicQuiver) :
      Reduction.TargetDeterminantalSpanningInput ℂ Q.Vertex :=
    Reduction.targetDeterminantalSpanningInput_of_acyclic Q.increasing (hDW Q).2.1
  have hLE (p : Pair) (d : p.quiver.Vertex → ℕ) :
      Reduction.LeftWeightEffectivityInput (TargetFunctionField d) p.target :=
    Reduction.leftWeightEffectivityInput_of_determinantalSpanning_opposite
      ((hDW p.quiver).2.2 d (fun v ↦ p.target v.unop))
  exact terminalTestRefinementInput_of_local_inputs hSpan
    (factorGroupRefinementRootInput_of_target_spanning hSpan)
    (testRefinementSplitInput_of_spanning hSpan hLE)
    (terminalMixedPrimeInput_of_spanning_and_specialization hSpan
      (fun p ↦ (hDW p.quiver).1 p.target) hSpec)

end StretchedLRFiniteness.Skeleton
