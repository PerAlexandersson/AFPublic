/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import AFPublic.Shared.RingTheory.MvPolynomial.FactorSplitSpans

public import AFPublic.StretchedLRFiniteness.Skeleton.CoreLemma3Construction
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.Reciprocity
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Tactic
import AFPublic.StretchedLRFiniteness.Skeleton.SplitDiagonal
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.CategoryTheory.Types.Basic

/-! # Refinement of a single source dimension -/

@[expose] public section

noncomputable section

namespace StretchedLRFiniteness.Skeleton

open Quiver Quiver.RepSpace

/-- The complete target character space for a source dimension. -/
def testTargetSpace (p : Pair) (d : p.quiver.Vertex → ℕ) :
    Submodule ℂ (MvPolynomial (RepVar p.target) ℂ) :=
  semiInvariants ℂ p.target (eulerWeightLeft d)

/-- The local complement invariant. Its spanning equality refers to complete spaces,
so replacing a node by a split does not depend on a choice of determinant gcd. -/
structure ParentTestContext (p : Pair) (d : p.quiver.Vertex → ℕ) where
  complement : Submodule ℂ (MvPolynomial (RepVar p.target) ℂ)
  complement_ne_bot : complement ≠ ⊥
  full_spanning : testTargetSpace p d * complement = testTargetSpace p p.source

/-- Proper positive child dimensions and the complete local spanning equality. -/
structure TestSplitData (p : Pair) (d : p.quiver.Vertex → ℕ) where
  left : p.quiver.Vertex → ℕ
  right : p.quiver.Vertex → ℕ
  sum : left + right = d
  left_ne_zero : left ≠ 0
  right_ne_zero : right ≠ 0
  left_positive : IsPositivePair left p.target
  right_positive : IsPositivePair right p.target
  span_mul : testTargetSpace p left * testTargetSpace p right = testTargetSpace p d

/-- Positivity makes the complete target space nonzero, even for nonsincere sources. -/
theorem testTargetSpace_ne_bot {p : Pair} {d : p.quiver.Vertex → ℕ}
    (hd : IsPositivePair d p.target) : testTargetSpace p d ≠ ⊥ := by
  classical
  let τ := positivePairIndexing hd
  obtain ⟨A, hA⟩ := exists_nonzero_targetDeterminant τ hd
  apply (testTargetSpace p d).ne_bot_iff.mpr
  refine ⟨targetDeterminant τ A, ?_, hA⟩
  have hw : Reduction.coordLeftEulerWeight d = eulerWeightLeft d := by
    funext v
    exact Reduction.coordLeftEulerWeight_eq_eulerForm d v
  simpa only [testTargetSpace, targetDeterminant, Reduction.schofieldPolyRight, hw] using
    (Reduction.schofieldPolyRight_mem_semiInvariants τ A)

namespace ParentTestContext

variable {p : Pair} {d : p.quiver.Vertex → ℕ}

/-- At the left child we incorporate the right sibling into the complement. -/
def left (C : ParentTestContext p d) (S : TestSplitData p d) :
    ParentTestContext p S.left where
  complement := testTargetSpace p S.right * C.complement
  complement_ne_bot := by
    rw [ne_eq, Submodule.mul_eq_bot]
    exact not_or.mpr ⟨testTargetSpace_ne_bot S.right_positive, C.complement_ne_bot⟩
  full_spanning := by rw [← mul_assoc, S.span_mul, C.full_spanning]

/-- At the right child we incorporate the left sibling into the complement. -/
def right (C : ParentTestContext p d) (S : TestSplitData p d) :
    ParentTestContext p S.right where
  complement := testTargetSpace p S.left * C.complement
  complement_ne_bot := by
    rw [ne_eq, Submodule.mul_eq_bot]
    exact not_or.mpr ⟨testTargetSpace_ne_bot S.left_positive, C.complement_ne_bot⟩
  full_spanning := by rw [← mul_assoc, mul_comm (testTargetSpace p S.right),
    S.span_mul, C.full_spanning]

/-- A pure target prime common to a node's complete system contradicts the full gcd
condition. The complement need not be a character space for this implication. -/
theorem not_forall_dvd (C : ParentTestContext p d) (hp : p.IsReduced)
    (f : MvPolynomial (RepVar p.target) ℂ) (hf : Irreducible f) :
    ∃ s ∈ testTargetSpace p d, ¬ f ∣ s := by
  by_contra hn
  push Not at hn
  obtain ⟨s, hs, hfs⟩ := hp.2.2.2.2.2.2.2.1 f hf
  apply hfs
  have hle : testTargetSpace p d * C.complement ≤
      Submodule.span ℂ {s : MvPolynomial (RepVar p.target) ℂ | f ∣ s} := by
    apply Submodule.mul_le.mpr
    intro a ha b _
    exact Submodule.subset_span (dvd_mul_of_dvd_left (hn a ha) b)
  change s ∈ testTargetSpace p p.source at hs
  rw [← C.full_spanning] at hs
  have hmem := hle hs
  clear hs hfs
  induction hmem using Submodule.span_induction with
  | mem a ha => exact ha
  | zero => exact dvd_zero f
  | add a b _ _ ha hb => exact dvd_add ha hb
  | smul c a _ ha =>
    rw [MvPolynomial.smul_eq_C_mul]
    exact dvd_mul_of_dvd_right ha _

/-- Every nonzero section of a node's complete system is squarefree: multiply by
one nonzero complementary section and use squarefreeness of the full system. -/
theorem squarefree (C : ParentTestContext p d) (hp : p.IsReduced)
    {s : MvPolynomial (RepVar p.target) ℂ} (hs : s ∈ testTargetSpace p d)
    (hs0 : s ≠ 0) : Squarefree s := by
  obtain ⟨t, ht, ht0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot C.complement_ne_bot
  have hst : s * t ∈ testTargetSpace p p.source := by
    rw [← C.full_spanning]
    exact Submodule.mul_mem_mul hs ht
  exact (hp.2.2.2.2.2.2.2.2 _ hst (mul_ne_zero hs0 ht0)).squarefree_of_dvd
    (dvd_mul_right s t)

/-- The power obstruction in the saturation argument: a power of a nonunit cannot
belong to a node's complete system at exponent greater than one. -/
theorem exponent_le_one (C : ParentTestContext p d) (hp : p.IsReduced)
    {s : MvPolynomial (RepVar p.target) ℂ} {m : ℕ} (hs0 : s ≠ 0)
    (hsunit : ¬ IsUnit s) (hmem : s ^ m ∈ testTargetSpace p d) : m ≤ 1 := by
  have hsq := C.squarefree hp hmem (pow_ne_zero m hs0)
  rcases hsq.eq_zero_or_one_of_pow_of_not_isUnit hsunit with hm | hm <;> lia

/-- After saturation supplies an effective nonzero divided target character, the
squarefree full system forces its multiplicity to be one. No Galois or specialization
claim is hidden here: effectiveness of the divided character is an explicit premise. -/
theorem multiplicity_eq_one_of_effective_character (C : ParentTestContext p d)
    (hp : p.IsReduced) {χ : p.quiver.Vertex → ℤ} {m : ℕ}
    (hm : 0 < m) (hχ : χ ≠ 0) (hweight : m • χ = eulerWeightLeft d)
    (heffective : semiInvariants ℂ p.target χ ≠ ⊥) : m = 1 := by
  obtain ⟨s, hs, hs0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot heffective
  have hsu : ¬ IsUnit s := by
    intro hu
    obtain ⟨c, hc, hsc⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp hu
    apply hχ
    apply eq_zero_of_C_mem_semiInvariants hc.ne_zero
      (by simpa only [hsc] using hs) hp.2.2.1
  have hpow : s ^ m ∈ testTargetSpace p d := by
    simpa only [testTargetSpace, ← hweight] using pow_mem_semiInvariants hs m
  have hle := C.exponent_le_one hp hs0 hsu hpow
  lia

end ParentTestContext

/-- The natural-number measure used in the recursion. -/
def testDimensionSize (p : Pair) (d : p.quiver.Vertex → ℕ) : ℕ := ∑ v, d v

namespace TestSplitData

variable {p : Pair} {d : p.quiver.Vertex → ℕ}

/-- Both children of a proper split have strictly smaller total dimension. -/
theorem size_lt (S : TestSplitData p d) :
    testDimensionSize p S.left < testDimensionSize p d ∧
      testDimensionSize p S.right < testDimensionSize p d := by
  classical
  have hpos (a : p.quiver.Vertex → ℕ) (ha : a ≠ 0) : 0 < ∑ v, a v := by
    by_contra hn
    apply ha
    funext v
    have hz : (∑ v, a v) = 0 := by lia
    simpa only [Pi.zero_apply] using (Finset.sum_eq_zero_iff.mp hz v (Finset.mem_univ v))
  have hl := hpos S.left S.left_ne_zero
  have hr := hpos S.right S.right_ne_zero
  have he : testDimensionSize p d =
      testDimensionSize p S.left + testDimensionSize p S.right := by
    calc
      testDimensionSize p d = testDimensionSize p (S.left + S.right) :=
        congrArg (testDimensionSize p) S.sum.symm
      _ = _ := by simp only [testDimensionSize, Pi.add_apply, Finset.sum_add_distrib]
  dsimp only [testDimensionSize] at he ⊢
  lia

end TestSplitData

/-- The terminal conclusions required of one mixed joint prime. The two orientations
of generic irreducibility are separate: only the target orientation is geometric. -/
def TerminalTestConclusion {p : Pair} {d : p.quiver.Vertex → ℕ}
    (P : ReducedDeterminant d p.target) : Prop :=
  Irreducible (atGenericTarget P.polynomial) ∧
    MvPolynomial.Generically ℂ fun x : RepVar d → ℂ ↦
      Irreducible (targetDeterminant P.indexing ((arrowCoords d d ℂ).symm x))

/-- A nonterminal node splits into proper positive dimensions. Products of complete
child spaces span the parent. See `testRefinementSplitInput_of_spanning`. -/
def TestRefinementSplitInput : Prop :=
  ∀ (p : Pair), p.IsReduced → ∀ (d : p.quiver.Vertex → ℕ),
    IsPositivePair d p.target → d ≠ 0 → ParentTestContext p d →
    ∀ P : ReducedDeterminant d p.target, ¬ Irreducible P.polynomial →
      Nonempty (TestSplitData p d)

/-- The terminal step uses localization and specialization.
See `terminalMixedPrimeInput_of_spanning_and_specialization`. -/
def TerminalMixedPrimeInput : Prop :=
  ∀ (p : Pair), p.IsReduced → ∀ (d : p.quiver.Vertex → ℕ),
    IsPositivePair d p.target → d ≠ 0 → ParentTestContext p d →
    ∀ P : ReducedDeterminant d p.target, Irreducible P.polynomial →
      TerminalTestConclusion P

/-- A finite family refining one dimension, before any choice of global finite indexing. -/
structure TestLeaves (p : Pair) (d : p.quiver.Vertex → ℕ) where
  Index : Type
  fintype : Fintype Index
  dimension : Index → p.quiver.Vertex → ℕ
  nonzero : ∀ i, dimension i ≠ 0
  positive : ∀ i, IsPositivePair (dimension i) p.target
  test : ∀ i, ReducedDeterminant (dimension i) p.target
  joint_irreducible : ∀ i, Irreducible (test i).polynomial
  terminal : ∀ i, TerminalTestConclusion (test i)
  dimension_sum : ∀ v, ∑ i, dimension i v = d v
  spans : ∏ i, testTargetSpace p (dimension i) = testTargetSpace p d

attribute [instance] TestLeaves.fintype

namespace TestLeaves

variable {p : Pair} {d : p.quiver.Vertex → ℕ}

/-- One terminal prime gives a singleton leaf system. -/
def singleton (hd : IsPositivePair d p.target) (hd0 : d ≠ 0)
    (P : ReducedDeterminant d p.target) (hP : Irreducible P.polynomial)
    (hterminal : TerminalTestConclusion P) : TestLeaves p d where
  Index := Unit
  fintype := inferInstance
  dimension := fun _ ↦ d
  nonzero := fun _ ↦ hd0
  positive := fun _ ↦ hd
  test := fun _ ↦ P
  joint_irreducible := fun _ ↦ hP
  terminal := fun _ ↦ hterminal
  dimension_sum := by simp
  spans := by simp

/-- Concatenation composes the complete-space spanning identities at one split. -/
def append (S : TestSplitData p d) (L : TestLeaves p S.left) (R : TestLeaves p S.right) :
    TestLeaves p d where
  Index := L.Index ⊕ R.Index
  fintype := inferInstance
  dimension := Sum.elim L.dimension R.dimension
  nonzero := by
    rintro (i | i)
    · exact L.nonzero i
    · exact R.nonzero i
  positive := by
    rintro (i | i)
    · exact L.positive i
    · exact R.positive i
  test := by
    rintro (i | i)
    · exact L.test i
    · exact R.test i
  joint_irreducible := by
    rintro (i | i)
    · exact L.joint_irreducible i
    · exact R.joint_irreducible i
  terminal := by
    rintro (i | i)
    · exact L.terminal i
    · exact R.terminal i
  dimension_sum := by
    intro v
    rw [Fintype.sum_sum_type]
    simpa only [Sum.elim_inl, Sum.elim_inr, L.dimension_sum, R.dimension_sum,
      Pi.add_apply] using
      congrFun S.sum v
  spans := by
    rw [Fintype.prod_sum_type]
    simpa only [Sum.elim_inl, Sum.elim_inr, L.spans, R.spans] using S.span_mul

/-- A refinement of a nonzero dimension has at least one leaf. -/
theorem nonempty (L : TestLeaves p d) (hd : d ≠ 0) : Nonempty L.Index := by
  by_contra h
  have : IsEmpty L.Index := not_nonempty_iff.mp h
  apply hd
  funext v
  simpa only [Finset.univ_eq_empty, Finset.sum_empty, Pi.zero_apply] using
    (L.dimension_sum v).symm

end TestLeaves

/-- Well-founded refinement of one source dimension. The complement invariant passes
to both children, and the natural-number size decreases at every proper split.
All recursive calls use the existing literal gcd construction, without assuming sincerity. -/
theorem exists_testLeaves (hSplit : TestRefinementSplitInput)
    (hTerminal : TerminalMixedPrimeInput) (p : Pair) (hp : p.IsReduced)
    (d : p.quiver.Vertex → ℕ) (hd : IsPositivePair d p.target) (hd0 : d ≠ 0)
    (C : ParentTestContext p d) : Nonempty (TestLeaves p d) := by
  classical
  generalize hn : testDimensionSize p d = n
  induction n using Nat.strong_induction_on generalizing d with
  | ind n ih =>
    obtain ⟨P⟩ := exists_reducedDeterminant hd
    by_cases hP : Irreducible P.polynomial
    · exact ⟨TestLeaves.singleton hd hd0 P hP (hTerminal p hp d hd hd0 C P hP)⟩
    · obtain ⟨S⟩ := hSplit p hp d hd hd0 C P hP
      obtain ⟨L⟩ := ih (testDimensionSize p S.left) (hn ▸ S.size_lt.1)
        S.left S.left_positive S.left_ne_zero (C.left S) rfl
      obtain ⟨R⟩ := ih (testDimensionSize p S.right) (hn ▸ S.size_lt.2)
        S.right S.right_positive S.right_ne_zero (C.right S) rfl
      exact ⟨L.append S R⟩

/-- Fixed-dimension target spanning is precisely the existing DW spanning input,
with the skeleton's left-weight notation. -/
theorem target_test_span_of_spanning {p : Pair}
    (hSpan : Reduction.TargetDeterminantalSpanningInput ℂ p.quiver.Vertex)
    {d : p.quiver.Vertex → ℕ} (P : ReducedDeterminant d p.target) :
    Submodule.span ℂ (Set.range fun A : CoordRep ℂ p.quiver.Vertex d ↦
      targetDeterminant P.indexing A) = testTargetSpace p d := by
  classical
  have hw : Reduction.coordLeftEulerWeight d = eulerWeightLeft d := by
    funext v
    exact Reduction.coordLeftEulerWeight_eq_eulerForm d v
  simpa only [testTargetSpace, targetDeterminant, Reduction.schofieldPolyRight, hw] using
    (hSpan d p.target P.indexing).symm

/-- Remaining root construction: the factor-group dimensions are positive and their
complete spaces multiply to the full target system. This is the root-level part of
blueprint T4 and T10, to be derived from factorization and determinantal spanning.
It is an internal obligation, not a quoted external theorem. -/
def FactorGroupRefinementRootInput : Prop :=
  ∀ (p : Pair), p.IsReduced → ∀ F : FactorGroupDecompositionData p,
    (∀ g, IsPositivePair (F.groupSource g) p.target) ∧
      (∏ g, testTargetSpace p (F.groupSource g)) = testTargetSpace p p.source

namespace FactorGroupDecompositionData

variable {p : Pair} (F : FactorGroupDecompositionData p)

/-- Each root has the product of the other group spaces as its nonzero complement. -/
def refinementContext
    (hpositive : ∀ g, IsPositivePair (F.groupSource g) p.target)
    (hprod : (∏ g, testTargetSpace p (F.groupSource g)) = testTargetSpace p p.source)
    (g : Fin F.groupCount) : ParentTestContext p (F.groupSource g) := by
  classical
  refine ⟨∏ h ∈ Finset.univ.erase g, testTargetSpace p (F.groupSource h), ?_, ?_⟩
  · exact Finset.prod_ne_zero_iff.mpr (fun h _ ↦ testTargetSpace_ne_bot (hpositive h))
  · exact (Finset.mul_prod_erase Finset.univ
      (fun h ↦ testTargetSpace p (F.groupSource h)) (Finset.mem_univ g)).trans hprod

end FactorGroupDecompositionData

/-- Assembly of the finite groupwise leaf systems into the original refinement structure.
All changes of finite indexing are explicit, and the output has the original API. -/
def terminalTestRefinementData_of_leaves {p : Pair} (F : FactorGroupDecompositionData p)
    (hSpan : Reduction.TargetDeterminantalSpanningInput ℂ p.quiver.Vertex)
    (hprod : (∏ g, testTargetSpace p (F.groupSource g)) = testTargetSpace p p.source)
    (L : ∀ g, TestLeaves p (F.groupSource g)) : TerminalTestRefinementData F := by
  classical
  let I := (g : Fin F.groupCount) × (L g).Index
  let e : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  let dim (i : Fin (Fintype.card I)) := (L (e i).1).dimension (e i).2
  let P (i : Fin (Fintype.card I)) := (L (e i).1).test (e i).2
  have hdim (v : p.quiver.Vertex) : ∑ i, dim i v = p.source v := by
    calc
      ∑ i, dim i v = ∑ j : I, (L j.1).dimension j.2 v :=
        Fintype.sum_equiv e _ _ (fun _ ↦ rfl)
      _ = ∑ g, ∑ j, (L g).dimension j v := Fintype.sum_sigma _
      _ = p.source v := by simp only [(L _).dimension_sum, F.source_sum]
  have hrefines (g : Fin F.groupCount) (v : p.quiver.Vertex) :
      ∑ i, (if (e i).1 = g then dim i v else 0) = F.groupSource g v := by
    calc
      ∑ i, (if (e i).1 = g then dim i v else 0) =
          ∑ j : I, if j.1 = g then (L j.1).dimension j.2 v else 0 :=
        Fintype.sum_equiv e _ _ (fun _ ↦ rfl)
      _ = _ := by
        rw [Fintype.sum_sigma]
        simp only [Finset.sum_ite_irrel, (L _).dimension_sum, Finset.sum_const_zero]
        simp
  have hgroup : Function.Surjective (fun i ↦ (e i).1) := by
    intro g
    obtain ⟨j⟩ := (L g).nonempty (F.source_nonzero g)
    exact ⟨e.symm ⟨g, j⟩, by simp⟩
  refine {
    count := Fintype.card I
    dimension := dim
    dimension_sum := hdim
    nonzero := fun i ↦ (L (e i).1).nonzero (e i).2
    group := fun i ↦ (e i).1
    groups_nonempty := hgroup
    source_refines := hrefines
    test := P
    generic_irreducible := fun i ↦ ((L (e i).1).terminal (e i).2).1
    target_integral := fun i ↦ ((L (e i).1).terminal (e i).2).2
    spans_group := ?_
    spans := ?_ }
  · exact (by
      intro g
      rw [Submodule.span_range_independent_product (fun i (A : CoordRep ℂ p.quiver.Vertex (dim i)) ↦
        if (e i).1 = g then targetDeterminant (P i).indexing A else 1)]
      have hsingle (i : Fin (Fintype.card I)) :
          Submodule.span ℂ (Set.range
            fun A : CoordRep ℂ p.quiver.Vertex (dim i) ↦
              if (e i).1 = g then targetDeterminant (P i).indexing A else 1) =
            if (e i).1 = g then testTargetSpace p (dim i) else 1 := by
        split_ifs with h
        · exact target_test_span_of_spanning hSpan (P i)
        · simp only [Set.range_const, Submodule.one_eq_span]
      simp_rw [hsingle]
      calc
        (∏ i, if (e i).1 = g then testTargetSpace p (dim i) else 1) =
            ∏ j : I, if j.1 = g then testTargetSpace p ((L j.1).dimension j.2) else 1 :=
          Fintype.prod_equiv e _ _ (fun _ ↦ rfl)
        _ = testTargetSpace p (F.groupSource g) := by
          rw [Fintype.prod_sigma]
          simp only [Finset.prod_ite_irrel, (L _).spans, Finset.prod_const_one]
          simp
    )
  · exact (by
      rw [F.full_unit]
      rw [Submodule.span_range_independent_product]
      simp_rw [target_test_span_of_spanning hSpan]
      calc
        (∏ i, testTargetSpace p (dim i)) =
            ∏ j : I, testTargetSpace p ((L j.1).dimension j.2) :=
          Fintype.prod_equiv e _ _ (fun _ ↦ rfl)
        _ = testTargetSpace p p.source := by
          rw [Fintype.prod_sigma]
          simp only [(L _).spans, hprod]
    )

/-- The global refinement input reduces to the local split, terminal integrality and
root construction, together with the existing precise target determinantal spanning.
The three internal obligations remain hypotheses of this theorem. -/
theorem terminalTestRefinementInput_of_local_inputs
    (hSpan : ∀ Q : FiniteAcyclicQuiver, Reduction.TargetDeterminantalSpanningInput ℂ Q.Vertex)
    (hRoots : FactorGroupRefinementRootInput) (hSplit : TestRefinementSplitInput)
    (hTerminal : TerminalMixedPrimeInput) : TerminalTestRefinementInput := by
  intro p hp F
  obtain ⟨hpositive, hprod⟩ := hRoots p hp F
  have hleaves (g : Fin F.groupCount) : Nonempty (TestLeaves p (F.groupSource g)) :=
    exists_testLeaves hSplit hTerminal p hp (F.groupSource g) (hpositive g)
      (F.source_nonzero g) (F.refinementContext hpositive hprod g)
  exact ⟨terminalTestRefinementData_of_leaves F (hSpan p.quiver) hprod
    (fun g ↦ Classical.choice (hleaves g))⟩

end StretchedLRFiniteness.Skeleton
