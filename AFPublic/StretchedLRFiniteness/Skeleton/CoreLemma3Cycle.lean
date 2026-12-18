/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.CoreLemma3Relations
public import AFPublic.Shared.RingTheory.MvPolynomial.CycleInvariant
import Mathlib.Tactic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Properness from a simultaneous cycle deformation

## Main declarations

* `CycleDeterminantModel`: explicit local polynomial data on a simple cycle of tests.
* `CycleDeterminantModel.false_of_different_groups`: the unconditional cycle contradiction.
* `CycleResidueRealizationInput`: simultaneous deformation for a specified residue system.
* `ExtensionResidueCycleInput`: joint existence of that system and its local realization.
* `cycle_relation_not_full`: properness assembled from the local model theorem.

Source: companion `core-lemma-3`, `factors-proposition-5`, `factors-proposition-6`, and
`local-extension-blocks-and-residues`. The model uses a ring homomorphism applied to the
actual full determinant and its actual group primes. It does not assume properness.
Existence of this model is a separate geometric input: nonempty invariant binary relations
alone do not assert simultaneous transversality or the claimed leading coefficient.
-/

@[expose] public section

noncomputable section

namespace StretchedLRFiniteness.Skeleton

open Quiver Quiver.RepSpace Quiver.RepSpace.Reduction

/-- The precise algebraic outputs required of a simultaneous residue deformation.
The cycle is simple (injective tests), has nonzero residues, and contains the selected arrow.
The two group factors are the groups of that arrow, not arbitrary local polynomials. -/
structure CycleDeterminantModel {p : Pair} (D : TestDecomposition p)
    (S : ExtensionResidueSystem D) (t u : Fin D.count) where
  length : ℕ
  length_ge_two : 2 ≤ length
  next : Equiv.Perm (Fin length)
  cyclic : MvPolynomial.IsCycleSuccessor next
  test : Fin length → Fin D.count
  simple : Function.Injective test
  arrow : ∀ i, D.extArrow (test i) (test (next i))
  crossing : ∃ i, test i = t ∧ test (next i) = u
  label : ∀ i, Fin (S.labels (test i)).count
  related : ∀ i, S.relation (test i) (test (next i)) (label i) (label (next i))
  residue : Fin length → (TargetAlgebraicClosure p.target)ˣ
  pullback : MvPolynomial (RepVar p.source ⊕ RepVar p.target) ℂ →+*
    MvPolynomial (Fin length) (TargetAlgebraicClosure p.target)
  leadingUnit : (TargetAlgebraicClosure p.target)ˣ
  leading : (pullback (determinantPolynomial D.indexing)).coeff
      (Finsupp.onFinset Finset.univ (fun _ ↦ 1) (by simp)) =
    (leadingUnit : TargetAlgebraicClosure p.target) *
      ∏ i, (residue i : TargetAlgebraicClosure p.target)
  row_vanishes : (pullback (D.groupPolynomial (D.group t))).coeff 0 = 0
  column_vanishes : (pullback (D.groupPolynomial (D.group u))).coeff 0 = 0
  row_weight_zero : MvPolynomial.HasCycleWeightZero next
    (pullback (D.groupPolynomial (D.group t)))
  column_weight_zero : MvPolynomial.HasCycleWeightZero next
    (pullback (D.groupPolynomial (D.group u)))

namespace CycleDeterminantModel

variable {p : Pair} {D : TestDecomposition p} {S : ExtensionResidueSystem D}
  {t u : Fin D.count}

/-- Two distinct original group factors force a zero cycle coefficient, whereas the
nonzero residue product makes that same coefficient nonzero. No geometric theorem is used. -/
theorem false_of_different_groups (M : CycleDeterminantModel D S t u)
    (hgroups : D.group t ≠ D.group u) : False := by
  classical
  let : NeZero M.length := ⟨by have := M.length_ge_two; lia⟩
  have hdiv : D.groupPolynomial (D.group t) * D.groupPolynomial (D.group u) ∣
      determinantPolynomial D.indexing := by
    have hd := (Finset.prod_dvd_prod_of_subset {D.group t, D.group u} Finset.univ
      D.groupPolynomial (Finset.subset_univ _)).trans D.group_factorization.symm.dvd
    simpa only [Finset.prod_pair hgroups] using hd
  obtain ⟨h, hh⟩ := map_dvd M.pullback hdiv
  have hz := MvPolynomial.cycle_two_factors_coeff_eq_zero M.next M.cyclic
    M.row_weight_zero M.column_weight_zero M.row_vanishes M.column_vanishes h
  have hfull : M.pullback (determinantPolynomial D.indexing) =
      M.pullback (D.groupPolynomial (D.group t)) *
        M.pullback (D.groupPolynomial (D.group u)) * h := by
    simpa only [map_mul] using hh
  rw [← hfull, M.leading] at hz
  exact (mul_ne_zero M.leadingUnit.ne_zero
    (Finset.prod_ne_zero_iff.mpr (fun i _ ↦ (M.residue i).ne_zero))) hz

end CycleDeterminantModel

/-- Remaining simultaneous local geometry. Assuming fullness of a cross-group relation,
a simple cycle through that edge and its compatible residues give the displayed polynomial
pullback, with two vanishing invariant group factors and the nonzero cycle coefficient.
The return path is supplied by the already proved Ext connectivity theorem.

This input includes simultaneous realization, corank-one/transversality, elimination of
invertible blocks, and invariance under summand scalings. None follows merely from the
finite binary-relation assumptions in `ExtensionResidueSystem`. -/
def CycleResidueRealizationInput {p : Pair} (D : TestDecomposition p)
    (S : ExtensionResidueSystem D) : Prop :=
  ∀ t u : Fin D.count, D.group t ≠ D.group u → D.extArrow t u →
    Relation.ReflTransGen D.extArrow u t →
    (∀ i j, S.relation t u i j) → Nonempty (CycleDeterminantModel D S t u)

/-- The residue system and its deformation theorem must describe the same actual residues.
We therefore ask for their joint existence. Requiring cycle realization for every arbitrary
invariant binary relation would be an unjustified strengthening: such relations can be full.
This is the geometric input used by the P7 assembly. -/
def ExtensionResidueCycleInput : Prop :=
  ∀ p : Pair, p.IsReduced → ∀ D : TestDecomposition p,
    ∃ S : ExtensionResidueSystem D, CycleResidueRealizationInput D S

/-- The local determinant cycle algebra proves properness once the simultaneous residue
model exists. No properness hypothesis is part of the geometric input. -/
theorem cycle_relation_not_full
    {p : Pair} (hp : p.IsReduced) (D : TestDecomposition p) (S : ExtensionResidueSystem D)
    (hCycle : CycleResidueRealizationInput D S)
    (t u : Fin D.count) (hgroups : D.group t ≠ D.group u) (hExt : D.extArrow t u) :
    ¬ ∀ i j, S.relation t u i j := by
  intro hfull
  obtain ⟨M⟩ := hCycle t u hgroups hExt
    ((D.testExtGraph_cutStronglyConnected hp).reachable u t) hfull
  exact M.false_of_different_groups hgroups

end StretchedLRFiniteness.Skeleton
