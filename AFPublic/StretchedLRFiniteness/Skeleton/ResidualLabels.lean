/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.SymmetricMonodromy
public import Mathlib.FieldTheory.Normal.Closure
import Mathlib.FieldTheory.SeparableDegree

/-! # The finite partner labels of a marked solution -/

public section

namespace StretchedLRFiniteness.Skeleton

/-- The normal closure of the generic solution field in the algebraic closure
of the ambient field. -/
noncomputable abbrev SolutionNormalClosure (p : Pair) : Type :=
  ↥(IntermediateField.normalClosure (AmbientField p.source p.target)
    (SolutionField p.source p.target) (AlgebraicClosure (AmbientField p.source p.target)))

/-- The embeddings labeling the generic solutions. -/
noncomputable abbrev SolutionLabels (p : Pair) : Type :=
  SolutionField p.source p.target →ₐ[AmbientField p.source p.target] SolutionNormalClosure p

/-- The labels of the solutions other than the marked one. -/
abbrev Partner (p : Pair) (x : SolutionLabels p) : Type := {y : SolutionLabels p // y ≠ x}

private theorem natCard_ne_subtype {α : Type} [Finite α] (x : α) :
    Nat.card {y : α // y ≠ x} = Nat.card α - 1 := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl, Fintype.card_subtype_eq]

set_option maxHeartbeats 800000 in
-- Comparing the two embedding spaces unfolds the intermediate-field algebra structures.
/-- The generic solution cover has a marked solution with a nonempty finite partner set
of size at most the coefficient minus one. -/
theorem residual_labels (p : Pair) (hp : p.IsReduced) (hLR : HasLRSubpairRealizations p) :
    ∃ x : SolutionLabels p, Finite (Partner p x) ∧ Nonempty (Partner p x) ∧
      Nat.card (Partner p x) ≤ p.coeff - 1 := by
  classical
  let F := AmbientField p.source p.target
  let L := SolutionField p.source p.target
  have hdeg : FiniteDimensional F L ∧ 0 < Module.finrank F L ∧
      Module.finrank F L ≤ p.coeff := solutionField_degree hp.1.1
  let _ : FiniteDimensional F L := hdeg.1
  let _ : CharZero F := charZero_of_injective_algebraMap (algebraMap ℂ F).injective
  let e : SolutionLabels p ≃ (L →ₐ[F] AlgebraicClosure F) :=
    normalClosure.algHomEquiv F L (AlgebraicClosure F)
  let labels : Fintype (SolutionLabels p) := Fintype.ofEquiv _ e.symm
  let _ : Finite (SolutionLabels p) := @Finite.of_fintype _ labels
  have hcard : Nat.card (SolutionLabels p) = Module.finrank F L := by
    calc
      _ = Nat.card (L →ₐ[F] AlgebraicClosure F) := Nat.card_congr e
      _ = Field.finSepDegree F L :=
        (Field.finSepDegree_eq_of_isAlgClosed F L (AlgebraicClosure F)).symm
      _ = _ := Field.finSepDegree_eq_finrank_of_isSeparable F L
  obtain ⟨⟨x, y, hxy⟩, _⟩ := reduced_symmetric_monodromy hp hLR
  have hfinite : Finite (Partner p x) :=
    Finite.of_injective (fun y : Partner p x ↦ y.val) Subtype.val_injective
  refine ⟨x, hfinite, ⟨⟨y, hxy.symm⟩⟩, ?_⟩
  calc
    Nat.card (Partner p x) = Nat.card (SolutionLabels p) - 1 :=
      natCard_ne_subtype (α := SolutionLabels p) x
    _ = Module.finrank F L - 1 := congrArg (· - 1) hcard
    _ ≤ p.coeff - 1 := Nat.sub_le_sub_right hdeg.2.2 1

set_option maxHeartbeats 800000 in
-- Applying symmetric monodromy unfolds the algebra structures on the normal closure.
/-- Every permutation of the partners comes from an automorphism fixing the marked label. -/
theorem partner_permutations (p : Pair) (hp : p.IsReduced) (hLR : HasLRSubpairRealizations p)
    (x : SolutionLabels p) (π : Equiv.Perm (Partner p x)) :
    ∃ g : SolutionNormalClosure p ≃ₐ[AmbientField p.source p.target] SolutionNormalClosure p,
      g.toAlgHom.comp x = x ∧ ∀ y : Partner p x, g.toAlgHom.comp y.val = (π y).val := by
  classical
  obtain ⟨_, hs⟩ := reduced_symmetric_monodromy hp hLR
  obtain ⟨g, hg⟩ := hs (Equiv.Perm.ofSubtype π)
  refine ⟨g, ?_, ?_⟩
  · exact (congrArg (fun e : Equiv.Perm (SolutionLabels p) ↦ e x) hg).trans
      (Equiv.Perm.ofSubtype_apply_of_not_mem π (fun h ↦ h rfl))
  · intro y
    exact (congrArg (fun e : Equiv.Perm (SolutionLabels p) ↦ e y.val) hg).trans
      (Equiv.Perm.ofSubtype_apply_coe π y)

end StretchedLRFiniteness.Skeleton
