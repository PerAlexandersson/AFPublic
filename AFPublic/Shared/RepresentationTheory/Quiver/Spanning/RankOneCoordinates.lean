/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import Mathlib.Tactic
import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.MultilinearCoordinates
public import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.MultilinearTensor

/-!
# Rank-one coordinates on block-multilinear polynomials

## Main declarations

* `rankOneMultilinearEquiv`
* `rankOneMultilinearEquiv_coe`
* `rankOneSubstitution_injective_multilinear`
* `rankOneSubstitution_multilinear_surjective`

Worksheet A3: issue144-7594089647.md, issue144-7599861785.md, and
issue144-7597811277.md.
Reference: Schofield--Van den Bergh, arXiv:math/9907174v1, Section 2.
-/

@[expose] public section

noncomputable section

namespace Quiver.RepSpace.Spanning

open MvPolynomial

universe u

variable {k I : Type*} [Field k] [Fintype I]
variable {J K : I → Type u} [∀ i, Fintype (J i)] [∀ i, Fintype (K i)]

/-- The two coordinate slots associated with each matrix block. -/
abbrev RankOneVar (J K : I → Type u) := Σ s : I ⊕ I, Sum.elim J K s

instance rankOneSlotFintype (s : I ⊕ I) : Fintype (Sum.elim J K s) := by
  cases s <;> dsimp only [Sum.elim] <;> infer_instance

/-- Replace a matrix entry by the product of its two rank-one coordinates. -/
def rankOneSubstitution : MvPolynomial (Σ i, J i × K i) k →ₐ[k]
    MvPolynomial (RankOneVar J K) k :=
  aeval fun x ↦ X ⟨Sum.inl x.1, x.2.1⟩ * X ⟨Sum.inr x.1, x.2.2⟩

/-- Splitting an entry assignment into its row and column assignments. -/
def rankOneAssignmentEquiv : (∀ i, J i × K i) ≃ (∀ s : I ⊕ I, Sum.elim J K s) where
  toFun a s := match s with
    | Sum.inl i => (a i).1
    | Sum.inr i => (a i).2
  invFun a i := (a (Sum.inl i), a (Sum.inr i))
  left_inv a := by funext i; rfl
  right_inv a := by funext s; cases s <;> rfl

/-- The canonical equivalence from block-multilinear matrices to their paired slots. -/
def rankOneMultilinearEquiv :
    weightedHomogeneousSubmodule k (sigmaBlockWeight (J := fun i ↦ J i × K i))
        (squarefreeExponent I) ≃ₗ[k]
      weightedHomogeneousSubmodule k (sigmaBlockWeight (J := Sum.elim J K))
        (squarefreeExponent (I ⊕ I)) :=
  (multilinearPolynomialBasis (k := k) (J := fun i ↦ J i × K i)).repr.trans
    ((Finsupp.domLCongr (rankOneAssignmentEquiv (J := J) (K := K))).trans
      (multilinearPolynomialBasis (k := k) (J := Sum.elim J K)).repr.symm)

omit [∀ i, Fintype (J i)] [∀ i, Fintype (K i)] in
/-- Rank-one substitution sends an entry monomial to its two-slot monomial. -/
theorem rankOneSubstitution_monomial (a : ∀ i, J i × K i) :
    rankOneSubstitution (k := k) (monomial (assignmentExponent a) 1) =
      monomial (assignmentExponent (rankOneAssignmentEquiv a)) 1 := by
  classical
  simp only [monomial_assignmentExponent, rankOneSubstitution, map_prod, aeval_X,
    Fintype.prod_sum_type, rankOneAssignmentEquiv, Equiv.coe_fn_mk, Finset.prod_mul_distrib]

/-- The equivalence on multilinear submodules is the actual rank-one algebra substitution. -/
theorem rankOneMultilinearEquiv_coe
    (f : weightedHomogeneousSubmodule k (sigmaBlockWeight (J := fun i ↦ J i × K i))
      (squarefreeExponent I)) :
    (rankOneMultilinearEquiv (J := J) (K := K) f : MvPolynomial (RankOneVar J K) k) =
      rankOneSubstitution (k := k) f := by
  classical
  let b := multilinearPolynomialBasis (k := k) (J := fun i ↦ J i × K i)
  have he : (weightedHomogeneousSubmodule k (sigmaBlockWeight (J := Sum.elim J K))
        (squarefreeExponent (I ⊕ I))).subtype.comp
          (rankOneMultilinearEquiv (J := J) (K := K)).toLinearMap =
      (rankOneSubstitution (k := k)).toLinearMap.comp
        (weightedHomogeneousSubmodule k (sigmaBlockWeight (J := fun i ↦ J i × K i))
          (squarefreeExponent I)).subtype := by
    refine b.ext fun a ↦ ?_
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, b, rankOneMultilinearEquiv,
      LinearEquiv.trans_apply, LinearEquiv.coe_coe, Module.Basis.repr_self,
      Finsupp.domLCongr_single, Module.Basis.repr_symm_single_one,
      multilinearPolynomialBasis_coe, AlgHom.toLinearMap_apply,
      rankOneSubstitution_monomial]
  exact LinearMap.congr_fun he f

omit [∀ i, Fintype (J i)] [∀ i, Fintype (K i)] in
/-- Rank-one substitution is injective on the block-multilinear subspace. -/
theorem rankOneSubstitution_injective_multilinear
    [∀ i, Finite (J i)] [∀ i, Finite (K i)]
    {f g : MvPolynomial (Σ i, J i × K i) k}
    (hf : f.IsWeightedHomogeneous sigmaBlockWeight (squarefreeExponent I))
    (hg : g.IsWeightedHomogeneous sigmaBlockWeight (squarefreeExponent I))
    (he : rankOneSubstitution f = rankOneSubstitution g) : f = g := by
  let : ∀ i, Fintype (J i) := fun i ↦ Fintype.ofFinite (J i)
  let : ∀ i, Fintype (K i) := fun i ↦ Fintype.ofFinite (K i)
  have h := (rankOneMultilinearEquiv (k := k) (J := J) (K := K)).injective
    (Subtype.ext (show (rankOneMultilinearEquiv (k := k) (J := J) (K := K) ⟨f, hf⟩ :
      MvPolynomial (RankOneVar J K) k) =
        (rankOneMultilinearEquiv (k := k) (J := J) (K := K) ⟨g, hg⟩ :
          MvPolynomial (RankOneVar J K) k) by
      simpa only [rankOneMultilinearEquiv_coe] using he))
  exact congrArg Subtype.val h

omit [∀ i, Fintype (J i)] [∀ i, Fintype (K i)] in
/-- Every polynomial linear in both slots of each block is a rank-one specialization. -/
theorem rankOneSubstitution_multilinear_surjective
    [∀ i, Finite (J i)] [∀ i, Finite (K i)]
    (g : weightedHomogeneousSubmodule k (sigmaBlockWeight (J := Sum.elim J K))
      (squarefreeExponent (I ⊕ I))) :
    ∃ f : weightedHomogeneousSubmodule k (sigmaBlockWeight (J := fun i ↦ J i × K i))
      (squarefreeExponent I), rankOneSubstitution (k := k) (J := J) (K := K) f =
        (g : MvPolynomial (RankOneVar J K) k) := by
  let : ∀ i, Fintype (J i) := fun i ↦ Fintype.ofFinite (J i)
  let : ∀ i, Fintype (K i) := fun i ↦ Fintype.ofFinite (K i)
  obtain ⟨f, hf⟩ := (rankOneMultilinearEquiv (k := k) (J := J) (K := K)).surjective g
  exact ⟨f, (rankOneMultilinearEquiv_coe f).symm.trans (congrArg Subtype.val hf)⟩

end Quiver.RepSpace.Spanning
