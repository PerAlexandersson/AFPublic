/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.ThreeArmColumns
public import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.HomogeneousCauchyCharacters
public import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.VertexCauchyCharacters
import Mathlib.LinearAlgebra.PiTensorProduct.Finite
import Mathlib.Tactic
public import AFPublic.StretchedLRFiniteness.Skeleton.ThreeArm

/-! # The finite tensor and vertex character calculation on the three-arm quiver -/

public section

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

namespace StretchedLRFiniteness.Skeleton

open Quiver Quiver.RepSpace Quiver.RepSpace.Spanning MvPolynomial

/-- The noncentral source labels an actual arrow uniquely. -/
@[expose]
def threeArmArrowLabel {W : ℕ} (e : ArrowIndex (ThreeArm W)) : Fin 3 × Fin W :=
  match e with
  | ⟨.inl hj, _, _⟩ => hj
  | ⟨.inr _, .inl _, he⟩ => False.elim he.down
  | ⟨.inr _, .inr _, he⟩ => False.elim he.down

/-- Every actual arrow has the stated noncentral source. -/
theorem threeArmArrowLabel_source {W : ℕ} (e : ArrowIndex (ThreeArm W)) :
    e.1 = .inl (threeArmArrowLabel e) := by
  rcases e with ⟨⟨h, j⟩ | u, v, he⟩
  · rfl
  · cases v <;> exact he.down.elim

/-- Every arrow from a labelled arm vertex has its unique successor as head. -/
theorem threeArmArrowLabel_target {W : ℕ} (e : ArrowIndex (ThreeArm W)) :
    e.2.1 = threeArmSuccessor (threeArmArrowLabel e).1 (threeArmArrowLabel e).2 := by
  rcases e with ⟨⟨h, j⟩ | u, v, he⟩
  · cases v with
    | inl v =>
      obtain ⟨h', k⟩ := v
      obtain ⟨rfl, hjk⟩ := he.down
      have hs : j.val + 1 < W := by lia
      simp only [threeArmArrowLabel, threeArmSuccessor, dite_eq_left hs]
      congr 2
      exact Fin.ext (by lia)
    | inr v =>
      cases v
      have hj : j.val + 1 = W := he.down
      simp only [threeArmArrowLabel, threeArmSuccessor, dite_eq_right (show ¬j.val + 1 < W by lia)]
  · cases v <;> exact he.down.elim

/-- Actual arrows are determined by their noncentral source labels. -/
theorem threeArmArrowLabel_injective {W : ℕ} :
    Function.Injective (threeArmArrowLabel (W := W)) := by
  intro e f hef
  have hs : e.1 = f.1 := by rw [threeArmArrowLabel_source e, threeArmArrowLabel_source f, hef]
  have ht : e.2.1 = f.2.1 := by rw [threeArmArrowLabel_target e, threeArmArrowLabel_target f, hef]
  rcases e with ⟨u, v, he⟩
  rcases f with ⟨u', v', hf⟩
  dsimp only at hs ht
  subst u'
  subst v'
  change PLift (threeArmRel u v) at he hf
  cases he
  cases hf
  rfl

/-- The signed cut degree, converted to a natural degree only at this final step. -/
@[expose]
def threeArmArrowDegree {W : ℕ} (a : ThreeArm W → ℕ) (theta : ThreeArm W → ℤ)
    (e : ArrowIndex (ThreeArm W)) : ℕ :=
  (threeArmEdgeDegree a theta (threeArmArrowLabel e).1 (threeArmArrowLabel e).2).toNat

open Classical in
private theorem threeArmBlockWeight_eq {W : ℕ} {a : ThreeArm W → ℕ}
    (e : ArrowIndex (ThreeArm W)) (x : RepVar a) :
    threeArmBlockWeight (threeArmArrowLabel e).1 (threeArmArrowLabel e).2 x =
      if x.1 = e then 1 else 0 := by
  classical
  have hi : x.1.1 = .inl (threeArmArrowLabel e) ↔ x.1 = e := by
    rw [threeArmArrowLabel_source x.1, Sum.inl.injEq]
    exact ⟨fun h ↦ threeArmArrowLabel_injective h, congrArg threeArmArrowLabel⟩
  simp only [threeArmBlockWeight, hi]

/-- All the individual cut-degree constraints combine into the actual dependent
arrow multidegree, without replacing the matrix-entry sigma types by a uniform space. -/
theorem threeArm_semiInvariants_le_multihomogeneous {W : ℕ} (a : ThreeArm W → ℕ)
    (theta : ThreeArm W → ℤ) : semiInvariants ℂ a theta ≤
      weightedHomogeneousSubmodule ℂ sigmaBlockWeight
        (blockDegree (threeArmArrowDegree a theta)) := by
  classical
  intro p hp s hs
  ext e
  have he := threeArm_isWeightedHomogeneous hp (threeArmArrowLabel e).1
    (threeArmArrowLabel e).2 hs
  simp only [Finsupp.weight, LinearMap.toAddMonoidHom_coe, Finsupp.linearCombination_apply,
    Finsupp.sum, Finsupp.finsetSum_apply, Finsupp.smul_apply, sigmaBlockWeight,
    Finsupp.single_apply, smul_eq_mul, threeArmBlockWeight_eq,
    blockDegree_apply, threeArmArrowDegree, eq_comm] at he ⊢
  exact he

/-- The full finite Cauchy decomposition of the complete three-arm character space. -/
@[expose]
def threeArmCauchySemiInvariantEquiv {W : ℕ} (a : ThreeArm W → ℕ)
    (theta : ThreeArm W → ℤ) : semiInvariants ℂ a theta ≃ₗ[ℂ]
      ∀ p : ∀ e : ArrowIndex (ThreeArm W), (threeArmArrowDegree a theta e).Partition,
        Representation.linearCharacterSpace (arrowCauchyTensorRep a (threeArmArrowDegree a theta) p)
          (matrixWeightCharacter a theta) :=
  homogeneousCauchySemiInvariantEquiv a theta (threeArmArrowDegree a theta)
    (threeArm_semiInvariants_le_multihomogeneous a theta)

open Quiver.RepSpace Quiver.RepSpace.Spanning
open scoped TensorProduct

/-- The finite tuple of partitions of all forced three-arm arrow degrees. -/
abbrev ThreeArmCauchyAssignment {W : ℕ} (a : ThreeArm W → ℕ) (theta : ThreeArm W → ℤ) :=
  ∀ e : ArrowIndex (ThreeArm W), (threeArmArrowDegree a theta e).Partition

/-- All tuples of partitions of the forced degrees form a finite type. -/
instance threeArmCauchyAssignmentFintype {W : ℕ} (a : ThreeArm W → ℕ)
    (theta : ThreeArm W → ℤ) : Fintype (ThreeArmCauchyAssignment a theta) := Fintype.ofFinite _

/-- The local character multiplicity space at one actual three-arm vertex. -/
abbrev threeArmVertexCharacterSpace {W : ℕ} (a : ThreeArm W → ℕ) (theta : ThreeArm W → ℤ)
    (p : ThreeArmCauchyAssignment a theta) (q : ThreeArm W) :=
  Representation.linearCharacterSpace (cauchyVertexRep a (threeArmArrowDegree a theta) p q)
    ((Matrix.GeneralLinearGroup.det : Matrix.GeneralLinearGroup (Fin (a q)) ℂ →* ℂˣ) ^ theta q)

/-- The complete character space, with Cauchy factors regrouped at their actual vertices. -/
@[expose]
def threeArmVertexSemiInvariantEquiv {W : ℕ} (a : ThreeArm W → ℕ) (theta : ThreeArm W → ℤ) :
    semiInvariants ℂ a theta ≃ₗ[ℂ]
      ∀ p : ThreeArmCauchyAssignment a theta, ⨂[ℂ] q, threeArmVertexCharacterSpace a theta p q :=
  (threeArmCauchySemiInvariantEquiv a theta).trans
    (LinearEquiv.piCongrRight fun p ↦
      arrowCauchyVertexCharacterEquiv a (threeArmArrowDegree a theta) p theta)

/-- Finite dimensionality of the actual dependent incidence tensor at every vertex. -/
instance threeArmVertexTensorFinite {W : ℕ} (a : ThreeArm W → ℕ) (theta : ThreeArm W → ℤ)
    (p : ThreeArmCauchyAssignment a theta) (q : ThreeArm W) :
    Module.Finite ℂ (⨂[ℂ] s : {s : ArrowIndex (ThreeArm W) ⊕ ArrowIndex (ThreeArm W) //
      arrowIncidenceVertex s = q},
      arrowIncidenceModule a (threeArmArrowDegree a theta) p s.val) := by
  let (s : ArrowIndex (ThreeArm W) ⊕ ArrowIndex (ThreeArm W)) :
      Module.Finite ℂ (arrowIncidenceModule a (threeArmArrowDegree a theta) p s) := by
    cases s <;> dsimp only [arrowIncidenceModule, arrowIncidenceModuleComplex,
      arrowIncidenceAddCommGroup] <;> infer_instance
  infer_instance

/-- The exact finite character calculation before evaluating the local Hom dimensions. -/
theorem threeArm_finrank_semiInvariants_eq_sum_prod {W : ℕ} (a : ThreeArm W → ℕ)
    (theta : ThreeArm W → ℤ) :
    Module.finrank ℂ (semiInvariants ℂ a theta) =
      ∑ p : ThreeArmCauchyAssignment a theta,
        ∏ q : ThreeArm W, Module.finrank ℂ (threeArmVertexCharacterSpace a theta p q) := by
  classical
  rw [(threeArmVertexSemiInvariantEquiv a theta).finrank_eq, Module.finrank_pi_fintype]
  apply Finset.sum_congr rfl
  intro p _
  exact finrank_indexedTensor

/-- Nonzero semi-invariants supply an actual finite shape assignment on which every
vertex contraction is nonzero. No certificate assertion is assumed here. -/
theorem threeArm_exists_assignment_pos_vertexCharacter {W : ℕ} (a : ThreeArm W → ℕ)
    (theta : ThreeArm W → ℤ) (h : semiInvariants ℂ a theta ≠ ⊥) :
    ∃ p : ThreeArmCauchyAssignment a theta,
      ∀ q : ThreeArm W, 0 < Module.finrank ℂ (threeArmVertexCharacterSpace a theta p q) := by
  classical
  let E := threeArmVertexSemiInvariantEquiv a theta
  have : Module.Finite ℂ (semiInvariants ℂ a theta) := Module.Finite.equiv E.symm
  have : Nontrivial (semiInvariants ℂ a theta) := Submodule.nontrivial_iff_ne_bot.mpr h
  have hp : 0 < ∑ p : ThreeArmCauchyAssignment a theta,
      ∏ q : ThreeArm W, Module.finrank ℂ (threeArmVertexCharacterSpace a theta p q) := by
    rw [← threeArm_finrank_semiInvariants_eq_sum_prod]
    exact Module.finrank_pos
  obtain ⟨p, _, hp⟩ := Finset.sum_pos_iff.mp hp
  exact ⟨p, fun q ↦ (CanonicallyOrderedAdd.prod_pos.mp hp) q (Finset.mem_univ q)⟩

end StretchedLRFiniteness.Skeleton
