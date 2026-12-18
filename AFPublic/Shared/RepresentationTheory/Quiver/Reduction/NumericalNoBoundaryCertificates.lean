/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.FintypeOpposite

public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.NumericalEulerCharacter
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableNegativeDegreeCertificates
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.OppositeCharacterProperties
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.SquarefreeDegreeStopping
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.GcdOne
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.ExceptionalOpen
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.InjectiveStabilization
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.OppositeStability
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.Reciprocity
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.SliceInput
import AFPublic.Shared.RepresentationTheory.Quiver.SemiInvariant.WeightSpaces
import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.SincereSpanningProof
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-! # No-boundary numerical opens give the actual endpoint polynomial properties -/

public section

noncomputable section

namespace Quiver.RepSpace.Reduction

variable {k Q : Type} [Field k] [IsAlgClosed k] [CharZero k]
variable [Fintype Q] [Quiver.{0} Q] [∀ i j : Q, Fintype (i ⟶ j)]

omit [CharZero k] in
/-- An actual nonzero target determinant section, rather than a section-space premise. -/
theorem StableNegativePair.target_semiInvariants_ne_bot {a b : Q → ℕ}
    (h : StableNegativePair k a b) : semiInvariants k b (coordLeftEulerWeight a) ≠ ⊥ := by
  classical
  have hc := card_VIdx_sub_card_AIdx a b
  rw [h.1] at hc
  let tau : AIdx a b ≃ VIdx a b := Fintype.equivOfCardEq (by lia)
  obtain ⟨A, B, hA, _⟩ := exists_pair_finrank_homSpace_extSpace_eq a b k
  have hd := (schofieldDet_ne_zero_iff tau A B).mpr
    (Submodule.finrank_eq_zero.mp (hA.trans h.2.1))
  intro hs
  have hm := schofieldPolyRight_mem_semiInvariants tau A
  rw [hs, Submodule.mem_bot] at hm
  exact hd (by rw [← eval_schofieldPolyRight tau A B, hm, map_zero])

/-- A numerical open with no omitted prime gives gcd one in the ORIGINAL Euler space. -/
theorem NumericalEulerCharacter.gcdOne_of_no_boundary {height : Q → ℕ}
    (hQ : IsAcyclicBy height) {a b : Q → ℕ} (C : NumericalEulerCharacter (k := k) a b)
    (h : StableNegativePair k a b)
    (hstop : ¬ HasDivisorialComplement
      {B : CoordRep k Q b | IsSemistable C.character B}) :
    ∀ f : MvPolynomial (RepVar b) k, Irreducible f →
      ∃ s ∈ semiInvariants k b (coordLeftEulerWeight a), ¬ f ∣ s := by
  exact unitGcdOne_of_hypersurface_meets
    (Spanning.determinantalSpanning_charZero_of_acyclic (k := k) b hQ)
    h.target_semiInvariants_ne_bot {B : CoordRep k Q b | IsSemistable C.character B}
    (fun B hB K ↦ C.nonpositive _
      (by intro i; simpa using Submodule.finrank_le (K.carrier i)) (hB K))
    ((no_divisorial_complement_iff _).mp hstop)

/-- Both original complete spaces are squarefree under one common large-degree bound. -/
theorem StableNegativePair.squarefree_of_large_degrees {height : Q → ℕ}
    (hQ : IsAcyclicBy height) {a b : Q → ℕ} (h : StableNegativePair ℂ a b)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (hgcd : ∀ f : MvPolynomial (RepVar a) ℂ, Irreducible f →
      ∃ s ∈ semiInvariants ℂ a (eulerWeightRight b), ¬ f ∣ s)
    (hgcdb : ∀ f : MvPolynomial (RepVar b) ℂ, Irreducible f →
      ∃ s ∈ semiInvariants ℂ b (coordLeftEulerWeight a), ¬ f ∣ s)
    (hLR : AllPositivePairsHaveLRRealizations ℂ Q) {D : ℕ}
    (hsmall : SmallerLRDegreeBound (circ ℂ a b) D)
    (halarge : 1 + ((circ ℂ a b : ℤ) - 1) ^ 2 * ((D : ℤ) - 1) < eulerDegree a)
    (hblarge : 1 + ((circ ℂ a b : ℤ) - 1) ^ 2 * ((D : ℤ) - 1) < eulerDegree b) :
    (∀ s ∈ semiInvariants ℂ a (eulerWeightRight b), s ≠ 0 → Squarefree s) ∧
    (∀ s ∈ semiInvariants ℂ b (coordLeftEulerWeight a), s ≠ 0 → Squarefree s) := by
  classical
  have hop := h.opposite hQ
  have hleft {I : Type} [Fintype I] [Quiver.{0} I] [∀ i j : I, Fintype (i ⟶ j)] (c : I → ℕ) :
      leftEulerWeight c = coordLeftEulerWeight c :=
    funext fun i ↦ (coordLeftEulerWeight_eq_eulerForm c i).symm
  obtain ⟨x, hx⟩ := h.2.2.2.1.exists_point
  obtain ⟨y, hy⟩ := hop.2.2.2.1.exists_point
  have hneg : eulerForm Q (fun i ↦ (b i : ℤ)) (fun i ↦ (b i : ℤ)) < 0 := by
    have hh := h.2.2.2.2.2
    unfold eulerDegree at hh
    lia
  have hnegop : eulerForm Qᵒᵖ (fun i ↦ (a i.unop : ℤ))
      (fun i ↦ (a i.unop : ℤ)) < 0 := by
    have hh := hop.2.2.2.2.2
    unfold eulerDegree at hh
    lia
  have hs := squarefree_unit_sections_of_large_degree hQ a b ha hgcd
    ⟨_, (hleft a).symm ▸ hx⟩ hLR hsmall hneg hblarge
  have hchar : eulerWeightRight (fun i : Qᵒᵖ ↦ a i.unop) =
      (fun i : Qᵒᵖ ↦ -coordLeftEulerWeight a i.unop) :=
    funext fun i ↦ eulerWeightRight_op a i.unop
  have hgcdop := (characterGcdOne_opposite_iff (k := ℂ) b (coordLeftEulerWeight a)).mpr hgcdb
  rw [← hchar] at hgcdop
  have hsmallop : SmallerLRDegreeBound
      (circ ℂ (fun i : Qᵒᵖ ↦ b i.unop) (fun i : Qᵒᵖ ↦ a i.unop)) D := by
    rwa [circ_opposite_of_acyclic hQ]
  have halargeop : 1 + ((circ ℂ (fun i : Qᵒᵖ ↦ b i.unop)
      (fun i : Qᵒᵖ ↦ a i.unop) : ℤ) - 1) ^ 2 * ((D : ℤ) - 1) <
      eulerDegree (fun i : Qᵒᵖ ↦ a i.unop) := by
    rwa [circ_opposite_of_acyclic hQ, eulerDegree_opposite]
  have hsop := squarefree_unit_sections_of_large_degree (isAcyclicBy_opposite hQ)
    (fun i : Qᵒᵖ ↦ b i.unop) (fun i : Qᵒᵖ ↦ a i.unop) (fun i ↦ hb i.unop)
    hgcdop ⟨_, (hleft (I := Qᵒᵖ) _).symm ▸ hy⟩
    (allPositivePairsHaveLRRealizations_opposite hQ hLR) hsmallop hnegop halargeop
  rw [hchar] at hsop
  exact ⟨hs, (characterSquarefree_opposite_iff (k := ℂ) b (coordLeftEulerWeight a)).mp hsop⟩

end Quiver.RepSpace.Reduction
