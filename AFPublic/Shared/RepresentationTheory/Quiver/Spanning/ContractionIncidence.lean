/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.ContractionOccurrences
import Mathlib.Tactic

/-!
# Incidence bijections for nonzero multilinear contractions

## Main declarations

* `mixedVectorLegEquiv`
* `mixedCovectorLegEquiv`
* `sum_mixedContractionLegSlot`

Worksheet A4, issue144-7597811277.md. Reference: Schofield--Van den Bergh,
arXiv:math/9907174v1, Section 2, the determinant-coefficient and path-composition steps.
The explicit identity and its indexing follow the supplied implementation blueprint.
-/

@[expose] public section

noncomputable section

namespace Quiver.RepSpace.Spanning

open MvPolynomial

/-- A finite family containing every label once is indexed bijectively by those labels. -/
theorem bijective_of_single_occurrences {A B : Type*} [Fintype A] (f : A → B)
    (h : ∀ b, (∑ a, Finsupp.single (f a) 1 : B →₀ ℕ) b = 1) : Function.Bijective f := by
  classical
  have hc (b : B) : (Finset.univ.filter (fun a ↦ f a = b)).card = 1 := by
    simpa only [Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_boole,
      Nat.cast_id] using h b
  choose g hg using fun b ↦ Finset.card_eq_one.mp (hc b)
  have hm (a : A) (b : B) : f a = b ↔ a = g b :=
    (by simp : f a = b ↔ a ∈ Finset.univ.filter (fun a ↦ f a = b)).trans
      (by rw [hg b]; exact Finset.mem_singleton)
  exact ⟨fun a a' he ↦ ((hm a (f a)).mp rfl).trans (((hm a' (f a)).mp he.symm).symm),
    fun b ↦ ⟨g b, (hm (g b) b).mpr rfl⟩⟩

variable {n p q : ℕ}

/-- The outgoing legs are pairing positions and ordered vector-bracket positions. -/
abbrev MixedVectorLeg (D : MixedContraction n p q) :=
  Fin D.pairings.length ⊕ (Fin D.vectors.length × Fin n)

/-- The incoming legs are the SAME pairing positions and ordered covector-bracket positions. -/
abbrev MixedCovectorLeg (D : MixedContraction n p q) :=
  Fin D.pairings.length ⊕ (Fin D.covectors.length × Fin n)

/-- The actual vector slot attached to each outgoing incidence position. -/
def mixedVectorLegSlot (D : MixedContraction n p q) : MixedVectorLeg D → Fin p :=
  Sum.elim (fun a ↦ (D.pairings.get a).1) (fun a ↦ (D.vectors.get a.1) a.2)

/-- The actual covector slot attached to each incoming incidence position. -/
def mixedCovectorLegSlot (D : MixedContraction n p q) : MixedCovectorLeg D → Fin q :=
  Sum.elim (fun a ↦ (D.pairings.get a).2) (fun a ↦ (D.covectors.get a.1) a.2)

/-- All occurrence positions, preserving the pairing and bracket tags on both variances. -/
def mixedContractionLegSlot (D : MixedContraction n p q) :
    MixedVectorLeg D ⊕ MixedCovectorLeg D → Fin p ⊕ Fin q :=
  Sum.elim (fun a ↦ Sum.inl (mixedVectorLegSlot D a))
    (fun a ↦ Sum.inr (mixedCovectorLegSlot D a))

private theorem sum_fin_get {A M : Type*} [AddCommMonoid M] (L : List A) (F : A → M) :
    (∑ i : Fin L.length, F (L.get i)) = (L.map F).sum := by
  rw [← List.sum_ofFn, ← Function.comp_def, ← List.map_ofFn, List.ofFn_get]

/-- The literal incidence positions give exactly the frozen occurrence-degree expression. -/
theorem sum_mixedContractionLegSlot (D : MixedContraction n p q) :
    (∑ a, Finsupp.single (mixedContractionLegSlot D a) 1) = mixedContractionDegree D := by
  simp only [mixedContractionLegSlot, mixedVectorLegSlot, mixedCovectorLegSlot,
    Fintype.sum_sum_type, Fintype.sum_prod_type, Sum.elim_inl, Sum.elim_inr]
  erw [sum_fin_get D.pairings (fun a ↦ Finsupp.single (Sum.inl a.1) 1),
    sum_fin_get D.vectors (fun v ↦ ∑ r, Finsupp.single (Sum.inl (v r)) 1),
    sum_fin_get D.pairings (fun a ↦ Finsupp.single (Sum.inr a.2) 1),
    sum_fin_get D.covectors (fun v ↦ ∑ r, Finsupp.single (Sum.inr (v r)) 1)]
  simp only [mixedContractionDegree, mixedPairingDegree, List.sum_map_add]
  ac_rfl

variable {k : Type*} [Field k]

/-- Nonzero multilinearity makes the full incidence attachment a bijection. -/
theorem mixedContractionLegSlot_bijective (D : MixedContraction n p q)
    (hD : mixedContractionPolynomial (k := k) D ≠ 0)
    (hdeg : (mixedContractionPolynomial (k := k) D).IsWeightedHomogeneous mixedSlotWeight
      (squarefreeExponent (Fin p ⊕ Fin q))) : Function.Bijective (mixedContractionLegSlot D) := by
  refine bijective_of_single_occurrences _ fun s ↦ ?_
  rw [sum_mixedContractionLegSlot, mixedContractionDegree_eq_squarefree D hD hdeg,
    squarefreeExponent_apply]

/-- Each outgoing slot occurs at exactly one pairing or one ordered vector bracket leg. -/
def mixedVectorLegEquiv (D : MixedContraction n p q)
    (hD : mixedContractionPolynomial (k := k) D ≠ 0)
    (hdeg : (mixedContractionPolynomial (k := k) D).IsWeightedHomogeneous mixedSlotWeight
      (squarefreeExponent (Fin p ⊕ Fin q))) : MixedVectorLeg D ≃ Fin p := by
  have h := mixedContractionLegSlot_bijective D hD hdeg
  refine Equiv.ofBijective (mixedVectorLegSlot D)
    ⟨fun a b hab ↦ Sum.inl.inj (h.injective (congrArg Sum.inl hab)), fun v ↦ ?_⟩
  obtain ⟨a, ha⟩ := h.surjective (Sum.inl v)
  rcases a with a | a
  · exact ⟨a, Sum.inl.inj ha⟩
  · cases ha

/-- Each incoming slot occurs at exactly one of the SAME pairings or a covector bracket leg. -/
def mixedCovectorLegEquiv (D : MixedContraction n p q)
    (hD : mixedContractionPolynomial (k := k) D ≠ 0)
    (hdeg : (mixedContractionPolynomial (k := k) D).IsWeightedHomogeneous mixedSlotWeight
      (squarefreeExponent (Fin p ⊕ Fin q))) : MixedCovectorLeg D ≃ Fin q := by
  have h := mixedContractionLegSlot_bijective D hD hdeg
  refine Equiv.ofBijective (mixedCovectorLegSlot D)
    ⟨fun a b hab ↦ Sum.inr.inj (h.injective (congrArg Sum.inr hab)), fun v ↦ ?_⟩
  obtain ⟨a, ha⟩ := h.surjective (Sum.inr v)
  rcases a with a | a
  · cases ha
  · exact ⟨a, Sum.inr.inj ha⟩

end Quiver.RepSpace.Spanning
