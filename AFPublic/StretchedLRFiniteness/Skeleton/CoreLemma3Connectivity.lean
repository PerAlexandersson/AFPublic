/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.Connectivity
import Mathlib.Tactic
public import AFPublic.StretchedLRFiniteness.Skeleton.Defs
import AFPublic.StretchedLRFiniteness.Skeleton.Bridges
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Connectivity of the test Ext graph

## Main declarations

* `TestDecomposition.testExtGraph_cutStronglyConnected`: the test graph is strongly connected.
* `TestDecomposition.exists_cross_group_arrow`: reducibility gives a cross-group Ext arrow.

Source: companion `core-lemma-3`, first paragraph. Simultaneous generic Ext minimization
is proved using injective coordinate inclusions into the full test-source parameter space.
No Ext-residue or factorization theorem is assumed here.
-/

@[expose] public section

noncomputable section

namespace StretchedLRFiniteness.Skeleton

open Quiver Quiver.RepSpace Quiver.RepSpace.Reduction

private theorem generically_pullback_injective {σ τ k : Type*} [Field k]
    (f : σ → τ) (hf : Function.Injective f) {P : (σ → k) → Prop}
    (hP : MvPolynomial.Generically k P) :
    MvPolynomial.Generically k fun x : τ → k ↦ P (x ∘ f) := by
  obtain ⟨p, hp, h⟩ := hP
  refine ⟨MvPolynomial.rename f p, ?_, fun x hx ↦ h _ ?_⟩
  · exact fun hz ↦ hp (MvPolynomial.rename_injective _ hf (hz.trans (map_zero _).symm))
  · simpa only [MvPolynomial.eval_rename] using hx

private theorem generically_forall_finset {σ k J : Type*} [Field k]
    (s : Finset J) (P : J → (σ → k) → Prop)
    (h : ∀ j ∈ s, MvPolynomial.Generically k (P j)) :
    MvPolynomial.Generically k fun x ↦ ∀ j ∈ s, P j x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact .of_forall (by simp)
  | @insert j s hj ih =>
    exact ((h j (Finset.mem_insert_self _ _)).and
      (ih (fun a ha ↦ h a (Finset.mem_insert_of_mem ha)))).mono
      (by simp only [Finset.mem_insert, forall_eq_or_imp]; tauto)

namespace TestDecomposition

variable {p : Pair} (D : TestDecomposition p)

/-- The arrow relation uses generic Ext, independently of any chosen test sources. -/
def extArrow (t u : Fin D.count) : Prop := 0 < genericExt (D.dimension t) (D.dimension u) ℂ

/-- Independent test sources can be chosen to minimize every off-diagonal Ext dimension. -/
theorem exists_simultaneous_ext_minimizers :
    ∃ B : ∀ t, CoordRep ℂ p.quiver.Vertex (D.dimension t),
      ∀ t u, t ≠ u → Module.finrank ℂ (extSpace (B t) (B u)) =
        genericExt (D.dimension t) (D.dimension u) ℂ := by
  classical
  let σ := (t : Fin D.count) × RepVar (D.dimension t)
  let P (tu : Fin D.count × Fin D.count) (x : σ → ℂ) : Prop :=
    tu.1 ≠ tu.2 → extDimension
      (Sum.elim (fun v ↦ x ⟨tu.1, v⟩) (fun v ↦ x ⟨tu.2, v⟩)) =
        genericExt (D.dimension tu.1) (D.dimension tu.2) ℂ
  have hP (tu : Fin D.count × Fin D.count) : MvPolynomial.Generically ℂ (P tu) := by
    by_cases htu : tu.1 = tu.2
    · exact .of_forall (fun _ hn ↦ (hn htu).elim)
    let f : RepVar (D.dimension tu.1) ⊕ RepVar (D.dimension tu.2) → σ :=
      Sum.elim (fun v ↦ (⟨tu.1, v⟩ : σ)) (fun v ↦ (⟨tu.2, v⟩ : σ))
    have hf : Function.Injective f := by
      rintro (a | a) (b | b) hab <;> simp only [f, Sum.elim_inl, Sum.elim_inr] at hab
      · exact congrArg Sum.inl (eq_of_heq (Sigma.mk.inj_iff.mp hab |>.2))
      · exact (htu (congrArg Sigma.fst hab)).elim
      · exact (htu (congrArg Sigma.fst hab).symm).elim
      · exact congrArg Sum.inr (eq_of_heq (Sigma.mk.inj_iff.mp hab |>.2))
    exact (generically_pullback_injective f hf
      (generically_extDimension_eq (D.dimension tu.1) (D.dimension tu.2) ℂ)).mono
        (fun _ hx _ ↦ hx)
  obtain ⟨x, hx⟩ := (generically_forall_finset Finset.univ P (fun tu _ ↦ hP tu)).exists_point
  let B : ∀ t, CoordRep ℂ p.quiver.Vertex (D.dimension t) := fun t ↦
    (arrowCoords (D.dimension t) (D.dimension t) ℂ).symm (fun v ↦ x ⟨t, v⟩)
  refine ⟨B, fun t u htu ↦ ?_⟩
  have he := hx (t, u) (Finset.mem_univ _) htu
  have hcoords : coords (B t) (B u) =
      Sum.elim (fun v ↦ x ⟨t, v⟩) (fun v ↦ x ⟨u, v⟩) := by
    simp only [B, coords, LinearEquiv.apply_symm_apply]
  exact (extDimension_coords (B t) (B u)).symm.trans (hcoords.symm ▸ he)

/-- A stable representation of the total dimension forces the generic Ext cut criterion. -/
theorem testExtGraph_cutStronglyConnected (hp : p.IsReduced) :
    CutStronglyConnected D.extArrow := by
  classical
  obtain ⟨B, hB⟩ := D.exists_simultaneous_ext_minimizers
  have hdim (t : Fin D.count) (v : p.quiver.Vertex) :
      Module.finrank ℂ (Fin (D.dimension t v) → ℂ) = D.dimension t v := by simp
  have hstable : ∃ A : CoordRep ℂ p.quiver.Vertex p.source,
      IsDimensionStable (eulerWeightRight p.target) A := by
    obtain ⟨x, hx⟩ := hp.1.2.1.exists_point
    exact ⟨_, isDimensionStable_of_subrep_inequalities _ _ hp.2.2.2.1.1 hx.1 hx.2⟩
  have hc : CutStronglyConnected (fun t u ↦ t = u ∨ D.extArrow t u) := by
    apply cutStronglyConnected_of_stable_sum B (eulerWeightRight p.target)
    · intro t
      simp_rw [hdim]
      rw [weight_eulerWeightRight]
      have he := Fintype.card_congr (D.test t).indexing
      rw [← card_VIdx_sub_card_AIdx, he, sub_self, neg_zero]
    · intro t
      have hn := D.nonzero t
      have hv : ∃ v, D.dimension t v ≠ 0 := Function.ne_iff.mp hn
      obtain ⟨v, hv⟩ := hv
      exact ⟨v, by rw [hdim]; exact Nat.pos_of_ne_zero hv⟩
    · intro t u hn
      rw [hB t u (fun h ↦ hn (Or.inl h))]
      have he : ¬ D.extArrow t u := fun h ↦ hn (Or.inr h)
      dsimp [extArrow] at he
      lia
    · have he : (fun v ↦ ∑ t, Module.finrank ℂ (Fin (D.dimension t v) → ℂ)) =
          p.source := by
        funext v
        simpa using D.dimension_sum v
      exact he.symm ▸ hstable
  intro s hs hs'
  obtain ⟨t, ht, u, hu, he⟩ := hc s hs hs'
  exact ⟨t, ht, u, hu, he.resolve_left (fun h ↦ hu (h ▸ ht))⟩

/-- Reducibility prevents a single group; source nonvanishing excludes an empty grouping. -/
theorem one_lt_groupCount (hp : p.IsReduced) (hred : ¬ p.DetIrreducible) :
    1 < D.groupCount := by
  classical
  have hg : 0 < D.groupCount := by
    by_contra hn
    have hz : D.groupCount = 0 := by lia
    have ht : D.count = 0 := by
      by_contra ht
      exact Fin.elim0 (hz ▸ D.group ⟨0, Nat.pos_of_ne_zero ht⟩)
    apply hp.2.2.2.1.1
    funext v
    simpa [ht] using (D.dimension_sum v).symm
  by_contra hn
  have hg₁ : D.groupCount = 1 := by lia
  apply hred
  refine ⟨D.indexing, D.group_factorization.irreducible_iff.mpr ?_⟩
  have he : (∏ g, D.groupPolynomial g) = D.groupPolynomial ⟨0, hg⟩ := by
    have hu : Unique (Fin D.groupCount) := hg₁.symm ▸ inferInstanceAs (Unique (Fin 1))
    let : Unique (Fin D.groupCount) := hu
    rw [Fintype.prod_unique]
    congr 1
    exact Subsingleton.elim _ _
  rw [he]
  exact D.group_irreducible _

/-- A nonempty proper group cut supplies an arrow crossing the original groups. -/
theorem exists_cross_group_arrow (hp : p.IsReduced) (hred : ¬ p.DetIrreducible) :
    ∃ t u, D.group t ≠ D.group u ∧ D.extArrow t u := by
  classical
  have hg := D.one_lt_groupCount hp hred
  let g : Fin D.groupCount := ⟨0, by lia⟩
  let h : Fin D.groupCount := ⟨1, hg⟩
  obtain ⟨t, ht⟩ := D.groups_nonempty g
  obtain ⟨u, hu⟩ := D.groups_nonempty h
  let s := Finset.univ.filter (fun t ↦ D.group t = g)
  have hs : s.Nonempty := ⟨t, by simp [s, ht]⟩
  have hproper : s ≠ Finset.univ := by
    intro he
    have hum : u ∈ s := he.symm ▸ Finset.mem_univ u
    have hgh : h = g := hu.symm.trans ((Finset.mem_filter.mp hum).2)
    have := congrArg Fin.val hgh
    simp [g, h] at this
  obtain ⟨a, ha, b, hb, hab⟩ := D.testExtGraph_cutStronglyConnected hp s hs hproper
  refine ⟨a, b, ?_, hab⟩
  intro he
  exact hb (by simp [s, ← he, (Finset.mem_filter.mp ha).2])

end TestDecomposition

end StretchedLRFiniteness.Skeleton
