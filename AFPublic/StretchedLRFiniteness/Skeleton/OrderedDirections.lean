/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.OrderedGeneric
public import AFPublic.StretchedLRFiniteness.Skeleton.PartnerTangent
import all AFPublic.StretchedLRFiniteness.Skeleton.GeometricPartners
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.FreeGraphPolynomial
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.SelectedDifferential
import AFPublic.Shared.RingTheory.Derivation.ChartBound
import AFPublic.Shared.RingTheory.Derivation.SplitDirections
import AFPublic.Shared.LinearAlgebra.KernelPair
import TauCeti.RingTheory.Derivation.Algebraic
import Mathlib.Tactic

/-! # The two flag charts over the diagonal field in `ordered-proposition-1` -/

public section

namespace StretchedLRFiniteness.Skeleton

open Quiver.RepSpace Derivation IntermediateField

variable {Q : FiniteAcyclicQuiver} {s t a b c : Q.Vertex → ℕ} {N : Type} [Field N]

theorem chartMap_mem [Algebra ℂ N] (z : ChartVar s t → N) (i : RepVar (s + t)) :
    chartMap z i ∈ adjoin ℂ (Set.range z) := by
  let E := adjoin ℂ (Set.range z)
  let v : ChartVar s t → E := fun j ↦ ⟨z j, subset_adjoin _ _ (Set.mem_range_self j)⟩
  have he : chartMap z = E.val.toRingHom ∘ chartMap v := chartMap_map E.val.toRingHom v
  rw [he]
  exact (chartMap v i).property

theorem ordered_flags_joint [Algebra ℂ N] (p : OrderedPt a b c N)
    (hi : AlgebraicIndependent ℂ (orderedPtEquiv.symm p)) :
    AlgebraicIndependent ℂ (Sum.elim (chartPtEquiv.symm p.src) (chartPtEquiv.symm p.tgt)) := by
  let f : ChartVar a b ⊕ ChartVar b c → OrderedVar a b c :=
    fun i ↦ Equiv.sumAssoc _ _ _ (.inl i)
  have he : Sum.elim (chartPtEquiv.symm p.src) (chartPtEquiv.symm p.tgt) =
      orderedPtEquiv.symm p ∘ f := by funext i; cases i <;> rfl
  rw [he]
  exact hi.comp _ ((Equiv.sumAssoc _ _ _).injective.comp Sum.inl_injective)

omit [Field N] in
private theorem markPair_permute (u : ChartPt s t N)
    (π : ∀ i, Equiv.Perm (Fin (s i))) (ρ : ∀ i, Equiv.Perm (Fin (t i))) :
    markPair (u.permute π ρ) = markPair u ∘ Equiv.sumCongr (permVar π) (permVar ρ) := by
  funext i
  cases i <;> rfl

local notation "L" => SolutionField s t
local notation "F" => AmbientField s t

theorem diagonal_parameters [Algebra F N] (x : L →ₐ[F] N)
    (π : ∀ i, Equiv.Perm (Fin (s i))) (ρ : ∀ i, Equiv.Perm (Fin (t i))) :
    let _ : Algebra ℂ N := (x.toRingHom.comp (algebraMap ℂ L)).toAlgebra
    let u := chartPtEquiv (x ∘ solutionPoint s t)
    let v := markPair (u.permute π ρ)
    AlgebraicIndependent ℂ v ∧
      (diagonalGround s t).map x.toRingHom = (adjoin ℂ (Set.range v)).toSubfield := by
  intro _ u v
  let xC : L →ₐ[ℂ] N := ⟨x.toRingHom, fun _ ↦ rfl⟩
  let d := fun j : RepVar s ⊕ RepVar t ↦ solutionPoint s t (.inr (diagonalEntry j))
  let e := Equiv.sumCongr (permVar π) (permVar ρ)
  have he : v = (xC ∘ d) ∘ e := by
    rw [show v = _ from markPair_permute u π ρ]
    simp only [markPair_eq, framedCoords, u, Equiv.symm_apply_apply]
    rfl
  rw [he]
  constructor
  · have hi : AlgebraicIndependent ℂ (xC ∘ solutionPoint s t) :=
      (solutionPoint_generates (s := s) (t := t)).1.map' xC.injective
    exact ((hi.comp Sum.inr Sum.inr_injective).comp diagonalEntry diagonalEntry.injective).comp
      e e.injective
  · change ((adjoin ℂ (Set.range d)).map xC).toSubfield = _
    rw [adjoin_map, e.surjective.range_comp, Set.range_comp]

theorem chart_card_of_dominant [Algebra ℂ N] (z : ChartVar s t → N)
    (hy : AlgebraicIndependent ℂ (chartMap z)) :
    Fintype.card (ChartVar s t) = Fintype.card (RepVar (s + t)) + genericHom s t ℂ := by
  have he := genericHom_sub_genericExt s t ℂ
  rw [genericExt_zero_of_independent_chart z hy] at he
  have hv := card_VIdx_sub_card_AIdx s t
  change _ = Fintype.card (RepVar (fun i ↦ s i + t i)) + _
  rw [← card_selectedChartVar (a := s) (b := t)]
  simp only [ChartVar, SelectedChartVar, Fintype.card_sum]
  lia

/-- The diagonal representations supply the field of constants of the marked cover. -/
structure FlagDirections [Algebra ℂ N] (V : Submodule N (Derivation ℤ N N))
    (z : ChartVar a b → N) (w : ChartVar b c → N) : Prop where
  joint : AlgebraicIndependent ℂ (Sum.elim z w)
  output : AlgebraicIndependent ℂ (Sum.elim (chartMap z) (chartMap w))
  tangent : ∀ X, X ∈ V ↔ X ∈ relative ℂ N ∧
    (∀ i, X (chartMap z i) = 0) ∧ (∀ i, X (chartMap w i) = 0)

private theorem tangent_iff [Algebra ℂ N] (E : IntermediateField ℂ N)
    (X : Derivation ℤ N N) :
    X ∈ relative (algebraicClosure E.toSubfield N) N ↔ ∀ a ∈ E, X a = 0 := by
  let _ : CharZero N := charZero_of_injective_algebraMap (algebraMap ℂ N).injective
  rw [mem_relative]
  refine ⟨fun h a ha ↦ h ⟨a, (algebraicClosure E.toSubfield N).algebraMap_mem ⟨a, ha⟩⟩, ?_⟩
  intro h a
  exact X.apply_eq_zero_of_isAlgebraic (B := E.toSubalgebra.restrictScalars ℤ)
    h (mem_algebraicClosure_iff.mp a.property)

/-- The two flag parameters are independent, and their outputs together
generate the field of constants up to algebraic extension. -/
theorem first_mark_directions [Algebra (AmbientField (a + b) (b + c)) N]
    (x : SolutionField (a + b) (b + c) →ₐ[AmbientField (a + b) (b + c)] N)
    (π : ∀ i, Equiv.Perm (Fin ((a + b) i))) (ρ : ∀ i, Equiv.Perm (Fin ((b + c) i)))
    (p : OrderedPt a b c N) :
    let _ : Algebra ℂ N :=
      (x.toRingHom.comp (algebraMap ℂ (SolutionField (a + b) (b + c)))).toAlgebra
    let u := chartPtEquiv (x ∘ solutionPoint (a + b) (b + c))
    AlgebraicIndependent ℂ (orderedPtEquiv.symm p) →
    framedCoords p.firstMark = framedCoords (u.permute π ρ) →
    FlagDirections (relative (partnerGround x) N) (chartPtEquiv.symm p.src)
      (chartPtEquiv.symm p.tgt) := by
  intro _ u hi hf
  let z := chartPtEquiv.symm p.src
  let w := chartPtEquiv.symm p.tgt
  let v := Sum.elim (chartMap z) (chartMap w)
  have he : markPair (u.permute π ρ) = v := by
    rw [markPair_eq, ← hf, ← markPair_eq, markPair_firstMark]
  have h : AlgebraicIndependent ℂ (markPair (u.permute π ρ)) ∧
      (diagonalGround (a + b) (b + c)).map x.toRingHom =
        (adjoin ℂ (Set.range (markPair (u.permute π ρ)))).toSubfield :=
    diagonal_parameters x π ρ
  rw [he] at h
  refine ⟨ordered_flags_joint p hi, h.1, fun X ↦ ?_⟩
  unfold partnerGround
  rw [h.2, tangent_iff]
  constructor
  · intro hx
    refine ⟨(mem_relative _).mpr (fun a ↦ hx _ (IntermediateField.algebraMap_mem _ a)), ?_, ?_⟩
    · exact fun i ↦ hx _ (subset_adjoin ℂ _ (Set.mem_range_self (f := v) (.inl i)))
    · exact fun i ↦ hx _ (subset_adjoin ℂ _ (Set.mem_range_self (f := v) (.inr i)))
  · rintro ⟨hr, hz, hw⟩ d hd
    apply Derivation.apply_eq_zero_of_mem_adjoin hr _ hd
    rintro (i | i)
    · exact hz i
    · exact hw i

variable [Algebra ℂ N] {V : Submodule N (Derivation ℤ N N)}
  {z : ChartVar a b → N} {w : ChartVar b c → N}

/-- Every relative tangent direction is a sum of two, each holding one
of the ordered flags fixed. -/
theorem FlagDirections.split (h : FlagDirections V z w) (X : Derivation ℤ N N) (hx : X ∈ V) :
    ∃ P ∈ V, ∃ R ∈ V, X = P + R ∧ (∀ i, P (z i) = 0) ∧ (∀ i, R (w i) = 0) := by
  obtain ⟨hr, hz, hw⟩ := (h.tangent X).mp hx
  obtain ⟨P, hp, R, hR, he, hpz, hRw⟩ := split_directions h.joint hr
  have hp' (i) := apply_eq_zero_of_mem_adjoin hp hpz (chartMap_mem z i)
  have hR' (i) := apply_eq_zero_of_mem_adjoin hR hRw (chartMap_mem w i)
  refine ⟨P, (h.tangent P).mpr ⟨hp, hp', ?_⟩, R, (h.tangent R).mpr ⟨hR, ?_, hR'⟩,
    he, hpz, hRw⟩
  · intro i
    simpa only [he, _root_.add_apply, hR', add_zero] using hw i
  · intro i
    simpa only [he, _root_.add_apply, hp', zero_add] using hz i

open Module

/-- Codimensions of kernels of forms pulled back from the two flag charts.
The two independent outputs are fixed on the relative tangent space. -/
theorem FlagDirections.ranks (h : FlagDirections V z w) [FiniteDimensional N V]
    {A B : Submodule N (Derivation ℤ N N)} (ha : A ≤ V) (hb : B ≤ V)
    (hz : ∀ X ∈ V, (∀ i, X (z i) = 0) → X ∈ A)
    (hw : ∀ X ∈ V, (∀ i, X (w i) = 0) → X ∈ B) :
    ∃ r s, finrank N A + r = finrank N V ∧ finrank N B + s = finrank N V ∧
      finrank N (A ⊓ B : Submodule N (Derivation ℤ N N)) + r + s = finrank N V ∧
      r ≤ genericHom a b ℂ ∧ s ≤ genericHom b c ℂ := by
  obtain ⟨r, hr⟩ := Submodule.exists_finrank_complement ha
  obtain ⟨s, hs⟩ := Submodule.exists_finrank_complement hb
  have hv : V ≤ relative ℂ N := fun X hx ↦ ((h.tangent X).mp hx).1
  refine ⟨r, s, hr, hs, Submodule.finrank_pair_of_split V A B ha hb ?_ hr hs, ?_, ?_⟩
  · intro X hx
    obtain ⟨P, hp, R, hR, he, hpz, hRw⟩ := h.split X hx
    exact ⟨P, hz P hp hpz, R, hw R hR hRw, he⟩
  · have hy : AlgebraicIndependent ℂ (chartMap z) := h.output.comp Sum.inl Sum.inl_injective
    have hu := chart_bound z (chartMap z) (h.joint.comp Sum.inl Sum.inl_injective)
      hy (chartMap_mem z) V A hv ha (fun X hx ↦ ((h.tangent X).mp hx).2.1) hz hr
    rw [chart_card_of_dominant z hy] at hu
    rw [Nat.add_comm r] at hu
    exact Nat.le_of_add_le_add_left hu
  · have hy : AlgebraicIndependent ℂ (chartMap w) := h.output.comp Sum.inr Sum.inr_injective
    have hu := chart_bound w (chartMap w) (h.joint.comp Sum.inr Sum.inr_injective)
      hy (chartMap_mem w) V B hv hb (fun X hx ↦ ((h.tangent X).mp hx).2.2) hw hs
    rw [chart_card_of_dominant w hy] at hu
    rw [Nat.add_comm s] at hu
    exact Nat.le_of_add_le_add_left hu

end StretchedLRFiniteness.Skeleton
