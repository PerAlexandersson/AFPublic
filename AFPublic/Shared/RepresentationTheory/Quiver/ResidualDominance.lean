/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.TangentPencil
import AFPublic.Shared.RepresentationTheory.Quiver.QuotientVelocity
import AFPublic.Shared.RepresentationTheory.Quiver.SourceObstruction
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.ExtVanishing
import Mathlib.Tactic

/-!
# Excluding obstructed Hom lines over a general source

We use the two counts of `local-lemma-2` at a point of codimension at
most two. At a Hom line, a variation that keeps the morphism valid can
be made stationary by subtracting a scalar multiple of the morphism.
This lets us descend all source variations to the residual pair.
-/

public section

namespace Quiver.RepSpace

open Module LinearMap

variable {k Q : Type} [Field k] [Quiver.{0} Q] {V W : Q → Type}
  [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
  [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)]
  {A : RepSpace k Q V} {B : RepSpace k Q W}

local notation "P" => RepSpace k Q V × RepSpace k Q W

private theorem stationary_of_hom_line (f : homSpace A B) (hf : f ≠ 0)
    (hd : finrank k (homSpace A B) = 1) (p : markedPairs f.val)
    (hp : p.val ∈ pairVelocity A B) : (p.val, 0) ∈ markedVelocity A B f.val := by
  rw [← markedVelocity_map_fst f.val] at hp
  obtain ⟨⟨q, g⟩, h, hq⟩ := hp
  change q = p.val at hq
  subst q
  have hg := velocity_equation f h
  have hz : markedDifferential f.val p.val = 0 := p.property
  rw [hz, zero_add] at hg
  obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one hd hf ⟨g, hg⟩
  have hu : c • f.val = g := congrArg Subtype.val hc
  have hm := (markedVelocity A B f.val).sub_mem h
    ((markedVelocity A B f.val).smul_mem c (velocity_scaling _))
  change (p.val, g) - c • ((0 : P), f.val) ∈ markedVelocity A B f.val at hm
  rwa [Prod.smul_mk, smul_zero, hu, Prod.mk_sub_mk, sub_zero, sub_self] at hm

/-- At a Hom line, every variation supported on the kernel is a
source variation of the residual pair. -/
theorem source_velocity_residual (f : homSpace A B) (hf : f ≠ 0)
    (hd : finrank k (homSpace A B) = 1)
    (hs : ∀ U : RepSpace k Q V, (U, 0) ∈ pairVelocity A B)
    (R : RepSpace k Q (fun i ↦ LinearMap.ker (f.val i))) :
    (R, 0) ∈ pairVelocity (residualPair f).1 (residualPair f).2 := by
  let r (i : Q) := (f.val i).ker.subtype.leftInverse
  have hr (i : Q) (x : LinearMap.ker (f.val i)) : r i x = x :=
    LinearMap.leftInverse_apply_of_inj (f.val i).ker.ker_subtype x
  let U : RepSpace k Q V := fun i j a ↦
    (f.val j).ker.subtype.comp ((R i j a).comp (r i))
  have hm : (U, (0 : RepSpace k Q W)) ∈ markedPairs f.val := by
    rw [mem_markedPairs]
    intro i j a
    ext x
    exact (LinearMap.mem_ker.mp (R i j a (r i x)).property).symm
  have hu := stationary_of_hom_line f hf hd ⟨_, hm⟩ (hs U)
  obtain ⟨hp, ht⟩ := residual_velocity f (U, 0) hu
  suffices kerCoker f.val ⟨(U, 0), hp⟩ = (R, 0) by rwa [this] at ht
  apply Prod.ext
  · ext i j a x
    change ((R i j a (r i x) : LinearMap.ker (f.val j)) : V j) = _
    rw [hr]
  funext i j a
  refine LinearMap.ext fun x ↦ ?_
  obtain ⟨w, rfl⟩ := (f.val i).range.mkQ_surjective x
  rw [kerCoker_coker_apply]
  simp

variable [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]

private theorem quotient_nonneg (h : SubquotientNonneg A B) (f : homSpace A B) :
    SubquotientNonneg A (residualPair f).2 := by
  change SubquotientNonneg A (Subrep.range f).quotient
  intro K L
  let L' := L.comap (Subrep.range f).projection
  have hl (i : Q) : finrank k (W i ⧸ L'.carrier i) =
      finrank k ((W i ⧸ (Subrep.range f).carrier i) ⧸ L.carrier i) :=
    L.finrank_quotient_comap_of_surjective (Subrep.range f).projection
      (fun i ↦ ((Subrep.range f).carrier i).mkQ_surjective) i
  simpa only [pairEuler, hl] using h K L'

variable [∀ i, FiniteDimensional k (V i)] [∀ i, FiniteDimensional k (W i)]

private theorem stationary_of_codim_one (h : SubquotientNonneg A B)
    (he : pairEuler k V W = 0) (hc : pairCodim A B = 1)
    (hd : finrank k (homSpace A B) = 1) (f : homSpace A B) (hf : f ≠ 0)
    (p : markedPairs f.val) : (p.val, 0) ∈ markedVelocity A B f.val := by
  apply stationary_of_hom_line f hf hd
  refine markedPairs_le_velocity_of_eq f ?_ ?_ p.property
  · intro g
    obtain ⟨c, rfl⟩ := exists_smul_eq_of_finrank_eq_one hd hf g
    change vertexObstruction f.val (c • f.val) = 0
    rw [map_smul, velocity_rank f.val (velocity_scaling (A := A) (B := B) _), smul_zero]
  · have := h.residualEuler_nonneg f
    lia

variable [Infinite k]

/-- Positive residual Ext forces a marked pair outside the pair velocities at a Hom line. -/
theorem exists_stationary_nonvelocity (h : SubquotientNonneg A B)
    (hd : finrank k (homSpace A B) = 1) (f : homSpace A B) (hf : f ≠ 0)
    (ho : 0 < finrank k (extSpace (residualPair f).1 (residualPair f).2)) :
    ∃ p : markedPairs f.val, p.val ∉ pairVelocity A B := by
  by_contra! hall
  have ht : pairVelocity (residualPair f).1 (residualPair f).2 = ⊤ := by
    apply top_unique
    intro q _
    obtain ⟨p, hp⟩ := markedPairs_kerCoker_surjective f.val q
    rw [← hp]
    obtain ⟨_, hq⟩ := residual_velocity f p.val (stationary_of_hom_line f hf hd p (hall p))
    exact hq
  have hz : pairCodim (residualPair f).1 (residualPair f).2 = 0 :=
    finrank_zero_iff.mpr (Submodule.Quotient.subsingleton_iff.mpr ht)
  exact (not_lt_of_ge ((h.residual f).ext_le_codim.trans_eq hz)) ho

/-- On a balanced locus of codimension one, all source-only velocities
are incompatible with a Hom line and the subquotient inequalities. -/
theorem no_source_velocity_of_hom_line (h : SubquotientNonneg A B)
    (he : pairEuler k V W = 0) (hc : pairCodim A B = 1)
    (hd : finrank k (homSpace A B) = 1)
    (hs : ∀ U : RepSpace k Q V, (U, 0) ∈ pairVelocity A B) : False := by
  obtain ⟨f, hf, _⟩ := finrank_eq_one_iff'.mp hd
  have ht := pairVelocity_quotient_top f (stationary_of_codim_one h he hc hd f hf) hs
  have hz : pairCodim A (residualPair f).2 = 0 :=
    finrank_zero_iff.mpr (Submodule.Quotient.subsingleton_iff.mpr ht)
  have hext := ext_zero_of_source_velocity f hs
    (Nat.eq_zero_of_le_zero ((quotient_nonneg h f).ext_le_codim.trans_eq hz))
  have hr := finrank_homSpace_sub_finrank_extSpace A B
  change _ - _ = pairEuler k V W at hr
  lia

/-- In codimension at most two, a Hom line over a general source
has zero residual Ext. -/
theorem jointImage_top_of_hom_line (h : SubquotientNonneg A B)
    (hz : pairEuler k V W + pairCodim A B ≤ 2)
    (hd : finrank k (homSpace A B) = 1)
    (hs : ∀ U : RepSpace k Q V, (U, 0) ∈ pairVelocity A B)
    (f : homSpace A B) (hf : f ≠ 0) : jointImage f = ⊤ := by
  by_contra hn
  have ho : 0 < finrank k (extSpace (residualPair f).1 (residualPair f).2) := by
    exact Nat.pos_of_ne_zero fun he ↦ hn ((jointImage_eq_top_iff f).mpr (finrank_zero_iff.mp he))
  obtain ⟨he, hd', _, hc⟩ := h.obstructed_count hz f hf ho
  exact no_source_velocity_of_hom_line (h.residual f) he hc hd'
    (source_velocity_residual f hf hd hs)

/-- Over a general source the nonzero normal evaluation can be realized
by varying the target alone. -/
theorem exists_target_defect_of_hom_line (h : SubquotientNonneg A B)
    (he : pairEuler k V W = 0) (hc : pairCodim A B ≤ 2)
    (hd : finrank k (homSpace A B) = 1)
    (hs : ∀ U : RepSpace k Q V, (U, 0) ∈ pairVelocity A B) :
    ∃ (f : homSpace A B) (Y : RepSpace k Q W),
      markedDifferential f.val (0, Y) ∉ range (homDifferential A B) := by
  by_contra! hz
  obtain ⟨f, hf, _⟩ := finrank_eq_one_iff'.mp hd
  have ht := jointImage_top_of_hom_line h (by rw [he, zero_add]; exact_mod_cast hc) hd hs f hf
  have hl : range (markedDifferential f.val) ≤ range (homDifferential A B) := by
    rintro _ ⟨⟨U, Y⟩, rfl⟩
    have hu := hs U
    rw [← markedVelocity_map_fst f.val] at hu
    obtain ⟨⟨p, g⟩, hg, hp⟩ := hu
    change p = (U, 0) at hp
    subst p
    have hv : markedDifferential f.val (U, 0) ∈ range (homDifferential A B) := by
      exact ⟨-g, by rw [map_neg]; exact (eq_neg_of_add_eq_zero_left
        (velocity_equation f hg)).symm⟩
    rw [show (U, Y) = (U, 0) + (0, Y) by simp, map_add]
    exact Submodule.add_mem _ hv (hz f Y)
  rw [jointImage, sup_eq_left.mpr hl] at ht
  have hx : finrank k (extSpace A B) = 0 :=
    finrank_zero_iff.mpr (Submodule.Quotient.subsingleton_iff.mpr ht)
  have hr := finrank_homSpace_sub_finrank_extSpace A B
  change _ - _ = pairEuler k V W at hr
  lia

end Quiver.RepSpace
