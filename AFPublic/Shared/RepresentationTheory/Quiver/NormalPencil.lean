/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.TangentPencil
import AFPublic.Shared.LinearAlgebra.DependentPencil
import AFPublic.Shared.LinearAlgebra.TransversePencil
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Tactic

/-!
# The normal pencil of the Hom differential in corank two

For a pair of representations we vary their arrows, apply the resulting
Hom differential to a morphism and pass to Ext. This bilinear map factors
through the quotient by the infinitesimal variations of the pair.
-/

public section

noncomputable section

namespace Quiver.RepSpace

open Module LinearMap

variable {k Q : Type} [Field k] [Quiver.{0} Q] {V W : Q → Type}
  [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
  [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)]
  {A : RepSpace k Q V} {B : RepSpace k Q W}

local notation "P" => RepSpace k Q V × RepSpace k Q W
local notation "H" => VertexMaps k Q V W

/-- The class of the first-order variation of the Hom differential. -/
def normalEvaluation (A : RepSpace k Q V) (B : RepSpace k Q W) :
    homSpace A B →ₗ[k] (P ⧸ pairVelocity A B) →ₗ[k] extSpace A B where
  toFun f := (pairVelocity A B).liftQ
    ((range (homDifferential A B)).mkQ.comp (markedDifferential f.val)) (by
      intro p hp
      rw [← markedVelocity_map_fst f.val] at hp
      obtain ⟨⟨q, g⟩, hg, rfl⟩ := hp
      apply LinearMap.mem_ker.mpr
      apply (Submodule.Quotient.mk_eq_zero _).mpr
      exact ⟨-g, by rw [map_neg]; exact (eq_neg_of_add_eq_zero_left
        (velocity_equation f hg)).symm⟩)
  map_add' f g := by
    refine LinearMap.ext fun x ↦ ?_
    obtain ⟨p, rfl⟩ := (pairVelocity A B).mkQ_surjective x
    change (range (homDifferential A B)).mkQ (homDifferential p.1 p.2 (f.val + g.val)) =
      (range (homDifferential A B)).mkQ (homDifferential p.1 p.2 f.val) +
      (range (homDifferential A B)).mkQ (homDifferential p.1 p.2 g.val)
    rw [map_add, map_add]
  map_smul' t f := by
    refine LinearMap.ext fun x ↦ ?_
    obtain ⟨p, rfl⟩ := (pairVelocity A B).mkQ_surjective x
    change (range (homDifferential A B)).mkQ (homDifferential p.1 p.2 (t • f.val)) =
      t • (range (homDifferential A B)).mkQ (homDifferential p.1 p.2 f.val)
    rw [map_smul, map_smul]

theorem normalEvaluation_mkQ (f : homSpace A B) (p : P) :
    normalEvaluation A B f ((pairVelocity A B).mkQ p) =
      (range (homDifferential A B)).mkQ (markedDifferential f.val p) := by rfl

theorem mem_normalEvaluation_range (f : homSpace A B) (u : ArrowMaps k Q V W) :
    (range (homDifferential A B)).mkQ u ∈ range (normalEvaluation A B f) ↔
      u ∈ jointImage f := by
  let π := (range (homDifferential A B)).mkQ
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨p, rfl⟩ := (pairVelocity A B).mkQ_surjective x
    rw [normalEvaluation_mkQ] at hx
    have hu : u - markedDifferential f.val p ∈ range (homDifferential A B) := by
      apply (Submodule.Quotient.mk_eq_zero _).mp
      change π (u - _) = 0
      rw [map_sub]
      exact sub_eq_zero.mpr hx.symm
    exact Submodule.mem_sup.mpr ⟨_, hu, _, mem_range_self _ p, sub_add_cancel _ _⟩
  intro hu
  obtain ⟨v, hv, _, ⟨p, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hu
  refine ⟨(pairVelocity A B).mkQ p, ?_⟩
  rw [normalEvaluation_mkQ, map_add]
  have hz : π v = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hv
  change _ = π v + _
  rw [hz, zero_add]

theorem normalEvaluation_not_surjective (f : homSpace A B)
    (hn : ¬ Function.Surjective (normalEvaluation A B f)) : jointImage f ≠ ⊤ := by
  intro h
  apply hn
  intro x
  obtain ⟨u, rfl⟩ := (range (homDifferential A B)).mkQ_surjective x
  exact (mem_normalEvaluation_range f u).mpr (by rw [h]; exact Submodule.mem_top)

/-- Cokernel of the joint differential, measured on the residual pair. -/
theorem finrank_quotient_jointImage (f : homSpace A B) :
    finrank k (ArrowMaps k Q V W ⧸ jointImage f) =
      finrank k (extSpace (residualPair f).1 (residualPair f).2) := by
  let π := (range (homDifferential (residualPair f).1 (residualPair f).2)).mkQ
  let R := π.comp (markedObstruction f.val)
  have he : jointImage f = ker R := by
    ext x
    rw [mem_jointImage_iff, mem_ker]
    exact (Submodule.Quotient.mk_eq_zero _).symm
  have hs : Function.Surjective R := by
    intro x
    obtain ⟨y, rfl⟩ := (range (homDifferential (residualPair f).1
      (residualPair f).2)).mkQ_surjective x
    obtain ⟨u, rfl⟩ := markedObstruction_surjective f.val y
    exact ⟨u, rfl⟩
  rw [he]
  exact (R.quotKerEquivOfSurjective hs).finrank_eq

variable [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]
  [∀ i, FiniteDimensional k (V i)] [∀ i, FiniteDimensional k (W i)] [Infinite k]

theorem normalEvaluation_ne_zero (h : SubquotientNonneg A B)
    (hz : pairEuler k V W + pairCodim A B ≤ 2)
    (hd : finrank k (extSpace A B) = 2)
    (f : homSpace A B) (hf : f ≠ 0) : normalEvaluation A B f ≠ 0 := by
  intro hn
  have he : jointImage f = range (homDifferential A B) := by
    apply sup_eq_left.mpr
    rintro _ ⟨p, rfl⟩
    have hu := normalEvaluation_mkQ f p
    rw [hn, LinearMap.zero_apply] at hu
    exact (Submodule.Quotient.mk_eq_zero _).mp hu.symm
  have hc := finrank_quotient_jointImage f
  rw [he] at hc
  change finrank k (extSpace A B) = _ at hc
  rw [hd] at hc
  have hpos : 0 < finrank k (extSpace (residualPair f).1 (residualPair f).2) := by lia
  have hu := (h.obstructed_count hz f hf hpos).2.2.1
  lia

/-- In corank two the normal pencil is diagonal in suitable bases of Hom
and Ext. The two pair variations act on different diagonal entries. -/
theorem normalEvaluation_diagonal [IsAlgClosed k]
    (h : SubquotientNonneg A B) (he : pairEuler k V W = 0)
    (hc : pairCodim A B ≤ 2) (hd : finrank k (homSpace A B) = 2) :
    ∃ (F : Basis (Fin 2) k (homSpace A B)) (G : Basis (Fin 2) k (extSpace A B))
      (u v : P ⧸ pairVelocity A B),
      normalEvaluation A B (F 0) u = G 0 ∧ normalEvaluation A B (F 1) u = 0 ∧
      normalEvaluation A B (F 0) v = 0 ∧ normalEvaluation A B (F 1) v = G 1 := by
  have hh := finrank_homSpace_sub_finrank_extSpace A B
  change _ - _ = pairEuler k V W at hh
  have hw : finrank k (extSpace A B) = 2 := by lia
  have hz : pairEuler k V W + pairCodim A B ≤ 2 := by lia
  obtain ⟨f, hf, hn⟩ :=
    exists_nonzero_not_surjective_of_two (normalEvaluation A B) hd.ge hc hw
  obtain ⟨g, r, hr, hg⟩ := exists_transverse_evaluation h hz hd.ge f hf
    (normalEvaluation_not_surjective f hn)
  apply diagonalize_transverse (normalEvaluation A B) hd hw f g ((pairVelocity A B).mkQ r)
  · rw [normalEvaluation_mkQ]
    exact (Submodule.Quotient.mk_eq_zero _).mpr hr
  · exact normalEvaluation_ne_zero h hz hw f hf
  rwa [normalEvaluation_mkQ, mem_normalEvaluation_range]

end Quiver.RepSpace
