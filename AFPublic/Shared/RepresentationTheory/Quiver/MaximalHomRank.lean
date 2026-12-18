/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.RepSpace
import Mathlib.Data.Set.Finite.Lattice
import TauCeti.LinearAlgebra.Matrix.Rank.Pencil

/-!
# Kernels of morphisms with maximal vertex ranks

Over an infinite field, the vertex ranks of a morphism can be maximized simultaneously.
Any other morphism sends each kernel of such a morphism into the corresponding image.
-/

namespace Quiver.RepSpace

open LinearMap Module

section Pencil

variable {k M N : Type} [Field k] [Infinite k] [AddCommGroup M] [Module k M]
  [AddCommGroup N] [Module k N] [FiniteDimensional k N]

omit [Infinite k] in
private theorem finite_pencil_rank_drop (f g : M →ₗ[k] N) :
    {t : k | finrank k (range (f + t • g)) < finrank k (range f)}.Finite := by
  by_contra hn
  have hinf : {t : k | finrank k (range (f + t • g)) < finrank k (range f)}.Infinite := hn
  obtain ⟨t, ht⟩ := hinf.nonempty
  have hpos : 0 < finrank k (range f) := (Nat.zero_le _).trans_lt ht
  have hb : {t : k | finrank k (range (f + t • g)) ≤ finrank k (range f) - 1}.Infinite :=
    hinf.mono fun _ ht => Nat.le_sub_one_of_lt ht
  have hr := finrank_range_add_smul_le_of_infinite hb 0
  rw [zero_smul, add_zero] at hr
  lia

private theorem mem_range_of_pencil_rank_le (f g : M →ₗ[k] N)
    (hmax : ∀ t : k, finrank k (range (f + t • g)) ≤ finrank k (range f))
    (x : M) (hx : f x = 0) : g x ∈ range f := by
  let U := Submodule.span k {g x}
  let F := f.coprod U.subtype
  let G : M × U →ₗ[k] N := g.coprod 0
  have hR (t : k) : range (F + t • G) = range (f + t • g) ⊔ U := by
    have he : F + t • G = (f + t • g).coprod U.subtype := by
      ext <;> simp [F, G]
    rw [he, range_coprod, Submodule.range_subtype]
  have hinf : {t : k | finrank k (range (F + t • G)) ≤ finrank k (range f)}.Infinite := by
    apply (Set.infinite_univ.sdiff (Set.finite_singleton (0 : k))).mono
    intro t ht
    have ht0 : t ≠ 0 := ht.2
    have hmem : g x ∈ range (f + t • g) := by
      refine ⟨t⁻¹ • x, ?_⟩
      rw [map_smul, LinearMap.add_apply, LinearMap.smul_apply, hx, zero_add, smul_smul,
        inv_mul_cancel₀ ht0, one_smul]
    have hU : U ≤ range (f + t • g) := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hmem)
    rw [Set.mem_ofPred_eq, hR, sup_eq_left.mpr hU]
    exact hmax t
  have hzero := finrank_range_add_smul_le_of_infinite hinf 0
  rw [hR, zero_smul, add_zero] at hzero
  have he : range f = range f ⊔ U := Submodule.eq_of_le_of_finrank_le le_sup_left hzero
  rw [he]
  exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)

end Pencil

/-- A morphism of maximal vertex ranks has the property that every other morphism sends its
kernel at each vertex into its image at that vertex. -/
public theorem exists_hom_ker_le_range {k Q : Type} [Field k] [Infinite k] [Quiver.{0} Q]
    [Finite Q] {V W : Q → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)] [∀ i, FiniteDimensional k (W i)]
    (A : RepSpace k Q V) (B : RepSpace k Q W) :
    ∃ f : homSpace A B, ∀ g : homSpace A B, ∀ i, ∀ x ∈ ker (f.val i),
      g.val i x ∈ range (f.val i) := by
  classical
  let : Fintype Q := Fintype.ofFinite Q
  let rankAt (f : homSpace A B) (i : Q) := finrank k (range (f.val i))
  let total (f : homSpace A B) := ∑ i, rankAt f i
  have hfinite : (Set.range total).Finite := by
    apply (Set.finite_le_nat (∑ i, finrank k (W i))).subset
    rintro _ ⟨f, rfl⟩
    exact Finset.sum_le_sum fun i _ => Submodule.finrank_le (range (f.val i))
  obtain ⟨_, ⟨f, rfl⟩, hmax⟩ := (Set.range total).exists_max_image _root_.id hfinite
    (Set.range_nonempty total)
  have hmaxAt (g : homSpace A B) (i : Q) : rankAt g i ≤ rankAt f i := by
    let bad (j : Q) : Set k := {t | rankAt (f + t • g) j < rankAt f j}
    have hbad : (⋃ j, bad j).Finite :=
      Set.finite_iUnion fun j => finite_pencil_rank_drop (f.val j) (g.val j)
    have hgood : {t : k | ∀ j, rankAt f j ≤ rankAt (f + t • g) j}.Infinite := by
      apply (Set.infinite_univ.sdiff hbad).mono
      intro t ht j
      exact le_of_not_gt fun h => ht.2 (Set.mem_iUnion.mpr ⟨j, h⟩)
    have hinf :
        {t : k | finrank k ↥(range (f.val i + t • g.val i) ⊔ ⊥) ≤ rankAt f i}.Infinite := by
      apply hgood.mono
      intro t ht
      have hsum : total f = total (f + t • g) :=
        (Finset.sum_le_sum fun j _ => ht j).antisymm (hmax _ (Set.mem_range_self _))
      have he := (Finset.sum_eq_sum_iff_of_le (fun j _ => ht j)).mp hsum i (Finset.mem_univ i)
      rw [Set.mem_ofPred_eq, sup_bot_eq]
      exact he.ge
    have h := finrank_range_sup_le_of_infinite hinf
    rwa [sup_bot_eq] at h
  refine ⟨f, fun g i x hx => ?_⟩
  exact mem_range_of_pencil_rank_le (f.val i) (g.val i)
    (fun t => hmaxAt (f + t • g) i) x (mem_ker.mp hx)

end Quiver.RepSpace
