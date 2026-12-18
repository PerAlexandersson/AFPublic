/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic

/-!
# Dimensions of a linear relation and its coordinate kernels

A subspace of a product can be counted using either coordinate projection.
We identify its vertical and horizontal fibres with subspaces of the two factors.
-/

public section

namespace Submodule

open Module LinearMap

variable {k X Y : Type} [Field k]
  [AddCommGroup X] [Module k X] [FiniteDimensional k X]
  [AddCommGroup Y] [Module k Y] [FiniteDimensional k Y]

omit [FiniteDimensional k Y] in
theorem finrank_map_add_finrank_comap_ker (S : Submodule k X) (p : X →ₗ[k] Y) :
    finrank k (S.map p) + finrank k ((LinearMap.ker p).comap S.subtype) = finrank k S := by
  have h := (p.comp S.subtype).finrank_range_add_finrank_ker
  rwa [LinearMap.range_comp, range_subtype, LinearMap.ker_comp] at h

theorem finrank_proj_add_finrank_vertical (S : Submodule k (X × Y)) :
    finrank k (S.map (LinearMap.fst k X Y)) +
      finrank k (S.comap (LinearMap.inr k X Y)) = finrank k S := by
  let L := LinearMap.fst k X Y
  let R := LinearMap.inr k X Y
  have he : ((ker L).comap S.subtype).map S.subtype = (S.comap R).map R := by
    rw [Submodule.map_comap_eq, Submodule.map_comap_eq, range_subtype,
      LinearMap.range_inr, inf_comm]
  have h := congrArg (fun U : Submodule k (X × Y) ↦ finrank k U) he
  have hr : Function.Injective R := LinearMap.inr_injective
  change finrank k ↥(((ker L).comap S.subtype).map S.subtype) =
    finrank k ↥((S.comap R).map R) at h
  rw [finrank_map_subtype_eq, ← (equivMapOfInjective R hr _).finrank_eq] at h
  rw [← h]
  exact finrank_map_add_finrank_comap_ker S L

theorem finrank_proj_add_finrank_horizontal (S : Submodule k (X × Y)) :
    finrank k (S.map (LinearMap.snd k X Y)) +
      finrank k (S.comap (LinearMap.inl k X Y)) = finrank k S := by
  let L := LinearMap.snd k X Y
  let R := LinearMap.inl k X Y
  have he : ((ker L).comap S.subtype).map S.subtype = (S.comap R).map R := by
    rw [Submodule.map_comap_eq, Submodule.map_comap_eq, range_subtype,
      LinearMap.range_inl, inf_comm]
  have h := congrArg (fun U : Submodule k (X × Y) ↦ finrank k U) he
  have hr : Function.Injective R := LinearMap.inl_injective
  change finrank k ↥(((ker L).comap S.subtype).map S.subtype) =
    finrank k ↥((S.comap R).map R) at h
  rw [finrank_map_subtype_eq, ← (equivMapOfInjective R hr _).finrank_eq] at h
  rw [← h]
  exact finrank_map_add_finrank_comap_ker S L

omit [FiniteDimensional k Y] in
theorem finrank_comap_add_of_surjective (p : X →ₗ[k] Y) (hp : Function.Surjective p)
    (S : Submodule k Y) :
    finrank k (S.comap p) + finrank k Y = finrank k S + finrank k X := by
  have h := finrank_map_add_finrank_comap_ker (S.comap p) p
  have he : ((ker p).comap (S.comap p).subtype).map (S.comap p).subtype = ker p := by
    rw [Submodule.map_comap_eq, range_subtype, inf_eq_right]
    intro x hx
    rw [Submodule.mem_comap, mem_ker.mp hx]
    exact S.zero_mem
  have hk := congrArg (fun U : Submodule k X ↦ finrank k U) he
  change finrank k ↥(((ker p).comap (S.comap p).subtype).map (S.comap p).subtype) =
    finrank k (ker p) at hk
  rw [finrank_map_subtype_eq] at hk
  have hd := p.finrank_range_add_finrank_ker
  rw [range_eq_top.mpr hp, finrank_top] at hd
  rw [hk, Submodule.map_comap_eq, range_eq_top.mpr hp, top_inf_eq] at h
  lia

end Submodule
