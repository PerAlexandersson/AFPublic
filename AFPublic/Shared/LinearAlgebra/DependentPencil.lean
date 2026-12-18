/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Rank loss in a two-parameter family of linear maps

If an evaluation is invertible, comparing an independent evaluation with its inverse produces
an eigenvalue. Subtracting the corresponding multiple makes the evaluation singular.
-/

public section

namespace LinearMap

open Module

/-- A family with at least two parameters contains a nonzero parameter whose evaluation
fails surjectivity onto a two-dimensional space from a space of dimension at most two. -/
theorem exists_nonzero_not_surjective_of_two {k U V W : Type} [Field k] [IsAlgClosed k]
    [AddCommGroup U] [Module k U] [FiniteDimensional k U]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (L : U →ₗ[k] V →ₗ[k] W) (hu : 2 ≤ finrank k U) (hv : finrank k V ≤ 2)
    (hw : finrank k W = 2) : ∃ u : U, u ≠ 0 ∧ ¬ Function.Surjective (L u) := by
  by_contra hn
  have hs (u : U) (hu0 : u ≠ 0) : Function.Surjective (L u) := by
    by_contra h
    exact hn ⟨u, hu0, h⟩
  let : Nontrivial U := nontrivial_of_finrank_pos (show 0 < finrank k U by lia)
  obtain ⟨u, hu0⟩ := exists_ne (0 : U)
  obtain ⟨u', huu'⟩ := exists_linearIndependent_pair_of_one_lt_finrank
    (show 1 < finrank k U by lia) hu0
  have hdim : finrank k V = finrank k W := by
    have hle := finrank_le_finrank_of_surjective (hs u hu0)
    lia
  let e := LinearEquiv.ofBijective (L u)
    ⟨(injective_iff_surjective_of_finrank_eq_finrank hdim).mpr (hs u hu0), hs u hu0⟩
  let P : Module.End k V := e.symm.toLinearMap.comp (L u')
  let : Nontrivial V := nontrivial_of_finrank_pos (show 0 < finrank k V by lia)
  obtain ⟨μ, hμ⟩ := P.exists_eigenvalue
  obtain ⟨x, hx⟩ := hμ.exists_hasEigenvector
  have hxe : L u' x = μ • L u x := by
    have he := congrArg e hx.apply_eq_smul
    change e (e.symm (L u' x)) = e (μ • x) at he
    rw [e.apply_symm_apply, map_smul] at he
    exact he
  have hu' : u' - μ • u ≠ 0 := by
    intro he
    exact (LinearIndependent.pair_iff' hu0).mp huu' μ (sub_eq_zero.mp he).symm
  have hxzero : L (u' - μ • u) x = 0 := by
    rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, hxe, sub_self]
  apply hx.2
  apply (injective_iff_surjective_of_finrank_eq_finrank hdim).mpr (hs _ hu')
  simpa only [map_zero] using hxzero

end LinearMap
