/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Module.LinearMap.Defs

import Mathlib.Algebra.Module.LinearMap.Prod
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # Linear sections of relations -/

public section

namespace LinearMap

/-- A linear relation defined on every vector admits a linear choice of related values. -/
theorem exists_relation_section {k V W : Type} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (p : V → W → Prop) (hz : p 0 0)
    (ha : ∀ x y v w, p x v → p y w → p (x + y) (v + w))
    (hm : ∀ (c : k) x v, p x v → p (c • x) (c • v)) (h : ∀ x, ∃ v, p x v) :
    ∃ f : V →ₗ[k] W, ∀ x, p x (f x) := by
  let S : Submodule k (V × W) :=
    { carrier := {z | p z.1 z.2}
      zero_mem' := hz
      add_mem' := fun {x y} hx hy ↦ ha x.1 y.1 x.2 y.2 hx hy
      smul_mem' := fun c x hx ↦ hm c x.1 x.2 hx }
  let π := (fst k V W).comp S.subtype
  have hπ : Function.Surjective π := by
    intro x
    obtain ⟨v, hv⟩ := h x
    exact ⟨⟨(x, v), hv⟩, rfl⟩
  obtain ⟨g, hg⟩ := π.exists_rightInverse_of_surjective (range_eq_top.mpr hπ)
  refine ⟨(snd k V W).comp (S.subtype.comp g), ?_⟩
  intro x
  have hx : (g x).val.1 = x := LinearMap.congr_fun hg x
  have hp : p (g x).val.1 (g x).val.2 := (g x).property
  rw [hx] at hp
  exact hp

end LinearMap
