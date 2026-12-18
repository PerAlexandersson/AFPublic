/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.RingTheory.Finiteness.Basic

import Mathlib.LinearAlgebra.Prod
import Mathlib.RingTheory.Finiteness.Prod

/-! # Finite projective intersections of submodules -/

public section

namespace Submodule

variable {B E : Type} [CommRing B] [AddCommGroup E] [Module B E]
  (I J W : Submodule B E) [Module.Projective B W]

/-- Split the identity on the sum. The component in the second summand sends
the first into the intersection, and conversely. -/
theorem split_sum (hs : I ⊔ J = W) :
    ∃ p q : W →ₗ[B] E, (∀ x, p x + q x = (x : E)) ∧
      (∀ x : W, (x : E) ∈ I → p x ∈ I ⊓ J) ∧ (∀ x : W, (x : E) ∈ J → q x ∈ I ⊓ J) := by
  have hIW : I ≤ W := by rw [← hs]; exact le_sup_left
  have hJW : J ≤ W := by rw [← hs]; exact le_sup_right
  let S : I × J →ₗ[B] W := (inclusion hIW).coprod (inclusion hJW)
  have hsurj : Function.Surjective S := by
    intro z
    have hz : (z : E) ∈ I ⊔ J := by rw [hs]; exact z.property
    obtain ⟨x, y, hxy⟩ := mem_sup'.mp hz
    exact ⟨(x, y), Subtype.ext hxy⟩
  obtain ⟨s, hS⟩ := S.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hsurj)
  let p := J.subtype.comp ((LinearMap.snd B I J).comp s)
  let q := I.subtype.comp ((LinearMap.fst B I J).comp s)
  have he (x : W) : p x + q x = (x : E) :=
    (add_comm _ _).trans (congrArg Subtype.val (LinearMap.congr_fun hS x))
  refine ⟨p, q, he, fun x hx ↦ ⟨?_, (s x).2.property⟩, fun x hx ↦ ⟨(s x).1.property, ?_⟩⟩
  · rw [eq_sub_of_add_eq (he x)]
    exact I.sub_mem hx (s x).1.property
  · rw [eq_sub_of_add_eq ((add_comm _ _).trans (he x))]
    exact J.sub_mem hx (s x).2.property

/-- The diagonal inclusion of the intersection splits. -/
theorem split_intersection (hs : I ⊔ J = W) :
    ∃ (a : I →ₗ[B] ↥(I ⊓ J)) (b : J →ₗ[B] ↥(I ⊓ J)),
      ∀ x : ↥(I ⊓ J), a (inclusion inf_le_left x) + b (inclusion inf_le_right x) = x := by
  obtain ⟨p, q, he, hp, hq⟩ := split_sum I J W hs
  have hi : I ≤ W := hs ▸ le_sup_left
  have hj : J ≤ W := hs ▸ le_sup_right
  exact ⟨(p.comp (inclusion hi)).codRestrict _ (fun x ↦ hp _ x.property),
    (q.comp (inclusion hj)).codRestrict _ (fun x ↦ hq _ x.property),
    fun x ↦ Subtype.ext (he (inclusion (inf_le_left.trans hi) x))⟩

/-- The intersection of two projective submodules with projective sum is projective.
It is finite when each submodule contains the intersection in a finite submodule. -/
theorem projective_intersection [Module.Projective B I] [Module.Projective B J]
    (hs : I ⊔ J = W)
    (hi : ∃ L : Submodule B E, Module.Finite B L ∧ L ≤ I ∧ I ⊓ J ≤ L)
    (hj : ∃ L : Submodule B E, Module.Finite B L ∧ L ≤ J ∧ I ⊓ J ≤ L) :
    Module.Projective B ↥(I ⊓ J) ∧ Module.Finite B ↥(I ⊓ J) := by
  obtain ⟨a, b, he⟩ := split_intersection I J W hs
  let M := I ⊓ J
  let j : M →ₗ[B] I × J := (inclusion inf_le_left).prod (inclusion inf_le_right)
  let r := a.coprod b
  refine ⟨Module.Projective.of_split j r (LinearMap.ext he), ?_⟩
  obtain ⟨L, hL, hLI, hML⟩ := hi
  obtain ⟨N, hN, hNJ, hMN⟩ := hj
  let Q : L × N →ₗ[B] I × J := (inclusion hLI).prodMap (inclusion hNJ)
  exact Module.Finite.of_surjective (r.comp Q) fun x ↦
    ⟨(inclusion hML x, inclusion hMN x), he x⟩

end Submodule
