/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.TangentCount
import AFPublic.Shared.RepresentationTheory.Quiver.ExtPushforward

/-!
# Source variations and extension obstructions

If the source can vary arbitrarily with stationary target, the marked morphism sends
every source extension class to zero. Exactness then forces the original Ext space to
vanish whenever it vanishes after passing to the cokernel of the morphism.
-/

public section

namespace Quiver.RepSpace

open Module LinearMap

variable {k Q : Type} [Field k] [Quiver.{0} Q] [Finite Q]
  [∀ i j : Q, Finite (i ⟶ j)] {V W : Q → Type}
  [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
  [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)]
  [∀ i, FiniteDimensional k (V i)] [∀ i, FiniteDimensional k (W i)]
  {A : RepSpace k Q V} {B : RepSpace k Q W}

/-- Free source variations and Ext vanishing to the cokernel imply Ext vanishing
to the original target. -/
theorem ext_zero_of_source_velocity (f : homSpace A B)
    (hs : ∀ U : RepSpace k Q V, (U, 0) ∈ pairVelocity A B)
    (he : finrank k (extSpace A (residualPair f).2) = 0) :
    finrank k (extSpace A B) = 0 := by
  have hquot := Module.finrank_zero_iff.mp he
  suffices h : ∀ x : extSpace A B, x = 0 by
    exact Module.finrank_zero_iff.mpr ⟨fun x y ↦ (h x).trans (h y).symm⟩
  intro x
  have hx : extQuotient A (Subrep.range f) x = 0 := hquot.elim _ _
  obtain ⟨y, rfl⟩ := (exact_extPushforward_extQuotient A f x).mp hx
  obtain ⟨U, rfl⟩ := (range (homDifferential A A)).mkQ_surjective y
  have hp := hs U
  rw [← markedVelocity_map_fst f.val] at hp
  obtain ⟨⟨p, g⟩, hg, hp⟩ := hp
  change p = (U, 0) at hp
  subst p
  have hmark : markedDifferential f.val (U, 0) = -arrowPostcomp f U := by
    funext i j e
    refine LinearMap.ext fun x ↦ ?_
    change 0 - f.val j (U i j e x) = -f.val j (U i j e x)
    exact zero_sub _
  have hd : -arrowPostcomp f U + homDifferential A B g = 0 := by
    calc
      _ = markedDifferential f.val (U, 0) + homDifferential A B g :=
        congrArg (fun z : ArrowMaps k Q V W ↦ z + homDifferential A B g) hmark.symm
      _ = 0 := velocity_equation f hg
  have hD : homDifferential A B g = arrowPostcomp f U :=
    (eq_neg_of_add_eq_zero_right hd).trans (neg_neg _)
  rw [extPushforward_mk, ← hD]
  exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨g, rfl⟩

end Quiver.RepSpace
