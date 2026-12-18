/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import Mathlib.Tactic
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.UniversalProjectiveEvaluation
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularHomFunctor

/-! # Exactness of the actual generator Hom functor -/

public section

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

namespace Quiver.RepSpace.Reduction

variable {k Q : Type} [Field k] [Quiver.{0} Q]
variable [Finite Q] [∀ i j : Q, Finite (i ⟶ j)] [DecidableEq Q]
variable {e : Q → ℕ} (E : CoordRep k Q e) (T : ∀ v, UniversalProjectiveExtension E v)

theorem generatorComponents_homModuleMap {a b : Q → ℕ}
    (A : CoordRep k Q a) (B : CoordRep k Q b)
    (hAH : Subsingleton (homSpace E A)) (hAE : Subsingleton (extSpace E A))
    (hBH : Subsingleton (homSpace E B)) (hBE : Subsingleton (extSpace E B))
    (f : homSpace A B) (g : homSpace (fixedPerpendicularGenerator E T) A) (v : Q) :
    generatorComponents E T B hBH hBE (homModuleMap (fixedPerpendicularGenerator E T) f g) v =
      f.val v (generatorComponents E T A hAH hAE g v) := rfl

omit [DecidableEq Q] in
/-- A vertexwise epimorphism between perpendicular objects induces a surjective module map. -/
theorem homModuleMap_surjective_of_vertex_surjective {a b : Q → ℕ}
    (A : CoordRep k Q a) (B : CoordRep k Q b)
    (hAH : Subsingleton (homSpace E A)) (hAE : Subsingleton (extSpace E A))
    (hBH : Subsingleton (homSpace E B)) (hBE : Subsingleton (extSpace E B))
    (f : homSpace A B) (hf : ∀ v, Function.Surjective (f.val v)) :
    Function.Surjective (homModuleMap (fixedPerpendicularGenerator E T) f) := by
  classical
  intro h
  let HA := generatorComponents E T A hAH hAE
  let HB := generatorComponents E T B hBH hBE
  choose x hx using fun v ↦ hf v (HB h v)
  refine ⟨HA.symm x, ?_⟩
  apply HB.injective
  funext v
  rw [generatorComponents_homModuleMap E T A B hAH hAE hBH hBE f]
  change f.val v (HA (HA.symm x) v) = HB h v
  rw [LinearEquiv.apply_symm_apply]
  exact hx v

omit [DecidableEq Q] in
/-- The actual Hom functor preserves a vertexwise exact sequence of perpendicular objects. -/
theorem homModuleMap_exact_of_vertex_exact {a b c : Q → ℕ}
    (A : CoordRep k Q a) (B : CoordRep k Q b) (C : CoordRep k Q c)
    (hAH : Subsingleton (homSpace E A)) (hAE : Subsingleton (extSpace E A))
    (hBH : Subsingleton (homSpace E B)) (hBE : Subsingleton (extSpace E B))
    (hCH : Subsingleton (homSpace E C)) (hCE : Subsingleton (extSpace E C))
    (f : homSpace A B) (g : homSpace B C)
    (hex : ∀ v, Function.Exact (f.val v) (g.val v)) :
    Function.Exact (homModuleMap (fixedPerpendicularGenerator E T) f)
      (homModuleMap (fixedPerpendicularGenerator E T) g) := by
  classical
  let HA := generatorComponents E T A hAH hAE
  let HB := generatorComponents E T B hBH hBE
  let HC := generatorComponents E T C hCH hCE
  intro h
  constructor
  · intro hh
    have hzero (v : Q) : g.val v (HB h v) = 0 := by
      have he := congrArg (fun t ↦ HC t v) hh
      change generatorComponents E T C hCH hCE
        (homModuleMap (fixedPerpendicularGenerator E T) g h) v = HC 0 v at he
      rw [generatorComponents_homModuleMap E T B C hBH hBE hCH hCE g] at he
      simpa only [HC.map_zero, Pi.zero_apply] using he
    choose x hx using fun v ↦ (hex v (HB h v)).mp (hzero v)
    refine ⟨HA.symm x, ?_⟩
    apply HB.injective
    funext v
    rw [generatorComponents_homModuleMap E T A B hAH hAE hBH hBE f]
    change f.val v (HA (HA.symm x) v) = HB h v
    rw [LinearEquiv.apply_symm_apply]
    exact hx v
  · rintro ⟨z, rfl⟩
    apply Subtype.ext
    funext v
    refine LinearMap.ext fun x ↦ ?_
    exact (hex v).apply_apply_eq_zero (z.val v x)

end Quiver.RepSpace.Reduction
