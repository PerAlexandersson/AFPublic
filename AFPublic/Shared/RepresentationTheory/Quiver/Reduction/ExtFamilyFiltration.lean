/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/

module

public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.ExtFamilyComplexMaps
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.HomBlockComposition
import Mathlib.Tactic
public import AFPublic.Shared.RepresentationTheory.Quiver.SemiInvariant.WeightSpaces

/-! # The varying Ext-family differential strictly increases block weight -/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

namespace Quiver.RepSpace.Reduction.FiniteExtFamily

variable {k Q R : Type} [Field k] [Quiver.{0} Q] [Fintype R] [Quiver.{0} R]
variable (d : R → Q → ℕ)
variable (ξ : ∀ i j : R, ((i ⟶ j) → k) →ₗ[k]
  ArrowMaps k Q (fun v ↦ Fin (d i v) → k) (fun v ↦ Fin (d j v) → k))
variable {height : R → ℕ} (hR : IsAcyclicBy height)

include hR

open scoped Classical in
/-- A block of the Ext lift vanishes unless its new-vertex height increases. -/
theorem cochainLift_block_eq_zero_of_height (x y : R → ℕ)
    (η : ArrowMaps k R (fun i ↦ Fin (x i) → k) (fun i ↦ Fin (y i) → k))
    (p : Copy x) (q : Copy y) (hpq : height q.1 ≤ height p.1) :
    arrowBlockEquiv (cochainLift d ξ x y η) p q = 0 := by
  rw [cochainLift_block]
  have hz : (fun a ↦ η p.1 q.1 a (Pi.single p.2 1) q.2) = 0 := by
    funext a
    have h := hR p.1 q.1 ⟨a⟩
    lia
  rw [hz, map_zero]

open scoped Classical in
/-- If the vertex cochain has no block below n, the variable part of the old differential
has no block at or below n. Both varying arguments are allowed independently. -/
theorem perturbation_strictly_increasing (x y : R → ℕ) (n : ℤ)
    (X : ArrowMaps k R (fun i ↦ Fin (x i) → k) (fun i ↦ Fin (x i) → k))
    (Y : ArrowMaps k R (fun i ↦ Fin (y i) → k) (fun i ↦ Fin (y i) → k))
    (f : VertexMaps k Q (Space (k := k) d x) (Space (k := k) d y))
    (hf : ∀ (p : Copy x) (q : Copy y),
      (height q.1 : ℤ) - height p.1 < n → ∀ v, vertexBlockEquiv f p q v = 0)
    (p : Copy x) (q : Copy y) (hpq : (height q.1 : ℤ) - height p.1 ≤ n)
    (v w : Q) (b : v ⟶ w) :
    arrowBlockEquiv
      (arrowAfterVertex (cochainLift d ξ y y Y) f -
        vertexAfterArrow f (cochainLift d ξ x x X)) p q v w b = 0 := by
  change arrowBlockEquiv (arrowAfterVertex (cochainLift d ξ y y Y) f) p q v w b -
    arrowBlockEquiv (vertexAfterArrow f (cochainLift d ξ x x X)) p q v w b = 0
  have ht : arrowBlockEquiv (arrowAfterVertex (cochainLift d ξ y y Y) f) p q v w b = 0 := by
    rw [arrowAfterVertex_block]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    by_cases hr : height q.1 ≤ height r.1
    · rw [cochainLift_block_eq_zero_of_height d ξ hR y y Y r q hr]
      exact LinearMap.zero_comp _
    · have hlt : (height r.1 : ℤ) - height p.1 < n := by
        have hNat : height r.1 < height q.1 := by lia
        lia
      rw [hf p r hlt v]
      exact LinearMap.comp_zero _
  have hs : arrowBlockEquiv (vertexAfterArrow f (cochainLift d ξ x x X)) p q v w b = 0 := by
    rw [vertexAfterArrow_block]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    by_cases hr : height r.1 ≤ height p.1
    · rw [cochainLift_block_eq_zero_of_height d ξ hR x x X p r hr]
      exact LinearMap.comp_zero _
    · have hlt : (height q.1 : ℤ) - height r.1 < n := by
        have hNat : height p.1 < height r.1 := by lia
        lia
      rw [hf r q hlt w]
      exact LinearMap.zero_comp _
  rw [ht, hs, sub_self]

end Quiver.RepSpace.Reduction.FiniteExtFamily
