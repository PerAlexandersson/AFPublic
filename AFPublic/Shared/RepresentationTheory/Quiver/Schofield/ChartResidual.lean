/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.Chart
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.GenericSmoothness
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Morphisms and residual Hom vanishing for pairs of graph charts

The shared quotient and subrepresentation block induces a morphism between the two chart
representations. In the perpendicular case, passage to the residual subrepresentation and
quotient preserves Ext vanishing.
-/

public section

namespace Quiver.RepSpace

variable {k Q : Type} [Field k] [Quiver.{0} Q] {a b c : Q → ℕ}

/-- A common nonzero block, realized as a quotient on the left and a subrepresentation on
 the right, gives a nonzero morphism between the ambient representations. -/
theorem hom_ne_bot_of_shared_chart (hb : b ≠ 0) (x : ChartVar a b → k)
    (y : ChartVar b c → k)
    (he : ∀ t : RepVar b, x (.inr (.inr (.inl t))) = y (.inr (.inl t))) :
    homSpace ((arrowCoords (a + b) (a + b) k).symm (chartMap x))
      ((arrowCoords (b + c) (b + c) k).symm (chartMap y)) ≠ ⊥ := by
  let A := (arrowCoords (a + b) (a + b) k).symm (chartMap x)
  let B := (arrowCoords (b + c) (b + c) k).symm (chartMap y)
  let p (i : Q) := graphQuotientLinear ((chartPtEquiv x).C i)
  let g (i : Q) := graphLinear ((chartPtEquiv y).C i)
  let f : VertexMaps k Q (fun i ↦ Fin ((a + b) i) → k) (fun i ↦ Fin ((b + c) i) → k) :=
    fun i ↦ (g i).comp (p i)
  have he' : repB x = repA y :=
    congrArg (fun z ↦ (arrowCoords b b k).symm z) (funext he)
  have hf : f ∈ homSpace A B := by
    apply (mem_homSpace _ _ _).mpr
    intro i j e
    apply LinearMap.ext
    intro z
    change B i j e (g i (p i z)) = g j (p j (A i j e z))
    have hg : B i j e (g i (p i z)) = g j (repA y i j e (p i z)) :=
      LinearMap.congr_fun (chartMap_comp_graphLinear y i j e) (p i z)
    have hp : p j (A i j e z) = repB x i j e (p i z) :=
      LinearMap.congr_fun (chartMap_comp_graphQuotientLinear x i j e) z
    rw [hg, hp, he']
  intro h
  have hf0 : f = 0 := h.le hf
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hb
  let r : Fin (b i) := ⟨0, Nat.pos_of_ne_zero hi⟩
  obtain ⟨z, hz⟩ := graphQuotientLinear_surjective ((chartPtEquiv x).C i) (fun _ ↦ 1)
  have hf1 : f i z (finSumFinEquiv (.inl r)) = 1 := by
    change g i (p i z) (finSumFinEquiv (.inl r)) = 1
    change p i z = (fun _ ↦ 1) at hz
    rw [hz]
    exact graphLinear_apply_inl _ _ _
  rw [hf0] at hf1
  exact zero_ne_one hf1

variable [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]

/-- For Euler-balanced ambient and residual pairs, ambient Hom vanishing implies residual
Hom vanishing. The residual source is the left subrepresentation and the residual target
is the right quotient. -/
theorem residual_hom_eq_bot_of_charts
    (hs : eulerForm Q (fun i ↦ ((a + b) i : ℤ)) (fun i ↦ ((b + c) i : ℤ)) = 0)
    (hr : eulerForm Q (fun i ↦ (a i : ℤ)) (fun i ↦ (c i : ℤ)) = 0)
    (x : ChartVar a b → k) (y : ChartVar b c → k)
    (h : homSpace ((arrowCoords (a + b) (a + b) k).symm (chartMap x))
      ((arrowCoords (b + c) (b + c) k).symm (chartMap y)) = ⊥) :
    homSpace ((arrowCoords a a k).symm (fun t ↦ x (.inr (.inl t))))
      ((arrowCoords c c k).symm (fun t ↦ y (.inr (.inr (.inl t))))) = ⊥ := by
  let A := (arrowCoords (a + b) (a + b) k).symm (chartMap x)
  let B := (arrowCoords (b + c) (b + c) k).symm (chartMap y)
  let S := repA x
  let T := repB y
  have hE : Subsingleton (extSpace A B) :=
    (homSpace_eq_bot_iff_subsingleton_extSpace A B (by
      simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using hs)).mp h
  have hD : Function.Surjective (homDifferential A B) :=
    LinearMap.range_eq_top.mp (Submodule.Quotient.subsingleton_iff.mp hE)
  change homSpace S T = ⊥
  apply (homSpace_eq_bot_iff_subsingleton_extSpace S T (by
    simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using hr)).mpr
  apply Submodule.Quotient.subsingleton_iff.mpr
  apply LinearMap.range_eq_top.mpr
  let g (i : Q) := graphLinear ((chartPtEquiv x).C i)
  let p (i : Q) := graphQuotientLinear ((chartPtEquiv y).C i)
  have hg (i : Q) : Function.Injective (g i) := by
    intro u v huv
    funext r
    simpa only [g, graphLinear_apply_inl] using congrFun huv (finSumFinEquiv (.inl r))
  classical
  choose l hl using fun i : Q ↦
    (g i).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr (hg i))
  choose r hr' using fun i : Q ↦ (p i).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (graphQuotientLinear_surjective ((chartPtEquiv y).C i)))
  intro z
  obtain ⟨f, hf⟩ := hD (fun i j e ↦ (r j).comp ((z i j e).comp (l i)))
  refine ⟨fun i ↦ (p i).comp ((f i).comp (g i)), ?_⟩
  funext i j e
  apply LinearMap.ext
  intro v
  have hg' : A i j e (g i v) = g j (S i j e v) :=
    LinearMap.congr_fun (chartMap_comp_graphLinear x i j e) v
  have hp' : p j (B i j e (f i (g i v))) = T i j e (p i (f i (g i v))) :=
    LinearMap.congr_fun (chartMap_comp_graphQuotientLinear y i j e) _
  have hl' : l i (g i v) = v := LinearMap.congr_fun (hl i) v
  have hr'' : p j (r j (z i j e v)) = z i j e v := LinearMap.congr_fun (hr' j) _
  have hf' : B i j e (f i (g i v)) - f j (A i j e (g i v)) =
      r j (z i j e (l i (g i v))) :=
    LinearMap.congr_fun (congrFun (congrFun (congrFun hf i) j) e) (g i v)
  change T i j e (p i (f i (g i v))) - p j (f j (g j (S i j e v))) = z i j e v
  rw [← hp', ← hg', ← map_sub, hf', hl', hr'']

end Quiver.RepSpace
