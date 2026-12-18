/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.GeneralRank
public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.TargetExtensionLine
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Projection

/-!
# Extension coordinates for injective quiver morphisms

Splitting the image independently at each vertex puts the target of an injective
morphism in extension coordinates, with the original source as the first block.
-/

namespace Quiver.RepSpace

open Reduction

variable {k Q : Type} [Field k] [Quiver.{0} Q] {a c : Q → ℕ}

/-- Choose target bases extending an injective morphism's given source bases. -/
public theorem exists_gauge_extensionTarget (A : CoordRep k Q a) (B : CoordRep k Q (a + c))
    (φ : homSpace A B) (hφ : vertexRank φ = a) :
    ∃ (g : GaugeGroup k Q (fun i ↦ Fin ((a + c) i) → k))
      (y : RepVar c → k) (z : AIdx c a → k),
      g • B = extensionTarget (arrowCoords a a k A) y z := by
  classical
  have hrank (i : Q) : Module.finrank k (LinearMap.range (φ.val i)) = a i :=
    congrFun hφ i
  have hinj (i : Q) : Function.Injective (φ.val i) := by
    apply LinearMap.ker_eq_bot.mp
    apply Submodule.finrank_eq_zero.mp
    have h := (φ.val i).finrank_range_add_finrank_ker
    simp only [hrank, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
    lia
  choose L hL using fun i ↦ (LinearMap.range (φ.val i)).exists_isCompl
  let p (i : Q) := (LinearMap.range (φ.val i)).prodEquivOfIsCompl (L i) (hL i)
  have hd (i : Q) : Module.finrank k (L i) = c i := by
    have h := (p i).finrank_eq
    simp only [Module.finrank_prod, hrank, Module.finrank_fintype_fun_eq_card,
      Fintype.card_fin] at h
    change a i + Module.finrank k (L i) = a i + c i at h
    lia
  let t (i : Q) : (Fin (c i) → k) ≃ₗ[k] L i :=
    LinearEquiv.ofFinrankEq _ _ (by simpa using (hd i).symm)
  let e (i : Q) := ((LinearEquiv.ofInjective (φ.val i) (hinj i)).prodCongr (t i)).trans (p i)
  have he (i : Q) (u : Fin (a i) → k) : e i (u, 0) = φ.val i u := by
    simp [e, p]
  let F (i j : Q) (r : i ⟶ j) :=
    (e j).symm.toLinearMap.comp ((B i j r).comp (e i).toLinearMap)
  have hF (i j : Q) (r : i ⟶ j) (u : Fin (a i) → k) :
      F i j r (u, 0) = (A i j r u, 0) := by
    apply (e j).injective
    change (e j) ((e j).symm (B i j r (e i (u, 0)))) = (e j) (A i j r u, 0)
    rw [LinearEquiv.apply_symm_apply, he, he]
    exact LinearMap.congr_fun ((mem_homSpace A B _).mp φ.property i j r) u
  let C : CoordRep k Q c := fun i j r ↦
    (LinearMap.snd k _ _).comp ((F i j r).comp (LinearMap.inr k _ _))
  let Z : ArrowMaps k Q (fun i ↦ Fin (c i) → k) (fun i ↦ Fin (a i) → k) := fun i j r ↦
    (LinearMap.fst k _ _).comp ((F i j r).comp (LinearMap.inr k _ _))
  let g : GaugeGroup k Q (fun i ↦ Fin ((a + c) i) → k) := fun i ↦
    (e i).symm.trans (coordinatePairEquiv (a i) (c i))
  refine ⟨g, arrowCoords c c k C, arrowCoords c a k Z, ?_⟩
  refine RepSpace.ext fun i j r ↦ LinearMap.ext fun x ↦ ?_
  obtain ⟨⟨u, v⟩, rfl⟩ := (coordinatePairEquiv (k := k) (a i) (c i)).surjective x
  change coordinatePairEquiv (a j) (c j)
    ((e j).symm (B i j r ((e i) ((coordinatePairEquiv (a i) (c i)).symm
      (coordinatePairEquiv (a i) (c i) (u, v)))))) = _
  rw [extensionTarget_apply]
  simp only [LinearEquiv.symm_apply_apply]
  apply congrArg (coordinatePairEquiv (a j) (c j))
  have hA : (arrowCoords a a k).symm (arrowCoords a a k A) = A :=
    (arrowCoords a a k).symm_apply_apply A
  have hC : (arrowCoords c c k).symm (arrowCoords c c k C) = C :=
    (arrowCoords c c k).symm_apply_apply C
  rw [hA, hC]
  change F i j r (u, v) = (A i j r u + (F i j r (0, v)).1, (F i j r (0, v)).2)
  calc
    _ = F i j r (u, 0) + F i j r (0, v) := by rw [← map_add]; simp
    _ = _ := by
      rw [hF]
      exact Prod.ext rfl (zero_add _)

end Quiver.RepSpace
