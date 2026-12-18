/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.ScalarHom
public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.TargetConnecting
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Rank of the source variations from connecting classes and frame changes

The frame directions span the image of the Hom differential. Independent connecting classes
in self Ext supply further independent directions modulo that image.
-/

public section

namespace Quiver.RepSpace

open Module

variable {k L Q : Type} [Field k] [Field L] [Algebra k L] [Quiver.{0} Q]
  [Finite Q] [∀ i j : Q, Finite (i ⟶ j)] {a c : Q → ℕ}

local notation "U" => fun i => Fin (a i) → L
local notation "W" => fun i => Fin (c i) → L

/-- If the connecting classes miss at most one dimension of self Ext, their representatives
together with the Hom differential span a subspace of codimension at most one. -/
theorem moving_rank_of_independent (A : CoordRep k Q a) (B : CoordRep k Q c)
    {n : ℕ} (bH : Module.Basis (Fin n) k (homSpace A B)) (ξ : ArrowMaps L Q W U)
    (hd : finrank L (extSpace (extendRep L A) (extendRep L A)) = n + 1)
    (hi : LinearIndependent L (fun i => targetConnectingLinear (extendRep L A) (extendRep L B)
      ξ (extendHom (k := k) L (bH i)))) (e : ArrowMaps L Q U U ≃ₗ[L] (RepVar a → L)) :
    Nat.card (RepVar a) ≤ finrank L (Submodule.span L (Set.range
      fun t : homSpace A B × VertexMaps L Q U U => e
        (targetExtensionDifferential ξ (extendHom (k := k) L t.1).val +
          homDifferential (extendRep L A) (extendRep L A) t.2))) + 1 := by
  let : Fintype (RepVar a) := Fintype.ofFinite _
  let : Module.Finite L (ArrowMaps L Q U U) :=
    Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective
  let D := homDifferential (extendRep L A) (extendRep L A)
  let P := LinearMap.range D
  let f : homSpace A B × VertexMaps L Q U U → ArrowMaps L Q U U := fun t =>
    targetExtensionDifferential ξ (extendHom (k := k) L t.1).val + D t.2
  let S := Submodule.span L (Set.range f)
  have hzero : (extendHom (k := k) L (0 : homSpace A B)).val = 0 := by
    funext j
    apply LinearMap.toMatrix'.injective
    simp only [toMatrix'_extendHom, Submodule.coe_zero, Pi.zero_apply, map_zero]
    exact Matrix.map_zero _ (map_zero _)
  have hPS : P ≤ S := by
    rintro _ ⟨v, rfl⟩
    exact Submodule.subset_span ⟨(0, v), by simp only [f, hzero, map_zero, zero_add]⟩
  let T := P.mkQ.comp S.subtype
  have hker : T.ker = P.comap S.subtype := by
    change (P.mkQ.comp S.subtype).ker = P.comap S.subtype
    rw [LinearMap.ker_comp, Submodule.ker_mkQ]
  have hkerdim : finrank L T.ker = finrank L P := by
    rw [hker]
    exact (Submodule.comapSubtypeEquivOfLe hPS).finrank_eq
  let g (i : Fin n) := targetConnectingLinear (extendRep L A) (extendRep L B)
    ξ (extendHom (k := k) L (bH i))
  have hg (i : Fin n) : g i ∈ LinearMap.range T := by
    refine ⟨⟨f (bH i, 0), Submodule.subset_span ⟨(bH i, 0), rfl⟩⟩, ?_⟩
    change P.mkQ (f (bH i, 0)) = g i
    have hf : f (bH i, 0) = targetExtensionDifferential ξ (extendHom L (bH i)).val := by
      simp only [f, map_zero, add_zero]
    exact (congrArg P.mkQ hf).trans (by rfl)
  let u (i : Fin n) : LinearMap.range T := ⟨g i, hg i⟩
  have hu : LinearIndependent L u := LinearIndependent.of_comp (LinearMap.range T).subtype hi
  have hrange : n ≤ finrank L (LinearMap.range T) := by
    simpa only [Fintype.card_fin] using hu.fintype_card_le_finrank
  have hS := T.finrank_range_add_finrank_ker
  rw [hkerdim] at hS
  have hdim : finrank L (ArrowMaps L Q U U) = Nat.card (RepVar a) := by
    rw [e.finrank_eq, finrank_fintype_fun_eq_card, Nat.card_eq_fintype_card]
  have hquot : finrank L (extSpace (extendRep L A) (extendRep L A)) + finrank L P =
      finrank L (ArrowMaps L Q U U) := P.finrank_quotient_add_finrank
  rw [hd, hdim] at hquot
  change Nat.card (RepVar a) ≤ finrank L (Submodule.span L (Set.range (e.toLinearMap ∘ f))) + 1
  rw [Set.range_comp, ← Submodule.map_span, ← show S = Submodule.span L (Set.range f) from rfl,
    e.finrank_map_eq]
  lia

end Quiver.RepSpace
