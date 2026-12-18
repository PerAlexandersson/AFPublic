/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.RepSpace
public import Mathlib.LinearAlgebra.Matrix.ToLin
import AFPublic.Shared.RepresentationTheory.Quiver.SchofieldDeterminant
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange

/-!
# Scalar extension of coordinate quiver representations

Entrywise scalar extension carries morphisms to morphisms and preserves their linear
independence. An arrow-map basis extends to a spanning family over the new field.
-/

public section

namespace Quiver.RepSpace

variable {k Q : Type} [Field k] [Quiver.{0} Q] {a c : Q → ℕ}

local notation "U(" R ", " d ")" => (fun i => Fin (d i) → R)

/-- Extend the scalar field of each arrow matrix. -/
@[expose] noncomputable def extendArrow (L : Type) [Field L] [Algebra k L]
    (ξ : ArrowMaps k Q U(k, a) U(k, c)) : ArrowMaps L Q U(L, a) U(L, c) :=
  fun i j e => Matrix.toLin' ((LinearMap.toMatrix' (ξ i j e)).map (algebraMap k L))

/-- The extended arrow matrix is obtained by mapping the entries into the new field. -/
@[simp] theorem toMatrix'_extendArrow (L : Type) [Field L] [Algebra k L]
    (ξ : ArrowMaps k Q U(k, a) U(k, c)) (i j : Q) (e : i ⟶ j) :
    LinearMap.toMatrix' (extendArrow L ξ i j e) =
      (LinearMap.toMatrix' (ξ i j e)).map (algebraMap k L) :=
  LinearMap.toMatrix'_toLin' _

/-- A coordinate representation extended along a field map. -/
@[expose] noncomputable def extendRep (L : Type) [Field L] [Algebra k L]
    (A : CoordRep k Q a) : CoordRep L Q a :=
  extendArrow L A

/-- The representation arrow matrices extend entrywise. -/
@[simp] theorem toMatrix'_extendRep (L : Type) [Field L] [Algebra k L]
    (A : CoordRep k Q a) (i j : Q) (e : i ⟶ j) :
    LinearMap.toMatrix' (extendRep L A i j e) =
      (LinearMap.toMatrix' (A i j e)).map (algebraMap k L) :=
  toMatrix'_extendArrow L A i j e

/-- A morphism extends by extending the matrix at each vertex. -/
@[expose] noncomputable def extendHom (L : Type) [Field L] [Algebra k L]
    {A : CoordRep k Q a} {B : CoordRep k Q c} (g : homSpace A B) :
    homSpace (extendRep L A) (extendRep L B) := by
  refine ⟨fun i => Matrix.toLin' ((LinearMap.toMatrix' (g.val i)).map (algebraMap k L)), ?_⟩
  apply (mem_homSpace _ _ _).mpr
  intro i j e
  have hg := congrArg (fun f => LinearMap.toMatrix' f)
    ((mem_homSpace A B g.val).mp g.property i j e)
  rw [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_comp] at hg
  apply LinearMap.toMatrix'.injective
  rw [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_comp, toMatrix'_extendRep,
    toMatrix'_extendRep, LinearMap.toMatrix'_toLin', LinearMap.toMatrix'_toLin',
    ← Matrix.map_mul, ← Matrix.map_mul, hg]

/-- The vertex matrices of a morphism extend entrywise. -/
@[simp] theorem toMatrix'_extendHom (L : Type) [Field L] [Algebra k L]
    {A : CoordRep k Q a} {B : CoordRep k Q c} (g : homSpace A B) (i : Q) :
    LinearMap.toMatrix' ((extendHom L g).val i) =
      (LinearMap.toMatrix' (g.val i)).map (algebraMap k L) :=
  LinearMap.toMatrix'_toLin' _

variable [Finite Q]

/-- A Hom basis stays linearly independent after scalar extension. -/
theorem extendHom_linearIndependent (L : Type) [Field L] [Algebra k L]
    {A : CoordRep k Q a} {B : CoordRep k Q c} {n : ℕ}
    (h : Module.Basis (Fin n) k (homSpace A B)) :
    LinearIndependent L (fun i => extendHom L (h i)) := by
  let v := (vertexCoords a c k).toLinearMap.comp (homSpace A B).subtype
  let w := (vertexCoords a c L).toLinearMap.comp
    (homSpace (extendRep L A) (extendRep L B)).subtype
  have hv : LinearIndependent k (v ∘ h) := h.linearIndependent.map_injOn v
    ((vertexCoords a c k).injective.comp Subtype.val_injective).injOn
  apply LinearIndependent.of_comp w
  have hw : w ∘ (fun i => extendHom L (h i)) = fun i => algebraMap k L ∘ (v (h i)) := by
    funext i x
    change LinearMap.toMatrix' ((extendHom L (h i)).val x.1) x.2.1 x.2.2 =
      algebraMap k L (LinearMap.toMatrix' ((h i).val x.1) x.2.1 x.2.2)
    simp only [toMatrix'_extendHom, Matrix.map_apply]
  rw [hw]
  exact linearIndependent_algebraMap_comp_iff.mpr hv

variable [∀ i j : Q, Finite (i ⟶ j)]

/-- An arrow-map basis spans the arrow space over the extended field. -/
theorem extendArrow_span (L : Type) [Field L] [Algebra k L] {Z : Type} [Finite Z]
    (b : Module.Basis Z k (ArrowMaps k Q U(k, a) U(k, c))) :
    Submodule.span L (Set.range fun i => extendArrow L (b i)) = ⊤ := by
  let : Fintype Q := Fintype.ofFinite Q
  let : ∀ i j : Q, Fintype (i ⟶ j) := fun i j => Fintype.ofFinite (i ⟶ j)
  let : Fintype Z := Fintype.ofFinite Z
  have hb : LinearIndependent k (arrowCoords a c k ∘ b) :=
    b.linearIndependent.map_injOn (arrowCoords a c k).toLinearMap
      (arrowCoords a c k).injective.injOn
  have he : arrowCoords a c L ∘ (fun i => extendArrow L (b i)) =
      fun i => algebraMap k L ∘ (arrowCoords a c k (b i)) := by
    funext i x
    rcases x with ⟨⟨s, t, e⟩, r, v⟩
    change LinearMap.toMatrix' (extendArrow L (b i) s t e) r v =
      algebraMap k L (LinearMap.toMatrix' (b i s t e) r v)
    simp only [toMatrix'_extendArrow, Matrix.map_apply]
  have hli : LinearIndependent L (fun i => extendArrow L (b i)) := by
    apply LinearIndependent.of_comp (arrowCoords a c L).toLinearMap
    change LinearIndependent L (arrowCoords a c L ∘ fun i => extendArrow L (b i))
    rw [he]
    exact linearIndependent_algebraMap_comp_iff.mpr hb
  let : FiniteDimensional L (ArrowMaps L Q U(L, a) U(L, c)) :=
    Module.Finite.of_surjective (arrowCoords a c L).symm.toLinearMap
      (arrowCoords a c L).symm.surjective
  apply hli.span_eq_top_of_card_eq_finrank'
  rw [(arrowCoords a c L).finrank_eq, Module.finrank_fintype_fun_eq_card,
    ← Module.finrank_fintype_fun_eq_card (η := AIdx a c) k, ← (arrowCoords a c k).finrank_eq]
  exact (Module.finrank_eq_card_basis b).symm

end Quiver.RepSpace
