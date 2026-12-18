/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.MarkedMap
import Mathlib.Tactic.Choose

/-!
# The Hom differential on a kernel and cokernel

Restriction to the kernel and projection to the cokernel define a surjective vertex map.
For a marked morphism, this map and its arrow counterpart commute with the Hom differential.
-/

public section

namespace Quiver.RepSpace

variable {k Q : Type*} [Field k]
  {V W : Q → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
  [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)]

/-- Restrict vertex maps to the kernel and project them to the cokernel. -/
@[expose] def vertexObstruction (f : VertexMaps k Q V W) :
    VertexMaps k Q V W →ₗ[k]
      VertexMaps k Q (fun i ↦ LinearMap.ker (f i)) (fun i ↦ W i ⧸ LinearMap.range (f i)) where
  toFun g i := markedArrowObstruction (f i) (f i) (g i)
  map_add' g h := funext fun i ↦ (markedArrowObstruction (f i) (f i)).map_add (g i) (h i)
  map_smul' c g := funext fun i ↦ (markedArrowObstruction (f i) (f i)).map_smul c (g i)

/-- Every family of residual vertex maps lifts to the original vertex spaces. -/
theorem vertexObstruction_surjective (f : VertexMaps k Q V W) :
    Function.Surjective (vertexObstruction f) := by
  intro h
  choose g hg using fun i ↦ markedArrowObstruction_surjective (f i) (f i) (h i)
  exact ⟨g, funext hg⟩

/-- A vertex map has zero obstruction exactly when it carries each kernel into the range. -/
theorem vertexObstruction_eq_zero_iff (f g : VertexMaps k Q V W) :
    vertexObstruction f g = 0 ↔
      ∀ i, ∀ x ∈ LinearMap.ker (f i), g i x ∈ LinearMap.range (f i) := by
  constructor
  · intro h i x hx
    have he := LinearMap.congr_fun (congrFun h i) ⟨x, hx⟩
    exact (Submodule.Quotient.mk_eq_zero _).mp he
  · intro h
    funext i
    exact LinearMap.ext fun x ↦ (Submodule.Quotient.mk_eq_zero _).mpr (h i x x.property)

variable [Quiver Q]

/-- View the representations of a morphism as a pair marked by its vertex maps. -/
@[expose] def markedOfHom {A : RepSpace k Q V} {B : RepSpace k Q W}
    (f : homSpace A B) : markedPairs f.val :=
  ⟨(A, B), (mem_markedPairs f.val (A, B)).mpr ((mem_homSpace A B f.val).mp f.property)⟩

/-- The residual of a Hom differential is the Hom differential of the residual vertex map. -/
theorem markedObstruction_homDifferential {A : RepSpace k Q V} {B : RepSpace k Q W}
    (f : homSpace A B) (g : VertexMaps k Q V W) :
    markedObstruction f.val (homDifferential A B g) =
      homDifferential (kerCoker f.val (markedOfHom f)).1 (kerCoker f.val (markedOfHom f)).2
        (vertexObstruction f.val g) := by
  funext i j a
  refine LinearMap.ext fun x ↦ ?_
  let p := markedOfHom f
  change (f.val j).range.mkQ (B i j a (g i x) - g j (A i j a x)) =
    (kerCoker f.val p).2 i j a ((f.val i).range.mkQ (g i x)) -
      (f.val j).range.mkQ (g j ((kerCoker f.val p).1 i j a x))
  rw [kerCoker_coker_apply, kerCoker_ker_apply, map_sub]
  rfl

end Quiver.RepSpace
