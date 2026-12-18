/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.RepSpace
import AFPublic.Shared.LinearAlgebra.FactorThrough
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Algebra.Module.Projective
import Mathlib.Tactic

/-! # Linear equations at a marked quiver morphism -/

@[expose] public section

noncomputable section

namespace Quiver.RepSpace

section LinearAlgebra

variable {k U V X Y : Type*} [Field k]
variable [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
variable [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]

/-- A map annihilating the kernel factors through the given map, after extending off its range. -/
theorem exists_comp_of_ker_le (f : U →ₗ[k] V) (h : U →ₗ[k] Y)
    (hh : LinearMap.ker f ≤ LinearMap.ker h) :
    ∃ b : V →ₗ[k] Y, b.comp f = h :=
  LinearMap.exists_comp_of_ker_le f h hh

/-- Restricting to a subspace and projecting to a quotient is surjective on linear maps. -/
theorem restrict_quotient_surjective (p : Submodule k U) (q : Submodule k Y) :
    Function.Surjective (fun h : U →ₗ[k] Y ↦ q.mkQ.comp (h.comp p.subtype)) := by
  intro h
  obtain ⟨h', hh'⟩ := Module.projective_lifting_property q.mkQ h q.mkQ_surjective
  obtain ⟨g, hg⟩ := h'.exists_extend
  exact ⟨g, by change q.mkQ.comp (g.comp p.subtype) = h; rw [hg, hh']⟩

/-- The arrowwise commutativity defect for two fixed vertex maps. -/
def markedArrowDifferential (f : U →ₗ[k] V) (g : X →ₗ[k] Y) :
    ((U →ₗ[k] X) × (V →ₗ[k] Y)) →ₗ[k] (U →ₗ[k] Y) where
  toFun p := p.2.comp f - g.comp p.1
  map_add' p q := by ext x; simp; abel
  map_smul' c p := by ext x; simp [smul_sub]

/-- The part of an arrow map from the kernel of `f` to the cokernel of `g`. -/
def markedArrowObstruction (f : U →ₗ[k] V) (g : X →ₗ[k] Y) :
    (U →ₗ[k] Y) →ₗ[k] (LinearMap.ker f →ₗ[k] Y ⧸ LinearMap.range g) where
  toFun h := g.range.mkQ.comp (h.comp f.ker.subtype)
  map_add' h h' := by ext x; simp
  map_smul' c h := by ext x; simp

/-- Every residual kernel-to-cokernel block is realizable. -/
theorem markedArrowObstruction_surjective (f : U →ₗ[k] V) (g : X →ₗ[k] Y) :
    Function.Surjective (markedArrowObstruction f g) :=
  restrict_quotient_surjective _ _

/-- The image of the commuting equations is exactly the maps carrying kernel into range. -/
theorem range_markedArrowDifferential (f : U →ₗ[k] V) (g : X →ₗ[k] Y) :
    LinearMap.range (markedArrowDifferential f g) =
      LinearMap.ker (markedArrowObstruction f g) := by
  apply le_antisymm
  · rintro _ ⟨⟨a, b⟩, rfl⟩
    ext x
    change g.range.mkQ (b (f x) - g (a x)) = 0
    simp [LinearMap.mem_ker.mp x.property]
  · intro h hh
    have hr : ∀ x : LinearMap.ker f, h x ∈ LinearMap.range g := by
      intro x
      have hx := LinearMap.congr_fun (LinearMap.mem_ker.mp hh) x
      exact (Submodule.Quotient.mk_eq_zero _).mp hx
    let h' : LinearMap.ker f →ₗ[k] LinearMap.range g :=
      (h.comp f.ker.subtype).codRestrict _ hr
    obtain ⟨a', ha'⟩ := Module.projective_lifting_property g.rangeRestrict h'
      g.surjective_rangeRestrict
    obtain ⟨a, ha⟩ := a'.exists_extend
    have hz : LinearMap.ker f ≤ LinearMap.ker (h - g.comp a) := by
      intro x hx
      have he := congrArg Subtype.val (LinearMap.congr_fun ha' ⟨x, hx⟩)
      have he' := LinearMap.congr_fun ha ⟨x, hx⟩
      change h x - g (a x) = 0
      change g (a' ⟨x, hx⟩) = h x at he
      change a x = a' ⟨x, hx⟩ at he'
      rw [he', he, sub_self]
    obtain ⟨b, hb⟩ := exists_comp_of_ker_le f (h - g.comp a) hz
    refine ⟨(-a, b), ?_⟩
    change b.comp f - g.comp (-a) = h
    rw [hb]
    ext x
    simp

/-- An arrow map occurs as a commutativity defect exactly when it maps kernel into range. -/
theorem mem_range_markedArrowDifferential (f : U →ₗ[k] V) (g : X →ₗ[k] Y)
    (h : U →ₗ[k] Y) :
    h ∈ LinearMap.range (markedArrowDifferential f g) ↔
      ∀ x, f x = 0 → h x ∈ LinearMap.range g := by
  rw [range_markedArrowDifferential]
  constructor
  · intro hh x hx
    have he := LinearMap.congr_fun (LinearMap.mem_ker.mp hh) ⟨x, hx⟩
    exact (Submodule.Quotient.mk_eq_zero _).mp he
  · intro hh
    ext x
    exact (Submodule.Quotient.mk_eq_zero _).mpr (hh x x.property)

end LinearAlgebra

universe u v w t t'

variable {k : Type u} [Field k] {Q : Type v} [Quiver.{w} Q]
variable {V : Q → Type t} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
variable {W : Q → Type t'} [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)]

/-- The commuting equations, linear in the two representations with the vertex maps fixed. -/
def markedDifferential (f : VertexMaps k Q V W) :
    (RepSpace k Q V × RepSpace k Q W) →ₗ[k] ArrowMaps k Q V W where
  toFun p i j a := markedArrowDifferential (f i) (f j) (p.1 i j a, p.2 i j a)
  map_add' p q := by ext i j a x; simp [markedArrowDifferential]; abel
  map_smul' c p := by ext i j a x; simp [markedArrowDifferential, smul_sub]

/-- Pairs of representations for which the fixed vertex maps are a morphism. -/
def markedPairs (f : VertexMaps k Q V W) :
    Submodule k (RepSpace k Q V × RepSpace k Q W) :=
  LinearMap.ker (markedDifferential f)

/-- Membership means commutativity on every arrow. -/
@[simp] theorem mem_markedPairs (f : VertexMaps k Q V W)
    (p : RepSpace k Q V × RepSpace k Q W) :
    p ∈ markedPairs f ↔ ∀ (i j : Q) (a : i ⟶ j),
      (p.2 i j a).comp (f i) = (f j).comp (p.1 i j a) := by
  change markedDifferential f p = 0 ↔ _
  simp only [markedDifferential, markedArrowDifferential, LinearMap.coe_mk, AddHom.coe_mk,
    funext_iff, Pi.zero_apply, sub_eq_zero]

/-- The full family of residual kernel-to-cokernel arrow blocks. -/
def markedObstruction (f : VertexMaps k Q V W) :
    ArrowMaps k Q V W →ₗ[k]
      ArrowMaps k Q (fun i ↦ LinearMap.ker (f i))
        (fun i ↦ W i ⧸ LinearMap.range (f i)) where
  toFun h i j a := markedArrowObstruction (f i) (f j) (h i j a)
  map_add' h h' := by ext i j a x; simp [markedArrowObstruction]
  map_smul' c h := by ext i j a x; simp [markedArrowObstruction]

/-- All residual arrow blocks are realizable independently. -/
theorem markedObstruction_surjective (f : VertexMaps k Q V W) :
    Function.Surjective (markedObstruction f) := by
  intro h
  choose g hg using fun i j a ↦ markedArrowObstruction_surjective (f i) (f j) (h i j a)
  exact ⟨g, funext fun i ↦ funext fun j ↦ funext fun a ↦ hg i j a⟩

/-- The residual blocks are the only dependencies among the commuting equations. -/
theorem range_markedDifferential (f : VertexMaps k Q V W) :
    LinearMap.range (markedDifferential f) = LinearMap.ker (markedObstruction f) := by
  apply le_antisymm
  · rintro _ ⟨p, rfl⟩
    apply funext fun i ↦ funext fun j ↦ funext fun a ↦ ?_
    have h := (range_markedArrowDifferential (f i) (f j)).le
      (LinearMap.mem_range_self (markedArrowDifferential (f i) (f j))
        (p.1 i j a, p.2 i j a))
    exact h
  · intro h hh
    have he (i j : Q) (a : i ⟶ j) :
        h i j a ∈ LinearMap.range (markedArrowDifferential (f i) (f j)) := by
      rw [range_markedArrowDifferential]
      exact congrFun (congrFun (congrFun hh i) j) a
    choose p hp using fun i j a ↦ he i j a
    exact ⟨(fun i j a ↦ (p i j a).1, fun i j a ↦ (p i j a).2),
      funext fun i ↦ funext fun j ↦ funext fun a ↦ hp i j a⟩

/-- A commuting pair preserves the vertex kernels. -/
theorem markedPairs_maps_ker (f : VertexMaps k Q V W) (p : markedPairs f)
    (i j : Q) (a : i ⟶ j) (x : V i) (hx : x ∈ LinearMap.ker (f i)) :
    p.val.1 i j a x ∈ LinearMap.ker (f j) := by
  have he := LinearMap.congr_fun ((mem_markedPairs f p.val).mp p.property i j a) x
  change f j (p.val.1 i j a x) = 0
  simpa only [LinearMap.comp_apply, LinearMap.mem_ker.mp hx, map_zero] using he.symm

/-- A commuting pair preserves the vertex ranges. -/
theorem markedPairs_maps_range (f : VertexMaps k Q V W) (p : markedPairs f)
    (i j : Q) (a : i ⟶ j) :
    LinearMap.range (f i) ≤ (LinearMap.range (f j)).comap (p.val.2 i j a) := by
  rintro _ ⟨x, rfl⟩
  exact ⟨p.val.1 i j a x,
    (LinearMap.congr_fun ((mem_markedPairs f p.val).mp p.property i j a) x).symm⟩

/-- Restriction to kernels and descent to cokernels, simultaneously on all arrows. -/
def kerCoker (f : VertexMaps k Q V W) :
    markedPairs f →ₗ[k]
      RepSpace k Q (fun i ↦ LinearMap.ker (f i)) ×
        RepSpace k Q (fun i ↦ W i ⧸ LinearMap.range (f i)) where
  toFun p :=
    (fun i j a ↦ ((p.val.1 i j a).comp (f i).ker.subtype).codRestrict (f j).ker
      (fun x ↦ markedPairs_maps_ker f p i j a x x.property),
     fun i j a ↦ (f i).range.mapQ (f j).range (p.val.2 i j a)
      (markedPairs_maps_range f p i j a))
  map_add' p q := by
    apply Prod.ext
    · ext i j a x
      rfl
    · ext i j a x
      rfl
  map_smul' c p := by
    apply Prod.ext
    · ext i j a x
      rfl
    · ext i j a x
      rfl

/-- The kernel part acts by the source representation restricted to the kernel. -/
@[simp] theorem kerCoker_ker_apply (f : VertexMaps k Q V W) (p : markedPairs f)
    (i j : Q) (a : i ⟶ j) (x : LinearMap.ker (f i)) :
    ((kerCoker f p).1 i j a x : V j) = p.val.1 i j a x := rfl

/-- The cokernel part acts by the target representation modulo the range. -/
@[simp] theorem kerCoker_coker_apply (f : VertexMaps k Q V W) (p : markedPairs f)
    (i j : Q) (a : i ⟶ j) (x : W i) :
    (kerCoker f p).2 i j a ((f i).range.mkQ x) =
      (f j).range.mkQ (p.val.2 i j a x) := rfl

/-- The induced kernel and cokernel representations can be prescribed independently.
This is the free-block assertion in the proof of companion `local-lemma-2`. -/
theorem markedPairs_kerCoker_surjective (f : VertexMaps k Q V W) :
    Function.Surjective (kerCoker f) := by
  intro p
  have hs (i : Q) := ((f i).range.mkQ).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (f i).range.mkQ_surjective)
  choose s hs using hs
  let r (i : Q) := (f i).ker.subtype.leftInverse
  have hr (i : Q) (x : LinearMap.ker (f i)) : r i x = x :=
    LinearMap.leftInverse_apply_of_inj (f i).ker.ker_subtype x
  let A : RepSpace k Q V := fun i j a ↦
    (f j).ker.subtype.comp ((p.1 i j a).comp (r i))
  let B : RepSpace k Q W := fun i j a ↦
    (s j).comp ((p.2 i j a).comp (f i).range.mkQ)
  have hAB : (A, B) ∈ markedPairs f := by
    rw [mem_markedPairs]
    intro i j a
    ext x
    change s j (p.2 i j a ((f i).range.mkQ (f i x))) =
      f j ((p.1 i j a (r i x) : LinearMap.ker (f j)) : V j)
    have hz : (f i).range.mkQ (f i x) = 0 := by
      exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨x, rfl⟩
    rw [hz, map_zero, map_zero, LinearMap.mem_ker.mp (p.1 i j a (r i x)).property]
  refine ⟨⟨(A, B), hAB⟩, ?_⟩
  apply Prod.ext
  · ext i j a x
    change ((p.1 i j a (r i x) : LinearMap.ker (f j)) : V j) = _
    rw [hr]
  · ext i j a x
    change (f j).range.mkQ (s j (p.2 i j a ((f i).range.mkQ x))) = _
    exact LinearMap.congr_fun (hs j) _

section Dimension

variable [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]
variable [∀ i, FiniteDimensional k (V i)] [∀ i, FiniteDimensional k (W i)]

/-- The linear count at a marked map, companion `local-lemma-2`.
The contribution at `i → j` is `uᵢ vⱼ − dim(ker fᵢ) dim(coker fⱼ)`. -/
theorem finrank_markedPairs (f : VertexMaps k Q V W) :
    (Module.finrank k (markedPairs f) : ℤ) =
      Module.finrank k (RepSpace k Q V) + Module.finrank k (RepSpace k Q W) -
        ∑ i, ∑ j, (Fintype.card (i ⟶ j) : ℤ) *
          ((Module.finrank k (V i) : ℤ) * Module.finrank k (W j) -
            (Module.finrank k (LinearMap.ker (f i)) : ℤ) *
              Module.finrank k (W j ⧸ LinearMap.range (f j))) := by
  have hd := (markedDifferential f).finrank_range_add_finrank_ker
  have ho := (markedObstruction f).finrank_range_add_finrank_ker
  rw [range_markedDifferential] at hd
  rw [LinearMap.range_eq_top.mpr (markedObstruction_surjective f),
    finrank_top] at ho
  rw [Module.finrank_prod] at hd
  have he :
      (Module.finrank k (markedPairs f) : ℤ) =
        Module.finrank k (RepSpace k Q V) + Module.finrank k (RepSpace k Q W) -
          ((Module.finrank k (ArrowMaps k Q V W) : ℤ) -
            Module.finrank k (ArrowMaps k Q (fun i ↦ LinearMap.ker (f i))
              (fun i ↦ W i ⧸ LinearMap.range (f i)))) := by
    change (Module.finrank k (LinearMap.ker (markedDifferential f)) : ℤ) = _
    lia
  rw [he, finrank_arrowMaps, finrank_arrowMaps]
  simp only [Nat.cast_sum, Nat.cast_mul, Finset.sum_sub_distrib, mul_sub]

end Dimension

end Quiver.RepSpace
