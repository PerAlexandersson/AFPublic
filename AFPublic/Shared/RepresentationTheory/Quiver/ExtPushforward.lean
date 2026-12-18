/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Hereditary
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Tactic

/-! # Actual pushforward of extensions and the local cokernel criterion -/

@[expose] public section

noncomputable section

namespace Quiver.RepSpace

universe u v w t t' t''

variable {k : Type u} [Field k] {Q : Type v} [Quiver.{w} Q]
variable {V : Q → Type t} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
variable {W : Q → Type t'} [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)]
variable {X : Q → Type t''} [∀ i, AddCommGroup (X i)] [∀ i, Module k (X i)]
variable {B : RepSpace k Q V} {C : RepSpace k Q W}

/-- Postcomposition at each vertex. -/
def vertexPostcomp (f : homSpace B C) :
    VertexMaps k Q X V →ₗ[k] VertexMaps k Q X W where
  toFun h i := (f.val i).comp (h i)
  map_add' h g := by ext; simp
  map_smul' c h := by ext; simp

/-- Postcomposition at the head of each arrow. -/
def arrowPostcomp (f : homSpace B C) :
    ArrowMaps k Q X V →ₗ[k] ArrowMaps k Q X W where
  toFun z i j a := (f.val j).comp (z i j a)
  map_add' h g := by ext; simp
  map_smul' c h := by ext; simp

/-- Morphism commutation makes postcomposition a map of Hom complexes. -/
theorem homDifferential_postcomp (A : RepSpace k Q X) (f : homSpace B C)
    (h : VertexMaps k Q X V) :
    arrowPostcomp f (homDifferential A B h) =
      homDifferential A C (vertexPostcomp f h) := by
  ext i j a x
  have hf := LinearMap.congr_fun ((mem_homSpace B C f.val).mp f.property i j a) (h i x)
  change C i j a (f.val i (h i x)) = f.val j (B i j a (h i x)) at hf
  change f.val j (B i j a (h i x) - h j (A i j a x)) =
    C i j a (f.val i (h i x)) - f.val j (h j (A i j a x))
  rw [map_sub, hf]

/-- Pushforward along an arbitrary representation morphism, on actual Ext classes. -/
def extPushforward (A : RepSpace k Q X) (f : homSpace B C) :
    extSpace A B →ₗ[k] extSpace A C :=
  (LinearMap.range (homDifferential A B)).mapQ
    (LinearMap.range (homDifferential A C)) (arrowPostcomp f) <| by
      rintro _ ⟨h, rfl⟩
      exact ⟨vertexPostcomp f h, (homDifferential_postcomp A f h).symm⟩

/-- The arrow-cochain formula for the induced map. -/
@[simp] theorem extPushforward_mk (A : RepSpace k Q X) (f : homSpace B C)
    (z : ArrowMaps k Q X V) :
    extPushforward A f ((LinearMap.range (homDifferential A B)).mkQ z) =
      (LinearMap.range (homDifferential A C)).mkQ (arrowPostcomp f z) := rfl

/-- Heredity for an arbitrary map: factor through its image, lift arrow cochains
along the surjection onto that image, then use the subrepresentation exact sequence. -/
theorem exact_extPushforward_extQuotient (A : RepSpace k Q X) (f : homSpace B C) :
    Function.Exact (extPushforward A f) (extQuotient A (Subrep.range f)) := by
  intro x
  constructor
  · intro hx
    obtain ⟨y, rfl⟩ :=
      (((Subrep.range f).covariantSequence A).exact_cokerLeft_cokerRight x).mp hx
    obtain ⟨z, rfl⟩ := (LinearMap.range
      (homDifferential A (Subrep.range f).restrict)).mkQ_surjective y
    choose z' hz' using fun i j (a : i ⟶ j) ↦
      Function.Surjective.surjective_linearMapComp_left
        (f.val j).surjective_rangeRestrict (z i j a)
    refine ⟨(LinearMap.range (homDifferential A B)).mkQ z', ?_⟩
    rw [extPushforward_mk]
    change (LinearMap.range (homDifferential A C)).mkQ (arrowPostcomp f z') =
      (LinearMap.range (homDifferential A C)).mkQ
        (fun i j a ↦ ((Subrep.range f).carrier j).subtype.comp (z i j a))
    congr 1
    funext i j a
    exact LinearMap.ext fun v ↦ congrArg Subtype.val (LinearMap.congr_fun (hz' i j a) v)
  · rintro ⟨y, rfl⟩
    obtain ⟨z, rfl⟩ := (LinearMap.range (homDifferential A B)).mkQ_surjective y
    rw [extPushforward_mk, extQuotient_mk]
    have hz : (fun i j (a : i ⟶ j) ↦
        ((Subrep.range f).carrier j).mkQ.comp (arrowPostcomp f z i j a)) = 0 := by
      ext i j a v
      exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨z i j a v, rfl⟩
    rw [hz, map_zero]

/-- Local Ext criterion on the actual source, target and cokernel. At target Ext
 dimension one, a nonzero moving map is exactly vanishing of the cokernel Ext. -/
theorem extPushforward_ne_zero_iff (A : RepSpace k Q X) (f : homSpace B C)
    [FiniteDimensional k (extSpace A C)] (hdim : Module.finrank k (extSpace A C) = 1) :
    extPushforward A f ≠ 0 ↔ Subsingleton (extSpace A (Subrep.range f).quotient) := by
  have hex := exact_extPushforward_extQuotient A f
  have hs := extSpace_quotient_surjective A (Subrep.range f)
  constructor
  · intro hn
    have hp := surjective_of_ne_zero_of_finrank_eq_one hdim hn
    have hz : extQuotient A (Subrep.range f) = 0 := by
      refine LinearMap.ext fun x ↦ ?_
      obtain ⟨y, rfl⟩ := hp x
      exact (hex _).mpr ⟨y, rfl⟩
    exact ⟨fun x y ↦ by
      obtain ⟨x, rfl⟩ := hs x
      obtain ⟨y, rfl⟩ := hs y
      simp [hz]⟩
  · intro hzero hn
    have ht : Subsingleton (extSpace A C) := ⟨fun x y ↦ by
      have hx := (hex x).mp (hzero.elim _ 0)
      have hy := (hex y).mp (hzero.elim _ 0)
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      have hx0 : x = 0 := by simpa [hn] using ha.symm
      have hy0 : y = 0 := by simpa [hn] using hb.symm
      exact hx0.trans hy0.symm⟩
    let := ht
    have hz := Module.finrank_zero_of_subsingleton (R := k) (M := extSpace A C)
    lia

/-- The local vanishing criterion can equally be tested by surjectivity of the
actual Hom differential for the cokernel representation. -/
theorem extPushforward_ne_zero_iff_differential_surjective
    (A : RepSpace k Q X) (f : homSpace B C)
    [FiniteDimensional k (extSpace A C)] (hdim : Module.finrank k (extSpace A C) = 1) :
    extPushforward A f ≠ 0 ↔
      Function.Surjective (homDifferential A (Subrep.range f).quotient) := by
  rw [extPushforward_ne_zero_iff A f hdim]
  constructor
  · intro h
    apply LinearMap.range_eq_top.mp
    exact Submodule.Quotient.subsingleton_iff.mp h
  · intro h
    exact Submodule.Quotient.subsingleton_iff.mpr (LinearMap.range_eq_top.mpr h)

end Quiver.RepSpace
