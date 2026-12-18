/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Combinatorics.Quiver.Basic
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

/-! # Coordinate quiver representations and their Hom differential

For the coordinate definitions and gauge action we adapted PaperLib
`RepresentationTheory/Quiver/RepresentationSpace.lean`, commit `73c76b4`.
We adapted the differential and rank-nullity argument from Tau Ceti
`RepresentationTheory/Quiver/Representation/HomDifferential.lean`, commit `b2350004`.
Both projects use Apache 2.0. See also Derksen--Weyman, arXiv:math/0608288v2,
Section 2, Lemma 2.1 and equations (4)--(6).
-/

@[expose] public section

universe u v w t t'

namespace Quiver

variable (k : Type u) [Field k] (Q : Type v) [Quiver.{w} Q]
variable (V : Q → Type t) [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]

/-- Representations with fixed vertex spaces, specified by their arrow maps. -/
def RepSpace := ∀ i j : Q, (i ⟶ j) → (V i →ₗ[k] V j)

/-- The coordinate representation space with dimension vector `d`. -/
abbrev CoordRep (d : Q → ℕ) := RepSpace k Q (fun i ↦ Fin (d i) → k)

/-- The group of vertexwise linear automorphisms, with composition as multiplication. -/
abbrev GaugeGroup := ∀ i : Q, V i ≃ₗ[k] V i

namespace RepSpace

instance : AddCommGroup (RepSpace k Q V) :=
  inferInstanceAs (AddCommGroup (∀ i j : Q, (i ⟶ j) → (V i →ₗ[k] V j)))

instance : Module k (RepSpace k Q V) :=
  inferInstanceAs (Module k (∀ i j : Q, (i ⟶ j) → (V i →ₗ[k] V j)))

instance : Inhabited (RepSpace k Q V) := ⟨0⟩

variable {k Q V}

/-- Two representations agree if their maps on every arrow agree. -/
@[ext] theorem ext {A B : RepSpace k Q V}
    (h : ∀ (i j : Q) (a : i ⟶ j), A i j a = B i j a) : A = B :=
  funext fun i ↦ funext fun j ↦ funext fun a ↦ h i j a

@[simp] theorem zero_apply (i j : Q) (a : i ⟶ j) :
    (0 : RepSpace k Q V) i j a = 0 := rfl

@[simp] theorem add_apply (A B : RepSpace k Q V) (i j : Q) (a : i ⟶ j) :
    (A + B) i j a = A i j a + B i j a := rfl

@[simp] theorem sub_apply (A B : RepSpace k Q V) (i j : Q) (a : i ⟶ j) :
    (A - B) i j a = A i j a - B i j a := rfl

@[simp] theorem smul_apply (c : k) (A : RepSpace k Q V) (i j : Q) (a : i ⟶ j) :
    (c • A) i j a = c • A i j a := rfl

variable (k Q V)
variable (W : Q → Type t') [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)]

/-- Families of maps between the spaces at corresponding vertices. -/
abbrev VertexMaps := ∀ i : Q, V i →ₗ[k] W i

/-- Families of maps from the source vertex to the target vertex of each arrow. -/
abbrev ArrowMaps := ∀ i j : Q, (i ⟶ j) → (V i →ₗ[k] W j)

variable {k Q V W}

/-- The arrowwise commutativity defect, with sign convention `B a ∘ f i - f j ∘ A a`. -/
def homDifferential (A : RepSpace k Q V) (B : RepSpace k Q W) :
    VertexMaps k Q V W →ₗ[k] ArrowMaps k Q V W where
  toFun f i j a := (B i j a).comp (f i) - (f j).comp (A i j a)
  map_add' f g := by
    ext i j a x
    simp only [Pi.add_apply, LinearMap.add_apply, LinearMap.comp_apply, map_add,
      LinearMap.sub_apply]
    abel
  map_smul' c f := by
    ext i j a x
    simp [smul_sub]

@[simp] theorem homDifferential_apply (A : RepSpace k Q V) (B : RepSpace k Q W)
    (f : VertexMaps k Q V W) (i j : Q) (a : i ⟶ j) :
    homDifferential A B f i j a = (B i j a).comp (f i) - (f j).comp (A i j a) := rfl

/-- Vanishing of the differential is precisely arrowwise commutativity. -/
@[simp] theorem homDifferential_eq_zero_iff (A : RepSpace k Q V) (B : RepSpace k Q W)
    (f : VertexMaps k Q V W) :
    homDifferential A B f = 0 ↔
      ∀ (i j : Q) (a : i ⟶ j), (B i j a).comp (f i) = (f j).comp (A i j a) := by
  simp only [funext_iff, homDifferential_apply, Pi.zero_apply, sub_eq_zero]

/-- The space of morphisms, defined as the kernel of the Hom differential. -/
def homSpace (A : RepSpace k Q V) (B : RepSpace k Q W) :
    Submodule k (VertexMaps k Q V W) := LinearMap.ker (homDifferential A B)

/-- First extensions in the coordinate model, defined as the cokernel of the differential. -/
abbrev extSpace (A : RepSpace k Q V) (B : RepSpace k Q W) :=
  ArrowMaps k Q V W ⧸ LinearMap.range (homDifferential A B)

@[simp] theorem mem_homSpace (A : RepSpace k Q V) (B : RepSpace k Q W)
    (f : VertexMaps k Q V W) :
    f ∈ homSpace A B ↔
      ∀ (i j : Q) (a : i ⟶ j), (B i j a).comp (f i) = (f j).comp (A i j a) :=
  homDifferential_eq_zero_iff A B f

/-- Direct sums act block-diagonally on the Cartesian product of the vertex spaces. -/
def prod (A : RepSpace k Q V) (B : RepSpace k Q W) :
    RepSpace k Q (fun i ↦ V i × W i) :=
  fun i j a ↦ (A i j a).prodMap (B i j a)

@[simp] theorem prod_apply (A : RepSpace k Q V) (B : RepSpace k Q W)
    (i j : Q) (a : i ⟶ j) :
    A.prod B i j a = (A i j a).prodMap (B i j a) := rfl

instance : SMul (GaugeGroup k Q V) (RepSpace k Q V) where
  smul g A i j a := (g j).toLinearMap.comp ((A i j a).comp (g i).symm.toLinearMap)

/-- Change of bases acts by `g j ∘ A a ∘ (g i)⁻¹`. -/
@[simp] theorem gaugeSmul_apply (g : GaugeGroup k Q V) (A : RepSpace k Q V)
    (i j : Q) (a : i ⟶ j) :
    (g • A) i j a = (g j).toLinearMap.comp ((A i j a).comp (g i).symm.toLinearMap) := rfl

instance : DistribMulAction (GaugeGroup k Q V) (RepSpace k Q V) where
  one_smul _ := RepSpace.ext fun _ _ _ ↦ LinearMap.ext fun _ ↦ rfl
  mul_smul _ _ _ := RepSpace.ext fun _ _ _ ↦ LinearMap.ext fun _ ↦ rfl
  smul_zero g := RepSpace.ext fun i j a ↦ LinearMap.ext fun x ↦ by
    simp only [gaugeSmul_apply, zero_apply, LinearMap.comp_apply, LinearMap.zero_apply,
      map_zero]
  smul_add g A B := RepSpace.ext fun i j a ↦ LinearMap.ext fun x ↦
    map_add (g j) (A i j a ((g i).symm x)) (B i j a ((g i).symm x))

instance : SMulCommClass k (GaugeGroup k Q V) (RepSpace k Q V) where
  smul_comm c g A := RepSpace.ext fun i j a ↦ LinearMap.ext fun x ↦
    (map_smul (g j) c (A i j a ((g i).symm x))).symm

instance : SMulCommClass (GaugeGroup k Q V) k (RepSpace k Q V) :=
  SMulCommClass.symm k (GaugeGroup k Q V) (RepSpace k Q V)

instance [Finite Q] [∀ i j : Q, Finite (i ⟶ j)] [∀ i, FiniteDimensional k (V i)] :
    FiniteDimensional k (RepSpace k Q V) :=
  inferInstanceAs (FiniteDimensional k (∀ i j : Q, (i ⟶ j) → (V i →ₗ[k] V j)))

section Dimension

variable [Fintype Q]
variable [∀ i, FiniteDimensional k (V i)] [∀ i, FiniteDimensional k (W i)]

omit [Quiver Q] in
/-- The vertex term of the Hom complex has the expected dimension. -/
theorem finrank_vertexMaps :
    Module.finrank k (VertexMaps k Q V W) =
      ∑ i, Module.finrank k (V i) * Module.finrank k (W i) := by
  simp only [VertexMaps, Module.finrank_pi_fintype, Module.finrank_linearMap]

variable [∀ i j : Q, Fintype (i ⟶ j)]

/-- The arrow term of the Hom complex has the expected dimension. -/
theorem finrank_arrowMaps :
    Module.finrank k (ArrowMaps k Q V W) =
      ∑ i, ∑ j, Fintype.card (i ⟶ j) *
        (Module.finrank k (V i) * Module.finrank k (W j)) := by
  simp only [ArrowMaps, Module.finrank_pi_fintype, Module.finrank_linearMap,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id]

variable (Q) in
/-- The Euler form on integer dimension vectors; arrows are counted with multiplicity. -/
def eulerForm (d e : Q → ℤ) : ℤ :=
  ∑ i, d i * e i - ∑ i, ∑ j, (Fintype.card (i ⟶ j) : ℤ) * (d i * e j)

/-- Euler pairing as the difference of the dimensions of the two terms of the Hom complex. -/
theorem eulerForm_eq_finrank_vertexMaps_sub_finrank_arrowMaps :
    eulerForm Q (fun i ↦ (Module.finrank k (V i) : ℤ))
      (fun i ↦ (Module.finrank k (W i) : ℤ)) =
      (Module.finrank k (VertexMaps k Q V W) : ℤ) -
        Module.finrank k (ArrowMaps k Q V W) := by
  rw [finrank_vertexMaps, finrank_arrowMaps]
  simp only [eulerForm, Nat.cast_sum, Nat.cast_mul]

/-- The kernel-minus-cokernel Euler identity, DW Lemma 2.1 and equation (6). -/
theorem finrank_homSpace_sub_finrank_extSpace (A : RepSpace k Q V) (B : RepSpace k Q W) :
    (Module.finrank k (homSpace A B) : ℤ) - Module.finrank k (extSpace A B) =
      eulerForm Q (fun i ↦ (Module.finrank k (V i) : ℤ))
        (fun i ↦ (Module.finrank k (W i) : ℤ)) := by
  rw [eulerForm_eq_finrank_vertexMaps_sub_finrank_arrowMaps]
  have hr := (homDifferential A B).finrank_range_add_finrank_ker
  have hc := (homDifferential A B).range.finrank_quotient_add_finrank
  change (Module.finrank k (LinearMap.ker (homDifferential A B)) : ℤ) -
    Module.finrank k (ArrowMaps k Q V W ⧸ LinearMap.range (homDifferential A B)) = _
  lia

/-- At Euler pairing zero, vanishing of morphisms is equivalent to vanishing of extensions. -/
theorem homSpace_eq_bot_iff_subsingleton_extSpace (A : RepSpace k Q V)
    (B : RepSpace k Q W)
    (h : eulerForm Q (fun i ↦ (Module.finrank k (V i) : ℤ))
      (fun i ↦ (Module.finrank k (W i) : ℤ)) = 0) :
    homSpace A B = ⊥ ↔ Subsingleton (extSpace A B) := by
  have he := finrank_homSpace_sub_finrank_extSpace A B
  rw [h] at he
  rw [← Submodule.finrank_eq_zero, ← Module.finrank_zero_iff (R := k)]
  lia

end Dimension

end RepSpace
end Quiver
