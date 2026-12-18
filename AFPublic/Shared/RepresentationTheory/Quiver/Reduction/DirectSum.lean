/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.RepSpace
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.EulerBookkeeping
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic

/-!
# Finite direct sums and the coordinate Hom complex

## Main declarations

* `piRep`: a finite direct sum in the coordinate model.
* `homSpacePiEquiv`: morphisms into a direct sum, block by block.
* `finrank_homSpace_pi`, `finrank_extSpace_pi`: target additivity of Hom and Ext.

Source: companion `reduction-theorem-2`, vanishing across a cut of the local Ext quiver.
Finite products are direct sums; the extension calculation uses the Euler identity.
-/

@[expose] public section

noncomputable section

namespace Quiver.RepSpace.Reduction

universe u v w t t' s

variable {k : Type u} [Field k] {Q : Type v} [Quiver.{w} Q]
variable {I : Type s}
variable {V : Q → Type t} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
variable {W : I → Q → Type t'}
variable [∀ a i, AddCommGroup (W a i)] [∀ a i, Module k (W a i)]

/-- The arrow maps of the finite direct sum, expressed on products. -/
def piRep (B : ∀ a, RepSpace k Q (W a)) : RepSpace k Q (fun i ↦ ∀ a, W a i) :=
  fun i j e ↦ LinearMap.pi fun a ↦ (B a i j e).comp (LinearMap.proj a)

/-- Splitting a morphism to a product into its components. -/
def homSpacePiEquiv (A : RepSpace k Q V) (B : ∀ a, RepSpace k Q (W a)) :
    homSpace A (piRep B) ≃ₗ[k] ∀ a, homSpace A (B a) where
  toFun f a := ⟨fun i ↦ (LinearMap.proj a).comp (f.val i), by
    rw [mem_homSpace]
    intro i j e
    ext x
    have h := LinearMap.congr_fun ((mem_homSpace A (piRep B) _).mp f.property i j e) x
    exact congrFun h a⟩
  invFun f := ⟨fun i ↦ LinearMap.pi fun a ↦ (f a).val i, by
    rw [mem_homSpace]
    intro i j e
    ext x a
    exact LinearMap.congr_fun ((mem_homSpace A (B a) _).mp (f a).property i j e) x⟩
  left_inv f := by ext i x a; rfl
  right_inv f := by ext a i x; rfl
  map_add' f g := by ext a i x; rfl
  map_smul' c f := by ext a i x; rfl

variable [Fintype I]

/-- Splitting a morphism from a finite direct sum into its restrictions. -/
def homSpacePiSourceEquiv [DecidableEq I] (B : ∀ a, RepSpace k Q (W a)) (A : RepSpace k Q V) :
    homSpace (piRep B) A ≃ₗ[k] ∀ a, homSpace (B a) A where
  toFun f a := ⟨fun i ↦ (f.val i).comp (LinearMap.single k (fun a ↦ W a i) a), by
    rw [mem_homSpace]
    intro i j e
    ext x
    have h := LinearMap.congr_fun
      ((mem_homSpace (piRep B) A _).mp f.property i j e) (Pi.single a x)
    have hb : (piRep B i j e) (Pi.single a x) =
        Pi.single a ((B a i j e) x) := by
      funext b
      by_cases hab : b = a
      · subst b; simp [piRep]
      · simp [piRep, hab]
    simp only [LinearMap.comp_apply] at h ⊢
    rw [hb] at h
    exact h⟩
  invFun f := ⟨fun i ↦ ∑ a, ((f a).val i).comp (LinearMap.proj a), by
    rw [mem_homSpace]
    intro i j e
    refine LinearMap.ext fun x ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
    exact Finset.sum_congr rfl fun a _ ↦
      LinearMap.congr_fun ((mem_homSpace (B a) A _).mp (f a).property i j e) (x a)⟩
  left_inv f := by
    refine Subtype.ext (funext fun i ↦ ?_)
    ext x
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
      LinearMap.single_apply, ← map_sum, Finset.univ_sum_single]
  right_inv f := by
    ext a i x
    exact LinearMap.lsum_piSingle k (fun a ↦ W a i) k (fun a ↦ (f a).val i) a x
  map_add' f g := by ext a i x; rfl
  map_smul' c f := by ext a i x; rfl

variable [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]
variable [∀ i, FiniteDimensional k (V i)] [∀ a i, FiniteDimensional k (W a i)]

omit [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] in
/-- Hom dimensions add over a finite target direct sum. -/
theorem finrank_homSpace_pi [Finite Q] (A : RepSpace k Q V) (B : ∀ a, RepSpace k Q (W a)) :
    Module.finrank k (homSpace A (piRep B)) =
      ∑ a, Module.finrank k (homSpace A (B a)) := by
  rw [(homSpacePiEquiv A B).finrank_eq, Module.finrank_pi_fintype]

omit [∀ i, FiniteDimensional k (V i)] in
/-- Euler pairings add over a finite target direct sum. -/
theorem eulerForm_pi_right :
    eulerForm Q (fun i ↦ (Module.finrank k (V i) : ℤ))
        (fun i ↦ (Module.finrank k (∀ a, W a i) : ℤ)) =
      ∑ a, eulerForm Q (fun i ↦ (Module.finrank k (V i) : ℤ))
        (fun i ↦ (Module.finrank k (W a i) : ℤ)) := by
  simpa only [Module.finrank_pi_fintype, Nat.cast_sum] using
    eulerForm_sum_right (fun i ↦ (Module.finrank k (V i) : ℤ))
      (fun a i ↦ (Module.finrank k (W a i) : ℤ))

omit [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] in
/-- Ext dimensions add over a finite target direct sum. -/
theorem finrank_extSpace_pi [Finite Q] [∀ i j : Q, Finite (i ⟶ j)]
    (A : RepSpace k Q V) (B : ∀ a, RepSpace k Q (W a)) :
    Module.finrank k (extSpace A (piRep B)) =
      ∑ a, Module.finrank k (extSpace A (B a)) := by
  let _ : Fintype Q := Fintype.ofFinite Q
  let _ : ∀ i j : Q, Fintype (i ⟶ j) := fun i j ↦ Fintype.ofFinite _
  have h := finrank_homSpace_sub_finrank_extSpace A (piRep B)
  rw [finrank_homSpace_pi, eulerForm_pi_right] at h
  have hs := congrArg (fun f : I → ℤ ↦ ∑ a, f a)
    (funext fun a ↦ finrank_homSpace_sub_finrank_extSpace A (B a))
  simp only [Finset.sum_sub_distrib, ← Nat.cast_sum] at h hs
  have he : (Module.finrank k (extSpace A (piRep B)) : ℤ) =
      (∑ a, Module.finrank k (extSpace A (B a)) : ℕ) := by linarith
  exact_mod_cast he

omit [Fintype I] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] in
/-- In particular, vanishing on every block implies vanishing on the direct sum. -/
theorem subsingleton_extSpace_pi [Finite I] [Finite Q]
    [∀ i j : Q, Finite (i ⟶ j)] (A : RepSpace k Q V) (B : ∀ a, RepSpace k Q (W a))
    (h : ∀ a, Subsingleton (extSpace A (B a))) :
    Subsingleton (extSpace A (piRep B)) := by
  let _ : Fintype I := Fintype.ofFinite I
  apply (Module.finrank_zero_iff (R := k)).mp
  rw [finrank_extSpace_pi]
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  let := h a
  exact Module.finrank_zero_of_subsingleton

omit [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] in
/-- Hom dimensions add over a finite source direct sum. -/
theorem finrank_homSpace_pi_source [Finite Q]
    (B : ∀ a, RepSpace k Q (W a)) (A : RepSpace k Q V) :
    Module.finrank k (homSpace (piRep B) A) =
      ∑ a, Module.finrank k (homSpace (B a) A) := by
  classical
  rw [(homSpacePiSourceEquiv B A).finrank_eq, Module.finrank_pi_fintype]

omit [∀ i, FiniteDimensional k (V i)] in
/-- Euler pairings add over a finite source direct sum. -/
theorem eulerForm_pi_left :
    eulerForm Q (fun i ↦ (Module.finrank k (∀ a, W a i) : ℤ))
        (fun i ↦ (Module.finrank k (V i) : ℤ)) =
      ∑ a, eulerForm Q (fun i ↦ (Module.finrank k (W a i) : ℤ))
        (fun i ↦ (Module.finrank k (V i) : ℤ)) := by
  simpa only [Module.finrank_pi_fintype, Nat.cast_sum] using
    eulerForm_sum_left (fun a i ↦ (Module.finrank k (W a i) : ℤ))
      (fun i ↦ (Module.finrank k (V i) : ℤ))

omit [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] in
/-- Ext dimensions add over a finite source direct sum. -/
theorem finrank_extSpace_pi_source [Finite Q] [∀ i j : Q, Finite (i ⟶ j)]
    (B : ∀ a, RepSpace k Q (W a)) (A : RepSpace k Q V) :
    Module.finrank k (extSpace (piRep B) A) =
      ∑ a, Module.finrank k (extSpace (B a) A) := by
  let _ : Fintype Q := Fintype.ofFinite Q
  let _ : ∀ i j : Q, Fintype (i ⟶ j) := fun i j ↦ Fintype.ofFinite _
  have h := finrank_homSpace_sub_finrank_extSpace (piRep B) A
  rw [finrank_homSpace_pi_source, eulerForm_pi_left] at h
  have hs := congrArg (fun f : I → ℤ ↦ ∑ a, f a)
    (funext fun a ↦ finrank_homSpace_sub_finrank_extSpace (B a) A)
  simp only [Finset.sum_sub_distrib, ← Nat.cast_sum] at h hs
  have he : (Module.finrank k (extSpace (piRep B) A) : ℤ) =
      (∑ a, Module.finrank k (extSpace (B a) A) : ℕ) := by linarith
  exact_mod_cast he

omit [Fintype I] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]
  [∀ a i, FiniteDimensional k (W a i)] in
/-- Repeating the source and target multiplies Ext dimension by the two multiplicities. -/
theorem finrank_extSpace_repeated [Finite Q] [∀ i j : Q, Finite (i ⟶ j)]
    {X : Q → Type t'} [∀ i, AddCommGroup (X i)] [∀ i, Module k (X i)]
    [∀ i, FiniteDimensional k (X i)] (A : RepSpace k Q V) (B : RepSpace k Q X)
    (m n : ℕ) :
    Module.finrank k (extSpace (piRep (fun _ : Fin m ↦ A))
      (piRep (fun _ : Fin n ↦ B))) = m * n * Module.finrank k (extSpace A B) := by
  rw [finrank_extSpace_pi_source]
  simp only [finrank_extSpace_pi, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_id]
  ring

end Quiver.RepSpace.Reduction
