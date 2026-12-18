/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.RepresentationEndAlgebra
import Mathlib.Tactic
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularGenerator
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.SupportVanishing
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularProjectives

/-! # The fixed perpendicular generator and its faithful Hom action -/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

namespace Quiver.RepSpace.Reduction

variable {k Q : Type} [Field k] [Quiver.{0} Q]

section Summands

variable {I : Type} {V : I → Q → Type}
variable [∀ t i, AddCommGroup (V t i)] [∀ t i, Module k (V t i)]

/-- Projection onto a fixed summand of the actual product representation. -/
def sumHomProjection (B : ∀ t, RepSpace k Q (V t)) (t : I) : homSpace (piRep B) (B t) :=
  ⟨fun _ ↦ LinearMap.proj t, (mem_homSpace _ _ _).mpr (by intros; rfl)⟩

/-- Inclusion of a fixed summand into the actual product representation. -/
def sumHomInclusion [DecidableEq I] (B : ∀ t, RepSpace k Q (V t)) (t : I) :
    homSpace (B t) (piRep B) :=
  ⟨fun i ↦ LinearMap.single k (fun t ↦ V t i) t, by
    rw [mem_homSpace]
    intro i j c
    refine LinearMap.ext fun x ↦ funext fun s ↦ ?_
    by_cases h : s = t
    · subst s
      simp [piRep]
    · simp [piRep, h]⟩

@[simp] theorem sumHomProjection_apply (B : ∀ t, RepSpace k Q (V t))
    (t : I) (i : Q) (x : ∀ t, V t i) : (sumHomProjection B t).val i x = x t := rfl

@[simp] theorem sumHomInclusion_apply [DecidableEq I] (B : ∀ t, RepSpace k Q (V t))
    (t : I) (i : Q) (x : V t i) :
    (sumHomInclusion B t).val i x = Pi.single t x := rfl

end Summands

variable [Finite Q] [∀ i j : Q, Finite (i ⟶ j)]
variable {e : Q → ℕ} (E : CoordRep k Q e) (T : ∀ v, UniversalProjectiveExtension E v)

/-- The fixed generator has one copy of each universal projective, independently of target. -/
def fixedPerpendicularGenerator :
    RepSpace k Q (fun i ↦ ∀ v, Fin ((T v).q i) → k) := piRep (fun v ↦ (T v).total)

/-- The fixed generator is an actual perpendicular object. -/
theorem fixedPerpendicularGenerator_perp
    (hT : ∀ v, Subsingleton (homSpace E (T v).total) ∧
      Subsingleton (extSpace E (T v).total)) :
    Subsingleton (homSpace E (fixedPerpendicularGenerator E T)) ∧
      Subsingleton (extSpace E (fixedPerpendicularGenerator E T)) := by
  classical
  let _ : Fintype Q := Fintype.ofFinite Q
  have hH : Subsingleton (homSpace E (fixedPerpendicularGenerator E T)) := by
    let _ (v : Q) := (hT v).1
    exact (homSpacePiEquiv E (fun v ↦ (T v).total)).injective.subsingleton
  refine ⟨hH, ?_⟩
  apply (Module.finrank_zero_iff (R := k)).mp
  rw [fixedPerpendicularGenerator, finrank_extSpace_pi]
  refine Finset.sum_eq_zero fun v _ ↦ ?_
  let _ := (hT v).2
  exact Module.finrank_zero_of_subsingleton

/-- Projectivity holds relative to every actual perpendicular target. -/
theorem fixedPerpendicularGenerator_projective {height : Q → ℕ} (hQ : IsAcyclicBy height)
    {b : Q → ℕ} (B : CoordRep k Q b)
    (hH : Subsingleton (homSpace E B)) (hExt : Subsingleton (extSpace E B)) :
    Subsingleton (extSpace (fixedPerpendicularGenerator E T) B) := by
  classical
  let _ : Fintype Q := Fintype.ofFinite Q
  apply (Module.finrank_zero_iff (R := k)).mp
  rw [fixedPerpendicularGenerator, finrank_extSpace_pi_source]
  refine Finset.sum_eq_zero fun v _ ↦ ?_
  let _ (i : Q) : Finite (Path v i) := finite_paths_of_height hQ v i
  let _ := (T v).ext_subsingleton B hH hExt
  exact Module.finrank_zero_of_subsingleton

/-- All actual morphisms from a perpendicular object are detected by the fixed generator. -/
theorem homModuleMap_injective_of_perp {a b : Q → ℕ}
    (A : CoordRep k Q a) (B : CoordRep k Q b)
    (hH : Subsingleton (homSpace E A)) (hExt : Subsingleton (extSpace E A)) :
    Function.Injective (fun f : homSpace A B ↦ homModuleMap (fixedPerpendicularGenerator E T) f) :=
  by
  classical
  intro f g hfg
  refine Subtype.ext (funext fun v ↦ LinearMap.ext fun x ↦ ?_)
  obtain ⟨h, hh⟩ := (T v).exists_hom_generatorVector A hH hExt x
  let h' := homComp h (sumHomProjection (fun v ↦ (T v).total) v)
  have he := congrArg (fun F ↦ (F h').val v (Pi.single v (T v).generatorVector)) hfg
  simpa only [h', homModuleMap_apply, homComp_apply, sumHomProjection_apply,
    Pi.single_eq_same, hh] using he

end Quiver.RepSpace.Reduction
