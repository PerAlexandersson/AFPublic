/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.FiniteExtFamily
import Mathlib.Tactic

/-! # The two inclusions for the Ext-family Hom-complex comparison -/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

namespace Quiver.RepSpace.Reduction.FiniteExtFamily

variable {k Q R : Type} [Field k] [qQ : Quiver.{0} Q] [finR : Fintype R] [qR : Quiver.{0} R]
variable (d : R → Q → ℕ)
variable (ξ : ∀ i j : R, ((i ⟶ j) → k) →ₗ[k]
  ArrowMaps k Q (fun v ↦ Fin (d i v) → k) (fun v ↦ Fin (d j v) → k))

/-- The degree-one inclusion with independent source and target dimensions. -/
def cochainLift (x y : R → ℕ) :
    ArrowMaps k R (fun i ↦ Fin (x i) → k) (fun i ↦ Fin (y i) → k) →ₗ[k]
      ArrowMaps k Q (Space (k := k) d x) (Space (k := k) d y) := by
  classical
  let L : ArrowMaps k R (fun i ↦ Fin (x i) → k) (fun i ↦ Fin (y i) → k) →ₗ[k]
      (∀ (p : Copy x) (q : Copy y),
        ArrowMaps k Q (fun v ↦ Fin (d p.1 v) → k) (fun v ↦ Fin (d q.1 v) → k)) := {
    toFun η p q := ξ p.1 q.1 (fun a ↦ η p.1 q.1 a (Pi.single p.2 1) q.2)
    map_add' _ _ := by funext p q; exact (ξ p.1 q.1).map_add _ _
    map_smul' c _ := by funext p q; exact (ξ p.1 q.1).map_smul c _ }
  exact arrowBlockEquiv.symm.toLinearMap.comp L

open scoped Classical in
/-- The exact old cochain block of the degree-one inclusion. -/
theorem cochainLift_block (x y : R → ℕ)
    (η : ArrowMaps k R (fun i ↦ Fin (x i) → k) (fun i ↦ Fin (y i) → k))
    (p : Copy x) (q : Copy y) :
    arrowBlockEquiv (cochainLift d ξ x y η) p q =
      ξ p.1 q.1 (fun a ↦ η p.1 q.1 a (Pi.single p.2 1) q.2) := by
  exact congrFun (congrFun (arrowBlockEquiv.apply_symm_apply
    (fun p q ↦ ξ p.1 q.1 (fun a ↦ η p.1 q.1 a (Pi.single p.2 1) q.2))) p) q

omit qR in
open scoped Classical in
/-- The differential at two base points acts separately on every simple-copy pair. -/
theorem base_differential_block (S : ∀ i, CoordRep k Q (d i)) (x y : R → ℕ)
    (f : VertexMaps k Q (Space (k := k) d x) (Space (k := k) d y))
    (p : Copy x) (q : Copy y) :
    arrowBlockEquiv (homDifferential (base d S x) (base d S y) f) p q =
      homDifferential (S p.1) (S q.1) (vertexBlockEquiv f p q) :=
  homDifferential_block (fun p : Copy x ↦ S p.1) (fun q : Copy y ↦ S q.1) f p q

omit [Fintype R] [Quiver Q] [Quiver R]

/-- The degree-zero inclusion is identity on each simple and the given multiplicity map.
Its formula sums only over copies at the same new vertex. -/
def vertexLift (x y : R → ℕ) :
    VertexMaps k R (fun i ↦ Fin (x i) → k) (fun i ↦ Fin (y i) → k) →ₗ[k]
      VertexMaps k Q (Space (k := k) d x) (Space (k := k) d y) where
  toFun f v := {
    toFun z q b := f q.1 (fun r ↦ z ⟨q.1, r⟩ b) q.2
    map_add' z z' := by
      funext q b
      exact congrFun ((f q.1).map_add (fun r ↦ z ⟨q.1, r⟩ b)
        (fun r ↦ z' ⟨q.1, r⟩ b)) q.2
    map_smul' c z := by
      funext q b
      exact congrFun ((f q.1).map_smul c (fun r ↦ z ⟨q.1, r⟩ b)) q.2 }
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The literal finite-copy formula, before taking an old basis coordinate. -/
theorem vertexLift_apply (x y : R → ℕ)
    (f : VertexMaps k R (fun i ↦ Fin (x i) → k) (fun i ↦ Fin (y i) → k))
    (v : Q) (z : Space (k := k) d x v) (q : Copy y) :
    vertexLift d x y f v z q =
      ∑ r : Fin (x q.1), f q.1 (Pi.single r 1) q.2 • z ⟨q.1, r⟩ := by
  funext b
  have hex : (fun r ↦ z ⟨q.1, r⟩ b) =
      ∑ r, (z ⟨q.1, r⟩ b) • (Pi.single r (1 : k)) := by
    simpa only [← Pi.single_smul, smul_eq_mul, mul_one] using
      (Finset.univ_sum_single (fun r ↦ z ⟨q.1, r⟩ b)).symm
  change f q.1 (fun r ↦ z ⟨q.1, r⟩ b) q.2 = _
  rw [hex]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _

/-- At an old basis coordinate the degree-zero inclusion is exactly the new vertex map. -/
theorem vertexLift_apply_coordinate (x y : R → ℕ)
    (f : VertexMaps k R (fun i ↦ Fin (x i) → k) (fun i ↦ Fin (y i) → k))
    (v : Q) (z : Space (k := k) d x v) (i : R) (r : Fin (y i)) (b : Fin (d i v)) :
    vertexLift d x y f v z ⟨i, r⟩ b = f i (fun s ↦ z ⟨i, s⟩ b) r := rfl

include finR

open scoped Classical in
/-- The diagonal simple block is exactly a scalar identity, with the new matrix entry. -/
theorem vertexLift_block_same (x y : R → ℕ)
    (f : VertexMaps k R (fun i ↦ Fin (x i) → k) (fun i ↦ Fin (y i) → k))
    (i : R) (s : Fin (x i)) (r : Fin (y i)) (v : Q) :
    vertexBlockEquiv (vertexLift d x y f) (⟨i, s⟩ : Copy x) (⟨i, r⟩ : Copy y) v =
      f i (Pi.single s 1) r • LinearMap.id := by
  refine LinearMap.ext fun z ↦ funext fun b ↦ ?_
  let Z : Space (k := k) d x v := Pi.single (⟨i, s⟩ : Copy x) z
  change vertexLift d x y f v Z ⟨i, r⟩ b =
    f i (Pi.single s 1) r * z b
  rw [vertexLift_apply_coordinate]
  have hz : (fun t ↦ Z ⟨i, t⟩ b) =
      z b • Pi.single s (1 : k) := by
    ext t
    by_cases hts : t = s
    · subst t
      simp [Z]
    · have hst : (⟨i, t⟩ : Copy x) ≠ ⟨i, s⟩ := fun he ↦ hts (eq_of_heq (Sigma.mk.inj he).2)
      simp [Z, hst, hts]
  rw [hz, map_smul]
  exact mul_comm _ _

open scoped Classical in
/-- Off-diagonal simple blocks of the degree-zero inclusion vanish literally. -/
theorem vertexLift_block_ne (x y : R → ℕ)
    (f : VertexMaps k R (fun i ↦ Fin (x i) → k) (fun i ↦ Fin (y i) → k))
    (p : Copy x) (q : Copy y) (h : p.1 ≠ q.1) (v : Q) :
    vertexBlockEquiv (vertexLift d x y f) p q v = 0 := by
  rcases q with ⟨j, r⟩
  refine LinearMap.ext fun z ↦ funext fun b ↦ ?_
  let Z : Space (k := k) d x v := Pi.single p z
  change vertexLift d x y f v Z ⟨j, r⟩ b = 0
  rw [vertexLift_apply_coordinate]
  have hn (t : Fin (x j)) : (⟨j, t⟩ : Copy x) ≠ p := fun he ↦ h (congrArg Sigma.fst he).symm
  have hz : (fun t ↦ Z ⟨j, t⟩ b) = 0 := by
    ext t
    simp [Z, hn t]
  rw [hz, map_zero]
  rfl

omit [Fintype R] [Quiver Q]

/-- Nonzero old simple dimensions make the degree-zero inclusion faithful on all cochains. -/
theorem vertexLift_injective (hd : ∀ i, d i ≠ 0) (x y : R → ℕ) :
    Function.Injective (vertexLift (k := k) d x y) := by
  classical
  intro f g hfg
  funext i
  refine (Pi.basisFun k (Fin (x i))).ext fun s ↦ ?_
  funext r
  obtain ⟨v, hv⟩ := Function.ne_iff.mp (hd i)
  let b : Fin (d i v) := ⟨0, Nat.pos_of_ne_zero hv⟩
  let z : Space (k := k) d x v := Pi.single (⟨i, s⟩ : Copy x) (Pi.single b 1)
  have h := congrArg (fun F ↦ F v z ⟨i, r⟩ b) hfg
  rw [vertexLift_apply_coordinate, vertexLift_apply_coordinate] at h
  have hz : (fun t ↦ z ⟨i, t⟩ b) = Pi.single s 1 := by
    ext t
    by_cases hts : t = s
    · subst t
      simp [z]
    · have hst : (⟨i, t⟩ : Copy x) ≠ ⟨i, s⟩ := fun he ↦ hts (eq_of_heq (Sigma.mk.inj he).2)
      simp [z, hst, hts]
  rw [hz] at h
  simpa only [Pi.basisFun_apply] using h

include qQ

/-- The degree-zero map is a morphism between the two constant semisimple base points. -/
theorem vertexLift_base_differential (S : ∀ i, CoordRep k Q (d i)) (x y : R → ℕ)
    (f : VertexMaps k R (fun i ↦ Fin (x i) → k) (fun i ↦ Fin (y i) → k)) :
    homDifferential (base d S x) (base d S y) (vertexLift d x y f) = 0 := by
  funext v w a
  refine LinearMap.ext fun z ↦ funext fun q ↦ ?_
  change S q.1 v w a (vertexLift d x y f v z q) -
    vertexLift d x y f w (fun p ↦ S p.1 v w a (z p)) q = 0
  rw [sub_eq_zero, vertexLift_apply, vertexLift_apply, map_sum]
  exact Finset.sum_congr rfl fun r _ ↦ map_smul (S q.1 v w a) _ _

end Quiver.RepSpace.Reduction.FiniteExtFamily
