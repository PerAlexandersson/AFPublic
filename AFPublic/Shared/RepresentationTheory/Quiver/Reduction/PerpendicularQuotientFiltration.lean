/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularComplementCoordinates
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.ExtFamilyFiltration
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.FilteredDeterminantComparison
import Mathlib.Tactic

/-! # Strict filtration of the actual complementary differential -/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

namespace Quiver.RepSpace.Reduction

attribute [local instance] Fintype.ofFinite

variable {k Q : Type} [Field k] [Finite Q] [Quiver.{0} Q]
variable [∀ i j : Q, Finite (i ⟶ j)]
variable {e : Q → ℕ} {E : CoordRep k Q e} {T : ∀ v, UniversalProjectiveExtension E v}

namespace PerpendicularBasicPresentation

variable (P : PerpendicularBasicPresentation E T)
variable (hT : ∀ v, Subsingleton (homSpace E (T v).total) ∧
  Subsingleton (extSpace E (T v).total)) {height : Q → ℕ} (hQ : IsAcyclicBy height)

/-- Project the variable old differential to the complementary image coordinates. -/
def quotientPerturbation (x y : P.Vertex → ℕ)
    (X : ArrowMaps k P.Vertex (fun i ↦ Fin (x i) → k) (fun i ↦ Fin (x i) → k))
    (Y : ArrowMaps k P.Vertex (fun i ↦ Fin (y i) → k) (fun i ↦ Fin (y i) → k)) :
    P.semisimpleComplement hT hQ x y →ₗ[k] P.semisimpleComplement hT hQ x y :=
  (LinearMap.snd k _ _).comp ((P.semisimpleTargetCoordinates hT hQ x y).symm.toLinearMap.comp
    ((homDifferential
      (FiniteExtFamily.cochainLift (P.extFamilyDimensions hT hQ) (P.simpleExtLift hT hQ) x x X)
      (FiniteExtFamily.cochainLift (P.extFamilyDimensions hT hQ)
        (P.simpleExtLift hT hQ) y y Y)).comp
        ((P.semisimpleSourceCoordinates hT hQ x y).toLinearMap.comp (LinearMap.inr k _ _))))

/-- The varying quotient map in fixed, pairwise chosen coordinates. -/
def quotientPerturbationMatrix (x y : P.Vertex → ℕ)
    [DecidableEq (P.ComplementIndex hT hQ x y)]
    (X : ArrowMaps k P.Vertex (fun i ↦ Fin (x i) → k) (fun i ↦ Fin (x i) → k))
    (Y : ArrowMaps k P.Vertex (fun i ↦ Fin (y i) → k) (fun i ↦ Fin (y i) → k)) :
    Matrix (P.ComplementIndex hT hQ x y) (P.ComplementIndex hT hQ x y) k :=
  LinearMap.toMatrix' ((P.complementCoordinates hT hQ x y).toLinearMap.comp
    ((P.quotientPerturbation hT hQ x y X Y).comp
      (P.complementCoordinates hT hQ x y).symm.toLinearMap))

/-- The actual quotient perturbation strictly increases height difference in its fixed basis. -/
theorem quotientPerturbationMatrix_strict {h : P.Vertex → ℕ} (hR : IsAcyclicBy h)
    (x y : P.Vertex → ℕ)
    [DecidableEq (P.ComplementIndex hT hQ x y)]
    (X : ArrowMaps k P.Vertex (fun i ↦ Fin (x i) → k) (fun i ↦ Fin (x i) → k))
    (Y : ArrowMaps k P.Vertex (fun i ↦ Fin (y i) → k) (fun i ↦ Fin (y i) → k))
    (i j : P.ComplementIndex hT hQ x y)
    (hij : (h i.2.1.1 : ℤ) - h i.1.1 ≤ (h j.2.1.1 : ℤ) - h j.1.1) :
    P.quotientPerturbationMatrix hT hQ x y X Y i j = 0 := by
  classical
  let z := (P.complementCoordinates hT hQ x y).symm (Pi.single j 1)
  let f := P.semisimpleSourceCoordinates hT hQ x y (0, z)
  have hf (p : FiniteExtFamily.Copy x) (q : FiniteExtFamily.Copy y)
      (hpq : (h q.1 : ℤ) - h p.1 < (h j.2.1.1 : ℤ) - h j.1.1) (v : Q) :
      vertexBlockEquiv f p q v = 0 := by
    have hoff : p ≠ j.1 ∨ q ≠ j.2.1 := by
      by_cases hp : p = j.1
      · right
        intro hq
        subst p q
        lia
      · exact Or.inl hp
    have hz : z p q = 0 := P.complementCoordinates_single_off_block hT hQ x y j p q hoff
    have hb := P.semisimpleSourceCoordinates_block hT hQ x y 0 z p q
    rw [hz, map_zero] at hb
    change vertexBlockEquiv (P.semisimpleSourceCoordinates hT hQ x y (0, z)) p q = 0 + 0 at hb
    exact congrFun (hb.trans (zero_add 0)) v
  have hd : arrowBlockEquiv (homDifferential
      (FiniteExtFamily.cochainLift (P.extFamilyDimensions hT hQ) (P.simpleExtLift hT hQ) x x X)
      (FiniteExtFamily.cochainLift (P.extFamilyDimensions hT hQ) (P.simpleExtLift hT hQ) y y Y)
        f) i.1 i.2.1 = 0 := by
    funext v w b
    exact FiniteExtFamily.perturbation_strictly_increasing
      (P.extFamilyDimensions hT hQ) (P.simpleExtLift hT hQ) hR x y
      ((h j.2.1.1 : ℤ) - h j.1.1) X Y f hf i.1 i.2.1 hij v w b
  have hzero : (P.quotientPerturbation hT hQ x y X Y z) i.1 i.2.1 = 0 :=
    P.semisimpleTargetCoordinates_symm_right_zero hT hQ x y _ i.1 i.2.1 hd
  exact P.complementCoordinates_zero_block hT hQ x y
    (P.quotientPerturbation hT hQ x y X Y z) i.1 i.2.1 hzero i.2.2

/-- The actual complementary matrix has determinant one for every independently varying pair. -/
theorem quotientPerturbationMatrix_det {h : P.Vertex → ℕ} (hR : IsAcyclicBy h)
    (x y : P.Vertex → ℕ)
    [DecidableEq (P.ComplementIndex hT hQ x y)]
    (X : ArrowMaps k P.Vertex (fun i ↦ Fin (x i) → k) (fun i ↦ Fin (x i) → k))
    (Y : ArrowMaps k P.Vertex (fun i ↦ Fin (y i) → k) (fun i ↦ Fin (y i) → k)) :
    (1 + P.quotientPerturbationMatrix hT hQ x y X Y).det = 1 := by
  classical
  rw [Matrix.det_add_strictly_increasing 1 (P.quotientPerturbationMatrix hT hQ x y X Y)
    (fun i ↦ (h i.2.1.1 : ℤ) - h i.1.1)]
  · exact Matrix.det_one
  · intro i j hij
    have hne : i ≠ j := fun he ↦ hij (congrArg (fun i ↦ (h i.2.1.1 : ℤ) - h i.1.1) he)
    simp [hne]
  · exact P.quotientPerturbationMatrix_strict hT hQ hR x y X Y

end PerpendicularBasicPresentation

end Quiver.RepSpace.Reduction
