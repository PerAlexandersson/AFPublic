/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularProjectiveCoordinates
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.IntegralPathBasis
import Mathlib.Tactic
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularPathPresentation

/-!
# The actual integral dimension map preserves the Euler pairing

## Main declarations

* `PerpendicularBasicPresentation.transportDimension_projectiveObject`: projective dimensions.
* `PerpendicularBasicPresentation.simpleDimensionMapZ_pathDimensionZ`: their actual old images.
* `PerpendicularBasicPresentation.simpleDimensionMapZ_euler_isometry`: the full integral isometry.

Source: companion revision 6b849680, `models-proposition-1`, dimension-lattice paragraph.
We expand in the proved integral projective basis and use actual projective Hom evaluations.
-/

public section

noncomputable section

namespace Quiver.RepSpace.Reduction

open CategoryTheory TauCeti
open scoped ModuleCat.Algebra

attribute [local instance] Fintype.ofFinite

variable {k Q : Type} [Field k] [Finite Q] [Quiver.{0} Q]
variable [∀ i j : Q, Finite (i ⟶ j)]
variable {e : Q → ℕ} {E : CoordRep k Q e} {T : ∀ v, UniversalProjectiveExtension E v}

namespace PerpendicularBasicPresentation

variable (P : PerpendicularBasicPresentation E T)
variable (hT : ∀ v, Subsingleton (homSpace E (T v).total) ∧
  Subsingleton (extSpace E (T v).total)) {height : Q → ℕ} (hQ : IsAcyclicBy height)

/-- A projective preimage has the path-count dimensions of the actual new vertex projective. -/
theorem transportDimension_projectiveObject (i : P.Vertex) :
    P.transportDimension hT hQ (P.projectiveObject hT hQ i) =
      fun v ↦ Nat.card (_root_.Quiver.Path i v) := by
  let F := P.perpendicularPathEquivalence hT hQ
  let η := (quiverRepFunctor k P.Vertex).mapIso
    ((forget₂ (FGModuleCat.{0} (pathAlgebra k P.Vertex)) (ModuleCat.{0} _)).mapIso
      (F.counitIso.app (vertexProjectiveModuleFG k P.Vertex i)))
  have hd := dimVector_eq_of_iso η
  change P.transportDimension hT hQ (P.projectiveObject hT hQ i) =
    dimVector ((quiverRepFunctor k P.Vertex).obj (vertexProjectiveModuleFG k P.Vertex i).obj) at hd
  rw [vertexProjectiveModuleFG_obj] at hd
  rw [dimVector_eq_of_iso (indecProjModuleIso k P.Vertex i)] at hd
  exact hd.trans (funext fun v ↦ dimVector_indecProjRep (k := k) (Q := P.Vertex) i v)

/-- The actual old projective-preimage dimensions are images of the integral path-count basis. -/
theorem simpleDimensionMapZ_pathDimensionZ (i : P.Vertex) :
    P.simpleDimensionMapZ hT hQ (pathDimensionZ P.Vertex i) =
      fun v ↦ ((P.projectiveObject hT hQ i).dimension v : ℤ) := by
  have h := P.simpleDimensionMapZ_transportDimension hT hQ (P.projectiveObject hT hQ i)
  rwa [P.transportDimension_projectiveObject hT hQ] at h

/-- The actual integral map preserves every Euler pairing. No Ext-comparison provider is used. -/
theorem simpleDimensionMapZ_euler_isometry (x y : P.Vertex → ℤ) :
    eulerForm P.Vertex x y =
      eulerForm Q (P.simpleDimensionMapZ hT hQ x) (P.simpleDimensionMapZ hT hQ y) := by
  classical
  let : Finite (Σ a b : P.Vertex, _root_.Quiver.Path a b) :=
    finite_paths_of_isAcyclic (P.isAcyclic hT hQ)
  let _ (a b : P.Vertex) : Finite (_root_.Quiver.Path a b) :=
    Finite.of_injective (fun p ↦ (⟨a, b, p⟩ : TauCeti.Quiver.TotalPath P.Vertex)) (by
      intro p q hpq
      exact eq_of_heq (Sigma.mk.inj_iff.mp (eq_of_heq (Sigma.mk.inj_iff.mp hpq).2)).2)
  have hC (i : P.Vertex) : eulerForm P.Vertex (pathDimensionZ P.Vertex i) y =
      eulerForm Q (P.simpleDimensionMapZ hT hQ (pathDimensionZ P.Vertex i))
        (P.simpleDimensionMapZ hT hQ y) := by
    rw [eulerForm_pathDimensionZ_left, P.simpleDimensionMapZ_pathDimensionZ hT hQ,
      P.projectiveObject_euler_simpleDimensionMapZ hT hQ]
  have hx : x = ∑ i, eulerForm P.Vertex x (Pi.single i 1) • pathDimensionZ P.Vertex i := by
    ext v
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
      congrFun (pathDimensionZ_expansion x) v
  have hC' (i : P.Vertex) : TauCeti.eulerForm P.Vertex (pathDimensionZ P.Vertex i) y =
      TauCeti.eulerForm Q (P.simpleDimensionMapZ hT hQ (pathDimensionZ P.Vertex i))
        (P.simpleDimensionMapZ hT hQ y) := by
    simpa only [tauCeti_eulerForm_eq] using hC i
  have hDx : P.simpleDimensionMapZ hT hQ x =
      ∑ i, eulerForm P.Vertex x (Pi.single i 1) •
        P.simpleDimensionMapZ hT hQ (pathDimensionZ P.Vertex i) := by
    conv_lhs => rw [hx]
    simp only [map_sum, map_zsmul]
  rw [← tauCeti_eulerForm_eq, ← tauCeti_eulerForm_eq]
  conv_lhs => rw [hx]
  conv_rhs => rw [hDx]
  simp only [map_sum, map_zsmul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  simp_rw [hC']

end PerpendicularBasicPresentation

end Quiver.RepSpace.Reduction
