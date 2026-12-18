/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.UniversalProjectiveEvaluation
import Mathlib.Tactic
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableDecomposition

/-! # Fullness of Hom from the actual perpendicular generator -/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

namespace Quiver.RepSpace.Reduction

variable {k Q : Type} [Field k] [Quiver.{0} Q]
variable [Finite Q] [∀ i j : Q, Finite (i ⟶ j)] [DecidableEq Q]
variable {e : Q → ℕ} (E : CoordRep k Q e) (T : ∀ v, UniversalProjectiveExtension E v)

local instance generatorHomSMul {b : Q → ℕ} (B : CoordRep k Q b) :
    SMul (representationEndAlgebra (fixedPerpendicularGenerator E T))ᵐᵒᵖ
      (homSpace (fixedPerpendicularGenerator E T) B) :=
  (representationEndHomModule (fixedPerpendicularGenerator E T) B).toSMul

/-- An actual corner morphism Q_w to Q_v becomes an endomorphism of their fixed sum. -/
def generatorBlockEnd (v w : Q) (f : homSpace (T w).total (T v).total) :
    (representationEndAlgebra (fixedPerpendicularGenerator E T))ᵐᵒᵖ :=
  MulOpposite.op ((representationEndHomEquiv _).symm
    (homComp (sumHomInclusion (fun v ↦ (T v).total) v)
      (homComp f (sumHomProjection (fun v ↦ (T v).total) w))))

theorem generatorBlockEnd_components (v w : Q) (f : homSpace (T w).total (T v).total)
    {b : Q → ℕ} (B : CoordRep k Q b)
    (hH : Subsingleton (homSpace E B)) (hExt : Subsingleton (extSpace E B))
    (g : homSpace (fixedPerpendicularGenerator E T) B) :
    generatorComponents E T B hH hExt (generatorBlockEnd E T v w f • g :
      homSpace (fixedPerpendicularGenerator E T) B) =
      Pi.single w ((homComp g (sumHomInclusion (fun v ↦ (T v).total) v)).val w
        (f.val w (T w).generatorVector)) := by
  funext u
  rw [generatorComponents_apply]
  change g.val u (Pi.single v (f.val u
    ((Pi.single u (T u).generatorVector : ∀ t, Fin ((T t).q u) → k) w))) = _
  by_cases hu : u = w
  · subst u
    simp
  · simp [hu, Ne.symm hu]

/-- Corner projections retain exactly one of the target-vector coordinates. -/
theorem generatorProjection_components (v : Q) {b : Q → ℕ} (B : CoordRep k Q b)
    (hH : Subsingleton (homSpace E B)) (hExt : Subsingleton (extSpace E B))
    (g : homSpace (fixedPerpendicularGenerator E T) B) :
    generatorComponents E T B hH hExt
      (generatorBlockEnd E T v v (homSpaceId (T v).total) • g :
        homSpace (fixedPerpendicularGenerator E T) B) =
        Pi.single v (generatorComponents E T B hH hExt g v) := by
  rw [generatorBlockEnd_components]
  rfl

/-- Every old arrow is induced by an actual map between the universal projectives.
The same corner endomorphism works for every perpendicular target. -/
theorem exists_generatorArrowEnd
    (hT : ∀ v, Subsingleton (homSpace E (T v).total) ∧
      Subsingleton (extSpace E (T v).total)) (v w : Q) (c : v ⟶ w) :
    ∃ a : (representationEndAlgebra (fixedPerpendicularGenerator E T))ᵐᵒᵖ,
      ∀ (b : Q → ℕ) (B : CoordRep k Q b)
        (hH : Subsingleton (homSpace E B)) (hExt : Subsingleton (extSpace E B))
        (g : homSpace (fixedPerpendicularGenerator E T) B),
        generatorComponents E T B hH hExt (a • g : homSpace (fixedPerpendicularGenerator E T) B) =
          Pi.single w (B v w c (generatorComponents E T B hH hExt g v)) := by
  obtain ⟨f, hf⟩ := (T w).exists_hom_generatorVector (T v).total (hT v).1 (hT v).2
    ((T v).total v w c (T v).generatorVector)
  refine ⟨generatorBlockEnd E T v w f, ?_⟩
  intro b B hH hExt g
  rw [generatorBlockEnd_components, hf]
  congr 1
  exact (LinearMap.congr_fun
    ((mem_homSpace _ _ _).mp
      (homComp g (sumHomInclusion (fun v ↦ (T v).total) v)).property v w c)
    (T v).generatorVector).symm

omit [DecidableEq Q] in
/-- Every module map over the actual opposite endomorphism algebra is postcomposition
by a representation morphism. The old arrows, not numerical dimensions, enforce naturality. -/
theorem homModuleMap_surjective_of_perp
    (hT : ∀ v, Subsingleton (homSpace E (T v).total) ∧
      Subsingleton (extSpace E (T v).total))
    {a b : Q → ℕ} (A : CoordRep k Q a) (B : CoordRep k Q b)
    (hAH : Subsingleton (homSpace E A)) (hAE : Subsingleton (extSpace E A))
    (hBH : Subsingleton (homSpace E B)) (hBE : Subsingleton (extSpace E B)) :
    Function.Surjective (fun f : homSpace A B ↦ homModuleMap (fixedPerpendicularGenerator E T) f) :=
  by
  classical
  intro F
  let HA := generatorComponents E T A hAH hAE
  let HB := generatorComponents E T B hBH hBE
  let L : (∀ v, Fin (a v) → k) →ₗ[k] ∀ v, Fin (b v) → k :=
    HB.toLinearMap.comp ((homModuleLinear E T A B F).comp HA.symm.toLinearMap)
  have hL (x : ∀ v, Fin (a v) → k) : L x = HB (F (HA.symm x)) := rfl
  have hproj (x : ∀ v, Fin (a v) → k) (v : Q) :
      L (Pi.single v (x v)) = Pi.single v (L x v) := by
    let p := generatorBlockEnd E T v v (homSpaceId (T v).total)
    have hA := generatorProjection_components E T v A hAH hAE (HA.symm x)
    have hB := generatorProjection_components E T v B hBH hBE (F (HA.symm x))
    have hp : HA.symm (Pi.single v (x v)) =
        (p • HA.symm x : homSpace (fixedPerpendicularGenerator E T) A) := by
      apply HA.injective
      simpa only [HA, p, LinearEquiv.apply_symm_apply] using hA.symm
    rw [hL, hp, F.map_smul]
    exact hB
  let f (v : Q) : (Fin (a v) → k) →ₗ[k] (Fin (b v) → k) :=
    (LinearMap.proj v).comp (L.comp (LinearMap.single k (fun v ↦ Fin (a v) → k) v))
  have hf (v : Q) (x : Fin (a v) → k) : f v x = L (Pi.single v x) v := rfl
  have hvalue (x : ∀ v, Fin (a v) → k) (v : Q) : f v (x v) = L x v := by
    rw [hf]
    have hh := congrFun (hproj x v) v
    simpa only [Pi.single_eq_same] using hh
  have hcomm (v w : Q) (c : v ⟶ w) (x : Fin (a v) → k) :
      B v w c (f v x) = f w (A v w c x) := by
    obtain ⟨r, hr⟩ := exists_generatorArrowEnd E T hT v w c
    let y : ∀ v, Fin (a v) → k := Pi.single v x
    have hA := hr a A hAH hAE (HA.symm y)
    have hB := hr b B hBH hBE (F (HA.symm y))
    have hp : HA.symm (Pi.single w (A v w c x)) =
        (r • HA.symm y : homSpace (fixedPerpendicularGenerator E T) A) := by
      apply HA.injective
      simpa only [HA, LinearEquiv.apply_symm_apply, y, Pi.single_eq_same] using hA.symm
    have he : L (Pi.single w (A v w c x)) = Pi.single w (B v w c (L y v)) := by
      rw [hL, hp, F.map_smul]
      exact hB
    have hh := congrFun he w
    simpa only [y, Pi.single_eq_same, ← hf] using hh.symm
  let g : homSpace A B := ⟨f, (mem_homSpace _ _ _).mpr fun v w c ↦ LinearMap.ext (hcomm v w c)⟩
  refine ⟨g, LinearMap.ext fun h ↦ HB.injective (funext fun v ↦ ?_)⟩
  change (homComp g h).val v (Pi.single v (T v).generatorVector) = HB (F h) v
  rw [homComp_apply]
  change f v (HA h v) = HB (F h) v
  rw [hvalue, hL, LinearEquiv.symm_apply_apply]

end Quiver.RepSpace.Reduction
