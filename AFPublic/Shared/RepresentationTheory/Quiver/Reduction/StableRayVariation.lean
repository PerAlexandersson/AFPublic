/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableRaySchofield
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Abel

/-!
# One-entry variations of the copy-indexed Schofield map

Over an infinite field, a change in one source arrow entry can stay in the Schofield
principal open. At the height cut through its target, such a change varies the image
of a single vertex column in just the corresponding arrow copy.
-/

public section

namespace Quiver.RepSpace.Reduction

variable {k : Type*} {Q : Type} [Field k] [Infinite k] [Fintype Q] [Quiver Q]
variable [∀ i j : Q, Fintype (i ⟶ j)] [DecidableEq Q] [∀ i j : Q, DecidableEq (i ⟶ j)]

/-- Varying one source entry preserves the arrow maps outside the height cut and
changes the indicated Schofield column by a nonzero scalar times the chosen arrow column. -/
theorem exists_schofield_column_variation {a b : Q → ℕ} (τ : AIdx a b ≃ VIdx a b)
    (A : CoordRep k Q a) (B : CoordRep k Q b) (ha : schofieldDet τ A B ≠ 0)
    (height : Q → ℕ) (hincr : ∀ i j : Q, (i ⟶ j) → height i < height j)
    (d : ArrowCopy a) (v : Fin (a (arrowCopyVertex d)))
    (y : Fin (b (arrowCopyVertex d)) → k) :
    ∃ (A' : CoordRep k Q a) (ha' : schofieldDet τ A' B ≠ 0) (t : k), t ≠ 0 ∧
      (∀ i j (e : i ⟶ j),
        ¬ (height i < height (arrowCopyVertex d) ∧ height (arrowCopyVertex d) ≤ height j) →
        A i j e = A' i j e) ∧
      schofieldColumnEquiv τ A B ha (Pi.single (⟨arrowCopyVertex d, v⟩ : VertexCopy a) y) -
        schofieldColumnEquiv τ A' B ha'
          (Pi.single (⟨arrowCopyVertex d, v⟩ : VertexCopy a) y) = t • Pi.single d y := by
  let c₀ : RepVar a := ⟨d.1, v, d.2⟩
  let x := arrowCoords a a k A
  let direction : RepVar a → k := Pi.single c₀ 1
  let point (t : k) : RepVar a → k := fun c ↦ x c + t * direction c
  let along (t : k) : CoordRep k Q a := (arrowCoords a a k).symm (point t)
  have hcoords (t : k) : arrowCoords a a k (along t) = point t :=
    (arrowCoords a a k).apply_symm_apply _
  let p : Polynomial k := MvPolynomial.eval₂Hom Polynomial.C
    (fun c ↦ Polynomial.C (x c) + Polynomial.X * Polynomial.C (direction c))
    (schofieldPolyLeft τ B)
  have hpoly (t : k) : p.eval t = schofieldDet τ (along t) B := by
    have hcoeff : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id k :=
      RingHom.ext fun z ↦ by simp [Polynomial.coe_evalRingHom]
    dsimp only [p]
    rw [← eval_schofieldPolyLeft, hcoords, ← Polynomial.coe_evalRingHom,
      MvPolynomial.map_eval₂Hom, hcoeff]
    simp only [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_id, Polynomial.coe_evalRingHom,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, point]
  have hzero : along 0 = A := by
    refine (arrowCoords a a k).injective ?_
    rw [hcoords]
    funext c
    simp [point, x]
  have hp : p ≠ 0 := fun hp ↦ ha (by rw [← hzero, ← hpoly, hp, Polynomial.eval_zero])
  obtain ⟨t, hpt, ht⟩ :=
    (p.eventually_eval_ne_zero_cofinite hp |>.and (Filter.eventually_cofinite_ne 0)).exists
  have ha' : schofieldDet τ (along t) B ≠ 0 := hpoly t ▸ hpt
  have hentry (i j : Q) (e : i ⟶ j) (u : Fin (a i)) (r : Fin (a j)) :
      along t i j e (Pi.single u 1) r =
        A i j e (Pi.single u 1) r + t * direction ⟨⟨i, j, e⟩, r, u⟩ :=
    congrFun (hcoords t) (⟨⟨i, j, e⟩, r, u⟩ : RepVar a)
  refine ⟨along t, ha', t, ht, ?_, ?_⟩
  · intro i j e h
    apply LinearMap.toMatrix'.injective
    refine Matrix.ext fun r u ↦ ?_
    rw [LinearMap.toMatrix'_apply, LinearMap.toMatrix'_apply, hentry]
    have hc : (⟨⟨i, j, e⟩, r, u⟩ : RepVar a) ≠ c₀ := by
      intro he
      have hj : j = arrowCopyVertex d :=
        congrArg (fun c : RepVar a ↦ c.1.2.1) he
      apply h
      rw [← hj]
      exact ⟨hincr i j e, le_rfl⟩
    simp [direction, Pi.single_eq_of_ne hc]
  · let F : ∀ c : VertexCopy a, Fin (b c.1) → k :=
      Pi.single (⟨arrowCopyVertex d, v⟩ : VertexCopy a) y
    let Y : ∀ c : ArrowCopy a, Fin (b (arrowCopyVertex c)) → k := Pi.single d y
    have hsum (c : ArrowCopy a) :
        ∑ r : Fin (a (arrowCopyVertex c)),
          (t * direction ⟨c.1, r, c.2⟩) • F ⟨arrowCopyVertex c, r⟩ = t • Y c := by
      by_cases hc : c = d
      · subst c
        rw [Finset.sum_eq_single v]
        · simp [c₀, direction, F, Y]
        · intro r _ hr
          have he : (⟨d.1, r, d.2⟩ : RepVar a) ≠ c₀ := by
            intro h
            apply hr
            exact congrArg Prod.fst (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
          simp [direction, Pi.single_eq_of_ne he]
        · simp
      · simp only [Y, Pi.single_eq_of_ne hc, smul_zero]
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        have he : (⟨c.1, r, c.2⟩ : RepVar a) ≠ c₀ := by
          intro h
          exact hc (congrArg (fun z : RepVar a ↦ (⟨z.1, z.2.2⟩ : ArrowCopy a)) h)
        simp [direction, Pi.single_eq_of_ne he]
    change schofieldColumnEquiv τ A B ha F - schofieldColumnEquiv τ (along t) B ha' F = t • Y
    funext c
    obtain ⟨⟨i, j, e⟩, u⟩ := c
    rw [Pi.sub_apply, Pi.smul_apply, schofieldColumnEquiv_apply, schofieldColumnEquiv_apply]
    simp only [hentry, add_smul, Finset.sum_add_distrib, hsum ⟨⟨i, j, e⟩, u⟩]
    abel

end Quiver.RepSpace.Reduction
