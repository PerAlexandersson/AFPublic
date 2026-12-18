/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableRaySchofield
import AFPublic.Shared.RepresentationTheory.Quiver.SchofieldDeterminant.Characters
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.Polynomial.Roots

/-!
# Polynomial inverse Schofield entries along a height cut

Scaling the source spaces above a cut rescales only the crossing arrows. A
polynomial that represents an inverse entry on the Schofield principal open
has the same value after setting these arrows to zero, provided the entry's
input copy is based below the cut.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

namespace Quiver.RepSpace.Reduction

variable {k : Type*} {Q : Type} [Field k] [Quiver Q]

private def cutUnit (height : Q → ℕ) (n : ℕ) (t : kˣ) (i : Q) : kˣ :=
  if height i < n then 1 else t

private def cutFactor (height : Q → ℕ) (n : ℕ) (t : k) (i j : Q) : k :=
  if height i < n ∧ n ≤ height j then t else 1

private def scaleCut {a : Q → ℕ} (height : Q → ℕ) (n : ℕ) (t : k)
    (A : CoordRep k Q a) : CoordRep k Q a :=
  fun i j e ↦ cutFactor height n t i j • A i j e

private theorem cutFactor_mul_invUnit (height : Q → ℕ)
    (hincr : ∀ i j : Q, (i ⟶ j) → height i < height j) (n : ℕ) (t : kˣ)
    (i j : Q) (e : i ⟶ j) :
    cutFactor height n (t : k) i j * (↑(cutUnit height n t j)⁻¹ : k) =
      (↑(cutUnit height n t i)⁻¹ : k) := by
  by_cases hi : height i < n
  · by_cases hj : n ≤ height j
    · simp [cutFactor, cutUnit, hi, hj, Nat.not_lt_of_ge hj]
    · simp [cutFactor, cutUnit, hi, hj, Nat.lt_of_not_ge hj]
  · have hj : ¬ height j < n := fun h ↦ hi ((hincr i j e).trans h)
    simp [cutFactor, cutUnit, hi, hj]

private theorem scaleCut_eq_gauge {a : Q → ℕ} (height : Q → ℕ)
    (hincr : ∀ i j : Q, (i ⟶ j) → height i < height j) (n : ℕ) (t : kˣ)
    (A : CoordRep k Q a) :
    scaleCut height n (t : k) A =
      (fun i ↦ LinearEquiv.smulOfUnit (cutUnit height n t i) :
        GaugeGroup k Q (fun i ↦ Fin (a i) → k)) • A := by
  refine RepSpace.ext fun i j e ↦ LinearMap.ext fun x ↦ ?_
  change cutFactor height n (t : k) i j • A i j e x =
    (↑(cutUnit height n t j) : k) • A i j e ((↑(cutUnit height n t i)⁻¹ : k) • x)
  rw [map_smul, smul_smul, ← cutFactor_mul_invUnit height hincr n t i j e]
  rw [← mul_assoc, mul_comm (↑(cutUnit height n t j) : k), Units.mul_inv_cancel_right]

private theorem eval_scaleCut {a : Q → ℕ} (height : Q → ℕ) (n : ℕ)
    (A : CoordRep k Q a) (p : MvPolynomial (RepVar a) k) :
    ∃ P : Polynomial k, ∀ t : k,
      P.eval t = MvPolynomial.eval (arrowCoords a a k (scaleCut height n t A)) p := by
  let coordinates (v : RepVar a) : Polynomial k :=
    if height v.1.1 < n ∧ n ≤ height v.1.2.1 then
      Polynomial.X * Polynomial.C (arrowCoords a a k A v)
    else Polynomial.C (arrowCoords a a k A v)
  refine ⟨MvPolynomial.eval₂ Polynomial.C coordinates p, fun t ↦ ?_⟩
  rw [MvPolynomial.polynomial_eval_eval₂]
  change MvPolynomial.eval₂Hom _ _ p = MvPolynomial.eval₂Hom _ _ p
  apply MvPolynomial.eval₂Hom_congr
  · ext x
    simp
  · funext v
    rcases v with ⟨⟨i, j, e⟩, r, s⟩
    change (if height i < n ∧ n ≤ height j then
        Polynomial.X * Polynomial.C (A i j e (Pi.single s 1) r)
      else Polynomial.C (A i j e (Pi.single s 1) r)).eval t =
      (cutFactor height n t i j • A i j e) (Pi.single s 1) r
    simp only [cutFactor, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul]
    split <;> simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, one_mul]
  · rfl

variable [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]
variable [DecidableEq Q] [∀ i j : Q, DecidableEq (i ⟶ j)]

private theorem inverse_scaleCut {a b : Q → ℕ} (τ : AIdx a b ≃ VIdx a b)
    (A : CoordRep k Q a) (B : CoordRep k Q b) (ha : schofieldDet τ A B ≠ 0)
    (d : ArrowCopy a) (y : Fin (b (arrowCopyVertex d)) → k)
    (height : Q → ℕ) (hincr : ∀ i j : Q, (i ⟶ j) → height i < height j)
    (n : ℕ) (hd : height d.1.1 < n) (t : kˣ)
    (ht : schofieldDet τ (scaleCut height n (t : k) A) B ≠ 0) :
    (schofieldColumnEquiv τ (scaleCut height n (t : k) A) B ht).symm (Pi.single d y) =
      fun c ↦ (↑(cutUnit height n t c.1)⁻¹ : k) •
        (schofieldColumnEquiv τ A B ha).symm (Pi.single d y) c := by
  let Y : ∀ w : ArrowCopy a, Fin (b (arrowCopyVertex w)) → k := Pi.single d y
  let F := (schofieldColumnEquiv τ A B ha).symm Y
  let r (i : Q) : k := ↑(cutUnit height n t i)⁻¹
  change (schofieldColumnEquiv τ (scaleCut height n (t : k) A) B ht).symm Y =
    fun c ↦ r c.1 • F c
  apply (schofieldColumnEquiv τ (scaleCut height n (t : k) A) B ht).injective
  rw [LinearEquiv.apply_symm_apply]
  funext w
  rcases w with ⟨⟨i, j, e⟩, u⟩
  symm
  calc
    schofieldColumnEquiv τ (scaleCut height n (t : k) A) B ht
        (fun c ↦ r c.1 • F c) ⟨⟨i, j, e⟩, u⟩ =
        r i • schofieldColumnEquiv τ A B ha F ⟨⟨i, j, e⟩, u⟩ := by
      rw [schofieldColumnEquiv_apply, schofieldColumnEquiv_apply]
      simp only [scaleCut, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, map_smul,
        smul_sub, Finset.smul_sum, smul_smul]
      congr 1
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      have hr : cutFactor height n (t : k) i j * r j = r i :=
        cutFactor_mul_invUnit height hincr n t i j e
      rw [mul_right_comm (cutFactor height n (t : k) i j), hr]
    _ = r i • Y ⟨⟨i, j, e⟩, u⟩ := by
      dsimp only [F]
      rw [LinearEquiv.apply_symm_apply]
    _ = Y ⟨⟨i, j, e⟩, u⟩ := by
      by_cases h : (⟨⟨i, j, e⟩, u⟩ : ArrowCopy a) = d
      · have hi : height i < n := by
          rw [show i = d.1.1 from congrArg (fun w : ArrowCopy a ↦ w.1.1) h]
          exact hd
        simp [r, cutUnit, hi]
      · simp [Y, Pi.single_eq_of_ne h]

private theorem inverse_eq_eval_cut [Infinite k] {a b : Q → ℕ}
    (τ : AIdx a b ≃ VIdx a b) (B : CoordRep k Q b) (c : VertexCopy a) (d : ArrowCopy a)
    (y : Fin (b (arrowCopyVertex d)) → k) (L : (Fin (b c.1) → k) →ₗ[k] k)
    (p : MvPolynomial (RepVar a) k)
    (hp : ∀ (A : CoordRep k Q a) (h : schofieldDet τ A B ≠ 0),
      MvPolynomial.eval (arrowCoords a a k A) p =
        L ((schofieldColumnEquiv τ A B h).symm (Pi.single d y) c))
    (height : Q → ℕ) (hincr : ∀ i j : Q, (i ⟶ j) → height i < height j)
    (n : ℕ) (hd : height d.1.1 < n) (A : CoordRep k Q a) (ha : schofieldDet τ A B ≠ 0) :
    MvPolynomial.eval (arrowCoords a a k (scaleCut height n 0 A)) p =
      L ((schofieldColumnEquiv τ A B ha).symm (Pi.single d y) c) := by
  obtain ⟨P, hP⟩ := eval_scaleCut height n A p
  let z := L ((schofieldColumnEquiv τ A B ha).symm (Pi.single d y) c)
  have hreg (t : kˣ) : schofieldDet τ (scaleCut height n (t : k) A) B ≠ 0 := by
    rw [scaleCut_eq_gauge height hincr, schofieldDet_smul_left]
    exact mul_ne_zero (Units.ne_zero _) ha
  have hEval (t : kˣ) : P.eval (t : k) = (↑(cutUnit height n t c.1)⁻¹ : k) * z := by
    rw [hP, hp _ (hreg t), inverse_scaleCut τ A B ha d y height hincr n hd t (hreg t),
      map_smul, smul_eq_mul]
  have hPolynomial : (if height c.1 < n then 1 else Polynomial.X) * P =
      Polynomial.C z := by
    refine Polynomial.eq_of_infinite_eval_eq _ _
      ((Set.toFinite ({0} : Set k)).infinite_compl.mono fun x hx ↦ ?_)
    have hx0 : x ≠ 0 := by simpa using hx
    let t := Units.mk0 x hx0
    have h := hEval t
    change P.eval x = _ at h
    change ((if height c.1 < n then 1 else Polynomial.X) * P).eval x = _
    by_cases hc : height c.1 < n
    · simpa [cutUnit, hc] using h
    · rw [cutUnit, ite_eq_right hc] at h
      rw [ite_eq_right hc, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, h,
        ← mul_assoc]
      simpa only [one_mul, t, Units.val_mk0] using congrArg (· * z) t.mul_inv
  rw [← hP]
  change P.eval 0 = z
  by_cases hc : height c.1 < n
  · have h : P = Polynomial.C z := by simpa [hc] using hPolynomial
    simp [h]
  · rw [ite_eq_right hc] at hPolynomial
    have hz : z = 0 := by
      simpa using (congrArg (Polynomial.eval (0 : k)) hPolynomial).symm
    have hp0 : P = 0 := (mul_eq_zero.mp (by simpa [hz] using hPolynomial)).resolve_left
      Polynomial.X_ne_zero
    simp [hp0, hz]

/-- A polynomial inverse entry is independent of the arrows crossing a height cut
when its input copy starts below the cut. -/
public theorem inverse_constant_across_cut [Infinite k] {a b : Q → ℕ}
    (τ : AIdx a b ≃ VIdx a b) (B : CoordRep k Q b) (c : VertexCopy a) (d : ArrowCopy a)
    (y : Fin (b (arrowCopyVertex d)) → k) (L : (Fin (b c.1) → k) →ₗ[k] k)
    (p : MvPolynomial (RepVar a) k)
    (hp : ∀ (A : CoordRep k Q a) (h : schofieldDet τ A B ≠ 0),
      MvPolynomial.eval (arrowCoords a a k A) p =
        L ((schofieldColumnEquiv τ A B h).symm (Pi.single d y) c))
    (height : Q → ℕ) (hincr : ∀ i j : Q, (i ⟶ j) → height i < height j)
    (n : ℕ) (hd : height d.1.1 < n) (A A' : CoordRep k Q a)
    (ha : schofieldDet τ A B ≠ 0) (ha' : schofieldDet τ A' B ≠ 0)
    (he : ∀ i j (e : i ⟶ j), ¬ (height i < n ∧ n ≤ height j) → A i j e = A' i j e) :
    L ((schofieldColumnEquiv τ A B ha).symm (Pi.single d y) c) =
      L ((schofieldColumnEquiv τ A' B ha').symm (Pi.single d y) c) := by
  rw [← inverse_eq_eval_cut τ B c d y L p hp height hincr n hd A ha,
    ← inverse_eq_eval_cut τ B c d y L p hp height hincr n hd A' ha']
  have hcut : scaleCut height n (0 : k) A = scaleCut height n (0 : k) A' := by
    refine RepSpace.ext fun i j e ↦ ?_
    by_cases h : height i < n ∧ n ≤ height j
    · simp [scaleCut, cutFactor, h]
    · simp [scaleCut, cutFactor, h, he i j e h]
  rw [hcut]

end Quiver.RepSpace.Reduction
