/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.FintypeOpposite

public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableOneCopy
import AFPublic.Shared.Polynomials.BoundedInterpolation
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.InjectiveStabilization
import AFPublic.Shared.SymmetricFunctions.LittlewoodRichardson.Stretch
import AFPublic.Shared.Combinatorics.LatticePoints.EhrhartDegree
import AFPublic.Shared.Combinatorics.LatticePoints.SimplexGrowth
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Topology.Instances.Rat
import Mathlib.Tactic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Stable-ray degrees from ordinary Hilbert growth

## Main declarations

* `RayGrowthUpperBound`: an eventual polynomial upper bound for a natural-valued ray.
* `RayGrowthUpperBound.prod`: upper bounds multiply and their exponents add.
* `lrStretch_rayGrowthUpperBound`: the hive lattice-point upper bound.
* `lrDim_le_of_rayGrowthUpperBound`: the converse bound from simplex growth.
* `natDegree_le_of_eval_le_ray`: compare a Hilbert polynomial with a Veronese ray.
* `StableRayHilbertInput`: the remaining stable-quotient Hilbert-polynomial input.
* `stable_eulerDegree_le_lrDim_of_hilbertInput`: the comparison on either character ray.
* `stableReciprocalRayDegreeLowerBound_of_hilbertInput`: the stable-ray comparison.

Sources: companion `reciprocal-theorem-1`, `reduction-theorem-2`, and the ordinary
stable-quotient dimension argument in `moduli-theorem-4`; Derksen--Weyman,
arXiv:math/0608288v2, Sections 2--3. The geometric input is stated on complete character
spaces, independently of LR realizations. It requires the stable quotient dimension and
the Hilbert polynomial of a descended ample multiple. Neither that geometry nor DW
spanning is asserted here. Reciprocity is a separate, existing input, and is discharged
from DW spanning in the final theorem. No local-quiver slice is used.

For P2, the same lattice-growth comparison bounds an LR degree by the sum of exponents
of any finite product that eventually dominates its ray. It needs no polynomiality of
LR stretching, exact degree additivity, or two-variable factorization.
-/

@[expose] public section

noncomputable section

namespace Quiver.RepSpace.Reduction

open Filter LittlewoodRichardson Polynomial

/-- An eventual upper bound of degree `d` for a natural-valued ray. -/
def RayGrowthUpperBound (f : ℕ → ℕ) (d : ℕ) : Prop :=
  ∃ C : ℕ, ∀ᶠ n : ℕ in atTop, f n ≤ C * n ^ d

/-- A positive Veronese rescaling preserves a polynomial upper exponent. -/
theorem RayGrowthUpperBound.veronese {f : ℕ → ℕ} {d q : ℕ}
    (h : RayGrowthUpperBound f d) (hq : 0 < q) :
    RayGrowthUpperBound (fun n ↦ f (q * n)) d := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨N, hN⟩ := eventually_atTop.mp hC
  refine ⟨C * q ^ d, eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩⟩
  simpa only [mul_pow, mul_assoc] using hN (q * n) (by nlinarith)

/-- The product of two upper growth bounds has the sum of their exponents. -/
theorem RayGrowthUpperBound.mul {f g : ℕ → ℕ} {d e : ℕ}
    (hf : RayGrowthUpperBound f d) (hg : RayGrowthUpperBound g e) :
    RayGrowthUpperBound (fun n ↦ f n * g n) (d + e) := by
  obtain ⟨C, hC⟩ := hf
  obtain ⟨D, hD⟩ := hg
  refine ⟨C * D, ?_⟩
  filter_upwards [hC, hD] with n hn hm
  exact (Nat.mul_le_mul hn hm).trans_eq (by ring)

/-- Finite products of upper bounds require only the sum of the exponents.
The empty product has exponent zero. -/
theorem RayGrowthUpperBound.prod {I : Type*} (s : Finset I)
    (f : I → ℕ → ℕ) (d : I → ℕ) (h : ∀ i ∈ s, RayGrowthUpperBound (f i) (d i)) :
    RayGrowthUpperBound (fun n ↦ ∏ i ∈ s, f i n) (∑ i ∈ s, d i) := by
  classical
  revert h
  induction s using Finset.induction_on with
  | empty => intro _; exact ⟨1, by simp⟩
  | @insert i s hi ih =>
    intro h
    have hs := ih (fun j hj ↦ h j (Finset.mem_insert_of_mem hj))
    simpa only [Finset.prod_insert hi, Finset.sum_insert hi] using
      (h i (Finset.mem_insert_self i s)).mul hs

/-- The hive model gives the upper exponent `lrDim`, including for empty polytopes. -/
theorem lrStretch_rayGrowthUpperBound (lam mu nu : YoungDiagram) :
    RayGrowthUpperBound (lrStretch lam mu nu) (lrDim lam mu nu) := by
  obtain ⟨C, hC⟩ := (lrPolytopeAt (lrRank lam mu nu) lam mu nu).ehrhart_le
  refine ⟨C, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  have he := ehrhart_lrPolytopeAt (r := lrRank lam mu nu)
    (lam := lam) (μ := mu) (ν := nu) (le_max_left _ _)
    ((le_max_left _ _).trans (le_max_right _ _))
    ((le_max_right _ _).trans (le_max_right _ _)) hn
  rw [← he]
  exact hC n hn

/-- A positive LR ray bounded by degree `d` has hive dimension at most `d`.
Only simplex lattice growth is used in this direction. -/
theorem lrDim_le_of_rayGrowthUpperBound {lam mu nu : YoungDiagram} {d : ℕ}
    (hpos : 0 < lrStretch lam mu nu 1)
    (h : RayGrowthUpperBound (lrStretch lam mu nu) d) : lrDim lam mu nu ≤ d := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨z, hz⟩ := nonempty_intPoints_lrPolytopeAt (r := lrRank lam mu nu)
    (lam := lam) (μ := mu) (ν := nu) (le_max_left _ _)
    ((le_max_left _ _).trans (le_max_right _ _))
    ((le_max_right _ _).trans (le_max_right _ _)) hpos
  apply LatticeCount.finrank_vectorSpan_le_of_encard_dilate_le
    (lrPolytopeAt (lrRank lam mu nu) lam mu nu).convex_toSet ⟨_, hz⟩ (C := C)
  filter_upwards [hC, eventually_ge_atTop 1] with n hn h1
  rw [← ((lrPolytopeAt (lrRank lam mu nu) lam mu nu).finite_intPoints h1).cast_ncard_eq]
  have he := ehrhart_lrPolytopeAt (r := lrRank lam mu nu)
    (lam := lam) (μ := mu) (ν := nu) (le_max_left _ _)
    ((le_max_left _ _).trans (le_max_right _ _))
    ((le_max_right _ _).trans (le_max_right _ _)) h1
  change (((lrPolytopeAt (lrRank lam mu nu) lam mu nu).ehrhart n : ℕ) : ℕ∞) ≤ _
  rw [he]
  exact_mod_cast hn

/-- A nonnegative polynomial dominated by a positive Veronese ray has degree at
most any upper growth exponent for that ray. Eventual hypotheses suffice. -/
theorem natDegree_le_of_eval_le_ray {p : ℚ[X]} {f : ℕ → ℕ} {d q : ℕ}
    (hq : 0 < q) (hf : RayGrowthUpperBound f d)
    (hp : ∀ᶠ n : ℕ in atTop, 0 ≤ p.eval (n : ℚ) ∧ p.eval (n : ℚ) ≤ f (q * n)) :
    p.natDegree ≤ d := by
  obtain ⟨C, hC⟩ := hf.veronese hq
  apply Polynomial.natDegree_le_of_eventually_le (C := (C : ℚ))
  filter_upwards [hp, hC] with n hn hm
  rw [abs_of_nonneg hn.1]
  exact hn.2.trans (by exact_mod_cast hm)

variable {Q : Type} [Fintype Q] [Quiver Q] [∀ i j : Q, Fintype (i ⟶ j)]

/-- The geometric Hilbert input, independent of LR triples and circle reciprocity.
For an actual stable object, a positive Veronese of the complete character spaces
has a nonzero Hilbert polynomial of degree `dim Ext¹(B,B)`. This is the ordinary
stable-quotient dimension and ample-descent theorem, not a local slice theorem.
No primitive character, sincere dimension, or nonzero character is assumed. -/
def StableRayHilbertInput : Prop :=
  ∀ (height : Q → ℕ), IsAcyclicBy height →
    ∀ (b : Q → ℕ) (theta : Q → ℤ) (B : CoordRep ℂ Q b),
      IsDimensionStable theta B →
      ∃ (q : ℕ) (p : ℚ[X]), 0 < q ∧ p ≠ 0 ∧
        p.natDegree = Module.finrank ℂ (extSpace B B) ∧
        ∀ᶠ n : ℕ in atTop, p.eval (n : ℚ) =
          (Module.finrank ℂ (semiInvariants ℂ b ((q * n) • theta)) : ℚ)

/-- Schur's lemma and the Euler identity give the stable quotient's expected dimension. -/
theorem stable_eulerDegree_eq_finrank_ext {b : Q → ℕ} {theta : Q → ℤ}
    {B : CoordRep ℂ Q b} (hB : IsDimensionStable theta B) :
    1 - eulerForm Q (fun v ↦ (b v : ℤ)) (fun v ↦ (b v : ℤ)) =
      (Module.finrank ℂ (extSpace B B) : ℤ) := by
  have he := finrank_homSpace_sub_finrank_extSpace B B
  rw [finrank_homSpace_stable_self hB] at he
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at he
  lia

/-- Scaling the source dimension scales its left Euler character. -/
theorem coordLeftEulerWeight_nsmul (a : Q → ℕ) (n : ℕ) :
    coordLeftEulerWeight (n • a) = n • leftEulerWeight a := by
  classical
  funext v
  change coordLeftEulerWeight (n • a) v = n • leftEulerWeight a v
  rw [leftEulerWeight, ← coordLeftEulerWeight_eq_eulerForm]
  simp only [coordLeftEulerWeight, Pi.smul_apply, smul_eq_mul, Nat.cast_mul, nsmul_eq_mul]
  rw [mul_sub, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- The complete target character ray is exactly the reciprocal circle ray. -/
theorem finrank_target_ray_eq_circ (hR : CircleReciprocityInput ℂ Q)
    (a b : Q → ℕ) (n : ℕ) :
    Module.finrank ℂ (semiInvariants ℂ b (n • leftEulerWeight a)) =
      circ ℂ (n • a) b := by
  rw [hR, coordLeftEulerWeight_nsmul]

/-- The stable degree comparison on any character ray identified with an LR ray.
It applies to the source ray in P2 as well as to the reciprocal target ray below. -/
theorem stable_eulerDegree_le_lrDim_of_hilbertInput
    (hH : StableRayHilbertInput (Q := Q)) {height : Q → ℕ} (hQ : IsAcyclicBy height)
    {b : Q → ℕ} {theta : Q → ℤ} {B : CoordRep ℂ Q b}
    (hB : IsDimensionStable theta B) {lam mu nu : YoungDiagram}
    (hreal : ∀ n : ℕ, 1 ≤ n → lrStretch lam mu nu n =
      Module.finrank ℂ (semiInvariants ℂ b (n • theta))) :
    1 - eulerForm Q (fun v ↦ (b v : ℤ)) (fun v ↦ (b v : ℤ)) ≤ (lrDim lam mu nu : ℤ) := by
  obtain ⟨q, p, hq, _hp, hdeg, hpoly⟩ := hH height hQ b theta B hB
  have hd : p.natDegree ≤ lrDim lam mu nu := by
    apply natDegree_le_of_eval_le_ray hq
      (lrStretch_rayGrowthUpperBound lam mu nu)
    filter_upwards [hpoly, eventually_ge_atTop 1] with n hn h1
    have hqn : 1 ≤ q * n := by nlinarith
    rw [hn, ← hreal (q * n) hqn]
    exact ⟨by positivity, le_rfl⟩
  rw [stable_eulerDegree_eq_finrank_ext hB, ← hdeg]
  exact_mod_cast hd

/-- The one-sided stable degree comparison from the ordinary Hilbert input and
complete reciprocity. Positivity of the LR coefficient is unnecessary here. -/
theorem stableReciprocalRayDegreeLowerBound_of_hilbertInput
    (hH : StableRayHilbertInput (Q := Q)) (hR : CircleReciprocityInput ℂ Q) :
    StableReciprocalRayDegreeLowerBound (Q := Q) := by
  rintro height hQ a b lam mu nu ⟨B, hB⟩ hreal
  refine stable_eulerDegree_le_lrDim_of_hilbertInput hH hQ hB fun n hn ↦ ?_
  rw [hreal n hn, finrank_target_ray_eq_circ hR]

end Quiver.RepSpace.Reduction
