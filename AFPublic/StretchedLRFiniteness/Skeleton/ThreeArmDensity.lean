/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.ThreeArmOrbit
public import Mathlib.Analysis.Complex.Basic
import all AFPublic.Shared.LinearAlgebra.KernelVariation
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Tactic

/-! # Density of the independent arm orbits -/

public section

noncomputable section

namespace StretchedLRFiniteness.Skeleton.ArmSlice

open Quiver.RepSpace MvPolynomial Filter Topology Module
open scoped Matrix.Norms.Elementwise

variable {W : ℕ} (a : ThreeArm W → ℕ)

private theorem local_lift (y : RepVar a → ℂ) :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∃ G : Operators a,
      (∀ h v, (G h v).det ≠ 0) ∧ equations a (origin a + t • y) G = 0 := by
  let D := equations a (origin a)
  let F := equations a y - equations a 0
  have hm (t : ℂ) : finrank ℂ (LinearMap.ker D) ≤ finrank ℂ (LinearMap.ker (D + t • F)) := by
    have H := D.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr (equations_surjective a), finrank_top] at H
    have := (D + t • F).finrank_range_add_finrank_ker
    have := (LinearMap.range (D + t • F)).finrank_le
    lia
  obtain ⟨g, hg, -, he⟩ := LinearMap.lift_kernel D (fun _ => F.toContinuousLinearMap)
    continuousAt_const 1 (equations_one a) (Eventually.of_forall hm)
  have hc : ContinuousAt (fun t => (1 : Operators a) + t • g t) 0 :=
    continuousAt_const.add (continuousAt_id.smul hg)
  have hi : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ h v, ((1 + t • g t) h v).det ≠ 0 := by
    apply eventually_all.mpr
    intro h
    apply eventually_all.mpr
    intro v
    have hd : Continuous (fun X : Operators a => (X h v).det) :=
      ((continuous_apply v).comp (continuous_apply h)).matrix_det
    exact (hd.continuousAt.comp hc).eventually_ne (by simp)
  filter_upwards [hi.filter_mono nhdsWithin_le_nhds, he] with t ht ht'
  exact ⟨_, ht, by rw [equations_pencil]; exact ht'.2⟩

/-- A polynomial vanishing on all chains isomorphic to the prefix
chain separately on each arm vanishes identically. -/
theorem eq_zero_of_vanish {P : MvPolynomial (RepVar a) ℂ}
    (h : ∀ x, ∀ G : Operators a, (∀ h v, (G h v).det ≠ 0) →
      equations a x G = 0 → eval x P = 0) : P = 0 := by
  apply MvPolynomial.funext
  intro x
  let y := x - origin a
  let L : RepVar a → Polynomial ℂ := fun i =>
    Polynomial.C (origin a i) + Polynomial.X * Polynomial.C (y i)
  let p := aeval L P
  have hp (t : ℂ) : p.eval t = eval (origin a + t • y) P := by
    change (Polynomial.aeval t) (aeval L P) = _
    rw [comp_aeval_apply]
    have he : (fun i => (Polynomial.aeval t) (L i)) = origin a + t • y := by
      funext i
      simp only [L, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, mul_comm t]
      rfl
    rw [he, aeval_eq_eval]
  have hz : ∀ᶠ t in 𝓝 (0 : ℂ), p.IsRoot t := by
    filter_upwards [eventually_nhdsWithin_iff.mp (local_lift a y)] with t ht
    by_cases ht0 : t = 0
    · subst t
      refine (hp 0).trans ?_
      rw [zero_smul, add_zero]
      exact h _ 1 (by simp) (equations_one a)
    specialize ht ht0
    obtain ⟨G, hg, he⟩ := ht
    exact (hp t).trans (h _ G hg he)
  have hp0 := p.eq_zero_of_infinite_isRoot (infinite_of_mem_nhds _ hz)
  have H := hp 1
  simpa [y, hp0] using H.symm

open LittlewoodRichardson MatrixPair Quiver

private theorem normalize {r : ℕ} (T : Frames r ℂ) (hT : (T 2).det ≠ 0) :
    ∃ (L : Matrix (Fin r) (Fin r) ℂ) (z : Var r → ℂ),
      L.det ≠ 0 ∧ ∀ h, T h = L * frames z h := by
  let R := frames (r := r) (0 : Var r → ℂ) 2
  have hr : R * R = 1 := by
    ext i j
    rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem j.rev (Finset.mem_univ _)]
    · simp [R, frames, Matrix.one_apply]
    intro k _ hne
    simp [R, frames, hne]
  have hr' : R.det ≠ 0 := by
    intro he
    have H := congrArg Matrix.det hr
    simp [he] at H
  let L := T 2 * R
  have hl : L.det ≠ 0 := by rw [show L = T 2 * R from rfl, Matrix.det_mul]; exact mul_ne_zero hT hr'
  let X := L⁻¹ * T 0
  let Y := L⁻¹ * T 1
  let z : Var r → ℂ := fun t => Sum.elim (fun j => X (ofLex t).2 j) (fun j => Y (ofLex t).2 j)
    (ofLex (ofLex t).1)
  have he : L * L⁻¹ = 1 := Matrix.mul_nonsing_inv L (isUnit_iff_ne_zero.mpr hl)
  refine ⟨L, z, hl, ?_⟩
  intro h
  fin_cases h
  · change T 0 = L * (L⁻¹ * T 0)
    rw [← Matrix.mul_assoc, he, Matrix.one_mul]
  · change T 1 = L * (L⁻¹ * T 1)
    rw [← Matrix.mul_assoc, he, Matrix.one_mul]
  change T 2 = T 2 * R * R
  rw [Matrix.mul_assoc, hr, Matrix.mul_one]

variable {a}

/-- No nonzero semi-invariant vanishes on the two-matrix slice. -/
theorem restrict_ne_zero {θ : ThreeArm W → ℤ} {P : MvPolynomial (RepVar a) ℂ}
    (hP : P ∈ semiInvariants ℂ a θ) (hne : P ≠ 0) : restrict a P ≠ 0 := by
  intro hz
  apply hne
  apply eq_zero_of_vanish
  intro x G hg he
  obtain ⟨L, z, hl, hL⟩ := normalize (fun h => G h (.inr ())) (hg 2 _)
  let U : ∀ i, Matrix (Fin (a i)) (Fin (a i)) ℂ
    | .inl (h, j) => G h (.inl (h, j))
    | .inr _ => L
  have hu (i) : (U i).det ≠ 0 := by
    rcases i with ⟨h, j⟩ | ⟨⟩
    · exact hg _ _
    exact hl
  have hb (i j : ThreeArm W) (e : i ⟶ j) :
      arrow a x i j e * U i =
        U j * block a (frames z) (threeArmArrowLabel ⟨i, j, e⟩).1 (a i) j := by
    rcases i with ⟨h, k⟩ | ⟨⟩
    · have H : arrow a x (.inl (h, k)) j e * G h (.inl (h, k)) =
          G h j * prefixId (a j) (a (.inl (h, k))) := by
        ext p q
        exact (sub_eq_zero.mp (congrFun he ⟨⟨.inl (h, k), j, e⟩, p, q⟩)).symm
      refine H.trans ?_
      rcases j with ⟨h', k'⟩ | ⟨⟩
      · obtain ⟨rfl, _⟩ := e.down
        rfl
      rw [hL, Matrix.mul_assoc]
      rfl
    cases j <;> exact e.down.elim
  have H := eval_coords_of_gauge hP U hu hb
  rw [← eval_restrict, hz, map_zero] at H
  exact (mul_eq_zero.mp H.symm).resolve_left
    (Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (hu i))

end StretchedLRFiniteness.Skeleton.ArmSlice
