/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.LiftGauge
public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.EquivariantSlice
import all AFPublic.Shared.RepresentationTheory.Quiver.Schofield.EquivariantSlice
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.TransverseSlice
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic

/-! # Detecting the obstruction to a lift on the Euler-semistable locus -/

public section

namespace Quiver.RepSpace

open MvPolynomial Reduction

variable {Q : Type} [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]
  {a b : Q → ℕ} {θ : Q → ℤ} {A : CoordRep ℂ Q b} {n : ℕ}
  {H : Matrix (AIdx a b) (AIdx a b) (MvPolynomial (RepVar b) ℂ)}

open Classical in
/-- At each split degeneration the numerator components have weights
strictly above the bound for a residue supported at zero. -/
theorem EquivariantSlice.liftChart {E : MaximalSlopeSubrep θ A}
    (D : EquivariantSlice a E) (τ : AIdx a b ≃ VIdx a b) (U V : CoordRep ℂ Q a)
    (hn : 0 < n) (hH : IsLiftNumerator a (n + 1) H) :
    Nonempty (PairResidueChart (rightSchofieldMatrix τ U).det
      ((rightSchofieldMatrix τ V).det ^ n) (fun i : AIdx a b × AIdx a b ↦ H i.1 i.2) E) := by
  obtain ⟨hU, hV, _⟩ := schofield_residue_weights τ U V U D.G D.w D.g D.p
    D.quadratic D.inverse D.character D.scaling
  obtain ⟨P, L, hP, hL, he⟩ := hH D.g
  have hh (x : D.δ ⊕ D.γ → ℂ) :
      P * H.map (eval (fun i ↦ eval (fun j ↦ (2 : ℂ) ^ D.w j * x j) (D.G i))) * L =
        (2 : ℂ) ^ (D.p + n • D.p) • H.map (eval (fun i ↦ eval x (D.G i))) := by
    have hc : χ_right a D.g ^ (n + 1) = (2 : ℂ) ^ (D.p + n • D.p) := by
      rw [D.character, pow_succ', zpow_add₀ (by norm_num : (2 : ℂ) ≠ 0),
        nsmul_eq_mul, mul_comm (n : ℤ), zpow_mul, zpow_natCast]
    have hz (y : D.δ ⊕ D.γ → ℂ) :
        arrowCoords b b ℂ (slicePoint D.G y) = fun i ↦ eval y (D.G i) :=
      LinearEquiv.apply_symm_apply _ _
    have h := he (slicePoint D.G x)
    rwa [← D.scaling, hz, hz, hc] at h
  obtain ⟨Z, hz, hr⟩ := exists_weighted_entries H D.G D.w _ P L
    (hP _ _ D.inverse) (hL _ _ D.quadratic) hh
  refine ⟨{
    β := D.δ ⊕ D.γ
    finite := D.finite
    F := D.F
    G := D.G
    e := D.e
    minor := D.minor
    orbit := D.orbit
    first := D.determinant τ U
    second := by rw [map_pow, map_pow, D.determinant τ V]
    κ := _
    H' := Z
    adapted := fun i ↦ by rw [← hz]; exact Ideal.subset_span (Set.mem_range_self i)
    pull := ?_
    w := D.w
    weights := D.weights
    p := D.p
    q := n • D.p
    pos := D.pos
    pos' := by rw [nsmul_eq_mul]; exact mul_pos (by exact_mod_cast hn) D.pos
    firstWeight := hU
    secondWeight := by rw [map_pow]; exact hV.pow n
    entries := hr
    reverse := D.reverse }⟩
  intro i
  apply mem_of_shear_specializations
  intro t
  obtain ⟨u, hu⟩ := D.specialize t
  rw [hu]
  have h := hH.gauge u i
  rw [← hz] at h
  have hm := Ideal.mem_map_of_mem (aeval D.G).toRingHom h
  rwa [Ideal.map_span, ← Set.range_comp] at hm

open Classical in
/-- A nonzero obstruction to lifting the numerator has a point of support
on the full Euler-semistable locus. -/
theorem IsLiftNumerator.exists_support (hH : IsLiftNumerator a (n + 1) H)
    (τ : AIdx a b ≃ VIdx a b) (U V : CoordRep ℂ Q a)
    (hn : 0 < n) (hd : (rightSchofieldMatrix τ V).det ≠ 0)
    (hc : IsRelPrime (rightSchofieldMatrix τ U).det (rightSchofieldMatrix τ V).det)
    {i j : AIdx a b} (hi : H i j ∉ Ideal.span
      {(rightSchofieldMatrix τ U).det, (rightSchofieldMatrix τ V).det ^ n}) :
    ∃ W : CoordRep ℂ Q b, PairSupport (rightSchofieldMatrix τ U).det
      ((rightSchofieldMatrix τ V).det ^ n) (fun i : AIdx a b × AIdx a b ↦ H i.1 i.2)
        (arrowCoords b b ℂ W) ∧
        IsSemistable (coordLeftEulerWeight a) W := by
  refine exists_semistable_pairSupport (H := fun i : AIdx a b × AIdx a b ↦ H i.1 i.2)
    (pow_ne_zero n hd) hc.pow_right
    ?_ hH.gauge ?_ (i := (i, j)) hi
  · intro u
    obtain ⟨L, R, he, _⟩ := sourceExtension_gauge τ u
    have h (W : CoordRep ℂ Q a) :
        (rightSchofieldMatrix τ W).det ∣ polynomialGaugePullback b u
          (rightSchofieldMatrix τ W).det := by
      change _ ∣ (polynomialGaugePullback b u).toRingHom _
      rw [RingHom.map_det, he, Matrix.det_mul, Matrix.det_mul]
      exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    rw [map_pow]
    exact ⟨Ideal.mem_of_dvd _ (h U) (Ideal.subset_span (by simp)),
      Ideal.mem_of_dvd _ (pow_dvd_pow_of_dvd (h V) n) (Ideal.subset_span (by simp))⟩
  · intro W hu E
    have hp : 0 < E.subrep.slopeDegree (coordLeftEulerWeight a) := by
      rw [E.degree_eq]
      exact mul_pos (E.positive_of_unstable hu) (by exact_mod_cast E.size_pos)
    unfold Subrep.slopeDegree at hp
    obtain ⟨D⟩ := Subrep.VertexSplitting.exists_equivariantSlice a E (by exact_mod_cast hp)
    exact D.liftChart τ U V hn hH

end Quiver.RepSpace
