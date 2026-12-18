/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.MvPolynomial.PairResidue
public import AFPublic.Shared.RingTheory.MvPolynomial.GraphJacobian
import AFPublic.Shared.RingTheory.UniqueFactorizationDomain.FlatRelPrime
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.Tactic

/-! # Pulling a residue back along a transverse chart -/

public section

namespace RingHom

variable {R S K : Type*} [CommRing R] [CommRing S] [CommRing K]

/-- Pulling a relation back to a flat algebra cannot remove the support of
a residue at a point lifted to that algebra. -/
theorem Flat.pair_residue (φ : R →+* S) (hφ : φ.Flat) (e : S →+* K)
    {f g h : R} (hbad : ∀ v, v * h ∈ Ideal.span {f, g} → e (φ v) = 0)
    (u : S) (hu : u * φ h ∈ Ideal.span {φ f, φ g}) : e u = 0 := by
  let _ := φ.toAlgebra
  let _ : Module.Flat R S := hφ
  obtain ⟨b, c, he⟩ := Ideal.mem_span_pair.mp hu
  have hr : ∑ i : Fin 3, ![h, f, g] i • ![u, -b, -c] i = 0 := by
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Algebra.smul_def]
    change φ h * u + φ f * -b + φ g * -c = 0
    linear_combination -he
  obtain ⟨n, a, y, hy, ha⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero
    (f := ![h, f, g]) (x := ![u, -b, -c]) hr
  have hu' : u = ∑ j, φ (a 0 j) * y j := hy 0
  rw [hu', map_sum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hmem : a 0 j * h ∈ Ideal.span {f, g} := by
    refine Ideal.mem_span_pair.mpr ⟨-a 1 j, -a 2 j, ?_⟩
    specialize ha j
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two] at ha
    change h * a 0 j + f * a 1 j + g * a 2 j = 0 at ha
    linear_combination -ha
  rw [map_mul, hbad _ hmem, zero_mul]

end RingHom

namespace MvPolynomial

variable {k α β : Type*} [Field k] [Fintype α] [DecidableEq α] [Finite β]
  {F : α → MvPolynomial β k} {e : α ↪ β} {f g h : MvPolynomial α k}

private theorem chart_flat (F : α → MvPolynomial β k) (e : α ↪ β) :
    let d := polynomialJacobianMinor F e
    ((algebraMap _ (Localization.Away d)).comp (eval₂Hom C F)).Flat := by
  let d := polynomialJacobianMinor F e
  exact polynomialMap_flat_of_localized_minor F e d
    (IsLocalization.Away.algebraMap_isUnit d)

/-- Local support lifts along a polynomial map whose differential at
the origin is surjective. -/
theorem pair_residue_of_minor (he : constantCoeff (polynomialJacobianMinor F e) ≠ 0)
    (hbad : ∀ v, v * h ∈ Ideal.span {f, g} → constantCoeff (aeval F v) = 0)
    (u : MvPolynomial β k) (hu : u * aeval F h ∈ Ideal.span {aeval F f, aeval F g}) :
    constantCoeff u = 0 := by
  let d := polynomialJacobianMinor F e
  let L := Localization.Away d
  let ι := algebraMap (MvPolynomial β k) L
  let ev : L →+* k := IsLocalization.Away.lift d (isUnit_iff_ne_zero.mpr he)
  have hev (a : MvPolynomial β k) : ev (ι a) = constantCoeff a :=
    IsLocalization.Away.lift_eq _ _ _
  rw [← hev]
  apply RingHom.Flat.pair_residue _ (chart_flat F e) ev (f := f) (g := g) (h := h)
  · exact fun v hv ↦ (hev (aeval F v)).trans (hbad v hv)
  · obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.mp hu
    refine Ideal.mem_span_pair.mpr ⟨ι a, ι b, ?_⟩
    simpa only [map_add, map_mul] using! congrArg ι hab

/-- Relative primeness persists up to a denominator nonvanishing at the
chart origin. The same denominator works for every divisibility test. -/
theorem local_coprime_of_minor (he : constantCoeff (polynomialJacobianMinor F e) ≠ 0)
    (hg : g ≠ 0) (hfg : IsRelPrime f g) :
    aeval F g ≠ 0 ∧ ∃ s : MvPolynomial β k, constantCoeff s ≠ 0 ∧
      ∀ u, aeval F g ∣ aeval F f * u → aeval F g ∣ s * u := by
  let d := polynomialJacobianMinor F e
  let L := Localization.Away d
  let ι := algebraMap (MvPolynomial β k) L
  let φ := ι.comp (eval₂Hom C F)
  let _ := φ.toAlgebra
  let _ : Module.Flat (MvPolynomial α k) L := chart_flat F e
  let _ : IsDomain L := Localization.Away.isDomain (show d ≠ 0 from
    fun h => he ((congrArg constantCoeff h).trans (map_zero _)))
  let ev : L →+* k := IsLocalization.Away.lift d (isUnit_iff_ne_zero.mpr he)
  have hev (a : MvPolynomial β k) : ev (ι a) = constantCoeff a :=
    IsLocalization.Away.lift_eq _ _ _
  have hrel : IsRelPrime (ι (aeval F g)) (ι (aeval F f)) :=
    hfg.symm.map_of_flat (S := L) hg
  constructor
  · intro hn
    have hzero := pair_residue_of_minor he (f := 0) (g := 0) (h := g) (by
      intro v hv
      simp [hg] at hv
      simp [hv]) 1 (by simpa using hn)
    simp at hzero
  · let _ : NormalizedGCDMonoid (MvPolynomial β k) := Classical.choice inferInstance
    let s := GCDMonoid.gcd (aeval F g) (aeval F f)
    have hu : IsUnit (ι s) := hrel (map_dvd ι (gcd_dvd_left _ _))
      (map_dvd ι (gcd_dvd_right _ _))
    exact ⟨s, by rw [← hev]; exact (hu.map ev).ne_zero,
      fun _ h => dvd_gcd_mul_of_dvd_mul h⟩

omit [Finite β] in
private theorem choose_residue {ι : Type*} (H : ι → MvPolynomial β k)
    {t : MvPolynomial β k} (ht : t ∈ Ideal.span (Set.range H))
    (I : Ideal (MvPolynomial β k)) (hbad : ∀ u, u * t ∈ I → constantCoeff u = 0) :
    ∃ i, ∀ u, u * H i ∈ I → constantCoeff u = 0 := by
  by_contra! h
  have hex : ∃ u : MvPolynomial β k, u * t ∈ I ∧ constantCoeff u ≠ 0 := by
    clear hbad
    induction ht using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨i, rfl⟩ := ha
      exact h i
    | zero => exact ⟨1, by simp, by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨u, hu, he⟩ := ha
      obtain ⟨v, hv, he'⟩ := hb
      refine ⟨u * v, ?_, by rw [map_mul]; exact mul_ne_zero he he'⟩
      rw [mul_add, mul_assoc, mul_assoc, mul_left_comm u v a]
      exact I.add_mem (I.mul_mem_left v hu) (I.mul_mem_left u hv)
    | smul a b _ hb =>
      obtain ⟨u, hu, he⟩ := hb
      exact ⟨u, by rw [smul_eq_mul, mul_left_comm]; exact I.mul_mem_left a hu, he⟩
  obtain ⟨u, hu, he⟩ := hex
  exact he (hbad u hu)

/-- Detect a bad point on the positive part of a transverse slice.
The full chart `F` includes the orbit variables. Removing them gives
`G`, with the same equations. A pulled-back numerator need only lie
in the ideal generated by the homogeneous numerators on the slice. -/
theorem exists_positive_point_of_minor (K : Type*) [Field K] [Algebra k K] [IsAlgClosed K]
    {ι : Type*} {w : β → ℤ} {p q : ℤ} (G : α → MvPolynomial β k)
    (H : ι → MvPolynomial α k)
    (he : constantCoeff (polynomialJacobianMinor F e) ≠ 0)
    (hg : g ≠ 0) (hfg : IsRelPrime f g)
    (hfG : aeval F f = aeval G f) (hgG : aeval F g = aeval G g)
    (hH : aeval F h ∈ Ideal.span (Set.range fun i => aeval G (H i)))
    (hw : ∀ i, w i ≤ 1) (hp : 0 < p) (hq : 0 < q)
    (hfp : (aeval G f).IsWeightedHomogeneous w p)
    (hgq : (aeval G g).IsWeightedHomogeneous w q)
    (hr : ∀ i, ∃ r, p + q - 2 < r ∧ (aeval G (H i)).IsWeightedHomogeneous w r)
    (hbad : ∀ v, v * h ∈ Ideal.span {f, g} → constantCoeff (aeval F v) = 0) :
    ∃ (x : β → K) (i : ι), x ≠ 0 ∧ (∀ j, w j ≤ 0 → x j = 0) ∧
      ∀ v, v * H i ∈ Ideal.span {f, g} → aeval (fun j => aeval x (G j)) v = 0 := by
  have hb := pair_residue_of_minor he hbad
  have hc := local_coprime_of_minor he hg hfg
  rw [hfG, hgG] at hb hc
  obtain ⟨hne, s, hs, hd⟩ := hc
  obtain ⟨i, hi⟩ := choose_residue _ hH _ hb
  obtain ⟨r, hr', hi'⟩ := hr i
  obtain ⟨x, hx, hwx, hmem⟩ := exists_positive_point_of_pair_residue K hs hne hd
    hw hp hq hfp hgq hi' hr' hi
  refine ⟨x, i, hx, hwx, fun v hv => ?_⟩
  rw [← comp_aeval_apply]
  apply hmem
  obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.mp hv
  refine Ideal.mem_span_pair.mpr ⟨aeval G a, aeval G b, ?_⟩
  rw [← map_mul, ← map_mul, ← map_add, hab, map_mul]

end MvPolynomial
