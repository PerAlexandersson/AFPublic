/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.ReverseExtensionSlope
public import AFPublic.Shared.RepresentationTheory.Quiver.SemiInvariant
public import AFPublic.Shared.RingTheory.MvPolynomial.FlatPairResidue
import AFPublic.Shared.LinearAlgebra.Matrix.DoubleAdjugate
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Tactic

/-! # Detecting pair residues at semistable representations -/

public section

namespace MvPolynomial

variable {α ι k : Type*} [Field k] {f g : MvPolynomial α k} {H : ι → MvPolynomial α k}

/-- The union of the supports of the classes of a family modulo two equations. -/
@[expose] def PairSupport (f g : MvPolynomial α k) (H : ι → MvPolynomial α k)
    (x : α → k) : Prop :=
  ∃ i, ∀ v, v * H i ∈ Ideal.span {f, g} → aeval x v = 0

/-- A nonzero entry supplies a closed point of the support. -/
theorem exists_pairSupport [Finite α] [IsAlgClosed k]
    {i : ι} (hi : H i ∉ Ideal.span {f, g}) : ∃ x, PairSupport f g H x := by
  let J := (Ideal.span {f, g}).colon {H i}
  have hn : (1 : MvPolynomial α k) ∉ J.radical := by
    rintro ⟨n, hn⟩
    rw [one_pow] at hn
    exact hi (by simpa using Submodule.mem_colon_singleton.mp hn)
  rw [← vanishingIdeal_zeroLocus_eq_radical (K := k), mem_vanishingIdeal_iff] at hn
  push Not at hn
  obtain ⟨x, hx, _⟩ := hn
  exact ⟨x, i, fun v hv => hx v (Submodule.mem_colon_singleton.mpr hv)⟩

private theorem common_denominator [Finite ι] {x : α → k} (hn : ¬ PairSupport f g H x) :
    ∃ u, aeval x u ≠ 0 ∧ ∀ i, u * H i ∈ Ideal.span {f, g} := by
  classical
  let := Fintype.ofFinite ι
  unfold PairSupport at hn
  push Not at hn
  choose v hv he using hn
  let u := ∏ i, v i
  have hu : aeval x u ≠ 0 := by
    unfold u
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => he i
  exact ⟨u, hu, fun i => Ideal.mem_of_dvd _
    (mul_dvd_mul_right (Finset.dvd_prod_of_mem v (Finset.mem_univ i)) _) (hv i)⟩

/-- A line of support points away from zero includes its special point.
Each parameter may use a different entry of the family. -/
theorem PairSupport.of_line [Infinite k] [Finite ι] {x y : α → k}
    (h : ∀ t : kˣ, PairSupport f g H (x + (t : k) • y)) : PairSupport f g H x := by
  by_contra hn
  obtain ⟨u, hu, hmem⟩ := common_denominator hn
  let P := eval₂Hom Polynomial.C
    (fun i => Polynomial.C (x i) + Polynomial.X * Polynomial.C (y i)) u
  have hp (c : k) : P.eval c = aeval (x + c • y) u := by
    change (Polynomial.evalRingHom c) (eval₂Hom _ _ u) = _
    rw [map_eval₂Hom, aeval_def]
    apply eval₂Hom_congr
    · ext
      simp
    · funext i
      simp only [map_add, map_mul, Polynomial.coe_evalRingHom, Polynomial.eval_C,
        Polynomial.eval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    · rfl
  have hz : P = 0 := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.toFinite ({0} : Set k)).infinite_compl.mono
    intro t ht
    have ht' : t ≠ 0 := by simpa using ht
    obtain ⟨i, hi⟩ := h (Units.mk0 t ht')
    change P.eval t = Polynomial.eval t 0
    rw [hp, Polynomial.eval_zero]
    exact hi u (hmem i)
  exact hu (by simpa [hz] using (hp 0).symm)

/-- Detecting any linear combination (even with polynomial coefficients)
suffices to detect the original family. -/
theorem PairSupport.of_mem_span [Finite ι] {x : α → k} {a : MvPolynomial α k}
    (ha : a ∈ Ideal.span (Set.range H))
    (hbad : ∀ v, v * a ∈ Ideal.span {f, g} → aeval x v = 0) : PairSupport f g H x := by
  classical
  let := Fintype.ofFinite ι
  by_contra hn
  obtain ⟨u, hu, hmem⟩ := common_denominator hn
  apply hu
  apply hbad
  obtain ⟨b, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp ha
  rw [Finset.mul_sum]
  apply Ideal.sum_mem
  intro i _
  rw [mul_left_comm]
  exact Ideal.mul_mem_left _ _ (hmem i)

end MvPolynomial

namespace Quiver.RepSpace

open MvPolynomial

variable {Q k ι : Type} [Field k] [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]
  {b : Q → ℕ} {θ : Q → ℤ}
  {f g : MvPolynomial (RepVar b) k} {H : ι → MvPolynomial (RepVar b) k}

/-- Gauge invariance of the numerator ideal suffices. The individual
entries need not be semi-invariants. -/
theorem pairSupport_gauge [Infinite k] [Finite ι] {A : CoordRep k Q b}
    (u : GaugeGroup k Q (fun i => Fin (b i) → k))
    (hf : polynomialGaugePullback b u⁻¹ f ∈ Ideal.span {f, g})
    (hg : polynomialGaugePullback b u⁻¹ g ∈ Ideal.span {f, g})
    (hh : ∀ i, polynomialGaugePullback b u (H i) ∈ Ideal.span (Set.range H))
    (hs : PairSupport f g H (arrowCoords b b k A)) :
    PairSupport f g H (arrowCoords b b k (u • A)) := by
  obtain ⟨i, hi⟩ := hs
  apply PairSupport.of_mem_span (hh i)
  intro v hv
  have he : polynomialGaugePullback b u⁻¹ (polynomialGaugePullback b u (H i)) = H i := by
    refine MvPolynomial.funext fun x ↦ ?_
    obtain ⟨Y, rfl⟩ : ∃ Y : CoordRep k Q b, arrowCoords b b k Y = x :=
      (arrowCoords b b k).surjective x
    rw [eval_polynomialGaugePullback, eval_polynomialGaugePullback,
      inverseGaugeCoords_apply, inv_inv, inverseGaugeCoords_apply, inv_smul_smul]
  have hm : polynomialGaugePullback b u⁻¹ v * H i ∈ Ideal.span {f, g} := by
    obtain ⟨a, c, hac⟩ := Ideal.mem_span_pair.mp hv
    have hm' := congrArg (polynomialGaugePullback b u⁻¹) hac
    rw [map_add, map_mul, map_mul, map_mul, he] at hm'
    rw [← hm']
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hf) (Ideal.mul_mem_left _ _ hg)
  have hz := hi _ hm
  rwa [aeval_eq_eval, eval_polynomialGaugePullback, inverseGaugeCoords_apply, inv_inv] at hz

open Classical in
/-- The polynomial data needed at the split degeneration of an unstable
representation. The numerators `H'` allow a basis adapted to the two
blocks. The two chart maps are compared before any localization. -/
structure PairResidueChart (f g : MvPolynomial (RepVar b) k)
    (H : ι → MvPolynomial (RepVar b) k) {A : CoordRep k Q b}
    (E : MaximalSlopeSubrep θ A) where
  β : Type
  finite : Finite β
  F : RepVar b → MvPolynomial β k
  G : RepVar b → MvPolynomial β k
  e : RepVar b ↪ β
  minor : constantCoeff (polynomialJacobianMinor F e) ≠ 0
  orbit : ∃ y : RepVar b → k, ∀ t : kˣ,
    ∃ u : GaugeGroup k Q (fun i => Fin (b i) → k),
      arrowCoords b b k (u • A) = (fun j => constantCoeff (F j)) + (t : k) • y
  first : aeval F f = aeval G f
  second : aeval F g = aeval G g
  κ : Type
  H' : κ → MvPolynomial (RepVar b) k
  adapted : ∀ i, H' i ∈ Ideal.span (Set.range H)
  pull : ∀ i, aeval F (H i) ∈ Ideal.span (Set.range fun j => aeval G (H' j))
  w : β → ℤ
  weights : ∀ i, w i ≤ 1
  p : ℤ
  q : ℤ
  pos : 0 < p
  pos' : 0 < q
  firstWeight : (aeval G f).IsWeightedHomogeneous w p
  secondWeight : (aeval G g).IsWeightedHomogeneous w q
  entries : ∀ i, ∃ r, p + q - 2 < r ∧ (aeval G (H' i)).IsWeightedHomogeneous w r
  reverse : ∀ x : β → k, x ≠ 0 → (∀ j, w j ≤ 0 → x j = 0) →
    E.IsNonsplitReverse ((arrowCoords b b k).symm fun j => aeval x (G j))

/-- Under the chart hypotheses a nonzero family of residues survives at
a semistable representation. -/
theorem exists_semistable_pairSupport [IsAlgClosed k] [Finite ι]
    (hg : g ≠ 0) (hfg : IsRelPrime f g)
    (heq : ∀ u : GaugeGroup k Q (fun i => Fin (b i) → k),
      polynomialGaugePullback b u f ∈ Ideal.span {f, g} ∧
      polynomialGaugePullback b u g ∈ Ideal.span {f, g})
    (hh : ∀ (u : GaugeGroup k Q (fun i => Fin (b i) → k)) i,
      polynomialGaugePullback b u (H i) ∈ Ideal.span (Set.range H))
    (hchart : ∀ A : CoordRep k Q b, ¬ IsSemistable θ A →
      ∀ E : MaximalSlopeSubrep θ A, Nonempty (PairResidueChart f g H E))
    {i : ι} (hi : H i ∉ Ideal.span {f, g}) :
    ∃ A : CoordRep k Q b, PairSupport f g H (arrowCoords b b k A) ∧ IsSemistable θ A := by
  classical
  let S : Set (CoordRep k Q b) := {A | PairSupport f g H (arrowCoords b b k A)}
  have hs : S.Nonempty := by
    obtain ⟨x, hx⟩ := exists_pairSupport hi
    refine ⟨(arrowCoords b b k).symm x, ?_⟩
    change PairSupport f g H (arrowCoords b b k ((arrowCoords b b k).symm x))
    rwa [LinearEquiv.apply_symm_apply]
  apply MaximalSlopeSubrep.exists_semistable_of_reverse_extensions θ S hs
  intro A ha hun E
  obtain ⟨D⟩ := hchart A hun E
  let _ := D.finite
  obtain ⟨y, hy⟩ := D.orbit
  have hsp : PairSupport f g H (fun j => constantCoeff (D.F j)) := by
    apply PairSupport.of_line (y := y)
    intro t
    obtain ⟨u, hu⟩ := hy t
    rw [← hu]
    exact pairSupport_gauge u (heq u⁻¹).1 (heq u⁻¹).2 (hh u) ha
  obtain ⟨l, hl⟩ := hsp
  have hb (v) (hv : v * H l ∈ Ideal.span {f, g}) :
      constantCoeff (aeval D.F v) = 0 := by
    have hc := comp_aeval_apply D.F (aeval (0 : D.β → k)) v
    simp only [aeval_zero, Algebra.algebraMap_self, RingHom.id_apply] at hc
    exact hc.trans (hl v hv)
  obtain ⟨x, j, hx, hw, hmem⟩ := exists_positive_point_of_minor k D.G D.H' D.minor hg hfg
    D.first D.second (D.pull l) D.weights D.pos D.pos' D.firstWeight D.secondWeight D.entries hb
  refine ⟨_, ?_, D.reverse x hx hw⟩
  change PairSupport f g H (arrowCoords b b k ((arrowCoords b b k).symm _))
  rw [LinearEquiv.apply_symm_apply]
  exact PairSupport.of_mem_span (D.adapted j) hmem

/-- The numerators for the raw boundary test, indexed by a pair of entries. -/
@[expose] noncomputable def pairNumerators {R I J : Type} [CommRing R]
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (M : Matrix I I R) (N : Matrix J J R) (T : Matrix I J R) (ij : I × J) : R :=
  (M.adjugate * T * N.adjugate) ij.1 ij.2

/-- On any polynomial cover of the semistable points, a nonboundary
survives on a chart provided the two equations and the numerator family
are gauge invariant as ideals and have the indicated transverse charts. -/
theorem exists_chart_of_nonboundary [IsAlgClosed k]
    {I J κ : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (M : Matrix I I (MvPolynomial (RepVar b) k))
    (N : Matrix J J (MvPolynomial (RepVar b) k))
    (T : Matrix I J (MvPolynomial (RepVar b) k))
    (hm : M.det ≠ 0) (hn : N.det ≠ 0) (hc : IsRelPrime M.det N.det)
    (heq : ∀ u : GaugeGroup k Q (fun i => Fin (b i) → k),
      polynomialGaugePullback b u M.det ∈ Ideal.span {M.det, N.det} ∧
      polynomialGaugePullback b u N.det ∈ Ideal.span {M.det, N.det})
    (hh : ∀ (u : GaugeGroup k Q (fun i => Fin (b i) → k)) i,
      polynomialGaugePullback b u (pairNumerators M N T i) ∈
        Ideal.span (Set.range (pairNumerators M N T)))
    (hchart : ∀ A : CoordRep k Q b, ¬ IsSemistable θ A →
      ∀ E : MaximalSlopeSubrep θ A,
        Nonempty (PairResidueChart M.det N.det (pairNumerators M N T) E))
    (D : κ → MvPolynomial (RepVar b) k)
    (hD : ∀ A : CoordRep k Q b, IsSemistable θ A →
      ∃ j, aeval (arrowCoords b b k A) (D j) ≠ 0)
    (ht : ¬ ∃ U V : Matrix I J (MvPolynomial (RepVar b) k), T = M * U + V * N) :
    ∃ j, D j ≠ 0 ∧ ¬ ∃ (n : ℕ) (U V : Matrix I J (MvPolynomial (RepVar b) k)),
      D j ^ n • T = M * U + V * N := by
  rw [← Matrix.double_adjugate_mem_pair_iff M N hm hn hc] at ht
  push Not at ht
  obtain ⟨i, j, hij⟩ := ht
  obtain ⟨A, ⟨⟨r, s⟩, hrs⟩, ha⟩ :=
    exists_semistable_pairSupport hn hc heq hh hchart (i := (i, j)) hij
  obtain ⟨l, hl⟩ := hD A ha
  refine ⟨l, fun h => hl (h ▸ map_zero _), ?_⟩
  intro h
  obtain ⟨n, hu⟩ := h
  have hb := (Matrix.double_adjugate_mem_pair_iff M N hm hn hc (D l ^ n • T)).mpr hu r s
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul] at hb
  have hz := hrs _ hb
  rw [map_pow] at hz
  exact pow_ne_zero n hl hz

section MatrixChange

variable {R S I : Type} [CommRing R] [CommRing S] [Fintype I] [DecidableEq I]

/-- The transformation law for the full double-adjugate matrix.
Neither change matrix needs to be invertible. -/
theorem double_adjugate_change (M N T L P : Matrix I I R) :
    (L * M * P).adjugate * (L * T * P) * (L * N * P).adjugate =
      (L.det * P.det) • (P.adjugate * (M.adjugate * T * N.adjugate) * L.adjugate) := by
  have he : (L * M * P).adjugate * (L * T * P) =
      L.det • (P.adjugate * (M.adjugate * T) * P) := by
    rw [Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib]
    calc
      _ = P.adjugate * M.adjugate * (L.adjugate * L) * T * P := by
        simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [Matrix.adjugate_mul, Matrix.mul_smul, Matrix.mul_one,
          Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc P.adjugate]
  rw [he, Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib, Matrix.smul_mul,
    ← Matrix.mul_assoc _ P.adjugate, Matrix.mul_assoc _ P P.adjugate,
    Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, mul_smul]
  simp only [Matrix.mul_assoc]

/-- A common left and right multiplier on three matrices sends each
numerator into the ideal generated by the original numerator entries. -/
theorem pairNumerators_map_mem (φ : R →+* S) (M N T : Matrix I I R)
    (A B H L P : Matrix I I S)
    (hm : φ.mapMatrix M = L * A * P) (hn : φ.mapMatrix N = L * B * P)
    (ht : φ.mapMatrix T = L * H * P) (ij : I × I) :
    φ (pairNumerators M N T ij) ∈ Ideal.span (Set.range (pairNumerators A B H)) := by
  change φ.mapMatrix (M.adjugate * T * N.adjugate) ij.1 ij.2 ∈ _
  rw [map_mul, map_mul, RingHom.map_adjugate, RingHom.map_adjugate, hm, hn, ht,
    double_adjugate_change, Matrix.smul_apply, smul_eq_mul]
  apply Ideal.mul_mem_left
  rw [Matrix.mul_apply]
  apply Ideal.sum_mem
  intro i _
  apply Ideal.mul_mem_right
  rw [Matrix.mul_apply]
  apply Ideal.sum_mem
  intro j _
  apply Ideal.mul_mem_left
  exact Ideal.subset_span ⟨(j, i), rfl⟩

end MatrixChange

end Quiver.RepSpace
