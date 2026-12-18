/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.DiagonalSmoothPoint
import AFPublic.StretchedLRFiniteness.Skeleton.TerminalTestRefinementProof
import Mathlib.Tactic
import AFPublic.Shared.RingTheory.MvPolynomial.FactorEvaluation
public import AFPublic.Shared.RepresentationTheory.Quiver.MarkedMap
import AFPublic.Shared.RepresentationTheory.Quiver.Hereditary
import AFPublic.StretchedLRFiniteness.Skeleton.CoreLemma1
import AFPublic.Shared.AlgebraicGeometry.AffineVariety.Hypersurface
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.MvPolynomial.Nilpotent

/-! # Mixed-prime simplicity supplies the direct diagonal point -/

@[expose] public section

noncomputable section

namespace StretchedLRFiniteness.Skeleton

open Quiver Quiver.RepSpace LittlewoodRichardson

section MarkedLinearAlgebra

variable {Q : FiniteAcyclicQuiver} {α β : Q.Vertex → ℕ}
  {A : CoordRep ℂ Q.Vertex α} {B : CoordRep ℂ Q.Vertex β}

/-- The first boxed conclusion of blueprint Section 7 for the actual kernel and
cokernel representations. It requires no determinant-scheme identification. -/
theorem range_homDifferential_sup_marked_eq_top_of_ext_ker_coker_zero
    (f : homSpace A B)
    (hExt : Subsingleton (extSpace (Subrep.ker f).restrict (Subrep.range f).quotient)) :
    LinearMap.range (homDifferential A B) ⊔
      LinearMap.range (markedDifferential f.val) = ⊤ := by
  classical
  let K := Subrep.ker f
  let I := Subrep.range f
  let r₀ := fun h : VertexMaps ℂ Q.Vertex (fun i ↦ Fin (α i) → ℂ)
      (fun i ↦ Fin (β i) → ℂ) ↦
    fun i ↦ markedArrowObstruction (f.val i) (f.val i) (h i)
  have hcomm (h : VertexMaps ℂ Q.Vertex (fun i ↦ Fin (α i) → ℂ)
      (fun i ↦ Fin (β i) → ℂ)) :
      markedObstruction f.val (homDifferential A B h) =
        homDifferential K.restrict I.quotient (r₀ h) := by
    ext i j a x
    change (I.carrier j).mkQ (B i j a (h i x) - h j (A i j a x)) =
      I.quotient i j a ((I.carrier i).mkQ (h i x)) -
        (I.carrier j).mkQ (h j (K.restrict i j a x))
    simp only [map_sub, Subrep.quotient_apply]
    exact congrArg (fun v : Fin (α j) → ℂ ↦
      (I.carrier j).mkQ (B i j a (h i x)) - (I.carrier j).mkQ (h j v))
      (Subrep.restrict_apply K i j a x).symm
  have hsurj : Function.Surjective (homDifferential K.restrict I.quotient) :=
    LinearMap.range_eq_top.mp (Submodule.Quotient.subsingleton_iff.mp hExt)
  apply (Submodule.sup_eq_top_iff _ _).mpr
  intro w
  obtain ⟨z, hz⟩ := hsurj (markedObstruction f.val w)
  choose h hh using fun i ↦ markedArrowObstruction_surjective (f.val i) (f.val i) (z i)
  have hr₀ : r₀ h = z := funext hh
  have hk : w - homDifferential A B h ∈ LinearMap.range (markedDifferential f.val) := by
    rw [range_markedDifferential]
    change markedObstruction f.val (w - homDifferential A B h) = 0
    rw [map_sub, hcomm, hr₀, hz, sub_self]
  exact ⟨_, LinearMap.mem_range_self _ h, _, hk, by abel⟩

/-- If the Hom differential is not surjective, an actual representation variation
induces a nonzero cokernel class. The corank-one determinant criterion remains separate. -/
theorem exists_marked_variation_outside_range
    (f : homSpace A B)
    (hExt : Subsingleton (extSpace (Subrep.ker f).restrict (Subrep.range f).quotient))
    (hD : LinearMap.range (homDifferential A B) ≠ ⊤) :
    ∃ δ, markedDifferential f.val δ ∉ LinearMap.range (homDifferential A B) := by
  by_contra hn
  push Not at hn
  have hle : LinearMap.range (markedDifferential f.val) ≤
      LinearMap.range (homDifferential A B) := by
    rintro _ ⟨δ, rfl⟩
    exact hn δ
  have hs := range_homDifferential_sup_marked_eq_top_of_ext_ker_coker_zero f hExt
  rw [sup_eq_left.mpr hle] at hs
  exact hD hs

end MarkedLinearAlgebra

section JointPolynomials

variable {σ τ : Type}

/-- Neither block becomes a scalar after localizing the other block. For a nonzero
irreducible polynomial this is precisely dependence on both blocks up to association. -/
def JointMixed (f : MvPolynomial (σ ⊕ τ) ℂ) : Prop :=
  ¬ IsUnit (MvPolynomial.genericRight f) ∧
    ¬ IsUnit (MvPolynomial.genericRight (MvPolynomial.rename Sum.swap f))

private theorem not_dvd_pure_target {f : MvPolynomial (σ ⊕ τ) ℂ}
    (hf : ¬ IsUnit (MvPolynomial.genericRight f))
    {b : MvPolynomial τ ℂ} (hb : b ≠ 0) :
    ¬ f ∣ MvPolynomial.rename Sum.inr b := by
  intro hdiv
  have hu : IsUnit (MvPolynomial.genericRight
      (MvPolynomial.rename Sum.inr b : MvPolynomial (σ ⊕ τ) ℂ)) := by
    rw [MvPolynomial.genericRight_rename_inr]
    apply IsUnit.map MvPolynomial.C
    exact isUnit_iff_ne_zero.mpr
      ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hb)
  exact hf (isUnit_of_dvd_unit (map_dvd MvPolynomial.genericRight hdiv) hu)

private theorem not_dvd_pure_source {f : MvPolynomial (σ ⊕ τ) ℂ}
    (hf : ¬ IsUnit (MvPolynomial.genericRight (MvPolynomial.rename Sum.swap f)))
    {a : MvPolynomial σ ℂ} (ha : a ≠ 0) :
    ¬ f ∣ MvPolynomial.rename Sum.inl a := by
  intro hd
  apply not_dvd_pure_target hf ha
  simpa only [MvPolynomial.rename_rename, Function.comp_def, Sum.swap_inl] using
    map_dvd (MvPolynomial.rename (R := ℂ) Sum.swap) hd

private theorem genericRight_pderiv_inl (f : MvPolynomial (σ ⊕ τ) ℂ) (s : σ) :
    MvPolynomial.genericRight (MvPolynomial.pderiv (Sum.inl s) f) =
      MvPolynomial.pderiv s (MvPolynomial.genericRight f) := by
  simp only [MvPolynomial.genericRight_eq_eval₂]
  exact MvPolynomial.aeval_sumElim_pderiv_inl f
    (fun j ↦ algebraMap (MvPolynomial τ ℂ) (FractionRing (MvPolynomial τ ℂ))
      (MvPolynomial.X j)) s

/-- Source dependence gives a source partial not divisible by the irreducible factor.
Irreducibility is used over the target function field, not its algebraic closure. -/
theorem exists_source_pderiv_not_dvd {f : MvPolynomial (σ ⊕ τ) ℂ}
    (hf : Irreducible f) (hsource : ¬ IsUnit (MvPolynomial.genericRight f)) :
    ∃ s : σ, ¬ f ∣ MvPolynomial.pderiv (Sum.inl s) f := by
  obtain ⟨s, hs⟩ := MvPolynomial.exists_not_dvd_pderiv
    (MvPolynomial.irreducible_genericRight hf hsource)
  refine ⟨s, fun hd ↦ hs ?_⟩
  simpa only [genericRight_pderiv_inl] using map_dvd MvPolynomial.genericRight hd

/-- Some joint irreducible factor retains source dependence whenever the generic
source polynomial is not a unit. Pure target factors cannot account for this. -/
theorem exists_source_dependent_irreducible_factor (P : MvPolynomial (σ ⊕ τ) ℂ)
    (hP : P ≠ 0) (hu : ¬ IsUnit (MvPolynomial.genericRight P)) :
    ∃ f, Irreducible f ∧ f ∣ P ∧ ¬ IsUnit (MvPolynomial.genericRight f) := by
  induction P using WfDvdMonoid.induction_on_irreducible with
  | zero => exact (hP rfl).elim
  | unit u hunit => exact (hu (hunit.map MvPolynomial.genericRight)).elim
  | mul a i ha0 hi ih =>
    by_cases hui : IsUnit (MvPolynomial.genericRight i)
    · have hua : ¬ IsUnit (MvPolynomial.genericRight a) := by
        intro h
        apply hu
        rw [map_mul]
        exact hui.mul h
      obtain ⟨f, hf, hfa, hfu⟩ := ih ha0 hua
      exact ⟨f, hf, hfa.trans (dvd_mul_left a i), hfu⟩
    · exact ⟨i, hi, dvd_mul_right i a, hui⟩

/-- One simple mixed component supplies a source-smooth point while avoiding a
prescribed source and target open. Other components may have arbitrary multiplicity. -/
theorem exists_sourceSmoothPoint_of_simple_mixed_factor
    {P f : MvPolynomial (σ ⊕ τ) ℂ} (hf : Irreducible f) (hmix : JointMixed f)
    (hfP : f ∣ P) (hsimple : ¬ f * f ∣ P)
    (a : MvPolynomial σ ℂ) (ha : a ≠ 0) (b : MvPolynomial τ ℂ) (hb : b ≠ 0) :
    ∃ (y : τ → ℂ) (x : σ → ℂ) (s : σ),
      MvPolynomial.eval y b ≠ 0 ∧ MvPolynomial.eval x a ≠ 0 ∧
      MvPolynomial.eval (Sum.elim x y) P = 0 ∧
      MvPolynomial.eval (Sum.elim x y) (MvPolynomial.pderiv (Sum.inl s) P) ≠ 0 := by
  obtain ⟨H, hH⟩ := hfP
  have hfH : ¬ f ∣ H := by
    intro hd
    apply hsimple
    rw [hH]
    exact mul_dvd_mul_left f hd
  obtain ⟨s, hs⟩ := exists_source_pderiv_not_dvd hf hmix.1
  let q := MvPolynomial.rename Sum.inl a * MvPolynomial.rename Sum.inr b * H *
    MvPolynomial.pderiv (Sum.inl s) f
  have hq : ¬ f ∣ q := by
    intro hd
    rcases hf.prime.dvd_or_dvd hd with hd | hd
    · rcases hf.prime.dvd_or_dvd hd with hd | hd
      · exact (hf.prime.dvd_or_dvd hd).elim
          (not_dvd_pure_source hmix.2 ha) (not_dvd_pure_target hmix.1 hb)
      · exact hfH hd
    · exact hs hd
  obtain ⟨z, hfz, hqz⟩ := MvPolynomial.GenericallyOnZeros.exists hf
    ⟨q, hq, fun _ _ h ↦ h⟩
  have hz : MvPolynomial.eval z (MvPolynomial.rename Sum.inl a) ≠ 0 ∧
      MvPolynomial.eval z (MvPolynomial.rename Sum.inr b) ≠ 0 ∧
      MvPolynomial.eval z H ≠ 0 ∧
      MvPolynomial.eval z (MvPolynomial.pderiv (Sum.inl s) f) ≠ 0 := by
    simpa only [q, map_mul, mul_ne_zero_iff, and_assoc] using hqz
  have he : Sum.elim (fun i ↦ z (Sum.inl i)) (fun j ↦ z (Sum.inr j)) = z := by
    funext v
    cases v <;> rfl
  refine ⟨fun j ↦ z (Sum.inr j), fun i ↦ z (Sum.inl i), s, ?_, ?_, ?_, ?_⟩
  · simpa only [MvPolynomial.eval_rename, Function.comp_def] using hz.2.1
  · simpa only [MvPolynomial.eval_rename, Function.comp_def] using hz.1
  · rw [he, hH, map_mul, hfz, zero_mul]
  · simp only [he, hH, MvPolynomial.pderiv_mul, map_add, map_mul, hfz, zero_mul, add_zero]
    exact mul_ne_zero hz.2.2.2 hz.2.2.1

end JointPolynomials

namespace ReducedDeterminant

variable {Q : FiniteAcyclicQuiver} {α β : Q.Vertex → ℕ} (P : ReducedDeterminant α β)

/-- Multiplicity one only for mixed primes of the actual determinant, before gcd
removal. This is the geometric conclusion of blueprint Sections 4--7, not a theorem here. -/
def MixedPrimeSimple : Prop :=
  ∀ f : MvPolynomial (RepVar α ⊕ RepVar β) ℂ, Irreducible f → JointMixed f →
    f ∣ determinantPolynomial P.indexing → ¬ f * f ∣ determinantPolynomial P.indexing

/-- Nonconstancy and maximality of the genuine source gcd supply a mixed residual
prime. No spanning, sincerity, or assumption that the gcd is a unit is needed. -/
theorem exists_mixed_residual_prime
    (hdeg : 0 < (atGenericTarget P.polynomial).totalDegree) :
    ∃ f, Irreducible f ∧ f ∣ P.polynomial ∧ JointMixed f := by
  have hP : P.polynomial ≠ 0 := by
    intro hz
    apply P.generic_polynomial_ne_zero
    simp only [hz, atGenericTarget, map_zero]
  have hu : ¬ IsUnit (MvPolynomial.genericRight P.polynomial) := by
    intro h
    rw [genericRight_eq_atGenericTarget] at h
    have he := (MvPolynomial.isUnit_iff_totalDegree_of_isReduced.mp h).2
    lia
  obtain ⟨f, hf, hfp, hfs⟩ := exists_source_dependent_irreducible_factor P.polynomial hP hu
  let p : Pair := ⟨Q, α, β⟩
  exact ⟨f, hf, hfp, hfs, P.not_isUnit_generic_flip_of_dvd (p := p) hf.not_isUnit hfp⟩

/-- The full direct point of blueprint Section 8, including nonvanishing of the gcd
and of the same source derivative of the unreduced Schofield determinant. -/
theorem exists_sourceSmoothPoint_of_mixedPrimeSimple (hSimple : P.MixedPrimeSimple)
    (hdeg : 0 < (atGenericTarget P.polynomial).totalDegree)
    (b : MvPolynomial (RepVar β) ℂ) (hb : b ≠ 0) :
    ∃ (y : RepVar β → ℂ) (x : RepVar α → ℂ) (s : RepVar α),
      MvPolynomial.eval y b ≠ 0 ∧ MvPolynomial.eval x P.gcd ≠ 0 ∧
      MvPolynomial.eval (Sum.elim x y) P.polynomial = 0 ∧
      MvPolynomial.eval (Sum.elim x y)
        (MvPolynomial.pderiv (Sum.inl s) P.polynomial) ≠ 0 ∧
      MvPolynomial.eval (Sum.elim x y)
        (MvPolynomial.pderiv (Sum.inl s) (determinantPolynomial P.indexing)) ≠ 0 := by
  obtain ⟨f, hf, hfp, hmix⟩ := P.exists_mixed_residual_prime hdeg
  have hPC : P.polynomial ∣ determinantPolynomial P.indexing :=
    ⟨MvPolynomial.rename Sum.inl P.gcd, P.factorization.trans (mul_comm _ _)⟩
  have hs : ¬ f * f ∣ P.polynomial := fun hd ↦
    hSimple f hf hmix (hfp.trans hPC) (hd.trans hPC)
  obtain ⟨y, x, s, hy, hxg, hx, hs⟩ := exists_sourceSmoothPoint_of_simple_mixed_factor
    hf hmix hfp hs P.gcd P.isGcd.1 b hb
  refine ⟨y, x, s, hy, hxg, hx, hs, ?_⟩
  rw [P.factorization]
  simp only [MvPolynomial.pderiv_mul, map_add, map_mul, hx, mul_zero, zero_add]
  exact mul_ne_zero (by
    simpa only [MvPolynomial.eval_rename, Function.comp_def, Sum.elim_inl] using hxg) hs

end ReducedDeterminant

/-- The exact remaining multiplicity-one assertion at the supported diagonal dimensions.
It concerns the unreduced determinant equation, for every normalization at those dimensions;
no full generic squarefreeness, fiber regularity, or character conclusion is assumed. -/
def SupportedDiagonalMixedPrimeSimplicityInput : Prop :=
  ∀ (p : Pair), p.IsReduced → ∀ (D : TestDecomposition p) (t : Fin D.count)
    (P : ReducedDeterminant (D.dimension t) (D.groupTarget (D.group t))), P.MixedPrimeSimple

/-- Mixed-prime simplicity supplies the exact weaker frozen point input. -/
theorem supportedDiagonalSmoothPointInput_of_mixedPrimeSimple
    (hSimple : SupportedDiagonalMixedPrimeSimplicityInput) : SupportedDiagonalSmoothPointInput := by
  intro p hp hLR T
  obtain ⟨S⟩ := splitDiagonalFamilyInput p hp hLR T
  obtain ⟨y, x, s, hy, _hg, hx, hs, _hC⟩ :=
    S.columnDiagonal.exists_sourceSmoothPoint_of_mixedPrimeSimple
      (hSimple p hp T.decomposition T.column S.columnDiagonal)
      S.column_nonconstant S.openPolynomial S.open_nonzero
  exact ⟨S, y, x, s, hy, hx, hs⟩

end StretchedLRFiniteness.Skeleton
