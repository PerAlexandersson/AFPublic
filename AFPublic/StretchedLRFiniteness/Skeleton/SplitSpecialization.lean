/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.ReducibleAssembly
import AFPublic.Shared.AlgebraicGeometry.AffineVariety.Hypersurface
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Tactic
import AFPublic.Shared.RingTheory.MvPolynomial.JacobianDirectional
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.CharZero.Infinite

/-!
# Split specialization and transverse lines

Source: companion `core-completion-of-the-argument`, the diagonal identification and
simple-root paragraphs. We separate the elementary algebra from the remaining split-target
geometry. Algebraic closure is essential for a rational zero; squarefreeness alone over an
arbitrary characteristic-zero field does not supply one.
-/

@[expose] public section

noncomputable section

namespace MvPolynomial

variable {k σ : Type*} [Field k] [CharZero k] [IsAlgClosed k]

/-- A nonconstant squarefree polynomial has a smooth rational zero over an algebraically
closed field of characteristic zero. We choose a point on one irreducible component away
from both the other components and one partial derivative of that component. -/
theorem exists_smooth_zero_of_squarefree {f : MvPolynomial σ k}
    (hf : Squarefree f) (hu : ¬ IsUnit f) :
    ∃ (x : σ → k) (s : σ), eval x f = 0 ∧ eval x (pderiv s f) ≠ 0 := by
  obtain ⟨g, hg, hgf⟩ := WfDvdMonoid.exists_irreducible_factor hu hf.ne_zero
  obtain ⟨h, rfl⟩ := hgf
  have hgh : ¬ g ∣ h := by
    intro hd
    exact hg.not_isUnit (hf g (mul_dvd_mul_left g hd))
  obtain ⟨s, hs⟩ := exists_not_dvd_pderiv hg
  have hprod : ¬ g ∣ pderiv s g * h := fun hd ↦
    (hg.prime.dvd_or_dvd hd).elim hs hgh
  have hpoint : ∃ x : σ → k, eval x g = 0 ∧ eval x (pderiv s g * h) ≠ 0 := by
    by_contra hn
    push Not at hn
    exact hprod (dvd_of_forall_eval_eq_zero hg hn)
  obtain ⟨x, hx, hdx⟩ := hpoint
  refine ⟨x, s, by simp [hx], ?_⟩
  simpa only [pderiv_mul, map_add, map_mul, hx, zero_mul, zero_add, add_zero] using hdx

/-- The coordinate line in direction `s`, based at `x`. -/
def coordinateLine (x : σ → k) (s : σ) (j : σ) : Polynomial k := by
  classical
  exact Polynomial.C (x j) + Polynomial.X * Polynomial.C (if j = s then 1 else 0)

omit [CharZero k] [IsAlgClosed k] in
/-- The line restriction evaluates to the original polynomial at the base point. -/
theorem eval_coordinateLine_zero (f : MvPolynomial σ k) (x : σ → k) (s : σ) :
    (eval₂Hom Polynomial.C (coordinateLine x s) f).eval 0 = eval x f := by
  classical
  have he : (Polynomial.evalRingHom (0 : k)).comp
      (eval₂Hom Polynomial.C (coordinateLine x s)) = eval x := by
    apply ringHom_ext
    · intro a
      simp
    · intro j
      simp only [RingHom.comp_apply, eval₂Hom_X', coordinateLine]
      split_ifs <;> simp
  exact DFunLike.congr_fun he f

variable [Finite σ]

omit [CharZero k] [IsAlgClosed k] in
/-- The first derivative along a coordinate line is the corresponding partial derivative. -/
theorem derivative_coordinateLine_zero (f : MvPolynomial σ k) (x : σ → k) (s : σ) :
    (eval₂Hom Polynomial.C (coordinateLine x s) f).derivative.eval 0 =
      eval x (pderiv s f) := by
  classical
  let := Fintype.ofFinite σ
  rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]
  simp only [Nat.cast_zero, zero_add, mul_one]
  change (eval₂Hom Polynomial.C (fun j ↦
    Polynomial.C (x j) + Polynomial.X * Polynomial.C (if j = s then 1 else 0)) f).coeff 1 = _
  have h := TauCeti.jacobiMatrixAt_mulVec_apply_eq_coeff_one
    (fun _ : Unit ↦ f) x (fun j ↦ if j = s then 1 else 0) ()
  simpa [Matrix.mulVec, dotProduct, TauCeti.jacobiMatrixAt_apply,
    aeval_def] using h.symm

end MvPolynomial

namespace MvPolynomial

variable {k K σ : Type*} [Field k] [Field K] [Algebra k K] [IsAlgClosed k] [Finite σ]

/-- An extension-valued zero avoiding one polynomial gives a base-field zero avoiding it.
This elementary form of Nullstellensatz allows us to descend a geometric generic smooth
point together with a prescribed nonempty open condition on its parameters. -/
theorem exists_eval_eq_zero_and_ne_zero_of_extension
    (f g : MvPolynomial σ k) (x : σ → K)
    (hf : aeval x f = 0) (hg : aeval x g ≠ 0) :
    ∃ y : σ → k, eval y f = 0 ∧ eval y g ≠ 0 := by
  by_contra hn
  push Not at hn
  have hvan : g ∈ vanishingIdeal k (zeroLocus k (Ideal.span {f})) := by
    intro y hy
    exact hn y (by simpa only [aeval_eq_eval] using
      (hy f (Ideal.mem_span_singleton_self f)))
  rw [vanishingIdeal_zeroLocus_eq_radical] at hvan
  obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp hvan
  obtain ⟨h, hh⟩ := Ideal.mem_span_singleton.mp hn
  have hz : aeval x g ^ n = 0 := by
    rw [← map_pow, hh, map_mul, hf, zero_mul]
  exact (pow_ne_zero n hg) hz

end MvPolynomial

namespace StretchedLRFiniteness.Skeleton

open Quiver Quiver.RepSpace LittlewoodRichardson

section SpecializingParameters

variable {σ τ : Type}

local notation "F" => FractionRing (MvPolynomial τ ℂ)
local notation "L" => AlgebraicClosure F

/-- Generic target coordinates in the algebraic closure of their rational-function field. -/
def geometricTargetPoint (j : τ) : L :=
  algebraMap F L (algebraMap (MvPolynomial τ ℂ) F (MvPolynomial.X j))

/-- Iterated evaluation at the geometric generic target is ordinary joint evaluation. -/
theorem eval_atGeometricGenericTarget (f : MvPolynomial (σ ⊕ τ) ℂ)
    (x : σ → L) :
    MvPolynomial.eval x (atGeometricGenericTarget f) =
      MvPolynomial.aeval (Sum.elim x geometricTargetPoint) f := by
  have he : (MvPolynomial.eval x).comp
      ((MvPolynomial.map (algebraMap F L)).comp
        (MvPolynomial.eval₂Hom (algebraMap ℂ (MvPolynomial σ F))
          (Sum.elim MvPolynomial.X (fun j ↦ MvPolynomial.C
            (algebraMap (MvPolynomial τ ℂ) F (MvPolynomial.X j)))))) =
      (MvPolynomial.aeval (Sum.elim x geometricTargetPoint)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_C, MvPolynomial.map_C,
        MvPolynomial.algebraMap_apply, MvPolynomial.eval_C, MvPolynomial.aeval_C,
        AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe]
      exact (IsScalarTower.algebraMap_apply ℂ (FractionRing (MvPolynomial τ ℂ))
        (AlgebraicClosure (FractionRing (MvPolynomial τ ℂ))) a).symm
    · rintro (i | j) <;> simp [geometricTargetPoint]
  exact DFunLike.congr_fun he f

/-- Partial derivatives in the source variables commute with geometric generic evaluation. -/
theorem pderiv_atGeometricGenericTarget (f : MvPolynomial (σ ⊕ τ) ℂ) (s : σ) :
    MvPolynomial.pderiv s (atGeometricGenericTarget f) =
      atGeometricGenericTarget (MvPolynomial.pderiv (Sum.inl s) f) := by
  rw [atGeometricGenericTarget, MvPolynomial.pderiv_map]
  congr 1
  exact (MvPolynomial.aeval_sumElim_pderiv_inl f
    (fun j ↦ algebraMap (MvPolynomial τ ℂ) _ (MvPolynomial.X j)) s).symm

variable [Finite σ] [Finite τ]

/-- A geometrically squarefree nonconstant generic fibre has a complex smooth zero
above every nonempty principal open of the target. In particular we need not assume
that a specified complex specialization remains squarefree. -/
theorem exists_smooth_specialization_on_open (f : MvPolynomial (σ ⊕ τ) ℂ)
    (hf : Squarefree (atGeometricGenericTarget f))
    (hu : ¬ IsUnit (atGeometricGenericTarget f))
    (b : MvPolynomial τ ℂ) (hb : b ≠ 0) :
    ∃ (y : τ → ℂ) (x : σ → ℂ) (s : σ),
      MvPolynomial.eval y b ≠ 0 ∧
      MvPolynomial.eval (Sum.elim x y) f = 0 ∧
      MvPolynomial.eval (Sum.elim x y) (MvPolynomial.pderiv (Sum.inl s) f) ≠ 0 := by
  obtain ⟨x, s, hx, hs⟩ := MvPolynomial.exists_smooth_zero_of_squarefree hf hu
  rw [pderiv_atGeometricGenericTarget, eval_atGeometricGenericTarget] at hs
  rw [eval_atGeometricGenericTarget] at hx
  have hb' : MvPolynomial.aeval (Sum.elim x geometricTargetPoint)
      (MvPolynomial.rename Sum.inr b : MvPolynomial (σ ⊕ τ) ℂ) ≠ 0 := by
    have he : (MvPolynomial.aeval (Sum.elim x geometricTargetPoint)).toRingHom.comp
        (MvPolynomial.rename Sum.inr).toRingHom =
        (algebraMap (FractionRing (MvPolynomial τ ℂ))
          (AlgebraicClosure (FractionRing (MvPolynomial τ ℂ)))).comp
          (algebraMap (MvPolynomial τ ℂ) (FractionRing (MvPolynomial τ ℂ))) := by
      apply MvPolynomial.ringHom_ext
      · intro a
        simp only [RingHom.comp_apply, MvPolynomial.rename_C,
          AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_C]
        simp only [← IsScalarTower.algebraMap_apply]
        exact IsScalarTower.algebraMap_apply ℂ (MvPolynomial τ ℂ) L a
      · intro j
        simp [geometricTargetPoint]
    change ((MvPolynomial.aeval (Sum.elim x geometricTargetPoint)).toRingHom.comp
      (MvPolynomial.rename Sum.inr).toRingHom) b ≠ 0
    rw [he]
    exact (map_ne_zero_iff _ (algebraMap F L).injective).mpr
      ((map_ne_zero_iff _ (IsFractionRing.injective (MvPolynomial τ ℂ) F)).mpr hb)
  obtain ⟨z, hz, hdz⟩ := MvPolynomial.exists_eval_eq_zero_and_ne_zero_of_extension f
    (MvPolynomial.pderiv (Sum.inl s) f * MvPolynomial.rename Sum.inr b)
    (Sum.elim x geometricTargetPoint) hx (by simpa using mul_ne_zero hs hb')
  have he : Sum.elim (fun i ↦ z (Sum.inl i)) (fun j ↦ z (Sum.inr j)) = z := by
    funext a
    cases a <;> rfl
  refine ⟨fun j ↦ z (Sum.inr j), fun i ↦ z (Sum.inl i), s, ?_, ?_, ?_⟩
  · have := (mul_ne_zero_iff.mp (by simpa only [map_mul] using hdz)).2
    simpa only [MvPolynomial.eval_rename, Function.comp_def] using this
  · simpa only [he] using hz
  · have := (mul_ne_zero_iff.mp (by simpa only [map_mul] using hdz)).1
    simpa only [he] using this

end SpecializingParameters

section ComplexSpecialization

variable {σ τ : Type}

/-- Specialize the target coordinates to complex scalars, retaining the source variables. -/
def atComplexTarget (f : MvPolynomial (σ ⊕ τ) ℂ) (y : τ → ℂ) : MvPolynomial σ ℂ :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (Sum.elim MvPolynomial.X (fun j ↦ MvPolynomial.C (y j))) f

/-- Evaluating a complex fibre is the same as evaluating the joint polynomial. -/
theorem eval_atComplexTarget (f : MvPolynomial (σ ⊕ τ) ℂ) (y : τ → ℂ) (x : σ → ℂ) :
    MvPolynomial.eval x (atComplexTarget f y) = MvPolynomial.eval (Sum.elim x y) f := by
  have he : (MvPolynomial.eval x).comp (MvPolynomial.eval₂Hom MvPolynomial.C
      (Sum.elim MvPolynomial.X (fun j ↦ MvPolynomial.C (y j)))) =
      MvPolynomial.eval (Sum.elim x y) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp
    · rintro (i | j) <;> simp
  exact DFunLike.congr_fun he f

/-- Source partial derivatives commute with complex target specialization. -/
theorem pderiv_atComplexTarget (f : MvPolynomial (σ ⊕ τ) ℂ) (y : τ → ℂ) (s : σ) :
    MvPolynomial.pderiv s (atComplexTarget f y) =
      atComplexTarget (MvPolynomial.pderiv (Sum.inl s) f) y := by
  exact (MvPolynomial.aeval_sumElim_pderiv_inl f y s).symm

variable {K : Type} [Field K] [Finite σ]

/-- A transverse complex line stays transverse after extending the coefficient field
and multiplying by a nonzero scalar. The simple root is still zero. -/
theorem exists_simple_root_line_of_associated_map
    (base : ℂ →+* K) {P : MvPolynomial σ K} {f : MvPolynomial σ ℂ}
    (hP : Associated P (MvPolynomial.map base f))
    (x : σ → ℂ) (s : σ) (h0 : MvPolynomial.eval x f = 0)
    (h1 : MvPolynomial.eval x (MvPolynomial.pderiv s f) ≠ 0) :
    ∃ line : σ → Polynomial K,
      (MvPolynomial.eval₂Hom Polynomial.C line P).eval 0 = 0 ∧
      (MvPolynomial.eval₂Hom Polynomial.C line P).derivative.eval 0 ≠ 0 := by
  let line : σ → Polynomial K := fun j ↦ (MvPolynomial.coordinateLine x s j).map base
  have he : (MvPolynomial.eval₂Hom Polynomial.C line).comp (MvPolynomial.map base) =
      (Polynomial.mapRingHom base).comp
        (MvPolynomial.eval₂Hom Polynomial.C (MvPolynomial.coordinateLine x s)) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp
    · intro j
      simp [line]
  have hline := DFunLike.congr_fun he f
  change MvPolynomial.eval₂Hom Polynomial.C line (MvPolynomial.map base f) =
    Polynomial.map base
      (MvPolynomial.eval₂Hom Polynomial.C (MvPolynomial.coordinateLine x s) f) at hline
  obtain ⟨c, hc⟩ := exists_scalar_mul_of_associated hP
  have h0' := (MvPolynomial.eval_coordinateLine_zero f x s).trans h0
  have h1' := (MvPolynomial.derivative_coordinateLine_zero f x s).trans_ne h1
  refine ⟨line, ?_, ?_⟩
  · rw [hc, map_mul, MvPolynomial.eval₂Hom_C, hline]
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_zero_map,
      h0', map_zero, mul_zero]
  · rw [hc, map_mul, MvPolynomial.eval₂Hom_C, hline]
    simpa [Polynomial.derivative_mul, Polynomial.derivative_map,
      Polynomial.eval_zero_map] using mul_ne_zero c.ne_zero
        ((map_ne_zero_iff base base.injective).mpr h1')

end ComplexSpecialization

namespace ReducedDeterminant

variable {Q : Type} [Quiver Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]
  {α β : Q → ℕ} (P : ReducedDeterminant α β)

/-- A positive source degree prevents the geometric generic reduced polynomial from
being a unit. This separates nonconstancy from the squarefreeness supplied by P6. -/
theorem geometricGeneric_not_isUnit_of_totalDegree_pos
    (hdeg : 0 < (atGenericTarget P.polynomial).totalDegree) :
    ¬ IsUnit (atGeometricGenericTarget P.polynomial) := by
  intro hu
  have hc := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp
    (MvPolynomial.isUnit_iff_totalDegree_of_isReduced.mp hu).2
  have he : atGenericTarget P.polynomial =
      MvPolynomial.C ((atGenericTarget P.polynomial).coeff 0) := by
    apply MvPolynomial.map_injective (algebraMap (TargetFunctionField β)
      (TargetAlgebraicClosure β))
      (algebraMap (TargetFunctionField β) (TargetAlgebraicClosure β)).injective
    simpa only [atGeometricGenericTarget, MvPolynomial.coeff_map, MvPolynomial.map_C]
      using hc
  rw [he, MvPolynomial.totalDegree_C] at hdeg
  exact (lt_irrefl 0) hdeg

end ReducedDeterminant

namespace TestRelation

variable {p : Pair} (T : TestRelation p)

/-- The remaining split-target geometry, with one column-group target still variable.

For parameters in a nonempty principal open, the row is its generic diagonal reduced
determinant, and the column is the complex fibre of its own diagonal reduced determinant,
both up to scalar. The column diagonal is nonconstant. Squarefreeness, a smooth complex
zero, a transverse line, and a rational simple root are conclusions, not fields.

The companion derives these identifications from split-target projective dependence,
spanning, and cancellation of the cross factors. Those geometric steps remain explicit.
-/
structure SplitDiagonalFamily where
  rowDiagonal : ReducedDeterminant (T.decomposition.dimension T.row)
    (T.decomposition.groupTarget (T.decomposition.group T.row))
  columnDiagonal : ReducedDeterminant (T.decomposition.dimension T.column)
    (T.decomposition.groupTarget (T.decomposition.group T.column))
  column_nonconstant : 0 < (atGenericTarget columnDiagonal.polynomial).totalDegree
  openPolynomial : MvPolynomial
    (RepVar (T.decomposition.groupTarget (T.decomposition.group T.column))) ℂ
  open_nonzero : openPolynomial ≠ 0
  point : (RepVar (T.decomposition.groupTarget (T.decomposition.group T.column)) → ℂ) →
    RepVar p.target →
      TargetFunctionField (T.decomposition.groupTarget (T.decomposition.group T.row))
  row_nonzero : ∀ y, MvPolynomial.eval y openPolynomial ≠ 0 →
    MvPolynomial.map (MvPolynomial.eval₂Hom (algebraMap ℂ _) (point y))
      (parameterPolynomial (T.decomposition.test T.row).polynomial) ≠ 0
  row_diagonal : ∀ y, MvPolynomial.eval y openPolynomial ≠ 0 → Associated
    (MvPolynomial.map (MvPolynomial.eval₂Hom (algebraMap ℂ _) (point y))
      (parameterPolynomial (T.decomposition.test T.row).polynomial))
    (atGenericTarget rowDiagonal.polynomial)
  column_diagonal : ∀ y, MvPolynomial.eval y openPolynomial ≠ 0 → Associated
    (MvPolynomial.map (MvPolynomial.eval₂Hom (algebraMap ℂ _) (point y))
      (parameterPolynomial (T.decomposition.test T.column).polynomial))
    (MvPolynomial.map (algebraMap ℂ _)
      (atComplexTarget columnDiagonal.polynomial y))

/-- P6 and the diagonal split family supply the entire specialization required by
`core-lemma-2`, including the transverse line and its simple rational root. -/
theorem SplitDiagonalFamily.exists_splitSpecialization
    (S : T.SplitDiagonalFamily) (h₁ : CoreLemma1) : Nonempty T.SplitSpecialization := by
  have hcol0 : atGenericTarget S.columnDiagonal.polynomial ≠ 0 := by
    intro hz
    have hdeg := S.column_nonconstant
    rw [hz, MvPolynomial.totalDegree_zero] at hdeg
    exact (lt_irrefl 0) hdeg
  have hsq := (h₁ p.quiver _ _
    (S.columnDiagonal.positive_of_generic_ne_zero hcol0) S.columnDiagonal).1
  obtain ⟨y, x, s, hy, hx, hs⟩ := exists_smooth_specialization_on_open
    S.columnDiagonal.polynomial hsq
    (S.columnDiagonal.geometricGeneric_not_isUnit_of_totalDegree_pos S.column_nonconstant)
    S.openPolynomial S.open_nonzero
  have hx' : MvPolynomial.eval x (atComplexTarget S.columnDiagonal.polynomial y) = 0 := by
    rwa [eval_atComplexTarget]
  have hs' : MvPolynomial.eval x (MvPolynomial.pderiv s
      (atComplexTarget S.columnDiagonal.polynomial y)) ≠ 0 := by
    rwa [pderiv_atComplexTarget, eval_atComplexTarget]
  obtain ⟨line, h0, h1⟩ := exists_simple_root_line_of_associated_map
    (algebraMap ℂ _) (S.column_diagonal y hy) x s hx' hs'
  exact ⟨{
    diagonal := S.rowDiagonal
    point := S.point y
    row_nonzero := S.row_nonzero y hy
    row_diagonal := S.row_diagonal y hy
    line := line
    root := 0
    root_zero := h0
    root_simple := h1 }⟩

end TestRelation

/-- Split-target projective dependence and diagonal identification, restricted to the
reduced admissible pairs occurring in P7. This input contains no simple-root data. -/
def SplitDiagonalFamilyInput : Prop :=
  ∀ p : Pair, p.IsReduced → HasLRSubpairRealizations p →
    ∀ T : TestRelation p, Nonempty T.SplitDiagonalFamily

/-- P6 discharges the simple-root part of the old split-specialization input. -/
theorem splitSpecializationInput_of_splitDiagonalFamilyInput
    (h₁ : CoreLemma1) (hDiag : SplitDiagonalFamilyInput) : SplitSpecializationInput := by
  intro p hp hLR T
  obtain ⟨S⟩ := hDiag p hp hLR T
  exact S.exists_splitSpecialization T h₁

/-- Conditional finiteness with split-target diagonal geometry as the reduced input.
P6 supplies geometric squarefreeness, and the algebra above supplies the transverse line
and simple rational root required by the completion assembly. -/
theorem finite_lrStretch_of_core_inputs_and_splitDiagonalFamily
    (hRec : ReciprocalReduction) (hTr : DegreeTransfer) (hRed : ReducedPairExists)
    (hIrr : IrreducibleBranch) (h₁ : CoreLemma1) (h₃ : CoreLemma3)
    (hDiag : SplitDiagonalFamilyInput) {k : ℕ} (hk : 1 ≤ k) :
    {f : ℕ+ → ℕ | ∃ lam μ ν : YoungDiagram,
      (f = fun n : ℕ+ ↦ lrStretch lam μ ν n) ∧ f 1 = k}.Finite := by
  exact finite_lrStretch_of_core_inputs hRec hTr hRed hIrr h₁ h₃
    (splitSpecializationInput_of_splitDiagonalFamilyInput h₁ hDiag) hk

end StretchedLRFiniteness.Skeleton
