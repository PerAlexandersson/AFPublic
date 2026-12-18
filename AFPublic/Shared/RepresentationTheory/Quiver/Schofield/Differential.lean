/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.Chart
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic
import AFPublic.Shared.RingTheory.MvPolynomial.JacobianDirectional
import AFPublic.Shared.RepresentationTheory.Quiver.GenericHomExt
public import TauCeti.RingTheory.MvPolynomial.Jacobian.Basic

/-! # The differential of the graph chart -/

@[expose] public section

namespace Quiver.RepSpace

open Matrix

universe u v w

variable {Q : Type v} [Quiver.{w} Q] {α β : Q → ℕ} {R : Type*} [CommRing R]

namespace ChartPt

@[simp] theorem add_C (p q : ChartPt α β R) : (p + q).C = p.C + q.C := rfl
@[simp] theorem add_A (p q : ChartPt α β R) : (p + q).A = p.A + q.A := rfl
@[simp] theorem add_B (p q : ChartPt α β R) : (p + q).B = p.B + q.B := rfl
@[simp] theorem add_X (p q : ChartPt α β R) : (p + q).X = p.X + q.X := rfl
@[simp] theorem smul_C (e : R) (p : ChartPt α β R) : (e • p).C = e • p.C := rfl
@[simp] theorem smul_A (e : R) (p : ChartPt α β R) : (e • p).A = e • p.A := rfl
@[simp] theorem smul_B (e : R) (p : ChartPt α β R) : (e • p).B = e • p.B := rfl
@[simp] theorem smul_X (e : R) (p : ChartPt α β R) : (e • p).X = e • p.X := rfl

end ChartPt

/-- The first-order variation of the chart at `p` in direction `w`. -/
def chartLinear (p w : ChartPt α β R) (i j : Q) (a : i ⟶ j) :
    Matrix (Fin (α j) ⊕ Fin (β j)) (Fin (α i) ⊕ Fin (β i)) R :=
  .fromBlocks (w.A i j a - w.X i j a * p.C i - p.X i j a * w.C i) (w.X i j a)
    (w.C j * p.A i j a + p.C j * w.A i j a - w.B i j a * p.C i -
      p.B i j a * w.C i - w.C j * p.X i j a * p.C i -
      p.C j * w.X i j a * p.C i - p.C j * p.X i j a * w.C i)
    (w.B i j a + w.C j * p.X i j a + p.C j * w.X i j a)

/-- The higher-order remainder, factored by the square of the scalar step. -/
theorem chartBlock_add_smul (p w : ChartPt α β R) (e : R) (i j : Q) (a : i ⟶ j) :
    ∃ N, chartBlock (p + e • w) i j a =
      chartBlock p i j a + e • chartLinear p w i j a + e ^ 2 • N := by
  refine ⟨Matrix.fromBlocks (-w.X i j a * w.C i) 0
    (w.C j * w.A i j a - w.B i j a * w.C i -
      w.C j * w.X i j a * p.C i - w.C j * p.X i j a * w.C i -
      p.C j * w.X i j a * w.C i - e • (w.C j * w.X i j a * w.C i))
    (w.C j * w.X i j a), ?_⟩
  simp only [chartBlock, chartLinear, ChartPt.add_C, ChartPt.add_A, ChartPt.add_B,
    ChartPt.add_X, ChartPt.smul_C, ChartPt.smul_A, ChartPt.smul_B, ChartPt.smul_X,
    Pi.add_apply, Pi.smul_apply,
    Matrix.fromBlocks_smul, Matrix.fromBlocks_add, Matrix.fromBlocks_inj,
    Matrix.add_mul, Matrix.mul_add,
    Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_sub, smul_smul,
    Matrix.neg_mul, smul_neg, smul_zero, Matrix.mul_assoc]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [pow_two, mul_assoc, add_zero] <;> abel

/-- The conjugated lower-left differential is the negative of the standard Hom differential. -/
theorem lowerLeft_conj_chartLinear (p w : ChartPt α β R) (i j : Q) (a : i ⟶ j) :
    (Matrix.fromBlocks (1 : Matrix (Fin (α j)) (Fin (α j)) R) 0 (-p.C j) 1 * chartLinear p w i j a *
      Matrix.fromBlocks 1 0 (p.C i) (1 : Matrix (Fin (β i)) (Fin (β i)) R)).toBlocks₂₁ =
        w.C j * p.A i j a - p.B i j a * w.C i := by
  simp only [chartLinear, Matrix.fromBlocks_multiply, Matrix.toBlocks_fromBlocks₂₁,
    Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero,
    zero_add, Matrix.neg_mul, Matrix.add_mul, Matrix.mul_add,
    Matrix.mul_sub, Matrix.mul_assoc]
  abel

/-- Naturality of the first-order formula. -/
theorem chartLinear_map {S : Type*} [CommRing S] (f : R →+* S)
    (p w : ChartPt α β R) (i j : Q) (a : i ⟶ j) :
    (chartLinear p w i j a).map f = chartLinear (p.map f) (w.map f) i j a := by
  simp [chartLinear, ChartPt.map, Matrix.fromBlocks_map, Matrix.map_sub,
    Matrix.map_add, Matrix.map_mul]

/-- The coefficient of `T` in the chart along a line is its explicit first-order term. -/
theorem coeff_one_chartBlock_line {k : Type u} [CommRing k]
    (p w : ChartPt α β k) (i j : Q) (a : i ⟶ j)
    (r : Fin (α j) ⊕ Fin (β j)) (s : Fin (α i) ⊕ Fin (β i)) :
    (chartBlock (p.map (Polynomial.C : k →+* Polynomial k) +
      (Polynomial.X : Polynomial k) • w.map (Polynomial.C : k →+* Polynomial k))
      i j a r s).coeff 1 = chartLinear p w i j a r s := by
  obtain ⟨N, hN⟩ := chartBlock_add_smul
    (p.map (Polynomial.C : k →+* Polynomial k))
    (w.map (Polynomial.C : k →+* Polynomial k)) Polynomial.X i j a
  rw [← chartBlock_map, ← chartLinear_map] at hN
  have h := congrArg (fun M ↦ (M r s).coeff 1) hN
  simpa only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply,
    Polynomial.coeff_add, Polynomial.coeff_C_succ, Polynomial.coeff_X_mul,
    Polynomial.coeff_C_zero, Polynomial.coeff_X_pow_mul', show ¬ (2 ≤ 1) by decide,
    ↓reduceIte, zero_add, add_zero] using h

/-- The Jacobian of the polynomial chart is the flattened first-order formula. -/
theorem jacobiMatrixAt_chartPoly_mulVec {k : Type u} [Field k]
    [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] (v w : ChartVar α β → k) :
    TauCeti.jacobiMatrixAt (chartPoly α β k) v *ᵥ w =
      flattenBlocks (chartLinear (chartPtEquiv v) (chartPtEquiv w)) := by
  ext t
  rw [TauCeti.jacobiMatrixAt_mulVec_apply_eq_coeff_one, aeval_chartPoly]
  have hp : chartPtEquiv (fun j ↦ Polynomial.C (v j) +
      Polynomial.X * Polynomial.C (w j)) =
        (chartPtEquiv v).map (Polynomial.C : k →+* Polynomial k) +
          (Polynomial.X : Polynomial k) •
            (chartPtEquiv w).map (Polynomial.C : k →+* Polynomial k) := by
    ext <;> rfl
  change (chartBlock (chartPtEquiv (fun j ↦ Polynomial.C (v j) +
    Polynomial.X * Polynomial.C (w j))) t.1.1 t.1.2.1 t.1.2.2
      (finSumFinEquiv.symm t.2.1) (finSumFinEquiv.symm t.2.2)).coeff 1 = _
  rw [hp]
  exact coeff_one_chartBlock_line _ _ _ _ _ _ _

section Field

variable {k : Type u} [Field k] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]

/-- The pair of diagonal representations read from a chart point. -/
noncomputable def repA (v : ChartVar α β → k) : CoordRep k Q α :=
  fun i j a ↦ Matrix.toLin' ((chartPtEquiv v).A i j a)

/-- The quotient diagonal representation read from a chart point. -/
noncomputable def repB (v : ChartVar α β → k) : CoordRep k Q β :=
  fun i j a ↦ Matrix.toLin' ((chartPtEquiv v).B i j a)

/-- The origin in the graph and extension directions, with prescribed diagonal blocks. -/
noncomputable def chartPtOfPair (A : CoordRep k Q α) (B : CoordRep k Q β) : ChartPt α β k where
  C _ := 0
  A i j a := LinearMap.toMatrix' (A i j a)
  B i j a := LinearMap.toMatrix' (B i j a)
  X _ _ _ := 0

/-- Coordinates of the chart point with zero graph and extension directions. -/
noncomputable def chartVarOfPair (A : CoordRep k Q α) (B : CoordRep k Q β) : ChartVar α β → k :=
  chartPtEquiv.symm (chartPtOfPair A B)

omit [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] in
/-- The matrix Hom differential is onto exactly when the extension space vanishes. -/
theorem matrixDifferential_surjective_iff_finrank_extSpace_eq_zero
    [Finite Q] [∀ i j : Q, Finite (i ⟶ j)]
    (A : CoordRep k Q α) (B : CoordRep k Q β) :
    Function.Surjective (matrixDifferential α β k
      (fun i j a ↦ LinearMap.toMatrix' (A i j a))
      (fun i j a ↦ LinearMap.toMatrix' (B i j a))) ↔
        Module.finrank k (extSpace A B) = 0 := by
  let : Fintype Q := Fintype.ofFinite Q
  let : ∀ i j : Q, Fintype (i ⟶ j) := fun i j ↦ Fintype.ofFinite (i ⟶ j)
  have hhom : Function.Surjective (homDifferential A B) ↔
      Module.finrank k (extSpace A B) = 0 := by
    rw [Module.finrank_zero_iff, extSpace, Submodule.Quotient.subsingleton_iff,
      LinearMap.range_eq_top]
  rw [← hhom, ← coordinateDifferential_eq]
  exact ((vertexCoords α β k).symm.toEquiv.surjective_comp _).trans
    (Equiv.comp_surjective _ (arrowCoords α β k).toEquiv)

/-- Sum-indexed matrices of an arbitrary target representation coordinate vector. -/
def unflattenBlocks (y : RepVar (fun i ↦ α i + β i) → R)
    (i j : Q) (a : i ⟶ j) :
    Matrix (Fin (α j) ⊕ Fin (β j)) (Fin (α i) ⊕ Fin (β i)) R :=
  Matrix.of fun r s ↦ y ⟨⟨i, j, a⟩, finSumFinEquiv r, finSumFinEquiv s⟩

omit [CommRing R] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] in
@[simp] theorem flattenBlocks_unflattenBlocks (y : RepVar (fun i ↦ α i + β i) → R) :
    flattenBlocks (unflattenBlocks y) = y := by
  funext t
  simp only [flattenBlocks, unflattenBlocks, Matrix.of_apply, Equiv.apply_symm_apply]

omit [CommRing R] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] in
/-- Equality in affine coordinates is equality of all sum-indexed arrow blocks. -/
theorem flattenBlocks_injective : Function.Injective
    (flattenBlocks (α := α) (β := β) (R := R)) := by
  intro M N h
  funext i j a
  ext r s
  have ht := congrFun h ⟨⟨i, j, a⟩, finSumFinEquiv r, finSumFinEquiv s⟩
  simpa only [flattenBlocks, Equiv.symm_apply_apply] using ht

omit [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] in
/-- At the zero graph and zero extension point, vanishing Ext makes the chart differential onto. -/
theorem chartLinear_surjective_of_finrank_extSpace_eq_zero
    [Finite Q] [∀ i j : Q, Finite (i ⟶ j)]
    (A : CoordRep k Q α) (B : CoordRep k Q β)
    (h : Module.finrank k (extSpace A B) = 0) :
    Function.Surjective (fun w : ChartVar α β → k ↦
      flattenBlocks (chartLinear (chartPtOfPair A B) (chartPtEquiv w))) := by
  intro y
  let T := unflattenBlocks y
  obtain ⟨c, hc⟩ :=
    (matrixDifferential_surjective_iff_finrank_extSpace_eq_zero A B).mpr h
      (fun t ↦ -T t.1.1 t.1.2.1 t.1.2.2 (.inr t.2.1) (.inl t.2.2))
  let w : ChartPt α β k :=
    ⟨fun i ↦ Matrix.of fun r s ↦ c ⟨i, r, s⟩, fun i j a ↦ (T i j a).toBlocks₁₁,
      fun i j a ↦ (T i j a).toBlocks₂₂, fun i j a ↦ (T i j a).toBlocks₁₂⟩
  have he (i j : Q) (a : i ⟶ j) : chartLinear (chartPtOfPair A B) w i j a = T i j a := by
    apply Matrix.ext_iff_blocks.mpr
    dsimp only [chartLinear, chartPtOfPair, w]
    simp only [Matrix.toBlocks_fromBlocks₁₁, Matrix.toBlocks_fromBlocks₁₂,
      Matrix.toBlocks_fromBlocks₂₁, Matrix.toBlocks_fromBlocks₂₂,
      Matrix.zero_mul, Matrix.mul_zero, sub_zero, add_zero]
    refine ⟨trivial, trivial, ?_, trivial⟩
    ext r s
    have ht := congrFun hc ⟨⟨i, j, a⟩, r, s⟩
    simp only [matrixDifferential, LinearMap.coe_mk, AddHom.coe_mk] at ht
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.of_apply]
    change (∑ t, c ⟨j, r, t⟩ * LinearMap.toMatrix' (A i j a) t s) -
      (∑ t, LinearMap.toMatrix' (B i j a) r t * c ⟨i, t, s⟩) =
        T i j a (.inr r) (.inl s)
    linear_combination -ht
  refine ⟨chartPtEquiv.symm w, ?_⟩
  simp only [Equiv.apply_symm_apply]
  rw [show chartLinear (chartPtOfPair A B) w = T by funext i j a; exact he i j a]
  exact flattenBlocks_unflattenBlocks y

omit [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] in
/-- Surjectivity at any graph point forces the matrix Hom differential to be onto. -/
theorem matrixDifferential_surjective_of_chartLinear_surjective
    (p : ChartPt α β k)
    (h : Function.Surjective (fun w : ChartVar α β → k ↦
      flattenBlocks (chartLinear p (chartPtEquiv w)))) :
    Function.Surjective (matrixDifferential α β k p.A p.B) := by
  intro z
  let Z := fun i j (a : i ⟶ j) ↦ Matrix.fromBlocks
    (0 : Matrix (Fin (α j)) (Fin (α i)) k)
    (0 : Matrix (Fin (α j)) (Fin (β i)) k)
    (Matrix.of fun r s ↦ -z ⟨⟨i, j, a⟩, r, s⟩)
    (0 : Matrix (Fin (β j)) (Fin (β i)) k)
  obtain ⟨w, hw⟩ := h (flattenBlocks Z)
  have he := flattenBlocks_injective hw
  refine ⟨fun t ↦ (chartPtEquiv w).C t.1 t.2.1 t.2.2, ?_⟩
  funext t
  have hk := lowerLeft_conj_chartLinear p (chartPtEquiv w) t.1.1 t.1.2.1 t.1.2.2
  rw [congrFun (congrFun (congrFun he t.1.1) t.1.2.1) t.1.2.2] at hk
  change (Matrix.fromBlocks (1 : Matrix (Fin (α t.1.2.1)) (Fin (α t.1.2.1)) k)
    0 (-(p.C t.1.2.1)) 1 * Z t.1.1 t.1.2.1 t.1.2.2 *
    Matrix.fromBlocks 1 0 (p.C t.1.1)
      (1 : Matrix (Fin (β t.1.1)) (Fin (β t.1.1)) k)).toBlocks₂₁ = _ at hk
  unfold Z at hk
  simp only [Matrix.fromBlocks_multiply, Matrix.toBlocks_fromBlocks₂₁,
    Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul,
    add_zero, zero_add] at hk
  have ht := congrFun (congrFun hk t.2.1) t.2.2
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.of_apply] at ht
  change (∑ r, p.B t.1.1 t.1.2.1 t.1.2.2 t.2.1 r *
      (chartPtEquiv w).C t.1.1 r t.2.2) -
    (∑ r, (chartPtEquiv w).C t.1.2.1 t.2.1 r * p.A t.1.1 t.1.2.1 t.1.2.2 r t.2.2) = z t
  linear_combination ht

/-- The reverse implication uses the surjective Jacobian at the zero graph point. -/
theorem jacobiMatrixAt_chartPoly_surjective_of_finrank_extSpace_eq_zero
    (A : CoordRep k Q α) (B : CoordRep k Q β)
    (h : Module.finrank k (extSpace A B) = 0) :
    (TauCeti.jacobiMatrixAt (chartPoly α β k) (chartVarOfPair A B)).mulVec.Surjective := by
  simpa only [Function.Surjective, jacobiMatrixAt_chartPoly_mulVec, chartVarOfPair,
    Equiv.apply_symm_apply] using chartLinear_surjective_of_finrank_extSpace_eq_zero A B h

/-- A surjective Jacobian at any chart point gives a pair with vanishing Ext. -/
theorem finrank_extSpace_eq_zero_of_jacobiMatrixAt_chartPoly_surjective
    (v : ChartVar α β → k)
    (h : (TauCeti.jacobiMatrixAt (chartPoly α β k) v).mulVec.Surjective) :
    Module.finrank k (extSpace (repA (α := α) (β := β) (k := k) v)
      (repB (α := α) (β := β) (k := k) v)) = 0 := by
  apply (matrixDifferential_surjective_iff_finrank_extSpace_eq_zero
    (repA (α := α) (β := β) (k := k) v) (repB (α := α) (β := β) (k := k) v)).mp
  simp only [repA, repB, LinearMap.toMatrix'_toLin']
  apply matrixDifferential_surjective_of_chartLinear_surjective
  simpa only [Function.Surjective, jacobiMatrixAt_chartPoly_mulVec] using h

end Field

end Quiver.RepSpace
