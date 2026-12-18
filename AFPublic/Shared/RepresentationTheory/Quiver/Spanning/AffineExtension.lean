/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.ExtensionTrace
import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.ScalarExtensionReflection
import Mathlib.Tactic

/-! # Reflection of polynomial extension boundaries -/

public section

noncomputable section

namespace Quiver.RepSpace.Spanning

open Reduction MvPolynomial

variable {Q k : Type} [Field k] [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]
variable {a b : Q → ℕ}

private abbrev Poly (Q k : Type) [Quiver.{0} Q] [Field k] := MvPolynomial (ScalarArrow Q) k

private def specialize (o : ∀ i, Fin (b i)) :
    MvPolynomial (RepVar b) k →+* Poly Q k :=
  eval₂Hom C fun v => if v.2.1 = o v.1.2.1 ∧ v.2.2 = o v.1.1 then X v.1 else 0

private def scalarDiff (o : ∀ i, Fin (b i)) (U : CoordRep k Q a) :=
  matrixDifferential a b (Poly Q k)
    (fun i j e r s => C (LinearMap.toMatrix' (U i j e) r s))
    (fun i j e r s => if r = o j ∧ s = o i then X ⟨i, j, e⟩ else 0)

open Classical in
private theorem specialize_diff (o : ∀ i, Fin (b i)) (τ : AIdx a b ≃ VIdx a b)
    (U : CoordRep k Q a) :
    (specialize o).mapMatrix (rightSchofieldMatrix τ U) =
      (LinearMap.toMatrix' (scalarDiff o U)).submatrix id τ := by
  refine Matrix.ext fun i j ↦ ?_
  simp [specialize, rightSchofieldMatrix, rightSpecialization, diffMatrixPoly,
    LinearMap.toMatrix'_apply, scalarDiff, matrixDifferential, Pi.single_apply,
    arrowCoords, apply_ite, ← ite_and, and_comm]

open Classical in
private def put (a : Q → ℕ) (i : Q) (f : Fin (a i) → Poly Q k) :
    ∀ j, Fin (a j) → Poly Q k := Pi.single i f

open Classical in
private theorem specialize_block (o : ∀ i, Fin (b i)) (τ : AIdx a b ≃ VIdx a b)
    (ξ : CoordRep k Q a) (e : ScalarArrow Q) (p : Fin (a e.1)) (j : Q) (r : Fin (a j)) :
    (specialize o).mapMatrix (sourceExtensionBlock τ ξ)
        ⟨e, o e.2.1, p⟩ (τ.symm ⟨j, o j, r⟩) =
      -put a e.2.1 (fun t => C (LinearMap.toMatrix' (ξ e.1 e.2.1 e.2.2) t p)) j r := by
  change specialize o (C (diffMatrix ξ (0 : CoordRep k Q b) _ (τ (τ.symm _)))) = _
  rw [Equiv.apply_symm_apply, diffMatrix, coordinateDifferential_eq]
  by_cases h : e.2.1 = j
  · subst j
    simp [put, specialize, LinearMap.toMatrix'_apply, matrixDifferential, Pi.single_apply]
  · simp [put, specialize, LinearMap.toMatrix'_apply, matrixDifferential, h]

open Classical in
private theorem scalar_column (o : ∀ i, Fin (b i)) (τ : AIdx a b ≃ VIdx a b)
    (U : CoordRep k Q a) (S : Matrix (AIdx a b) (AIdx a b) (Poly Q k))
    (e : ScalarArrow Q) (p : Fin (a e.1)) (l : AIdx a b) :
    ((LinearMap.toMatrix' (scalarDiff o U)).submatrix id τ * S) ⟨e, o e.2.1, p⟩ l =
      X e * S (τ.symm ⟨e.1, o e.1, p⟩) l -
        ∑ t, S (τ.symm ⟨e.2.1, o e.2.1, t⟩) l *
          C (LinearMap.toMatrix' (U e.1 e.2.1 e.2.2) t p) := by
  let f := fun v => S (τ.symm v) l
  have he : ((LinearMap.toMatrix' (scalarDiff o U)).submatrix id τ * S) ⟨e, o e.2.1, p⟩ l =
      (LinearMap.toMatrix' (scalarDiff o U)).mulVec f ⟨e, o e.2.1, p⟩ := by
    rw [Matrix.mul_apply, Matrix.mulVec, dotProduct, ← Equiv.sum_comp τ]
    simp [f]
  rw [he, ← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
  simp [scalarDiff, matrixDifferential, f, ite_mul]

omit [∀ i j : Q, Fintype (i ⟶ j)] in
open Classical in
private theorem scalar_row (o : ∀ i, Fin (b i)) (V : CoordRep k Q a)
    (e : ScalarArrow Q) (w : Fin (b e.2.1) → Fin (a e.1) → Poly Q k)
    (j : Q) (r : Fin (a j)) :
    (∑ y, ∑ p, w y p * LinearMap.toMatrix' (scalarDiff o V)
      ⟨e, y, p⟩ ⟨j, o j, r⟩) =
      put a e.1 (fun t => X e * w (o e.2.1) t) j r -
      put a e.2.1 (fun t => ∑ p, C (LinearMap.toMatrix' (V e.1 e.2.1 e.2.2) t p) *
        w (o e.2.1) p) j r := by
  simp only [LinearMap.toMatrix'_apply, scalarDiff, matrixDifferential, LinearMap.coe_mk,
    AddHom.coe_mk, mul_sub, Finset.sum_sub_distrib]
  congr 1
  · by_cases h : e.1 = j
    · subst j
      rw [Finset.sum_eq_single (o e.2.1)]
      · simp [put, Pi.single_apply, ite_and, mul_ite, mul_comm]
      · exact fun y _ hy ↦ by simp [hy]
      · simp
    · simp [put, h]
  · by_cases h : e.2.1 = j
    · subst j
      rw [Finset.sum_eq_single (o e.2.1)]
      · simp [put, Pi.single_apply, ite_mul, mul_comm]
      · exact fun y _ hy ↦ by simp [hy]
      · simp
    · simp [put, h]

private abbrev VBlock (Q k : Type) [Quiver.{0} Q] [Field k] (a : Q → ℕ) :=
  ∀ i j, Fin (a i) → Fin (a j) → Poly Q k

private abbrev ABlock (Q k : Type) [Quiver.{0} Q] [Field k] (a : Q → ℕ) :=
  ∀ e f : ScalarArrow Q, Fin (a e.1) → Fin (a f.1) → Poly Q k

open Classical in
private def ScalarBoundary (U V ξ : CoordRep k Q a) (S : VBlock Q k a) (T : ABlock Q k a) :
    Prop :=
  ∀ (e : ScalarArrow Q) (p : Fin (a e.1)) (j : Q) (r : Fin (a j)),
    -put a e.2.1 (fun t => C (LinearMap.toMatrix' (ξ e.1 e.2.1 e.2.2) t p)) j r =
      (X e * S e.1 j p r -
        ∑ t, S e.2.1 j t r * C (LinearMap.toMatrix' (U e.1 e.2.1 e.2.2) t p)) +
      ∑ f : ScalarArrow Q, (put a f.1 (fun t => X f * T e f p t) j r -
        put a f.2.1 (fun t => ∑ q, C (LinearMap.toMatrix' (V f.1 f.2.1 f.2.2) t q) *
          T e f p q) j r)

open Classical in
private theorem scalarBoundary_of_polynomial (o : ∀ i, Fin (b i)) (τ : AIdx a b ≃ VIdx a b)
    (U V ξ : CoordRep k Q a) (S T : Matrix (AIdx a b) (AIdx a b) (MvPolynomial (RepVar b) k))
    (h : sourceExtensionBlock τ ξ = rightSchofieldMatrix τ U * S +
      T * rightSchofieldMatrix τ V) :
    ∃ S T, ScalarBoundary U V ξ S T := by
  let L := (specialize o).mapMatrix S
  let R := (specialize o).mapMatrix T
  refine ⟨fun i j p r => L (τ.symm ⟨i, o i, p⟩) (τ.symm ⟨j, o j, r⟩),
    fun e f p r => R ⟨e, o e.2.1, p⟩ ⟨f, o f.2.1, r⟩, fun e p j r ↦ ?_⟩
  have he := congrArg (specialize o).mapMatrix h
  rw [map_add, map_mul, map_mul, specialize_diff, specialize_diff] at he
  rw [← specialize_block o τ, he, Matrix.add_apply, scalar_column]
  congr 1
  rw [Matrix.mul_apply, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [Fintype.sum_prod_type]
  simp only [Matrix.submatrix_apply, id_eq, Equiv.apply_symm_apply]
  exact scalar_row o V f (fun y q => R ⟨e, o e.2.1, p⟩ ⟨f, y, q⟩) j r

private def entries {m d : ℕ} (f : Fin m → Fin d → Poly Q k) :
    ArrowCoefficients Q ((Fin m → k) →ₗ[k] (Fin d → k)) :=
  fun n => Matrix.toLin' (Matrix.of fun r p => (f p r).coeff n)

omit [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] in
private theorem entries_shift {m d : ℕ} (f : Fin m → Fin d → Poly Q k)
    (e : ScalarArrow Q) (n) (r : Fin d) (p : Fin m) :
    LinearMap.toMatrix' (coefficientShift (k := k) e (entries f) n) r p =
      (X e * f p r).coeff n := by
  rw [← congrFun (coefficientShift_polynomial e (f p r)) n]
  simp only [coefficientShift, LinearMap.coe_mk, AddHom.coe_mk]
  split <;> simp [entries]

omit [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] in
open Classical in
private theorem put_coeff {m : ℕ} (a : Q → ℕ) (i : Q)
    (f : Fin m → Fin (a i) → Poly Q k)
    (g : ArrowCoefficients Q ((Fin m → k) →ₗ[k] (Fin (a i) → k)))
    (j : Q) (n : ScalarArrow Q →₀ ℕ) (r : Fin (a j)) (p : Fin m)
    (h : ∀ t, LinearMap.toMatrix' (g n) t p = (f p t).coeff n) :
    LinearMap.toMatrix'
      ((Pi.single i g : ∀ u, ArrowCoefficients Q ((Fin m → k) →ₗ[k] (Fin (a u) → k)))
        j n) r p =
      (put a i (f p) j r).coeff n := by
  by_cases hij : j = i
  · subst j
    simpa [put] using h r
  · simp [put, hij]

open Classical in
private theorem extract_boundary (U V ξ : CoordRep k Q a) (S : VBlock Q k a) (T : ABlock Q k a)
    (h : ScalarBoundary U V ξ S T) :
    ScalarCoefficientBoundary U V ξ (fun i j => entries (S i j)) (fun e f => entries (T e f)) := by
  intro s t e
  funext j n
  refine LinearMap.toMatrix'.injective (Matrix.ext fun r p ↦ ?_)
  have he := congrArg (fun f : Poly Q k => f.coeff n) (h ⟨s, t, e⟩ p j r)
  simp only [coeff_neg, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_sub, coeff_sum] at he
  simp only [Pi.neg_apply, Pi.add_apply, Pi.sub_apply, Finset.sum_apply, map_neg, map_add,
    map_sub, map_sum, Matrix.neg_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.sum_apply]
  refine Eq.trans ?_ (he.trans ?_)
  · congr 1
    apply put_coeff a t (fun p u => C (LinearMap.toMatrix' (ξ s t e) u p))
    intro u
    by_cases hn : n = 0 <;> simp [hn, coeff_C, eq_comm]
  · congr 1
    · congr 1
      · exact (entries_shift (S s j) ⟨s, t, e⟩ n r p).symm
      · simp only [LinearMap.toMatrix'_comp, entries, LinearMap.toMatrix'_toLin',
          Matrix.mul_apply, Matrix.of_apply]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [mul_comm _ (C _), coeff_C_mul, mul_comm]
    · refine Finset.sum_congr rfl fun f _ ↦ ?_
      symm
      congr 1
      · apply put_coeff a f.1 (fun p u => X f * T ⟨s, t, e⟩ f p u)
        exact fun _ => entries_shift (T ⟨s, t, e⟩ f) f n _ p
      · apply put_coeff a f.2.1 (fun p u => ∑ q,
          C (LinearMap.toMatrix' (V f.1 f.2.1 f.2.2) u q) * T ⟨s, t, e⟩ f p q)
        intro u
        simp only [LinearMap.toMatrix'_comp, entries, LinearMap.toMatrix'_toLin',
          Matrix.mul_apply, Matrix.of_apply, coeff_sum, coeff_C_mul]

open Classical in
theorem sourceExtensionBlock_reflects_boundary {height : Q → ℕ}
    (hQ : ∀ i j : Q, (i ⟶ j) → height i < height j) (hb : ∀ i, 0 < b i)
    (τ : AIdx a b ≃ VIdx a b) (U V ξ : CoordRep k Q a)
    (S T : Matrix (AIdx a b) (AIdx a b) (MvPolynomial (RepVar b) k))
    (h : sourceExtensionBlock τ ξ = rightSchofieldMatrix τ U * S +
      T * rightSchofieldMatrix τ V) :
    ξ ∈ LinearMap.range (homDifferential U V) := by
  obtain ⟨S', T', h'⟩ :=
    scalarBoundary_of_polynomial (fun i => ⟨0, hb i⟩) τ U V ξ S T h
  exact scalarCoefficientBoundary_coboundary hQ U V ξ _ _
    (extract_boundary U V ξ S' T' h')

end Quiver.RepSpace.Spanning
