/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.ResidueWeights
import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.FieldDescent
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.Reciprocity
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-! # Equivariant slices for Schofield residues -/

public section

namespace Quiver.RepSpace

open MvPolynomial Reduction

section Interpolation

variable {k δ γ : Type} [Field k] [Infinite k]

/-- Lift membership for every constant choice of the first set of
variables to membership for the original polynomial. -/
theorem mem_of_shear_specializations (J : Ideal (MvPolynomial (δ ⊕ γ) k))
    (p : MvPolynomial (δ ⊕ γ) k)
    (h : ∀ t : δ → k, aeval (Sum.elim (C ∘ t) (X ∘ Sum.inr)) p ∈ J) : p ∈ J := by
  let R := MvPolynomial (δ ⊕ γ) k
  let σ : δ ⊕ γ → MvPolynomial δ R := Sum.elim X (C ∘ X ∘ Sum.inr)
  let P := aeval σ p
  have he (y : δ → R) :
      eval y P = aeval (Sum.elim y (X ∘ Sum.inr)) p := by
    change eval y (eval₂Hom _ σ p) = eval₂Hom _ _ p
    rw [map_eval₂Hom]
    apply eval₂Hom_congr
    · apply RingHom.ext
      exact fun r ↦ eval_C (algebraMap k R r)
    · funext i
      cases i <;> simp [σ]
    · rfl
  have hm (t : δ → k) : eval (fun i => algebraMap k R (t i)) P ∈ J.restrictScalars k := by
    rw [he]
    exact h t
  have hd := Spanning.coeff_mem_of_forall_eval_mem P _ hm
  have hu : eval (X ∘ Sum.inl) P = p := by
    rw [he, show Sum.elim (X ∘ Sum.inl) (X ∘ Sum.inr) = (X : δ ⊕ γ → R) by
      funext i; cases i <;> rfl]
    exact eval₂_eta p
  rw [← hu, P.as_sum, map_sum]
  apply Ideal.sum_mem
  intro d _
  rw [eval_monomial]
  exact J.mul_mem_right _ (hd d)

end Interpolation

variable {Q : Type} [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]
  {a b : Q → ℕ} {θ : Q → ℤ} {A : CoordRep ℂ Q b}

omit [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] in
/-- Evaluate polynomial arrow coordinates as a representation. -/
@[expose] noncomputable def slicePoint {β : Type}
    (F : RepVar b → MvPolynomial β ℂ) (x : β → ℂ) : CoordRep ℂ Q b :=
  (arrowCoords b b ℂ).symm fun i => eval x (F i)

open Classical in
/-- A slice for a maximal-slope block, independent of the two sources
and the extension cochain. The first coordinates parameterize the shear. -/
structure EquivariantSlice (a : Q → ℕ) (E : MaximalSlopeSubrep θ A) where
  δ : Type
  γ : Type
  finite : Finite (δ ⊕ γ)
  F : RepVar b → MvPolynomial (δ ⊕ γ) ℂ
  G : RepVar b → MvPolynomial (δ ⊕ γ) ℂ
  e : RepVar b ↪ δ ⊕ γ
  minor : constantCoeff (polynomialJacobianMinor F e) ≠ 0
  orbit : ∃ y : RepVar b → ℂ, ∀ t : ℂˣ,
    ∃ u : GaugeGroup ℂ Q (fun i => Fin (b i) → ℂ),
      arrowCoords b b ℂ (u • A) = (fun j => constantCoeff (F j)) + (t : ℂ) • y
  shear : ∀ t : δ → ℂ, ∃ u : GaugeGroup ℂ Q (fun i => Fin (b i) → ℂ),
    χ_right a u = 1 ∧ ∀ x : δ ⊕ γ → ℂ,
      slicePoint F (Sum.elim t (x ∘ Sum.inr)) = u • slicePoint G x
  w : δ ⊕ γ → ℤ
  weights : ∀ i, w i ≤ 1
  g : GaugeGroup ℂ Q (fun i => Fin (b i) → ℂ)
  quadratic : ∀ i x, g i (g i x) = (3 / 2 : ℂ) • g i x - (1 / 2 : ℂ) • x
  inverse : ∀ i x, g⁻¹ i (g⁻¹ i x) = (3 : ℂ) • g⁻¹ i x - (2 : ℂ) • x
  p : ℤ
  pos : 0 < p
  character : χ_right a g = (2 : ℂ) ^ p
  scaling : ∀ x, slicePoint G (fun j => (2 : ℂ) ^ w j * x j) = g • slicePoint G x
  reverse : ∀ x : δ ⊕ γ → ℂ, x ≠ 0 → (∀ j, w j ≤ 0 → x j = 0) →
    E.IsNonsplitReverse (slicePoint G x)

namespace EquivariantSlice

variable {E : MaximalSlopeSubrep θ A} (D : EquivariantSlice a E)

open Classical in
/-- Shear coordinates do not change a determinant. -/
theorem determinant (τ : AIdx a b ≃ VIdx a b) (U : CoordRep ℂ Q a) :
    aeval D.F (rightSchofieldMatrix τ U).det = aeval D.G (rightSchofieldMatrix τ U).det := by
  refine MvPolynomial.funext fun x ↦ ?_
  obtain ⟨u, hu, he⟩ := D.shear (x ∘ Sum.inl)
  have hx : slicePoint D.F x = u • slicePoint D.G x := by
    simpa only [show Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) = x by
      funext i; cases i <;> rfl] using he x
  have hv (Z : RepVar b → MvPolynomial (D.δ ⊕ D.γ) ℂ) :
      eval x (aeval Z (rightSchofieldMatrix τ U).det) =
        ((diffMatrix U (slicePoint Z x)).submatrix id τ).det := by
    have hz : arrowCoords b b ℂ (slicePoint Z x) = fun i => eval x (Z i) :=
      LinearEquiv.apply_symm_apply _ _
    rw [← aeval_eq_eval, comp_aeval_apply, ← eval_rightSchofieldMatrix, hz]
    exact (eval (fun i => eval x (Z i))).map_det _
  obtain ⟨L, R, hd, hm, _⟩ := square_gauge_quadratic τ u
  rw [hv, hv, hx, hm, Matrix.det_mul, Matrix.det_mul, mul_right_comm, hd, hu, one_mul]

open Classical in
/-- Polynomial pullback along a fixed shear agrees with the gauge action
on the polynomial before restriction to the slice. -/
private theorem specialize (t : D.δ → ℂ) :
    ∃ u : GaugeGroup ℂ Q (fun i => Fin (b i) → ℂ), ∀ h : MvPolynomial (RepVar b) ℂ,
      aeval (Sum.elim (C ∘ t) (X ∘ Sum.inr)) (aeval D.F h) =
        aeval D.G (polynomialGaugePullback b u h) := by
  obtain ⟨u, _, hu⟩ := D.shear t
  refine ⟨u⁻¹, fun h => ?_⟩
  refine MvPolynomial.funext fun x ↦ ?_
  have he (Z : RepVar b → MvPolynomial (D.δ ⊕ D.γ) ℂ) (y : D.δ ⊕ D.γ → ℂ)
      (f : MvPolynomial (RepVar b) ℂ) :
      aeval y (aeval Z f) = eval (arrowCoords b b ℂ (slicePoint Z y)) f := by
    have hz : arrowCoords b b ℂ (slicePoint Z y) = fun i => eval y (Z i) :=
      LinearEquiv.apply_symm_apply _ _
    rw [comp_aeval_apply, hz]
    rfl
  have hx : (fun i => aeval x (Sum.elim (C ∘ t) (X ∘ Sum.inr) i)) =
      Sum.elim t (x ∘ Sum.inr) := by
    funext i
    cases i <;> simp
  rw [← aeval_eq_eval, comp_aeval_apply, hx, he, he, hu, eval_polynomialGaugePullback,
    inverseGaugeCoords_apply, inv_inv]

open Classical in
/-- The pullback of each numerator lies in the ideal generated by the
restricted numerators, with the shear variables still free. -/
theorem pull (τ : AIdx a b ≃ VIdx a b) (U V ξ : CoordRep ℂ Q a)
    {κ : Type} (Z : κ → MvPolynomial (RepVar b) ℂ)
    (hz : Ideal.span (Set.range Z) = Ideal.span (Set.range (pairNumerators
      (rightSchofieldMatrix τ U) (rightSchofieldMatrix τ V) (sourceExtensionBlock τ ξ))))
    (i : AIdx a b × AIdx a b) :
    aeval D.F (pairNumerators (rightSchofieldMatrix τ U)
      (rightSchofieldMatrix τ V) (sourceExtensionBlock τ ξ) i) ∈
        Ideal.span (Set.range fun j => aeval D.G (Z j)) := by
  apply mem_of_shear_specializations
  intro t
  obtain ⟨u, hu⟩ := D.specialize t
  rw [hu]
  obtain ⟨L, R, he, ht⟩ := sourceExtension_gauge τ u
  have h := pairNumerators_map_mem (polynomialGaugePullback b u).toRingHom _ _ _ _ _ _
    L R (he U) (he V) (ht ξ) i
  rw [← hz] at h
  have hm := Ideal.mem_map_of_mem (aeval D.G).toRingHom h
  rwa [Ideal.map_span, ← Set.range_comp] at hm

open Classical in
/-- A single equivariant slice supplies the residue charts for all
sources and all extension cochains of the given dimension. -/
theorem nonempty_pairResidueChart (D : EquivariantSlice a E)
    (τ : AIdx a b ≃ VIdx a b) (U V ξ : CoordRep ℂ Q a) :
    let M := rightSchofieldMatrix τ U
    let N := rightSchofieldMatrix τ V
    Nonempty (PairResidueChart M.det N.det
      (pairNumerators M N (sourceExtensionBlock τ ξ)) E) := by
  obtain ⟨hU, hV, Z, hz, hr⟩ := schofield_residue_weights τ U V ξ D.G D.w D.g D.p
    D.quadratic D.inverse D.character D.scaling
  exact ⟨{
    β := D.δ ⊕ D.γ
    finite := D.finite
    F := D.F
    G := D.G
    e := D.e
    minor := D.minor
    orbit := D.orbit
    first := D.determinant τ U
    second := D.determinant τ V
    κ := _
    H' := Z
    adapted := fun i => by rw [← hz]; exact Ideal.subset_span (Set.mem_range_self i)
    pull := D.pull τ U V ξ Z hz
    w := D.w
    weights := D.weights
    p := D.p
    q := D.p
    pos := D.pos
    pos' := D.pos
    firstWeight := hU
    secondWeight := hV
    entries := hr
    reverse := D.reverse }⟩

end EquivariantSlice

end Quiver.RepSpace
