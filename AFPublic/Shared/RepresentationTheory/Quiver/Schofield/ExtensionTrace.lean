/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableRaySchofieldLocalization
public import AFPublic.Shared.RepresentationTheory.Quiver.ExtensionDifferential
public import AFPublic.Shared.RepresentationTheory.Quiver.SchofieldDeterminant.Characters
public import AFPublic.Shared.RepresentationTheory.Quiver.SemiInvariant.WeightSpaces
public import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Trace
import AFPublic.Shared.LinearAlgebra.Matrix.AdjugateTraceCovariance
import Mathlib.Tactic

/-! # Trace sections of two Schofield differentials -/

public section

noncomputable section

namespace Quiver.RepSpace

open MvPolynomial Reduction

theorem extensionTrace_change {k I : Type*} [Field k] [Fintype I] [DecidableEq I]
    (A B H G L R : Matrix I I k) :
    Matrix.trace ((L * A * R).adjugate * (L * H * R) * (L * B * R).adjugate * (L * G * R)) =
      (L.det * R.det) ^ 2 * Matrix.trace (A.adjugate * H * B.adjugate * G) := by
  have h := Matrix.adjugateTracePairing_covariance L R A B H G
  simp only [Matrix.adjugateTracePairing_apply] at h
  linear_combination -h

variable {Q k : Type} [Field k] [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]
variable {a b : Q → ℕ}

open Classical in
private theorem schofield_coordinates (τ : AIdx a b ≃ VIdx a b)
    (U : CoordRep k Q a) (W : CoordRep k Q b) :
    let e := (vertexCoords a b k).trans (LinearEquiv.funCongrLeft k k τ)
    LinearMap.toMatrix' (((arrowCoords a b k).toLinearMap.comp (homDifferential U W)).comp
      e.symm.toLinearMap) = (diffMatrix U W).submatrix id τ := by
  intro e
  ext i j
  have ht : (LinearEquiv.funCongrLeft k k τ.symm) (Pi.single j 1) = Pi.single (τ j) 1 := by
    ext x
    change (Pi.single j (1 : k) : AIdx a b → k) (τ.symm x) =
      (Pi.single (τ j) (1 : k) : VIdx a b → k) x
    simp [Pi.single_apply, Equiv.symm_apply_eq]
  change arrowCoords a b k (homDifferential U W ((vertexCoords a b k).symm
    (LinearEquiv.funCongrLeft k k τ.symm (Pi.single j 1)))) i = _
  rw [ht]
  rfl

private theorem quadratic_matrix {I V : Type} [Fintype I] [DecidableEq I]
    [AddCommGroup V] [Module k V] (f : V ≃ₗ[k] (I → k)) (A : V ≃ₗ[k] V)
    (p q : k) (h : ∀ x, A (A x) = p • A x - q • x) :
    let M := LinearMap.toMatrix'
      ((f.toLinearMap.comp A.toLinearMap).comp f.symm.toLinearMap)
    M * M = p • M - q • (1 : Matrix I I k) := by
  dsimp only
  rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_id, ← map_smul,
    ← map_smul, ← map_sub]
  apply congrArg LinearMap.toMatrix'
  refine LinearMap.ext fun x ↦ ?_
  simp [h]

open Classical in
/-- The coordinate changes on the arrow and vertex spaces of the Hom differential. -/
theorem square_gauge_coordinates (τ : AIdx a b ≃ VIdx a b)
    (g : GaugeGroup k Q (fun i => Fin (b i) → k)) :
  let e := (vertexCoords a b k).trans (LinearEquiv.funCongrLeft k k τ)
  let f := arrowCoords a b k
  let u : GaugeGroup k Q (fun i => Fin (a i) → k) := 1
  let L := (f.toLinearMap.comp (arrowChange u⁻¹ g).toLinearMap).comp f.symm.toLinearMap
  let R := (e.toLinearMap.comp (familyChange u g⁻¹).toLinearMap).comp e.symm.toLinearMap
  let X := LinearMap.toMatrix' L
  let Y := LinearMap.toMatrix' R
  X.det * Y.det = χ_right a g ∧
    ∀ (U : CoordRep k Q a) (W : CoordRep k Q b),
      (diffMatrix U (g • W)).submatrix id τ = X * (diffMatrix U W).submatrix id τ * Y := by
  intro e f u L R
  dsimp only
  constructor
  · rw [LinearMap.det_toMatrix', LinearMap.det_toMatrix']
    have hinv {V : Type} [AddCommGroup V] [Module k V] (v : V ≃ₗ[k] V) :
        LinearMap.det (v⁻¹).toLinearMap = (LinearMap.det v.toLinearMap)⁻¹ := by
      change LinearMap.det v.symm.toLinearMap = _
      rw [← LinearEquiv.coe_inv_det, Units.val_inv_eq_inv_val, LinearEquiv.coe_det]
    simp only [L, R, LinearMap.comp_assoc, LinearMap.det_conj]
    simp [u, χ_right, det_arrowChange, det_familyChange, hinv, inv_pow, Finset.prod_inv_distrib]
  · intro U W
    rw [← schofield_coordinates, ← schofield_coordinates, ← LinearMap.toMatrix'_comp,
      ← LinearMap.toMatrix'_comp]
    apply congrArg LinearMap.toMatrix'
    have h := homDifferential_gauge u g U W
    rw [show u • U = U from one_smul _ _] at h
    rw [h]
    ext x i
    simp only [L, R, f, e, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]

open Classical in
/-- The simultaneous square changes of bases inherit quadratic identities
of the vertex operators and their inverses. -/
theorem square_gauge_quadratic (τ : AIdx a b ≃ VIdx a b)
    (g : GaugeGroup k Q (fun i => Fin (b i) → k)) :
    ∃ L R : Matrix (AIdx a b) (AIdx a b) k, L.det * R.det = χ_right a g ∧
      (∀ (U : CoordRep k Q a) (W : CoordRep k Q b),
        (diffMatrix U (g • W)).submatrix id τ = L * (diffMatrix U W).submatrix id τ * R) ∧
      (∀ p q : k, (∀ i x, g i (g i x) = p • g i x - q • x) →
        L * L = p • L - q • (1 : Matrix (AIdx a b) (AIdx a b) k)) ∧
      (∀ p q : k, (∀ i x, g⁻¹ i (g⁻¹ i x) = p • g⁻¹ i x - q • x) →
        R * R = p • R - q • (1 : Matrix (AIdx a b) (AIdx a b) k)) := by
  let e := (vertexCoords a b k).trans (LinearEquiv.funCongrLeft k k τ)
  let f := arrowCoords a b k
  let u : GaugeGroup k Q (fun i => Fin (a i) → k) := 1
  let L := (f.toLinearMap.comp (arrowChange u⁻¹ g).toLinearMap).comp f.symm.toLinearMap
  let R := (e.toLinearMap.comp (familyChange u g⁻¹).toLinearMap).comp e.symm.toLinearMap
  have h := square_gauge_coordinates τ g
  refine ⟨LinearMap.toMatrix' L, LinearMap.toMatrix' R, h.1, h.2, ?_, ?_⟩
  · exact fun p q h ↦ quadratic_matrix f (arrowChange u⁻¹ g) p q fun X ↦
      funext₃ fun i j r ↦ LinearMap.ext fun x ↦ h j (X i j r x)
  · exact fun p q h ↦ quadratic_matrix e (familyChange u g⁻¹) p q fun X ↦
      funext fun i ↦ LinearMap.ext fun x ↦ h i (X i x)

open Classical in
/-- The extension cochain in the same square coordinates as the determinant.
It is constant in the target variables. -/
@[expose] def sourceExtensionBlock (τ : AIdx a b ≃ VIdx a b) :
    CoordRep k Q a →ₗ[k] Matrix (AIdx a b) (AIdx a b) (MvPolynomial (RepVar b) k) where
  toFun ξ := ((diffMatrix ξ (0 : CoordRep k Q b)).submatrix id τ).map C
  map_add' ξ η := by
    have h : homDifferential (ξ + η) (0 : CoordRep k Q b) =
        homDifferential ξ (0 : CoordRep k Q b) + homDifferential η (0 : CoordRep k Q b) := by
      ext f i j r x
      simp [add_comm]
    ext i j
    simp [diffMatrix, h, LinearMap.comp_add, LinearMap.add_comp]
  map_smul' c ξ := by
    have h : homDifferential (c • ξ) (0 : CoordRep k Q b) =
        c • homDifferential ξ (0 : CoordRep k Q b) := by
      ext f i j r x
      simp
    ext i j
    simp [diffMatrix, h, LinearMap.comp_smul, LinearMap.smul_comp, MvPolynomial.smul_eq_C_mul]

open Classical in
/-- The constant block is the actual contravariant differential, including its sign. -/
theorem sourceExtensionBlock_eq (τ : AIdx a b ≃ VIdx a b) (ξ : CoordRep k Q a) :
    let e := (vertexCoords a b k).trans (LinearEquiv.funCongrLeft k k τ)
    sourceExtensionBlock τ ξ = (LinearMap.toMatrix'
      (((arrowCoords a b k).toLinearMap.comp (extensionDifferential ξ)).comp
        e.symm.toLinearMap)).map C := by
  intro e
  have he : extensionDifferential (W := fun i => Fin (b i) → k) ξ =
      homDifferential ξ (0 : CoordRep k Q b) := by
    ext f i j r x
    simp [extensionDifferential]
  rw [he, schofield_coordinates]
  rfl

open Classical in
/-- The trace numerator with fixed opposite cochain, linear in the first. -/
@[expose] def sourceExtensionTrace (τ : AIdx a b ≃ VIdx a b) (U V η : CoordRep k Q a) :
    CoordRep k Q a →ₗ[k] MvPolynomial (RepVar b) k where
  toFun ξ := Matrix.trace ((rightSchofieldMatrix τ U).adjugate * sourceExtensionBlock τ ξ *
    (rightSchofieldMatrix τ V).adjugate * sourceExtensionBlock τ η)
  map_add' ξ ζ := by simp only [map_add, Matrix.mul_add, Matrix.add_mul, Matrix.trace_add]
  map_smul' c ξ := by
    simp only [map_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, RingHom.id_apply]

open Classical in
private theorem eval_sourceExtensionTrace (τ : AIdx a b ≃ VIdx a b)
    (U V η ξ : CoordRep k Q a) (W : CoordRep k Q b) :
    eval (arrowCoords b b k W) (sourceExtensionTrace τ U V η ξ) =
      Matrix.trace (((diffMatrix U W).submatrix id τ).adjugate *
        (diffMatrix ξ (0 : CoordRep k Q b)).submatrix id τ *
        ((diffMatrix V W).submatrix id τ).adjugate *
        (diffMatrix η (0 : CoordRep k Q b)).submatrix id τ) := by
  let φ := eval (arrowCoords b b k W)
  have he (A : CoordRep k Q a) :
      ((rightSchofieldMatrix τ A).adjugate).map φ =
        ((diffMatrix A W).submatrix id τ).adjugate := by
    rw [← eval_rightSchofieldMatrix]
    exact φ.map_adjugate _
  have hx (x : CoordRep k Q a) : (sourceExtensionBlock τ x).map φ =
      (diffMatrix x (0 : CoordRep k Q b)).submatrix id τ := by
    ext i j
    exact eval_C _
  dsimp only [φ] at he hx
  simp only [sourceExtensionTrace, LinearMap.coe_mk, AddHom.coe_mk, AddMonoidHom.map_trace,
    Matrix.map_mul, he, hx]

/-- The extension trace is a polynomial section of twice the target
Euler weight, for arbitrary sources and cochains of the same dimension. -/
theorem sourceExtensionTrace_mem [Infinite k] (τ : AIdx a b ≃ VIdx a b)
    (U V η ξ : CoordRep k Q a) :
    sourceExtensionTrace τ U V η ξ ∈ semiInvariants k b (2 • coordLeftEulerWeight a) := by
  classical
  intro g
  refine MvPolynomial.funext fun x ↦ ?_
  let W : CoordRep k Q b := (arrowCoords b b k).symm x
  have hx : arrowCoords b b k W = x := LinearEquiv.apply_symm_apply _ _
  have hw : weightCharacter (2 • coordLeftEulerWeight a) g =
      weightCharacter (coordLeftEulerWeight a) g ^ 2 := by
    rw [two_smul ℕ, pow_two]
    simp [weightCharacter, zpow_add, Finset.prod_mul_distrib]
  rw [eval_polynomialGaugePullback, ← hx, inverseGaugeCoords_apply,
    MvPolynomial.smul_eq_C_mul, map_mul, eval_C, hw, pow_two, Units.val_mul, ← pow_two,
    weightCharacter_coordLeftEulerWeight, eval_sourceExtensionTrace, eval_sourceExtensionTrace]
  obtain ⟨L, R, hd, he, _⟩ := square_gauge_quadratic τ g⁻¹
  have h0 (Y : CoordRep k Q a) :
      (diffMatrix Y (0 : CoordRep k Q b)).submatrix id τ =
        L * (diffMatrix Y (0 : CoordRep k Q b)).submatrix id τ * R := by
    simpa only [smul_zero] using he Y 0
  rw [he U W, he V W, ← hd]
  conv_lhs =>
    rw [h0 ξ, h0 η]
  exact extensionTrace_change _ _ _ _ _ _

/-- The two multiples of a weight space by coprime sections have just
the scalar Koszul relation. We only need the resulting dimension estimate. -/
theorem finrank_bound_of_trace_detection [Infinite k] {height : Q → ℕ}
    (hQ : IsAcyclicBy height) (hD : DeterminantalSpanning k b)
    {θ : Q → ℤ} {f g : MvPolynomial (RepVar b) k}
    (hf : f ∈ semiInvariants k b θ) (hg : g ∈ semiInvariants k b θ)
    (hg0 : g ≠ 0) (hc : IsRelPrime f g)
    {E : Type} [AddCommGroup E] [Module k E] [FiniteDimensional k E] (D : Submodule k E)
    (T : E →ₗ[k] MvPolynomial (RepVar b) k)
    (ht : ∀ x, T x ∈ semiInvariants k b (2 • θ))
    (hdet : ∀ x, x ∉ D → T x ∉ Ideal.span {f, g}) :
    Module.finrank k (E ⧸ D) + 2 * Module.finrank k (semiInvariants k b θ) ≤
      Module.finrank k (semiInvariants k b (2 • θ)) + 1 := by
  let V := semiInvariants k b θ
  let W := semiInvariants k b (2 • θ)
  have hV : FiniteDimensional k V := hD.finiteDimensional _
  have hW : FiniteDimensional k W := hD.finiteDimensional _
  let M : V × V →ₗ[k] W :=
    { toFun := fun p => ⟨f * p.1.val + g * p.2.val, by
        unfold W
        rw [two_smul ℕ]
        exact Submodule.add_mem _ (mul_mem_semiInvariants hf p.1.property)
          (mul_mem_semiInvariants hg p.2.property)⟩
      map_add' := by
        intro p q
        apply Subtype.ext
        simp [mul_add, add_add_add_comm]
      map_smul' := by
        intro c p
        apply Subtype.ext
        simp [smul_add] }
  let z : V × V := (⟨g, hg⟩, ⟨-f, V.neg_mem hf⟩)
  have hz0 : z ≠ 0 := fun h => hg0 (congrArg (fun p : V × V => p.1.val) h)
  have hk : LinearMap.ker M ≤ Submodule.span k {z} := by
    rintro ⟨x, y⟩ hxy
    have hz : f * x.val + g * y.val = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hxy)
    have hd : g ∣ f * x.val := by
      rw [eq_neg_of_add_eq_zero_left hz]
      exact dvd_neg.mpr (dvd_mul_right _ _)
    obtain ⟨q, hq⟩ := hc.symm.dvd_of_dvd_mul_left hd
    have hq0 : q ∈ semiInvariants k b 0 := by
      apply semiInvariants_of_mul_mem hg hg0
      rw [add_zero, ← hq]
      exact x.property
    change q ∈ (semiInvariants k b 0 : Set _) at hq0
    rw [semiInvariants_zero_eq_range_C hQ] at hq0
    obtain ⟨c, rfl⟩ := hq0
    apply Submodule.mem_span_singleton.mpr
    refine ⟨c, Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
    · change c • g = x.val
      rw [smul_eq_C_mul, hq, mul_comm]
    · change c • (-f) = y.val
      apply mul_left_cancel₀ hg0
      rw [hq] at hz
      rw [smul_eq_C_mul]
      linear_combination -hz
  have hk1 := Submodule.finrank_mono hk
  rw [finrank_span_singleton hz0] at hk1
  let F := (LinearMap.range M).mkQ.comp (T.codRestrict W ht)
  have hker : LinearMap.ker F ≤ D := by
    intro x hx
    by_contra hn
    have hm : T.codRestrict W ht x ∈ LinearMap.range M :=
      (Submodule.Quotient.mk_eq_zero _).mp (LinearMap.mem_ker.mp hx)
    obtain ⟨⟨u, v⟩, huv⟩ := hm
    apply hdet x hn
    have he : f * u.val + g * v.val = T x := congrArg Subtype.val huv
    rw [← he]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
      (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
  have h1 := Submodule.finrank_mono hker
  have h2 := F.finrank_range_add_finrank_ker
  have h4 := (LinearMap.range M).finrank_quotient_add_finrank
  have h5 := D.finrank_quotient_add_finrank
  have h6 := M.finrank_range_add_finrank_ker
  rw [Module.finrank_prod] at h6
  have h7 := Submodule.finrank_le (LinearMap.range F)
  change Module.finrank k (E ⧸ D) + 2 * Module.finrank k V ≤ Module.finrank k W + 1
  lia

open Classical in
/-- Simultaneous left and right changes for both polynomial Schofield
matrices and constant extension blocks. The multipliers are independent
of the source and of the cochain. -/
theorem sourceExtension_gauge [Infinite k] (τ : AIdx a b ≃ VIdx a b)
    (g : GaugeGroup k Q (fun i => Fin (b i) → k)) :
    let ψ := (polynomialGaugePullback b g).toRingHom
    ∃ L R : Matrix (AIdx a b) (AIdx a b) (MvPolynomial (RepVar b) k),
      (∀ U, ψ.mapMatrix (rightSchofieldMatrix τ U) = L * rightSchofieldMatrix τ U * R) ∧
      (∀ ξ, ψ.mapMatrix (sourceExtensionBlock τ ξ) = L * sourceExtensionBlock τ ξ * R) := by
  intro ψ
  obtain ⟨L, R, _, he, _⟩ := square_gauge_quadratic τ g⁻¹
  refine ⟨L.map C, R.map C, ?_, ?_⟩
  · intro U
    refine Matrix.ext fun i j ↦ MvPolynomial.funext fun x ↦ ?_
    obtain ⟨W, rfl⟩ : ∃ W : CoordRep k Q b, arrowCoords b b k W = x :=
      (arrowCoords b b k).surjective x
    let ε := eval (arrowCoords b b k W)
    have hC (M : Matrix (AIdx a b) (AIdx a b) k) : (M.map C).map ε = M := by
      ext r s
      exact eval_C _
    change eval _ (polynomialGaugePullback b g (rightSchofieldMatrix τ U i j)) = _
    rw [eval_polynomialGaugePullback, inverseGaugeCoords_apply]
    change ((rightSchofieldMatrix τ U).map (eval _)) i j =
      ((L.map C * rightSchofieldMatrix τ U * R.map C).map ε) i j
    rw [Matrix.map_mul, Matrix.map_mul, hC, hC, eval_rightSchofieldMatrix]
    unfold ε
    rw [eval_rightSchofieldMatrix, he]
  · intro ξ
    let D := (diffMatrix ξ (0 : CoordRep k Q b)).submatrix id τ
    have hd : D = L * D * R := by simpa only [smul_zero] using he ξ 0
    change ψ.mapMatrix (D.map C) = L.map C * D.map C * R.map C
    rw [← Matrix.map_mul, ← Matrix.map_mul, ← hd]
    refine Matrix.ext fun i j ↦ ?_
    exact (polynomialGaugePullback b g).commutes (D i j)

end Quiver.RepSpace
