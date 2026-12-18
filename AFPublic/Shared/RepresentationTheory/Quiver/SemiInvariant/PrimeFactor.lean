/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.SemiInvariant
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.GroupTheory.MonoidLocalization.UniqueFactorization
import Mathlib.RingTheory.MvPolynomial.Localization
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
import Mathlib.Tactic
import AFPublic.Shared.RingTheory.MvPolynomial.GenericDeterminant

/-! # Prime factors of quiver semi-invariants -/

@[expose] public section

noncomputable section

namespace MvPolynomial

variable {k σ τ : Type*} [Field k]

/-- Adjoining a disjoint set of polynomial variables preserves irreducibility. -/
theorem irreducible_map_C {p : MvPolynomial σ k} (hp : Irreducible p) :
    Irreducible (p.map (C : k →+* MvPolynomial τ k)) := by
  have h := irreducible_C_of_isDomain (α := τ) hp
  have he : commAlgEquiv k τ σ (C p) = p.map C := by simp
  rw [← he]
  exact (MulEquiv.irreducible_iff (commAlgEquiv k τ σ).toMulEquiv).mpr h

/-- A nonconstant polynomial stays nonconstant under an injective coefficient map. -/
theorem not_isUnit_map_of_irreducible {A : Type*} [CommRing A] [IsDomain A]
    (f : k →+* A) (hf : Function.Injective f) {p : MvPolynomial σ k}
    (hp : Irreducible p) : ¬ IsUnit (p.map f) := by
  intro hu
  have he := totalDegree_eq_zero_iff_eq_C.mp
    (isUnit_iff_totalDegree_of_isReduced.mp hu).2
  have hpC : p = C (p.coeff 0) := by
    apply map_injective f hf
    simpa only [map_C, coeff_map] using he
  have hp0 : p.coeff 0 ≠ 0 := by
    intro h
    apply hp.ne_zero
    rw [hpC, h, map_zero]
  exact hp.not_isUnit (hpC ▸ hp0.isUnit.map C)

/-- Localizing the coefficient variables does not turn an irreducible polynomial in the
other variables into a reducible polynomial. -/
theorem irreducible_map_localization {A : Type*} [CommRing A] [IsDomain A]
    [Algebra (MvPolynomial τ k) A] (M : Submonoid (MvPolynomial τ k))
    [IsLocalization M A] (hinj : Function.Injective (algebraMap (MvPolynomial τ k) A))
    {p : MvPolynomial σ k} (hp : Irreducible p) :
    Irreducible (p.map ((algebraMap (MvPolynomial τ k) A).comp C)) := by
  let := algebraMvPolynomial (σ := σ) (R := MvPolynomial τ k) (S := A)
  let f := IsLocalization.toLocalizationMap (M.map (C (σ := σ))) (MvPolynomial σ A)
  have he : f (p.map (C : k →+* MvPolynomial τ k)) =
      p.map ((algebraMap (MvPolynomial τ k) A).comp C) := by
    simp only [f, IsLocalization.toLocalizationMap_apply, algebraMap_def, map_map]
  rw [← he]
  apply (f.map_prime (UniqueFactorizationMonoid.irreducible_iff_prime.mp
    (irreducible_map_C hp)) ?_ ?_).irreducible
  · rw [he]
    intro hz
    apply hp.ne_zero
    apply map_injective ((algebraMap (MvPolynomial τ k) A).comp C)
      (hinj.comp (C_injective τ k))
    simpa only [map_zero] using hz
  · rw [he]
    exact not_isUnit_map_of_irreducible _ (hinj.comp (C_injective τ k)) hp

end MvPolynomial

namespace UniqueFactorizationMonoid

variable {R ι : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
variable [Fintype ι]

/-- A divisor of a power of a product of primes has no other prime factors. -/
theorem exists_unit_mul_prod_pow_of_dvd {d : ι → R} (hd : ∀ i, Prime (d i))
    {a : R} {n : ℕ} (ha : a ∣ (∏ i, d i) ^ n) :
    ∃ (u : R) (m : ι → ℕ), IsUnit u ∧ a = u * ∏ i, d i ^ m i := by
  classical
  induction a using WfDvdMonoid.induction_on_irreducible with
  | zero =>
    exact (pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr
      (fun i _ ↦ (hd i).ne_zero)) (zero_dvd_iff.mp ha)).elim
  | unit u hu => exact ⟨u, 0, hu, by simp⟩
  | mul a p _ hp ih =>
    have hp' := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp
    have hpd : p ∣ ∏ i, d i := hp'.dvd_of_dvd_pow ((dvd_mul_right p a).trans ha)
    obtain ⟨i, _, hi⟩ := hp'.exists_mem_finset_dvd hpd
    obtain ⟨v, hv⟩ := (hp.associated_of_dvd (hd i).irreducible hi).symm
    obtain ⟨u, m, hu, hma⟩ := ih ((dvd_mul_left a p).trans ha)
    refine ⟨(v : R) * u, Function.update m i (m i + 1), v.isUnit.mul hu, ?_⟩
    have hm : (∏ j, d j ^ Function.update m i (m i + 1) j) = d i * ∏ j, d j ^ m j := by
      calc
        _ = ∏ j, d j ^ m j * (if j = i then d i else 1) := by
          apply Finset.prod_congr rfl
          intro j _
          by_cases h : j = i <;> simp [h, pow_succ]
        _ = _ := by rw [Finset.prod_mul_distrib]; simp [mul_comm]
    rw [hm, hma]
    rw [← hv]
    ring

end UniqueFactorizationMonoid

namespace IsLocalization.Away

variable {R A ι : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
variable [CommRing A] [IsDomain A] [Algebra R A] [Fintype ι]

/-- Units of a localization at a product of primes are products of their integral powers
and images of units of the original ring. The primes need not be pairwise nonassociated. -/
theorem exists_eq_unit_mul_prod_zpow (d : ι → R) (hd : ∀ i, Prime (d i))
    [IsLocalization.Away (∏ i, d i) A] (δ : ι → Aˣ)
    (hδ : ∀ i, algebraMap R A (d i) = δ i) {y : A} (hy : IsUnit y) :
    ∃ (c : Rˣ) (z : ι → ℤ), y = algebraMap R A c * ∏ i, ((δ i ^ z i : Aˣ) : A) := by
  classical
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (Submonoid.powers (∏ i, d i)) y
  obtain ⟨n, hn⟩ := b.property
  have hnum : IsUnit (algebraMap R A a) := by
    rw [← hab]
    exact hy.mul (IsLocalization.map_units A b)
  obtain ⟨N, hN⟩ := (IsLocalization.Away.algebraMap_isUnit_iff (S := A) (∏ i, d i)).mp hnum
  obtain ⟨u, m, hu, hm⟩ :=
    UniqueFactorizationMonoid.exists_unit_mul_prod_pow_of_dvd hd hN
  obtain ⟨c, rfl⟩ := hu
  refine ⟨c, fun i ↦ (m i : ℤ) - n, ?_⟩
  have hD : algebraMap R A (∏ i, d i) = (∏ i, δ i : Aˣ) := by simp [hδ]
  have hb : algebraMap R A b = ((∏ i, δ i : Aˣ) : A) ^ n := by
    rw [← hn, map_pow, hD]
  have ha : algebraMap R A a = algebraMap R A c * ∏ i, ((δ i : A) ^ m i) := by
    rw [hm, map_mul, map_prod]
    simp only [map_pow, hδ]
  apply mul_right_cancel₀ (pow_ne_zero n (Units.ne_zero (∏ i, δ i)))
  rw [← hb, hab, ha, hb]
  rw [mul_assoc, Units.coe_prod, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  change ((δ i ^ m i : Aˣ) : A) = ↑(δ i ^ ((m i : ℤ) - n) * δ i ^ n)
  congr 1
  rw [← zpow_natCast (δ i) (m i), ← zpow_natCast (δ i) n, ← zpow_add,
    sub_add_cancel]

end IsLocalization.Away

namespace UniqueFactorizationMonoid

variable {R S : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
variable [CommRing S] [IsDomain S]

omit [IsDomain R] in
/-- A prime dividing a mapped nonzero element comes from one of its prime factors when
irreducible elements remain irreducible under the map. -/
theorem exists_associated_factor_of_dvd_map (f : R →+* S)
    (hf : ∀ a : R, Irreducible a → Irreducible (f a))
    {s : R} (hs : s ≠ 0) {p : S} (hp : Prime p) (hps : p ∣ f s) :
    ∃ q : R, Irreducible q ∧ q ∣ s ∧ Associated p (f q) := by
  induction s using WfDvdMonoid.induction_on_irreducible with
  | zero => exact (hs rfl).elim
  | unit u hu => exact (hp.not_isUnit (isUnit_of_dvd_unit hps (hu.map f))).elim
  | mul a q ha hq ih =>
    rw [map_mul] at hps
    rcases hp.dvd_or_dvd hps with hqp | hap
    · exact ⟨q, hq, dvd_mul_right q a,
        hp.irreducible.associated_of_dvd (hf q hq) hqp⟩
    · obtain ⟨r, hr, hra, hpr⟩ := ih ha hap
      exact ⟨r, hr, hra.trans (dvd_mul_left a q), hpr⟩

end UniqueFactorizationMonoid

namespace MvPolynomial

variable {k A σ : Type*} [Field k] [CommRing A] [IsDomain A]

/-- The factor-preservation step for a polynomial automorphism over a coefficient ring.
Specialization at the identity identifies the factor; no choice of a generic factor is made. -/
theorem exists_unit_mul_of_irreducible_dvd_of_specialization [UniqueFactorizationMonoid A]
    (f : k →+* A) (hf : ∀ q : MvPolynomial σ k,
      Irreducible q → Irreducible (q.map f))
    (e : A →+* k) (hef : e.comp f = RingHom.id k)
    (Φ : MvPolynomial σ A ≃ₐ[A] MvPolynomial σ A)
    {s p : MvPolynomial σ k} (hs0 : s ≠ 0) (hp : Irreducible p) (hps : p ∣ s)
    (v : Aˣ) (hs : Φ (s.map f) = C (v : A) * s.map f)
    (he : (Φ (p.map f)).map e = p) :
    ∃ a : Aˣ, Φ (p.map f) = C (a : A) * p.map f := by
  have hpΦ : Irreducible (Φ (p.map f)) :=
    (MulEquiv.irreducible_iff Φ.toMulEquiv).mpr (hf p hp)
  have hp' := UniqueFactorizationMonoid.irreducible_iff_prime.mp hpΦ
  have hd : Φ (p.map f) ∣ s.map f := by
    have h := map_dvd Φ (map_dvd (map f) hps)
    rw [hs] at h
    exact (hp'.dvd_or_dvd h).resolve_left fun h' ↦
      hp'.not_isUnit (isUnit_of_dvd_unit h' (v.isUnit.map C))
  obtain ⟨q, hq, _, hΦq⟩ :=
    UniqueFactorizationMonoid.exists_associated_factor_of_dvd_map (map f) hf hs0 hp' hd
  have hpq : Associated p q := by
    have h := hΦq.map (map e)
    simpa only [he, map_map, hef, map_id] using h
  have hΦp : Associated (p.map f) (Φ (p.map f)) :=
    (hpq.map (map f)).trans hΦq.symm
  obtain ⟨u, hu⟩ := hΦp
  obtain ⟨a, ha, hau⟩ := isUnit_iff_eq_C_of_isReduced.mp u.isUnit
  obtain ⟨a, rfl⟩ := ha
  refine ⟨a, ?_⟩
  rw [← hu, hau, mul_comm]

end MvPolynomial

namespace Quiver.RepSpace

universe u v w

variable {k : Type u} [Field k] {Q : Type v}
variable [Fintype Q]

/-- Matrix-entry coordinates for a family of changes of bases. -/
abbrev GaugeVar (α : Q → ℕ) := Σ i : Q, Fin (α i) × Fin (α i)

/-- The generic change-of-basis matrix at a vertex. -/
def genericGaugeMatrix (α : Q → ℕ) (i : Q) :
    Matrix (Fin (α i)) (Fin (α i)) (MvPolynomial (GaugeVar α) k) :=
  fun r s ↦ MvPolynomial.X ⟨i, r, s⟩

/-- The determinant at one vertex. -/
def genericGaugeDet (α : Q → ℕ) (i : Q) : MvPolynomial (GaugeVar α) k :=
  (genericGaugeMatrix (k := k) α i).det

/-- We invert only determinants at vertices with nonzero dimension. -/
def genericGaugeDenom (α : Q → ℕ) : MvPolynomial (GaugeVar α) k :=
  ∏ i : {i : Q // α i ≠ 0}, genericGaugeDet (k := k) α i

variable {α : Q → ℕ}

omit [Fintype Q] in
@[simp] theorem eval_genericGaugeDet (x : GaugeVar α → k) (i : Q) :
    MvPolynomial.eval x (genericGaugeDet (k := k) α i) =
      (Matrix.of fun r s ↦ x ⟨i, r, s⟩).det := by
  rw [genericGaugeDet, RingHom.map_det]
  congr 1
  ext r s
  simp [genericGaugeMatrix]

omit [Fintype Q] in
/-- Each nonempty generic vertex determinant is prime, including after adjoining
all other vertex variables. -/
theorem prime_genericGaugeDet (i : Q) (hi : α i ≠ 0) :
    Prime (genericGaugeDet (k := k) α i) := by
  have hn : 0 < α i := Nat.pos_of_ne_zero hi
  have h := Matrix.irreducible_det_mvPolynomialX_fin (R := k) hn
  have hirr := MvPolynomial.irreducible_rename_of_injective
    (fun p : Fin (α i) × Fin (α i) ↦ (⟨i, p⟩ : GaugeVar α))
    (fun _ _ h ↦ eq_of_heq (Sigma.mk.inj_iff.mp h).2) h
  apply UniqueFactorizationMonoid.irreducible_iff_prime.mp
  convert hirr using 1
  rw [genericGaugeDet, AlgHom.map_det]
  congr 1
  ext r s
  simp [genericGaugeMatrix, Matrix.mvPolynomialX_apply]

/-- The product of generic vertex determinants is nonzero. -/
theorem genericGaugeDenom_ne_zero : genericGaugeDenom (k := k) α ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  exact (prime_genericGaugeDet (k := k) (α := α) i.val i.property).ne_zero

/-- The coordinate ring of the group of vertexwise changes of bases. -/
abbrev GaugeRing (k : Type u) [Field k] (α : Q → ℕ) :=
  Localization.Away (genericGaugeDenom (k := k) α)

instance : IsDomain (GaugeRing k α) :=
  IsLocalization.Away.isDomain _ (genericGaugeDenom_ne_zero (k := k) (α := α))

/-- Evaluation of the gauge coordinates at an invertible family of matrices. -/
def gaugeRingEval (x : GaugeVar α → k)
    (hx : MvPolynomial.eval x (genericGaugeDenom (k := k) α) ≠ 0) :
    GaugeRing k α →+* k :=
  IsLocalization.Away.lift (genericGaugeDenom (k := k) α) hx.isUnit

@[simp] theorem gaugeRingEval_algebraMap (x : GaugeVar α → k)
    (hx : MvPolynomial.eval x (genericGaugeDenom (k := k) α) ≠ 0)
    (p : MvPolynomial (GaugeVar α) k) :
    gaugeRingEval x hx (algebraMap _ (GaugeRing k α) p) = MvPolynomial.eval x p := by
  exact IsLocalization.Away.lift_eq _ _ _

/-- Polynomial identities can be checked on the basic open of invertible gauges. -/
theorem eq_zero_of_eval_eq_zero_on_gauges [Infinite k] {p : MvPolynomial (GaugeVar α) k}
    (hp : ∀ x : GaugeVar α → k,
      MvPolynomial.eval x (genericGaugeDenom (k := k) α) ≠ 0 →
        MvPolynomial.eval x p = 0) : p = 0 := by
  have h : p * genericGaugeDenom (k := k) α = 0 := by
    apply MvPolynomial.funext
    intro x
    rw [map_mul, map_zero]
    by_cases hx : MvPolynomial.eval x (genericGaugeDenom (k := k) α) = 0
    · rw [hx, mul_zero]
    · rw [hp x hx, zero_mul]
  exact (mul_eq_zero.mp h).resolve_right genericGaugeDenom_ne_zero

/-- Evaluation at invertible gauges detects elements of their coordinate ring. -/
theorem gaugeRing_ext [Infinite k] {a b : GaugeRing k α}
    (h : ∀ (x : GaugeVar α → k)
      (hx : MvPolynomial.eval x (genericGaugeDenom (k := k) α) ≠ 0),
      gaugeRingEval x hx a = gaugeRingEval x hx b) : a = b := by
  suffices hab : a - b = 0 by exact sub_eq_zero.mp hab
  obtain ⟨n, p, hp⟩ :=
    IsLocalization.Away.surj (genericGaugeDenom (k := k) α) (a - b)
  have hp0 : p = 0 := by
    apply eq_zero_of_eval_eq_zero_on_gauges
    intro x hx
    have he := congrArg (gaugeRingEval x hx) hp
    simpa [map_mul, map_sub, h x hx] using he.symm
  rw [hp0, map_zero] at hp
  exact (mul_eq_zero.mp hp).resolve_right
    (pow_ne_zero _ (IsLocalization.Away.algebraMap_isUnit
      (S := GaugeRing k α) (genericGaugeDenom (k := k) α)).ne_zero)

end Quiver.RepSpace

namespace Quiver.RepSpace

section MatrixPullback

variable {A B : Type*} [CommRing A] [CommRing B]
variable {Q : Type*} [Quiver Q] {α : Q → ℕ}

/-- The arrow matrix with independent polynomial entries. -/
def representationMatrix (a : Σ i : Q, Σ j : Q, i ⟶ j) :
    Matrix (Fin (α a.2.1)) (Fin (α a.1)) (MvPolynomial (RepVar α) A) :=
  fun r s ↦ MvPolynomial.X ⟨a, r, s⟩

/-- Inverse change of bases on the polynomial ring, valid over any commutative ring. -/
def matrixGaugePullback
    (U : ∀ i, Matrix.GeneralLinearGroup (Fin (α i)) A) :
    MvPolynomial (RepVar α) A →ₐ[A] MvPolynomial (RepVar α) A :=
  MvPolynomial.aeval fun a : RepVar α ↦
    (((U a.1.2.1)⁻¹).val.map (MvPolynomial.C (σ := RepVar α)) *
      representationMatrix (A := A) (α := α) a.1 *
      (U a.1.1).val.map (MvPolynomial.C (σ := RepVar α)))
      a.2.1 a.2.2

@[simp] theorem matrixGaugePullback_C
    (U : ∀ i, Matrix.GeneralLinearGroup (Fin (α i)) A) (c : A) :
    matrixGaugePullback U (MvPolynomial.C c) = MvPolynomial.C c := by
  exact MvPolynomial.aeval_C _ c

@[simp] theorem map_representationMatrix
    (U : ∀ i, Matrix.GeneralLinearGroup (Fin (α i)) A)
    (a : Σ i : Q, Σ j : Q, i ⟶ j) :
    (representationMatrix (A := A) (α := α) a).map (matrixGaugePullback U) =
      ((U a.2.1)⁻¹).val.map (MvPolynomial.C (σ := RepVar α)) *
          representationMatrix (A := A) (α := α) a *
        (U a.1).val.map (MvPolynomial.C (σ := RepVar α)) := by
  apply Matrix.ext
  intro r s
  change matrixGaugePullback U (MvPolynomial.X (⟨a, r, s⟩ : RepVar α)) = _
  simp only [matrixGaugePullback, MvPolynomial.aeval_X]

@[simp] theorem matrixGaugePullback_one (p : MvPolynomial (RepVar α) A) :
    matrixGaugePullback (1 : ∀ i, Matrix.GeneralLinearGroup (Fin (α i)) A) p = p := by
  have he : matrixGaugePullback (fun i ↦
      (1 : Matrix.GeneralLinearGroup (Fin (α i)) A)) = AlgHom.id A _ := by
    apply MvPolynomial.algHom_ext
    intro a
    simp [matrixGaugePullback, Matrix.map_one _ (map_zero _) (map_one _),
      representationMatrix]
  exact AlgHom.congr_fun he p

/-- Pullback is a representation of the gauge group. -/
theorem matrixGaugePullback_mul
    (U V : ∀ i, Matrix.GeneralLinearGroup (Fin (α i)) A)
    (p : MvPolynomial (RepVar α) A) :
    matrixGaugePullback U (matrixGaugePullback V p) =
      matrixGaugePullback (U * V) p := by
  have he : (matrixGaugePullback U).comp (matrixGaugePullback V) =
      matrixGaugePullback (U * V) := by
    apply MvPolynomial.algHom_ext
    intro a
    have hm :
        ((((V a.1.2.1)⁻¹).val.map (MvPolynomial.C (σ := RepVar α)) *
          representationMatrix (A := A) (α := α) a.1 *
          (V a.1.1).val.map (MvPolynomial.C (σ := RepVar α))).map (matrixGaugePullback U)) =
        (((((U * V) a.1.2.1)⁻¹).val.map (MvPolynomial.C (σ := RepVar α))) *
          representationMatrix (A := A) (α := α) a.1 *
          ((U * V) a.1.1).val.map (MvPolynomial.C (σ := RepVar α))) := by
      simp only [Matrix.map_mul, Matrix.map_map, Function.comp_def,
        matrixGaugePullback_C, map_representationMatrix, Pi.mul_apply, mul_inv_rev,
        Matrix.GeneralLinearGroup.coe_mul]
      simp only [Matrix.mul_assoc]
    simpa only [AlgHom.comp_apply, matrixGaugePullback, MvPolynomial.aeval_X,
      Matrix.map_apply] using
      congrArg (fun M ↦ M a.2.1 a.2.2) hm
  exact AlgHom.congr_fun he p

/-- The ring automorphism induced by inverse change of bases. -/
def matrixGaugePullbackEquiv
    (U : ∀ i, Matrix.GeneralLinearGroup (Fin (α i)) A) :
    MvPolynomial (RepVar α) A ≃ₐ[A] MvPolynomial (RepVar α) A :=
  AlgEquiv.ofAlgHom (matrixGaugePullback U) (matrixGaugePullback U⁻¹)
    (by
      apply DFunLike.ext
      intro p
      change matrixGaugePullback _ (matrixGaugePullback _ p) = p
      rw [matrixGaugePullback_mul]
      simp)
    (by
      apply DFunLike.ext
      intro p
      change matrixGaugePullback _ (matrixGaugePullback _ p) = p
      rw [matrixGaugePullback_mul]
      simp)

/-- Change of coefficient ring commutes with the matrix pullback. -/
theorem map_matrixGaugePullback (f : A →+* B)
    (U : ∀ i, Matrix.GeneralLinearGroup (Fin (α i)) A)
    (p : MvPolynomial (RepVar α) A) :
    (matrixGaugePullback U p).map f =
      matrixGaugePullback (fun i ↦ Matrix.GeneralLinearGroup.map f (U i)) (p.map f) := by
  have he : (MvPolynomial.map f).comp (matrixGaugePullback U).toRingHom =
      (matrixGaugePullback (fun i ↦ Matrix.GeneralLinearGroup.map f (U i))).toRingHom.comp
        (MvPolynomial.map f) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp
    · intro a
      simp [matrixGaugePullback, representationMatrix, Matrix.mul_apply,
        Matrix.GeneralLinearGroup.map, Matrix.map_apply]
  exact RingHom.congr_fun he p

end MatrixPullback

end Quiver.RepSpace

namespace Quiver.RepSpace

variable {k Q : Type*} [Field k] [Quiver Q] {α : Q → ℕ}

/-- The vertexwise linear equivalences attached to invertible matrices. -/
def linearGaugeOfMatrices (U : ∀ i, Matrix.GeneralLinearGroup (Fin (α i)) k) :
    GaugeGroup k Q (fun i ↦ Fin (α i) → k) :=
  fun i ↦ (Matrix.GeneralLinearGroup.toLin (U i)).toLinearEquiv

omit [Quiver Q] in
@[simp] theorem toMatrix_linearGaugeOfMatrices
    (U : ∀ i, Matrix.GeneralLinearGroup (Fin (α i)) k) (i : Q) :
    LinearMap.toMatrix' (linearGaugeOfMatrices U i).toLinearMap = (U i).val := by
  change LinearMap.toMatrix' (Matrix.toLin' (U i).val) = _
  exact LinearMap.toMatrix'_toLin' _

omit [Quiver Q] in
@[simp] theorem linearGaugeOfMatrices_inv
    (U : ∀ i, Matrix.GeneralLinearGroup (Fin (α i)) k) :
    linearGaugeOfMatrices U⁻¹ = (linearGaugeOfMatrices U)⁻¹ := by
  funext i
  rfl

/-- The matrix formula for inverse change of coordinates. -/
theorem inverseGaugeCoords_linearGaugeOfMatrices
    (U : ∀ i, Matrix.GeneralLinearGroup (Fin (α i)) k)
    (x : RepVar α → k) (a : RepVar α) :
    inverseGaugeCoords α (linearGaugeOfMatrices U) x a =
      (((U a.1.2.1)⁻¹).val * (Matrix.of fun r s ↦ x ⟨a.1, r, s⟩) *
        (U a.1.1).val) a.2.1 a.2.2 := by
  let A : CoordRep k Q α := (arrowCoords α α k).symm x
  have hx : arrowCoords α α k A = x := (arrowCoords α α k).apply_symm_apply x
  have he := congrFun (inverseGaugeCoords_apply (linearGaugeOfMatrices U) A) a
  rw [hx] at he
  rw [he]
  change LinearMap.toMatrix'
    (((linearGaugeOfMatrices U)⁻¹ a.1.2.1).toLinearMap.comp
      ((A a.1.1 a.1.2.1 a.1.2.2).comp
        (((linearGaugeOfMatrices U)⁻¹ a.1.1).symm.toLinearMap)))
      a.2.1 a.2.2 = _
  have hi (i : Q) : ((linearGaugeOfMatrices U)⁻¹ i).symm =
      linearGaugeOfMatrices U i := rfl
  have hg (i : Q) : LinearMap.toMatrix'
      (((linearGaugeOfMatrices U)⁻¹ i).toLinearMap) = ((U i)⁻¹).val :=
    toMatrix_linearGaugeOfMatrices U⁻¹ i
  simp only [LinearMap.toMatrix'_comp, hi, hg, toMatrix_linearGaugeOfMatrices]
  have hA : LinearMap.toMatrix' (A a.1.1 a.1.2.1 a.1.2.2) =
      Matrix.of fun r s ↦ x ⟨a.1, r, s⟩ := by
    change LinearMap.toMatrix' (Matrix.toLin' _) = _
    exact LinearMap.toMatrix'_toLin' _
  rw [hA, Matrix.mul_assoc]

section Finite

variable [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]

/-- The ring-level formula agrees with the existing semi-invariant pullback. -/
theorem matrixGaugePullback_eq_polynomialGaugePullback [Infinite k]
    (U : ∀ i, Matrix.GeneralLinearGroup (Fin (α i)) k)
    (p : MvPolynomial (RepVar α) k) :
    matrixGaugePullback U p = polynomialGaugePullback α (linearGaugeOfMatrices U) p := by
  apply MvPolynomial.funext
  intro x
  rw [eval_polynomialGaugePullback]
  change MvPolynomial.aeval x (MvPolynomial.aeval _ p) =
    MvPolynomial.aeval (inverseGaugeCoords α (linearGaugeOfMatrices U) x) p
  rw [MvPolynomial.comp_aeval_apply]
  apply congrArg (fun y ↦ MvPolynomial.aeval y p)
  funext a
  rw [inverseGaugeCoords_linearGaugeOfMatrices]
  simp [Matrix.mul_apply, representationMatrix]

end Finite

end Quiver.RepSpace

namespace Quiver.RepSpace

variable {k Q : Type*} [Field k] [Fintype Q] {α : Q → ℕ}

/-- The generic matrix becomes invertible on the gauge open. -/
theorem isUnit_det_genericGaugeMatrix (i : Q) :
    IsUnit (((genericGaugeMatrix (k := k) α i).map
      (algebraMap _ (GaugeRing k α))).det) := by
  have he : ((genericGaugeMatrix (k := k) α i).map
      (algebraMap _ (GaugeRing k α))).det =
      algebraMap _ (GaugeRing k α) (genericGaugeDet α i) := (RingHom.map_det _ _).symm
  rw [he]
  by_cases hi : α i = 0
  · let : IsEmpty (Fin (α i)) := ⟨fun x ↦ by have := x.isLt; lia⟩
    simp [genericGaugeDet]
  · apply isUnit_of_dvd_unit
      (map_dvd (algebraMap _ (GaugeRing k α))
        (Finset.dvd_prod_of_mem (fun j : {i : Q // α i ≠ 0} ↦
          genericGaugeDet (k := k) α j.val) (Finset.mem_univ ⟨i, hi⟩)))
    exact IsLocalization.Away.algebraMap_isUnit (S := GaugeRing k α)
      (genericGaugeDenom (k := k) α)

/-- The universal invertible gauge over its coordinate ring. -/
def genericGaugeUnit (α : Q → ℕ) (i : Q) :
    Matrix.GeneralLinearGroup (Fin (α i)) (GaugeRing k α) :=
  Matrix.GeneralLinearGroup.mk''
    ((genericGaugeMatrix (k := k) α i).map (algebraMap _ (GaugeRing k α)))
    (isUnit_det_genericGaugeMatrix i)

@[simp] theorem genericGaugeUnit_val (i : Q) :
    (genericGaugeUnit (k := k) α i).val =
      (genericGaugeMatrix (k := k) α i).map (algebraMap _ (GaugeRing k α)) := rfl

/-- The determinant of the universal matrix is the image of the generic determinant. -/
@[simp] theorem det_genericGaugeUnit (i : Q) :
    ((Matrix.GeneralLinearGroup.det (genericGaugeUnit (k := k) α i) :
      (GaugeRing k α)ˣ) : GaugeRing k α) =
        algebraMap _ (GaugeRing k α) (genericGaugeDet (k := k) α i) := by
  change ((genericGaugeMatrix (k := k) α i).map _).det = _
  exact (RingHom.map_det _ _).symm

/-- Specializing the universal gauge recovers the prescribed matrix entries. -/
@[simp] theorem gaugeRingEval_genericGaugeUnit (x : GaugeVar α → k)
    (hx : MvPolynomial.eval x (genericGaugeDenom (k := k) α) ≠ 0) (i : Q) :
    ((Matrix.GeneralLinearGroup.map (gaugeRingEval x hx)
      (genericGaugeUnit (k := k) α i)).val) = Matrix.of fun r s ↦ x ⟨i, r, s⟩ := by
  ext r s
  simp [Matrix.GeneralLinearGroup.map, genericGaugeMatrix]

/-- Coefficientwise evaluation at all gauges detects polynomial identities. -/
theorem gaugePolynomial_ext [Infinite k] {σ : Type*} {p q : MvPolynomial σ (GaugeRing k α)}
    (h : ∀ (x : GaugeVar α → k)
      (hx : MvPolynomial.eval x (genericGaugeDenom (k := k) α) ≠ 0),
      p.map (gaugeRingEval x hx) = q.map (gaugeRingEval x hx)) : p = q := by
  ext d
  apply gaugeRing_ext
  intro x hx
  have he := congrArg (fun t : MvPolynomial σ k ↦ t.coeff d) (h x hx)
  simpa only [MvPolynomial.coeff_map] using he

/-- Gauge-ring evaluation is a retraction of the base-field inclusion. -/
theorem gaugeRingEval_comp_C (x : GaugeVar α → k)
    (hx : MvPolynomial.eval x (genericGaugeDenom (k := k) α) ≠ 0) :
    (gaugeRingEval x hx).comp
      ((algebraMap (MvPolynomial (GaugeVar α) k) (GaugeRing k α)).comp
        MvPolynomial.C) = RingHom.id k := by
  ext c
  simp

end Quiver.RepSpace

namespace Quiver.RepSpace

variable {k Q : Type*} [Field k] [Fintype Q] {α : Q → ℕ}

/-- The generic determinant does not vanish at an invertible matrix family. -/
theorem eval_genericGaugeDenom_ne_zero
    (U : ∀ i, Matrix.GeneralLinearGroup (Fin (α i)) k) :
    MvPolynomial.eval (fun a : GaugeVar α ↦ (U a.1).val a.2.1 a.2.2)
      (genericGaugeDenom (k := k) α) ≠ 0 := by
  rw [genericGaugeDenom, map_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  rw [eval_genericGaugeDet]
  exact Matrix.GeneralLinearGroup.det_ne_zero (U i)

/-- Evaluating the universal gauge at an invertible matrix family gives that family. -/
theorem map_genericGaugeUnit_matrices
    (U : ∀ i, Matrix.GeneralLinearGroup (Fin (α i)) k) :
    (fun i ↦ Matrix.GeneralLinearGroup.map
      (gaugeRingEval (fun a : GaugeVar α ↦ (U a.1).val a.2.1 a.2.2)
        (eval_genericGaugeDenom_ne_zero U)) (genericGaugeUnit (k := k) α i)) = U := by
  funext i
  apply Units.ext
  exact gaugeRingEval_genericGaugeUnit _ _ i

/-- The universal determinant character. -/
def genericWeightUnit (α : Q → ℕ) (θ : Q → ℤ) : (GaugeRing k α)ˣ :=
  ∏ i, Matrix.GeneralLinearGroup.det (genericGaugeUnit (k := k) α i) ^ θ i

section Quiver

variable [Quiver Q]

omit [Quiver Q] [Fintype Q] in
/-- Matrix and linear-equivalence determinants agree. -/
theorem det_linearGaugeOfMatrices
    (U : ∀ i, Matrix.GeneralLinearGroup (Fin (α i)) k) (i : Q) :
    LinearEquiv.det (linearGaugeOfMatrices U i) = Matrix.GeneralLinearGroup.det (U i) := by
  apply Units.ext
  rw [LinearEquiv.coe_det, ← LinearMap.det_toMatrix', toMatrix_linearGaugeOfMatrices]
  rfl

omit [Quiver Q] in
/-- The universal character specializes to the chosen vertex-weight character. -/
theorem gaugeRingEval_genericWeightUnit (x : GaugeVar α → k)
    (hx : MvPolynomial.eval x (genericGaugeDenom (k := k) α) ≠ 0) (θ : Q → ℤ) :
    gaugeRingEval x hx (genericWeightUnit (k := k) α θ : GaugeRing k α) =
      (weightCharacter θ (linearGaugeOfMatrices fun i ↦
        Matrix.GeneralLinearGroup.map (gaugeRingEval x hx)
          (genericGaugeUnit (k := k) α i)) : k) := by
  have he : Units.map (gaugeRingEval x hx) (genericWeightUnit (k := k) α θ) =
      weightCharacter θ (linearGaugeOfMatrices fun i ↦
        Matrix.GeneralLinearGroup.map (gaugeRingEval x hx)
          (genericGaugeUnit (k := k) α i)) := by
    simp only [genericWeightUnit, weightCharacter, map_prod, map_zpow,
      det_linearGaugeOfMatrices, Matrix.GeneralLinearGroup.map_det]
  exact congrArg Units.val he

variable [∀ i j : Q, Fintype (i ⟶ j)]

/-- A semi-invariant identity holds for the universal invertible gauge. -/
theorem matrixGaugePullback_generic_semiInvariant [Infinite k] {θ : Q → ℤ}
    {s : MvPolynomial (RepVar α) k} (hs : s ∈ semiInvariants k α θ) :
    matrixGaugePullback (genericGaugeUnit (k := k) α)
      (s.map ((algebraMap (MvPolynomial (GaugeVar α) k) (GaugeRing k α)).comp
        MvPolynomial.C)) =
    MvPolynomial.C (genericWeightUnit (k := k) α θ : GaugeRing k α) *
      s.map ((algebraMap (MvPolynomial (GaugeVar α) k) (GaugeRing k α)).comp
        MvPolynomial.C) := by
  apply gaugePolynomial_ext
  intro x hx
  rw [map_matrixGaugePullback]
  simp only [MvPolynomial.map_map, gaugeRingEval_comp_C, MvPolynomial.map_id,
    map_mul, MvPolynomial.map_C, gaugeRingEval_genericWeightUnit]
  rw [matrixGaugePullback_eq_polynomialGaugePullback, hs]
  exact MvPolynomial.smul_eq_C_mul _ _

omit [∀ i j : Q, Fintype (i ⟶ j)] in
/-- The universal pullback specializes to the identity at the identity gauge. -/
theorem map_matrixGaugePullback_generic_one
    (p : MvPolynomial (RepVar α) k) :
    (matrixGaugePullback (genericGaugeUnit (k := k) α)
      (p.map ((algebraMap (MvPolynomial (GaugeVar α) k) (GaugeRing k α)).comp
        MvPolynomial.C))).map
      (gaugeRingEval (fun a : GaugeVar α ↦
        (1 : Matrix.GeneralLinearGroup (Fin (α a.1)) k).val a.2.1 a.2.2)
        (eval_genericGaugeDenom_ne_zero (1 : ∀ i,
          Matrix.GeneralLinearGroup (Fin (α i)) k))) = p := by
  rw [map_matrixGaugePullback, MvPolynomial.map_map, gaugeRingEval_comp_C,
    MvPolynomial.map_id]
  exact (congrArg (fun U : ∀ i, Matrix.GeneralLinearGroup (Fin (α i)) k ↦
    matrixGaugePullback U p) (map_genericGaugeUnit_matrices
      (1 : ∀ i, Matrix.GeneralLinearGroup (Fin (α i)) k))).trans
        (matrixGaugePullback_one p)

end Quiver

end Quiver.RepSpace

namespace Quiver.RepSpace

variable {k Q : Type*} [Field k] [Fintype Q] {α : Q → ℕ}

/-- Every unit in the gauge coordinate ring is a scalar times a vertex determinant character.
Zero-dimensional vertices receive weight zero. -/
theorem exists_scalar_mul_genericWeightUnit (a : (GaugeRing k α)ˣ) :
    ∃ (c : kˣ) (ε : Q → ℤ), (a : GaugeRing k α) =
      algebraMap (MvPolynomial (GaugeVar α) k) (GaugeRing k α)
        (MvPolynomial.C (c : k)) *
        (genericWeightUnit (k := k) α ε : GaugeRing k α) := by
  classical
  let d : {i : Q // α i ≠ 0} → MvPolynomial (GaugeVar α) k :=
    fun i ↦ genericGaugeDet α i.val
  let δ : {i : Q // α i ≠ 0} → (GaugeRing k α)ˣ :=
    fun i ↦ Matrix.GeneralLinearGroup.det (genericGaugeUnit (k := k) α i.val)
  have hd (i : {i : Q // α i ≠ 0}) : Prime (d i) :=
    prime_genericGaugeDet i.val i.property
  have hδ (i : {i : Q // α i ≠ 0}) : algebraMap _ (GaugeRing k α) (d i) = δ i :=
    (det_genericGaugeUnit i.val).symm
  have : IsLocalization.Away (∏ i, d i) (GaugeRing k α) :=
    inferInstanceAs (IsLocalization.Away (genericGaugeDenom (k := k) α) (GaugeRing k α))
  obtain ⟨u, z, hz⟩ :=
    IsLocalization.Away.exists_eq_unit_mul_prod_zpow d hd δ hδ a.isUnit
  obtain ⟨r, hr, hur⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp u.isUnit
  obtain ⟨c, rfl⟩ := hr
  let ε : Q → ℤ := fun i ↦ if hi : α i ≠ 0 then z ⟨i, hi⟩ else 0
  have hε : genericWeightUnit (k := k) α ε = ∏ i : {i : Q // α i ≠ 0}, δ i ^ z i := by
    rw [genericWeightUnit, ← Fintype.prod_subtype_mul_prod_subtype
      (fun i : Q ↦ α i ≠ 0)]
    have hpos (i : {i : Q // α i ≠ 0}) : ε i.val = z i := by
      simp only [ε, dite_eq_left i.property]
    have hneg (i : {i : Q // ¬ α i ≠ 0}) : ε i.val = 0 := by
      simp only [ε, dite_eq_right i.property]
    simp only [hpos, hneg, zpow_zero, Finset.prod_const_one, mul_one, δ]
  refine ⟨c, ε, ?_⟩
  rw [hz, hur, hε, Units.coe_prod]

section Quiver

variable [Quiver Q]

omit [Quiver Q] in
/-- Specializing a universal determinant character at a matrix family. -/
theorem gaugeRingEval_genericWeightUnit_matrices
    (U : ∀ i, Matrix.GeneralLinearGroup (Fin (α i)) k) (θ : Q → ℤ) :
    gaugeRingEval (fun a : GaugeVar α ↦ (U a.1).val a.2.1 a.2.2)
      (eval_genericGaugeDenom_ne_zero U) (genericWeightUnit (k := k) α θ : GaugeRing k α) =
        (weightCharacter θ (linearGaugeOfMatrices U) : k) := by
  rw [gaugeRingEval_genericWeightUnit, map_genericGaugeUnit_matrices U]

/-- Every linear gauge comes from a family of invertible matrices. -/
def matricesOfLinearGauge (g : GaugeGroup k Q (fun i ↦ Fin (α i) → k)) :
    ∀ i, Matrix.GeneralLinearGroup (Fin (α i)) k :=
  fun i ↦ Matrix.GeneralLinearGroup.toLin.symm
    ((LinearMap.GeneralLinearGroup.generalLinearEquiv k _).symm (g i))

omit [Quiver Q] [Fintype Q] in
@[simp] theorem linearGaugeOfMatrices_matricesOfLinearGauge
    (g : GaugeGroup k Q (fun i ↦ Fin (α i) → k)) :
    linearGaugeOfMatrices (matricesOfLinearGauge g) = g := by
  funext i
  simp only [linearGaugeOfMatrices, matricesOfLinearGauge, MulEquiv.apply_symm_apply]
  exact (LinearMap.GeneralLinearGroup.generalLinearEquiv k _).apply_symm_apply (g i)

variable [∀ i j : Q, Fintype (i ⟶ j)]

/-- An irreducible factor of a nonzero semi-invariant is a semi-invariant.
This is the connected-base-change step used in the companion's equal-dimensional
multiplication argument (`sec:fixed`). -/
theorem exists_weight_of_irreducible_dvd [Infinite k] {θ : Q → ℤ}
    {s p : MvPolynomial (RepVar α) k} (hs : s ∈ semiInvariants k α θ)
    (hs0 : s ≠ 0) (hp : Irreducible p) (hps : p ∣ s) :
    ∃ ε : Q → ℤ, p ∈ semiInvariants k α ε := by
  classical
  let f : k →+* GaugeRing k α :=
    (algebraMap (MvPolynomial (GaugeVar α) k) (GaugeRing k α)).comp MvPolynomial.C
  let U₁ : ∀ i, Matrix.GeneralLinearGroup (Fin (α i)) k := 1
  let e : GaugeRing k α →+* k := gaugeRingEval
    (fun a : GaugeVar α ↦ (U₁ a.1).val a.2.1 a.2.2) (eval_genericGaugeDenom_ne_zero U₁)
  have hf (q : MvPolynomial (RepVar α) k) (hq : Irreducible q) :
      Irreducible (q.map f) := by
    apply MvPolynomial.irreducible_map_localization
      (Submonoid.powers (genericGaugeDenom (k := k) α)) _ hq
    exact IsLocalization.injective _ (Submonoid.powers_le.mpr
      (mem_nonZeroDivisors_iff_ne_zero.mpr genericGaugeDenom_ne_zero))
  obtain ⟨a, ha⟩ := MvPolynomial.exists_unit_mul_of_irreducible_dvd_of_specialization
    f hf e (gaugeRingEval_comp_C _ _) (matrixGaugePullbackEquiv (genericGaugeUnit (k := k) α))
    hs0 hp hps (genericWeightUnit (k := k) α θ)
    (matrixGaugePullback_generic_semiInvariant hs) (map_matrixGaugePullback_generic_one p)
  obtain ⟨c, ε, hε⟩ := exists_scalar_mul_genericWeightUnit a
  have hε₁ : e (genericWeightUnit (k := k) α ε : GaugeRing k α) = 1 := by
    change gaugeRingEval _ _ _ = _
    rw [gaugeRingEval_genericWeightUnit_matrices U₁]
    simp [weightCharacter, det_linearGaugeOfMatrices, U₁]
  have hec : e (a : GaugeRing k α) = c := by
    rw [hε, map_mul, hε₁, mul_one]
    simp [e]
  have hid := congrArg (MvPolynomial.map e) ha
  change (matrixGaugePullback (genericGaugeUnit (k := k) α) (p.map f)).map e = _ at hid
  have hidlhs : (matrixGaugePullback (genericGaugeUnit (k := k) α) (p.map f)).map e = p :=
    map_matrixGaugePullback_generic_one p
  have hef : e.comp f = RingHom.id k := gaugeRingEval_comp_C _ _
  rw [hidlhs, map_mul, MvPolynomial.map_C, MvPolynomial.map_map, hef,
    MvPolynomial.map_id, hec] at hid
  have hc : (c : k) = 1 := by
    apply MvPolynomial.C_injective (RepVar α) k
    apply mul_right_cancel₀ hp.ne_zero
    simpa only [map_one, one_mul] using hid.symm
  have hc' : c = 1 := Units.ext hc
  have haε : (a : GaugeRing k α) = genericWeightUnit (k := k) α ε := by
    simpa only [hc', Units.val_one, map_one, one_mul] using hε
  refine ⟨ε, ?_⟩
  intro g
  let U := matricesOfLinearGauge g
  let ev := gaugeRingEval (fun a : GaugeVar α ↦ (U a.1).val a.2.1 a.2.2)
    (eval_genericGaugeDenom_ne_zero U)
  have hspec := congrArg (MvPolynomial.map ev) ha
  change (matrixGaugePullback (genericGaugeUnit (k := k) α) (p.map f)).map ev = _ at hspec
  rw [haε, map_matrixGaugePullback] at hspec
  simp only [f, ev, MvPolynomial.map_map, gaugeRingEval_comp_C, MvPolynomial.map_id,
    map_mul, MvPolynomial.map_C, gaugeRingEval_genericWeightUnit_matrices] at hspec
  rw [map_genericGaugeUnit_matrices U, matrixGaugePullback_eq_polynomialGaugePullback,
    linearGaugeOfMatrices_matricesOfLinearGauge] at hspec
  simpa only [MvPolynomial.smul_eq_C_mul] using hspec

end Quiver

end Quiver.RepSpace
