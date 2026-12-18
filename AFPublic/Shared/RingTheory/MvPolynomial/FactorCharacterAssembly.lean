/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.MvPolynomial.FactorCharacter
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Algebra.Group.Action.Hom
import Mathlib.Tactic
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

/-!
# Assembly of the factor-character specialization lemma

We assemble the original-parameter form of the companion's `core-lemma-2` from
`FactorCharacter.lean`. We transport the original normal-field labels through the
injective generic deformation and lift the given simple root on the prescribed line.

## Main declarations

* `MvPolynomial.exists_character_factor_of_generic_relation`: the original-parameter
  specialization theorem, with no transported-label or lifted-root hypotheses.
* `MvPolynomial.exists_character_factor_of_normal_model`: transport of the original labels,
  restriction to the prescribed curve, simple-root lifting, and DVR reduction.
* `MvPolynomial.curveRestriction`: restrict geometric factor equations to a line defined
  over the deformed base field.
* `MvPolynomial.map_curveRestriction`: restriction commutes with the restricted Galois action.
* `MvPolynomial.parameterDeformation_injective`: the original parameter ring embeds into
  `K(Z)[[z]]` after coefficient extension; reduction is the prescribed specialization.

Source: the LR finiteness companion, `core-lemma-2`. We use original normal-field labels
and their equivariant polynomial representatives. Geometric squarefree factorizations
supply these data. No additional mathematical input is assumed. Polynomial curves are
allowed, so the affine-line statement follows by taking linear coordinate polynomials.
-/

@[expose] public section

namespace MvPolynomial

section Curve

variable {E M F L γ : Type*} [Field E] [Field M] [Field F] [Field L]
  [Algebra E M] [Normal E M] [Algebra E F] [Algebra F L] [Algebra E L]
  [IsScalarTower E F L] [Algebra M L] [IsScalarTower E M L]

/-- Restrict a factor over the original normal coefficient field to a curve defined
 over the deformed base field. The companion uses an affine line. -/
noncomputable def curveRestriction (line : γ → Polynomial F) :
    MvPolynomial γ M →+* Polynomial L :=
  eval₂Hom (Polynomial.C.comp (algebraMap M L))
    (fun y ↦ (line y).map (algebraMap F L))

/-- The factor equations on a base-defined curve retain their Galois equivariance. -/
theorem map_curveRestriction (line : γ → Polynomial F) (g : L ≃ₐ[F] L)
    (q : MvPolynomial γ M) :
    (curveRestriction line q).map g.toRingHom =
      curveRestriction line (map (factorLabelRestriction (E := E) (M := M) g).toRingHom q) := by
  have he : (Polynomial.mapRingHom g.toRingHom).comp (curveRestriction (M := M) line) =
      (curveRestriction line).comp
        (map (factorLabelRestriction (E := E) (M := M) g).toRingHom) := by
    apply ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, curveRestriction, eval₂Hom_C, map_C,
        Polynomial.coe_mapRingHom, Polynomial.map_C]
      exact congrArg Polynomial.C
        (AlgEquiv.restrictNormal_commutes (g.restrictScalars E) M c).symm
    · intro y
      simp only [RingHom.comp_apply, curveRestriction, eval₂Hom_X', map_X,
        Polynomial.coe_mapRingHom, Polynomial.map_map]
      congr 1
      ext c
      exact g.commutes c
  exact DFunLike.congr_fun he q

omit [Normal E M] in
/-- Evaluating a base polynomial before or after passage through the two compatible
field towers gives the same polynomial on the curve. -/
theorem curveRestriction_map_base (line : γ → Polynomial F) (Q : MvPolynomial γ E) :
    curveRestriction line (map (algebraMap E M) Q) =
      (eval₂Hom Polynomial.C line (map (algebraMap E F) Q)).map (algebraMap F L) := by
  have he : (curveRestriction (M := M) line).comp (map (algebraMap E M)) =
      (Polynomial.mapRingHom (algebraMap F L)).comp
        ((eval₂Hom Polynomial.C line).comp (map (algebraMap E F))) := by
    apply ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, curveRestriction, map_C, eval₂Hom_C,
        Polynomial.coe_mapRingHom, Polynomial.map_C]
      congr 1
      rw [← IsScalarTower.algebraMap_apply E M L, ← IsScalarTower.algebraMap_apply E F L]
    · intro y
      simp [curveRestriction]
  exact DFunLike.congr_fun he Q

end Curve

section Deformation

variable {k K H ν : Type*} [Field k] [Field K] [Field H]
  [Algebra (MvPolynomial ν K) H] [IsFractionRing (MvPolynomial ν K) H]

/-- Generic deformation including extension of the original coefficient field. -/
noncomputable def parameterDeformation (base : k →+* K) (W₀ : ν → K) :
    MvPolynomial ν k →+* PowerSeries H :=
  (genericDeformation W₀).comp (map base)

/-- The original parameter polynomial ring embeds into `K(Z)[[z]]`. -/
theorem parameterDeformation_injective (base : k →+* K) (W₀ : ν → K) :
    Function.Injective (parameterDeformation (H := H) base W₀) :=
  (genericDeformation_injective W₀).comp (map_injective base base.injective)

omit [IsFractionRing (MvPolynomial ν K) H] in
/-- Reducing the generic deformation is exactly specialization at the prescribed point. -/
theorem constantCoeff_parameterDeformation (base : k →+* K) (W₀ : ν → K) :
    PowerSeries.constantCoeff.comp (parameterDeformation (H := H) base W₀) =
      ((algebraMap (MvPolynomial ν K) H).comp C).comp (eval₂Hom base W₀) := by
  apply ringHom_ext
  · intro c
    simp [parameterDeformation, genericDeformation, polynomialDeformation]
  · intro i
    simpa only [RingHom.comp_apply, parameterDeformation, map_X, eval₂Hom_X',
      RingHom.coe_comp, Function.comp_apply] using
      constantCoeff_genericDeformation_X (H := H) W₀ i

end Deformation

section NormalModel

variable {k H F L E M σ γ Γ ι κ : Type*} [CommRing k] [Field H]
  [Field F] [Algebra (PowerSeries H) F] [IsFractionRing (PowerSeries H) F]
  [Field E] [Field M] [Field L] [Algebra E M] [Normal E M]
  [Algebra E F] [Algebra F L] [IsGalois F L] [Algebra E L]
  [IsScalarTower E F L] [Algebra M L] [IsScalarTower E M L]
  [Fintype ι] [Fintype κ] [MulAction (M ≃ₐ[E] M) ι] [MulAction (M ≃ₐ[E] M) κ]

include L in
/-- We transport labels from an original normal coefficient field, restrict the target
labels to the prescribed curve, and lift the prescribed simple root. All the label and
root hypotheses of the committed local wrapper are constructed here. -/
theorem exists_character_factor_of_normal_model
    (baseE : k →+* E) (baseH : k →+* H)
    (hbase : (algebraMap E F).comp baseE =
      (algebraMap (PowerSeries H) F).comp (PowerSeries.C.comp baseH))
    (a : Γ → σ → MvPolynomial σ k) (χ : Γ → k)
    (P : MvPolynomial σ E) (Pz : MvPolynomial σ (PowerSeries H))
    (hP : map (algebraMap (PowerSeries H) F) Pz = map (algebraMap E F) P)
    (hP0 : map PowerSeries.constantCoeff Pz ≠ 0)
    (Q : MvPolynomial γ E) (Qz : Polynomial (PowerSeries H))
    (line : γ → Polynomial F)
    (hQ : Qz.map (algebraMap (PowerSeries H) F) =
      eval₂Hom Polynomial.C line (map (algebraMap E F) Q))
    (p : ι → MvPolynomial σ M) (q : κ → MvPolynomial γ M)
    (hp0 : ∀ i, p i ≠ 0)
    (hpsep : ∀ i j, Associated (p i) (p j) → i = j)
    (hpmap : ∀ (g : M ≃ₐ[E] M) i, Associated (map g.toRingHom (p i)) (p (g • i)))
    (hqmap : ∀ (g : M ≃ₐ[E] M) j, Associated (map g.toRingHom (q j)) (q (g • j)))
    (hpP : (∏ i, p i) ∣ map (algebraMap E M) P)
    (c : Mˣ) (hqQ : map (algebraMap E M) Q = C (c : M) * ∏ j, q j)
    (hpchar : ∀ i, HasPolynomialCharacter ((algebraMap E M).comp baseE) a χ (p i))
    (R : ι → κ → Prop) [DecidableRel R]
    (hR : ∀ (g : M ≃ₐ[E] M) i j, R (g • i) (g • j) ↔ R i j)
    (l : ℕ) (hcard : ∀ j, (Finset.univ.filter (fun i ↦ R i j)).card = l)
    (u₀ : H) (h0 : (Qz.map PowerSeries.constantCoeff).eval u₀ = 0)
    (h1 : (Qz.map PowerSeries.constantCoeff).derivative.eval u₀ ≠ 0) :
    ∃ G J : MvPolynomial σ H,
      map PowerSeries.constantCoeff Pz = G * J ∧ G ≠ 0 ∧ J ≠ 0 ∧
      HasPolynomialCharacter baseH a (fun g ↦ χ g ^ l) G := by
  classical
  let r : (L ≃ₐ[F] L) →* (M ≃ₐ[E] M) := factorLabelRestriction
  let : MulAction (L ≃ₐ[F] L) ι := MulAction.compHom ι r
  let : MulAction (L ≃ₐ[F] L) κ := MulAction.compHom κ r
  let pL : ι → MvPolynomial σ L := fun i ↦ map (algebraMap M L) (p i)
  let qL : κ → Polynomial L := fun j ↦ curveRestriction line (q j)
  let baseF := (algebraMap (PowerSeries H) F).comp (PowerSeries.C.comp baseH)
  have ht : (algebraMap M L).comp (algebraMap E M) =
      (algebraMap F L).comp (algebraMap E F) := by
    rw [← IsScalarTower.algebraMap_eq E M L, ← IsScalarTower.algebraMap_eq E F L]
  have hpL0 : ∀ i, pL i ≠ 0 := fun i ↦
    (map_ne_zero_iff (map (algebraMap M L))
      (map_injective _ (algebraMap M L).injective)).mpr (hp0 i)
  have hpLsep : ∀ i j, Associated (pL i) (pL j) → i = j := fun i j hij ↦
    hpsep i j (associated_of_map_associated (algebraMap M L) (hp0 i) hij)
  have hpLmap : ∀ (g : L ≃ₐ[F] L) i,
      Associated (map g.toRingHom (pL i)) (pL (g • i)) := by
    intro g i
    change Associated (map g.toRingHom (map (algebraMap M L) (p i)))
      (map (algebraMap M L) (p (r g • i)))
    rw [map_factorLabelRestriction (E := E) (M := M)]
    exact (hpmap (r g) i).map (map (algebraMap M L))
  have hqLmap : ∀ (g : L ≃ₐ[F] L) j,
      Associated ((qL j).map g.toRingHom) (qL (g • j)) := by
    intro g j
    change Associated ((curveRestriction line (q j)).map g.toRingHom)
      (curveRestriction line (q (r g • j)))
    rw [map_curveRestriction (E := E) (M := M)]
    exact (hqmap (r g) j).map (curveRestriction line)
  have hpLP : (∏ i, pL i) ∣ map (algebraMap F L)
      (map (algebraMap (PowerSeries H) F) Pz) := by
    have hd := map_dvd (map (algebraMap M L)) hpP
    rwa [map_prod, map_map, ht, ← map_map, ← hP] at hd
  have hpLchar : ∀ i, HasPolynomialCharacter ((algebraMap F L).comp baseF) a χ (pL i) := by
    intro i
    have hc := (hpchar i).map (algebraMap M L)
    have hb : (algebraMap M L).comp ((algebraMap E M).comp baseE) =
        (algebraMap F L).comp baseF := by
      rw [← RingHom.comp_assoc, ht, RingHom.comp_assoc, hbase]
    simpa only [hb] using hc
  obtain ⟨u, hu, _, hu'⟩ :=
    PowerSeries.exists_simple_root_of_simple_root_reduction Qz u₀ h0 h1
  let uF : F := algebraMap (PowerSeries H) F u
  let uL : L := algebraMap F L uF
  have hQprod : (Qz.map (algebraMap (PowerSeries H) F)).map (algebraMap F L) =
      Polynomial.C (algebraMap M L (c : M)) * ∏ j, qL j := by
    rw [hQ, ← curveRestriction_map_base (M := M) line Q, hqQ, map_mul, map_prod]
    simp only [curveRestriction, eval₂Hom_C, RingHom.comp_apply, qL]
  have hQroot : ((Qz.map (algebraMap (PowerSeries H) F)).map (algebraMap F L)).eval uL = 0 := by
    simp only [uL, uF, Polynomial.eval_map_apply, hu, map_zero]
  have hQderiv : ((Qz.map (algebraMap (PowerSeries H) F)).map (algebraMap F L)).derivative.eval
      uL ≠ 0 := by
    simp only [uL, uF, Polynomial.derivative_map, Polynomial.eval_map_apply]
    exact (map_ne_zero_iff _ (algebraMap F L).injective).mpr
      ((map_ne_zero_iff _ (IsFractionRing.injective (PowerSeries H) F)).mpr hu')
  have hprod0 : (∏ j, qL j).eval uL = 0 := by
    rw [hQprod, Polynomial.eval_mul, Polynomial.eval_C] at hQroot
    exact (mul_eq_zero.mp hQroot).resolve_left ((map_ne_zero _).mpr c.ne_zero)
  have hprod1 : (∏ j, qL j).derivative.eval uL ≠ 0 := by
    rw [hQprod, Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
      Polynomial.eval_mul, Polynomial.eval_C] at hQderiv
    exact right_ne_zero_of_mul hQderiv
  obtain ⟨G, J, hfactor, _, hchar⟩ :=
    exists_character_factor_of_simple_root_relation baseF a χ
      (map (algebraMap (PowerSeries H) F) Pz) pL qL hpL0 hpLsep hpLmap hqLmap hpLP hpLchar
      R (fun g i j ↦ hR (r g) i j) l hcard uF hprod0 hprod1
  exact exists_character_factor_of_powerSeries baseH a (fun g ↦ χ g ^ l)
    Pz hP0 G J hfactor hchar

end NormalModel

section CoefficientMaps

variable {R S γ : Type*} [CommRing R] [CommRing S]

/-- Coefficient change commutes with restriction of multivariate polynomials to a curve. -/
theorem map_eval₂Hom_polynomial (f : R →+* S) (line : γ → Polynomial R)
    (Q : MvPolynomial γ R) :
    (eval₂Hom Polynomial.C line Q).map f =
      eval₂Hom Polynomial.C (fun y ↦ (line y).map f) (map f Q) := by
  have he : (Polynomial.mapRingHom f).comp (eval₂Hom Polynomial.C line) =
      (eval₂Hom Polynomial.C (fun y ↦ (line y).map f)).comp (map f) :=
    ringHom_ext (fun c ↦ by simp) fun y ↦ by simp
  exact DFunLike.congr_fun he Q

end CoefficientMaps

section Original

variable {k K E M ν σ γ Γ ι κ : Type*} [Field k] [Field K] [CharZero K]
  [Field E] [Algebra (MvPolynomial ν k) E] [IsFractionRing (MvPolynomial ν k) E]
  [Field M] [Algebra E M] [Normal E M]
  [Fintype ι] [Fintype κ] [MulAction (M ≃ₐ[E] M) ι] [MulAction (M ≃ₐ[E] M) κ]

set_option maxHeartbeats 800000 in
-- The two fraction fields and algebraic closure require compatible local algebras.
-- Elaborating these field towers needs more reductions than the default limit allows.
/-- Companion `core-lemma-2`, with the original parameter-field factor labels.

Here `E = k(W)` and `M/E` is a normal algebraic field containing all geometric factor
labels (in particular, one may take an algebraic closure). The labels are represented
by nonzero polynomials up to scalar, with their original Galois action. Their source
product divides `P`; their target product equals `Q` up to a nonzero scalar. These are
the factorization data supplied by the companion's squarefree geometric factorizations.

The curve can be any polynomial curve over `K`; taking `line y = C(v y) + X * C(w y)`
gives the affine-line statement. No transported labels, field diagram, or lifted root
are hypotheses: we construct them by generic deformation and Hensel lifting. -/
theorem exists_character_factor_of_generic_relation (base : k →+* K)
    (a : Γ → σ → MvPolynomial σ k) (χ : Γ → k)
    (P : MvPolynomial σ (MvPolynomial ν k)) (Q : MvPolynomial γ (MvPolynomial ν k))
    (p : ι → MvPolynomial σ M) (q : κ → MvPolynomial γ M)
    (hp0 : ∀ i, p i ≠ 0)
    (hpsep : ∀ i j, Associated (p i) (p j) → i = j)
    (hpmap : ∀ (g : M ≃ₐ[E] M) i, Associated (map g.toRingHom (p i)) (p (g • i)))
    (hqmap : ∀ (g : M ≃ₐ[E] M) j, Associated (map g.toRingHom (q j)) (q (g • j)))
    (hpP : (∏ i, p i) ∣ map (algebraMap E M) (map (algebraMap (MvPolynomial ν k) E) P))
    (c : Mˣ) (hqQ : map (algebraMap E M) (map (algebraMap (MvPolynomial ν k) E) Q) =
      C (c : M) * ∏ j, q j)
    (hpchar : ∀ i, HasPolynomialCharacter
      ((algebraMap E M).comp ((algebraMap (MvPolynomial ν k) E).comp C)) a χ (p i))
    (R : ι → κ → Prop) [DecidableRel R]
    (hR : ∀ (g : M ≃ₐ[E] M) i j, R (g • i) (g • j) ↔ R i j)
    (l : ℕ) (hcard : ∀ j, (Finset.univ.filter (fun i ↦ R i j)).card = l)
    (W₀ : ν → K) (hP₀ : map (eval₂Hom base W₀) P ≠ 0)
    (line : γ → Polynomial K) (u₀ : K)
    (h0 : (eval₂Hom Polynomial.C line (map (eval₂Hom base W₀) Q)).eval u₀ = 0)
    (h1 : (eval₂Hom Polynomial.C line
      (map (eval₂Hom base W₀) Q)).derivative.eval u₀ ≠ 0) :
    ∃ G J : MvPolynomial σ K, map (eval₂Hom base W₀) P = G * J ∧ G ≠ 0 ∧ J ≠ 0 ∧
      HasPolynomialCharacter base a (fun g ↦ χ g ^ l) G := by
  classical
  let A := MvPolynomial ν k
  let H := FractionRing (MvPolynomial ν K)
  let F := FractionRing (PowerSeries H)
  let L := AlgebraicClosure F
  let incH : K →+* H := (algebraMap (MvPolynomial ν K) H).comp C
  let incR : K →+* PowerSeries H := PowerSeries.C.comp incH
  let d : A →+* PowerSeries H := parameterDeformation base W₀
  let f : A →+* F := (algebraMap (PowerSeries H) F).comp d
  have hf : Function.Injective f :=
    (IsFractionRing.injective (PowerSeries H) F).comp
      (parameterDeformation_injective base W₀)
  let emb : E →+* F := IsFractionRing.lift (K := E) hf
  let : Algebra E F := emb.toAlgebra
  have hemb : (algebraMap E F).comp (algebraMap A E) = f := by
    apply RingHom.ext
    intro x
    change emb (algebraMap A E x) = f x
    exact IsFractionRing.lift_algebraMap (A := A) (K := E) (g := f) hf x
  let e : M →ₐ[E] L := IsAlgClosed.lift
  let : Algebra M L := e.toRingHom.toAlgebra
  have : IsScalarTower E M L :=
    IsScalarTower.of_algebraMap_eq (fun x ↦ (e.commutes x).symm)
  have : CharZero F := charZero_of_injective_ringHom
    (((algebraMap (PowerSeries H) F).comp incR).injective)
  have : IsGalois F L := inferInstance
  let spec : A →+* K := eval₂Hom base W₀
  let Pz := map d P
  let Qz : Polynomial (PowerSeries H) :=
    eval₂Hom Polynomial.C (fun y ↦ (line y).map incR) (map d Q)
  let lineF : γ → Polynomial F :=
    fun y ↦ (line y).map ((algebraMap (PowerSeries H) F).comp incR)
  have hdC (x : k) : d (C x) = PowerSeries.C (incH (base x)) := by
    change genericDeformation W₀ (map base (C x)) = _
    rw [map_C]
    simp [genericDeformation, polynomialDeformation, incH]
  have hbase : (algebraMap E F).comp ((algebraMap A E).comp C) =
      (algebraMap (PowerSeries H) F).comp (PowerSeries.C.comp (incH.comp base)) := by
    rw [← RingHom.comp_assoc, hemb]
    ext x
    exact congrArg (algebraMap (PowerSeries H) F) (hdC x)
  have hPz : map (algebraMap (PowerSeries H) F) Pz =
      map (algebraMap E F) (map (algebraMap A E) P) := by
    simp only [Pz, map_map, hemb]
    rfl
  have hQz : Qz.map (algebraMap (PowerSeries H) F) =
      eval₂Hom Polynomial.C lineF (map (algebraMap E F) (map (algebraMap A E) Q)) := by
    rw [map_eval₂Hom_polynomial]
    simp only [map_map, Polynomial.map_map, hemb]
    rfl
  have hconst : PowerSeries.constantCoeff.comp d = incH.comp spec :=
    constantCoeff_parameterDeformation base W₀
  have hred : map PowerSeries.constantCoeff Pz = map incH (map spec P) := by
    simp only [Pz, map_map, hconst]
  have hPz0 : map PowerSeries.constantCoeff Pz ≠ 0 := by
    rw [hred]
    exact (map_ne_zero_iff (map incH) (map_injective incH incH.injective)).mpr hP₀
  have hinc : PowerSeries.constantCoeff.comp incR = incH := by
    ext x
    exact PowerSeries.constantCoeff_C _
  have hQred : Qz.map PowerSeries.constantCoeff =
      (eval₂Hom Polynomial.C line (map spec Q)).map incH := by
    rw [map_eval₂Hom_polynomial, map_eval₂Hom_polynomial]
    simp only [map_map, Polynomial.map_map, hconst, hinc]
  have h0H : (Qz.map PowerSeries.constantCoeff).eval (incH u₀) = 0 := by
    rw [hQred, Polynomial.eval_map_apply, h0, map_zero]
  have h1H : (Qz.map PowerSeries.constantCoeff).derivative.eval (incH u₀) ≠ 0 := by
    rw [hQred, Polynomial.derivative_map, Polynomial.eval_map_apply]
    exact (map_ne_zero incH).mpr h1
  obtain ⟨G, J, hfactor, _, _, hchar⟩ :=
    exists_character_factor_of_normal_model (L := L)
      ((algebraMap A E).comp C) (incH.comp base) hbase a χ
      (map (algebraMap A E) P) Pz hPz hPz0
      (map (algebraMap A E) Q) Qz lineF hQz
      p q hp0 hpsep hpmap hqmap hpP c hqQ hpchar R hR l hcard (incH u₀) h0H h1H
  rw [hred] at hfactor
  exact exists_character_factor_of_fraction_mvPolynomial base a (fun g ↦ χ g ^ l)
    (map spec P) hP₀ G J hfactor hchar

end Original

end MvPolynomial
