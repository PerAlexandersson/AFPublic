/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.RingTheory.Localization.Integer
import Mathlib.Tactic
import AFPublic.Shared.RingTheory.MvPolynomial.ValuationReduction
import AFPublic.Shared.FieldTheory.Galois.InvariantFactors
import AFPublic.Shared.Mathlib.Algebra.MvPolynomial.PositiveEvaluation
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Character factors under descent and specialization

We formalize the local algebra and generic affine embedding in the companion's
`core-lemma-2`. We express a character by polynomial substitutions defined over the base
field; weighted homogeneity alone does not express an arbitrary source frame character.

## Main declarations

* `MvPolynomial.HasPolynomialCharacter`: the character identity for a family of base-defined
  polynomial substitutions. It is preserved by scalar normalization and coefficient maps.
* `Polynomial.existsUnique_eval_eq_zero_of_simple_root_prod`: a simple root selects exactly
  one label in a product of line restrictions.
* `MvPolynomial.exists_character_factor_of_invariant`: invariant geometric factor sets
  descend with their product character.
* `MvPolynomial.exists_character_factor_of_reduction`: the descended character factor
  survives normalization and reduction over a discrete valuation ring.
* `MvPolynomial.exists_character_factor_of_fraction_mvPolynomial`: finite specialization
  descends a character factor from `K(Z)` to `K`.
* `MvPolynomial.genericDeformation_injective`: `W ↦ W₀ + zZ` is injective.
* `MvPolynomial.factorLabelRestriction`: Galois automorphisms restrict to an original
  normal coefficient field; `map_factorLabelRestriction` transports their factor equations.
* `MvPolynomial.exists_character_factor_of_deformed_relation`: the local wrapper, after
  transport of geometric labels and the simple root, produces a character factor over `K`.

The full companion lemma, starting solely with the original parameter-field labels and
the simple root at `W₀`, is not yet assembled. The local wrapper states its transported
label and lifted-root hypotheses explicitly. In particular we do not claim that its
extra input data have already been constructed from the companion's hypotheses.
-/

@[expose] public section

namespace MvPolynomial

section Character

variable {k R S σ Γ : Type*} [CommRing k] [CommRing R] [CommRing S]

/-- The character identity for substitutions defined over `k`. For a frame group, `a g`
is the pullback of its action on coordinates and `χ g` is its character. The identity
itself needs neither a chosen presentation of the group nor laws for the substitutions. -/
def HasPolynomialCharacter (base : k →+* R) (a : Γ → σ → MvPolynomial σ k)
    (χ : Γ → k) (p : MvPolynomial σ R) : Prop :=
  ∀ g, eval₂ C (fun i ↦ map base (a g i)) p = C (base (χ g)) * p

variable {base : k →+* R} {a : Γ → σ → MvPolynomial σ k} {χ : Γ → k}
  {p : MvPolynomial σ R}

/-- Character identities specialize along arbitrary coefficient homomorphisms. -/
theorem HasPolynomialCharacter.map (hp : HasPolynomialCharacter base a χ p)
    (f : R →+* S) : HasPolynomialCharacter (f.comp base) a χ (MvPolynomial.map f p) := by
  intro g
  have h := congrArg (MvPolynomial.map f) (hp g)
  simpa only [map_eval₂, map_mul, map_C, Function.comp_def, map_map,
    RingHom.comp_apply] using h

/-- Character identities descend along injective coefficient homomorphisms. -/
theorem HasPolynomialCharacter.of_map (f : R →+* S) (hf : Function.Injective f)
    (hp : HasPolynomialCharacter (f.comp base) a χ (MvPolynomial.map f p)) :
    HasPolynomialCharacter base a χ p := by
  intro g
  apply map_injective f hf
  simpa only [map_eval₂, map_mul, map_C, Function.comp_def, map_map,
    RingHom.comp_apply] using hp g

/-- Multiplication by a scalar preserves the character, including a scalar that becomes
zero after specialization. Nonzeroness of specialized factors is checked separately. -/
theorem HasPolynomialCharacter.C_mul (hp : HasPolynomialCharacter base a χ p) (c : R) :
    HasPolynomialCharacter base a χ (C c * p) := by
  intro g
  simp only [eval₂_mul, eval₂_C, hp g]
  ring

/-- Unit scalar normalization preserves the character. -/
theorem HasPolynomialCharacter.of_map_eq_smul {q : MvPolynomial σ S}
    (f : R →+* S) (hf : Function.Injective f)
    (hq : HasPolynomialCharacter (f.comp base) a χ q) (c : Sˣ)
    (hp : MvPolynomial.map f p = c • q) : HasPolynomialCharacter base a χ p := by
  apply HasPolynomialCharacter.of_map f hf
  rw [hp, Units.smul_def, smul_eq_C_mul]
  exact hq.C_mul _

/-- The product of `l` factors of character `χ` has character `χ ^ l`. -/
theorem HasPolynomialCharacter.prod {ι : Type*} (s : Finset ι)
    (p : ι → MvPolynomial σ R) (hp : ∀ i ∈ s, HasPolynomialCharacter base a χ (p i)) :
    HasPolynomialCharacter base a (fun g ↦ χ g ^ s.card) (∏ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro g; simp [eval₂_one]
  | @insert i s hi ih =>
    have hs := ih (fun j hj ↦ hp j (Finset.mem_insert_of_mem hj))
    intro g
    simp only [Finset.prod_insert hi, eval₂_mul, hp i (Finset.mem_insert_self _ _) g, hs g,
      Finset.card_insert_of_notMem hi, pow_succ, map_mul]
    ring

end Character

section Galois

variable {k F L σ Γ : Type*} [CommRing k] [Field F] [Field L]
  [Algebra F L] [IsGalois F L]

/-- An invariant set of distinct geometric factors descends to an actual divisor over
the base field, with the product character. The complementary factor descends as well.
The divisibility hypothesis records that the selected labels occur without repetition. -/
theorem exists_character_factor_of_invariant (base : k →+* F)
    (a : Γ → σ → MvPolynomial σ k) (χ : Γ → k)
    (P : MvPolynomial σ F) (S : Finset (MvPolynomial σ L))
    (h0 : ∀ p ∈ S, p ≠ 0)
    (hsep : ∀ p ∈ S, ∀ q ∈ S, Associated p q → p = q)
    (hS : ∀ (g : L ≃ₐ[F] L), ∀ p ∈ S,
      ∃ q ∈ S, Associated (map g.toRingHom p) q)
    (hdvd : (∏ p ∈ S, p) ∣ map (algebraMap F L) P)
    (hchar : ∀ p ∈ S, HasPolynomialCharacter ((algebraMap F L).comp base) a χ p) :
    ∃ G H : MvPolynomial σ F, P = G * H ∧ G ≠ 0 ∧
      HasPolynomialCharacter base a (fun g ↦ χ g ^ S.card) G := by
  classical
  obtain ⟨G, c, hG⟩ := exists_map_eq_smul_prod_of_invariant S h0 hsep hS
  have hGc : HasPolynomialCharacter base a (fun g ↦ χ g ^ S.card) G :=
    (HasPolynomialCharacter.prod S id hchar).of_map_eq_smul (algebraMap F L)
      (algebraMap F L).injective c hG
  have hG0 : map (algebraMap F L) G ≠ 0 := by
    rw [hG, Units.smul_def]
    exact smul_ne_zero c.ne_zero (Finset.prod_ne_zero_iff.mpr h0)
  have hdiv : map (algebraMap F L) G ∣ map (algebraMap F L) P := by
    rw [hG, Units.smul_def, smul_eq_C_mul]
    exact (associated_unit_mul_left _ _ (c.isUnit.map C)).dvd.trans hdvd
  obtain ⟨H, hH⟩ := hdiv
  have hHfixed : ∀ g : L ≃ₐ[F] L, map g.toRingHom H = H := fun g ↦ by
    apply mul_left_cancel₀ hG0
    calc
      map (algebraMap F L) G * map g.toRingHom H =
          map g.toRingHom (map (algebraMap F L) P) := by
        rw [hH, map_mul, map_base_fixed]
      _ = map (algebraMap F L) G * H := (map_base_fixed P g).trans hH
  obtain ⟨H₀, hH₀⟩ := exists_map_eq_of_fixed H hHfixed
  refine ⟨G, H₀, ?_, ?_, hGc⟩
  · apply map_injective (algebraMap F L) (algebraMap F L).injective
    rw [map_mul, hH₀]
    exact hH
  · exact fun h ↦ hG0 (by rw [h, map_zero])

end Galois

section Reduction

variable {k R F σ Γ : Type*} [CommRing k] [CommRing R] [IsDomain R]
  [IsDiscreteValuationRing R] [Field F] [Algebra R F] [IsFractionRing R F]

/-- A character factor over the fraction field of a DVR specializes to a nonzero
character factor of the nonzero reduction. We retain both nonzero factors, so the
normalizing scalar cannot silently kill the selected factor. -/
theorem exists_character_factor_of_reduction (base : k →+* R)
    (a : Γ → σ → MvPolynomial σ k) (χ : Γ → k)
    (P : MvPolynomial σ R) (hP : map (IsLocalRing.residue R) P ≠ 0)
    (G H : MvPolynomial σ F) (h : map (algebraMap R F) P = G * H)
    (hG : HasPolynomialCharacter ((algebraMap R F).comp base) a χ G) :
    ∃ G₀ H₀ : MvPolynomial σ (IsLocalRing.ResidueField R),
      map (IsLocalRing.residue R) P = G₀ * H₀ ∧ G₀ ≠ 0 ∧ H₀ ≠ 0 ∧
      HasPolynomialCharacter ((IsLocalRing.residue R).comp base) a χ G₀ := by
  obtain ⟨G', H', c, _, hc, _, hfactor, hG', hH'⟩ :=
    exists_integral_factorization P hP G H h
  have hchar := hG.of_map_eq_smul (algebraMap R F)
    (IsFractionRing.injective R F) c hc
  refine ⟨map (IsLocalRing.residue R) G', map (IsLocalRing.residue R) H',
    ?_, hG', hH', hchar.map (IsLocalRing.residue R)⟩
  rw [hfactor, map_mul]

end Reduction

section Specialization

variable {k K F σ τ Γ : Type*} [CommRing k] [Field K] [CharZero K]
  [Field F] [Algebra (MvPolynomial τ K) F] [IsFractionRing (MvPolynomial τ K) F]

private theorem exists_clear_denominators {A E : Type*} [CommRing A] [IsDomain A]
    [Field E] [Algebra A E] [IsFractionRing A E] (G : MvPolynomial σ E) :
    ∃ (d : A) (G' : MvPolynomial σ A), d ≠ 0 ∧
      map (algebraMap A E) G' = C (algebraMap A E d) * G := by
  classical
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors A) G.support G.coeff
  have hint : ∀ i, ∃ c : A, algebraMap A E c = algebraMap A E d * G.coeff i := by
    intro i
    by_cases hi : i ∈ G.support
    · obtain ⟨c, hc⟩ := hd i hi
      exact ⟨c, by simpa only [Algebra.smul_def] using hc⟩
    · exact ⟨0, by simp [notMem_support_iff.mp hi]⟩
  have hrange : C (algebraMap A E d) * G ∈ Set.range (map (algebraMap A E)) := by
    refine mem_range_map_iff_coeffs_subset.mpr fun c hc ↦ ?_
    obtain ⟨i, _, rfl⟩ := mem_coeffs_iff.mp hc
    rw [coeff_C_mul]
    exact Set.mem_range.mpr (hint i)
  obtain ⟨G', hG'⟩ := hrange
  exact ⟨d, G', nonZeroDivisors.ne_zero d.property, hG'⟩

/-- A factorization of a constant polynomial over `K(Z)` specializes to `K`, retaining
its character. We choose a positive integer point avoiding both denominators and one
nonzero coefficient of each factor; no rational-function evaluation map at poles is used. -/
theorem exists_character_factor_of_fraction_mvPolynomial (base : k →+* K)
    (a : Γ → σ → MvPolynomial σ k) (χ : Γ → k)
    (P : MvPolynomial σ K) (hP : P ≠ 0) (G H : MvPolynomial σ F)
    (h : map ((algebraMap (MvPolynomial τ K) F).comp C) P = G * H)
    (hG : HasPolynomialCharacter
      ((algebraMap (MvPolynomial τ K) F).comp (C.comp base)) a χ G) :
    ∃ G₀ H₀ : MvPolynomial σ K, P = G₀ * H₀ ∧ G₀ ≠ 0 ∧ H₀ ≠ 0 ∧
      HasPolynomialCharacter base a χ G₀ := by
  classical
  let A := MvPolynomial τ K
  let f : A →+* F := algebraMap A F
  obtain ⟨d, G', hd, hG'⟩ := exists_clear_denominators (A := A) G
  obtain ⟨e, H', he, hH'⟩ := exists_clear_denominators (A := A) H
  change map f G' = C (f d) * G at hG'
  change map f H' = C (f e) * H at hH'
  change map (f.comp (C : K →+* A)) P = G * H at h
  have hf : Function.Injective f := IsFractionRing.injective A F
  have hprod0 : G * H ≠ 0 := by
    rw [← h]
    intro hz
    apply hP
    apply map_injective (f.comp (C : K →+* A)) (hf.comp (C_injective τ K))
    exact hz.trans (map_zero _).symm
  have hG'0 : G' ≠ 0 := by
    intro hz
    have hz' : C (f d) * G = 0 := by simpa only [hz, map_zero] using hG'.symm
    exact mul_ne_zero (C_ne_zero.mpr ((map_ne_zero_iff f hf).mpr hd))
      (left_ne_zero_of_mul hprod0) hz'
  have hH'0 : H' ≠ 0 := by
    intro hz
    have hz' : C (f e) * H = 0 := by simpa only [hz, map_zero] using hH'.symm
    exact mul_ne_zero (C_ne_zero.mpr ((map_ne_zero_iff f hf).mpr he))
      (right_ne_zero_of_mul hprod0) hz'
  have hfactor : C (d * e) * map (C : K →+* A) P = G' * H' := by
    apply map_injective f hf
    simp only [map_mul, map_C, map_map, hG', hH', h]
    ring
  have hchar : HasPolynomialCharacter ((C : K →+* A).comp base) a χ G' := by
    apply HasPolynomialCharacter.of_map f hf
    rw [hG']
    exact hG.C_mul _
  obtain ⟨i, hi⟩ := exists_coeff_ne_zero hG'0
  obtain ⟨j, hj⟩ := exists_coeff_ne_zero hH'0
  have havoid : d * e * G'.coeff i * H'.coeff j ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hd he) hi) hj
  obtain ⟨w, _, hw⟩ := exists_eval_natCast_ne_zero havoid
  let v : A →+* K := eval (fun t ↦ (w t : K))
  have hv : v d * v e * v (G'.coeff i) * v (H'.coeff j) ≠ 0 := by
    simpa only [map_mul] using hw
  have hde : v (d * e) ≠ 0 := by
    rw [map_mul]
    exact left_ne_zero_of_mul (left_ne_zero_of_mul hv)
  have hGi : v (G'.coeff i) ≠ 0 := by grind
  have hHj : v (H'.coeff j) ≠ 0 := by grind
  have hGv : map v G' ≠ 0 := fun hz ↦
    hGi (by simpa [coeff_map] using congrArg (·.coeff i) hz)
  have hHv : map v H' ≠ 0 := fun hz ↦
    hHj (by simpa [coeff_map] using congrArg (·.coeff j) hz)
  have hvC : v.comp (C : K →+* A) = RingHom.id K := by
    ext c
    exact eval_C c
  have hspec : C (v (d * e)) * P = map v G' * map v H' := by
    have hs := congrArg (map v) hfactor
    simpa only [map_mul, map_C, map_map, hvC, map_id] using hs
  refine ⟨C (v (d * e))⁻¹ * map v G', map v H', ?_, ?_, hHv, ?_⟩
  · rw [mul_assoc, ← hspec, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hde, C_1, one_mul]
  · exact mul_ne_zero (C_ne_zero.mpr (inv_ne_zero hde)) hGv
  · have hc := (hchar.map v).C_mul (v (d * e))⁻¹
    simpa only [← RingHom.comp_assoc, hvC, RingHom.id_comp] using hc

end Specialization

end MvPolynomial

namespace Polynomial

variable {F ι : Type*} [Field F]

/-- A simple root of a product lies on exactly one factor label. The individual line
restrictions need not be irreducible, and global squarefreeness is unnecessary here. -/
theorem existsUnique_eval_eq_zero_of_simple_root_prod (s : Finset ι)
    (q : ι → Polynomial F) (u : F)
    (h0 : (∏ i ∈ s, q i).eval u = 0)
    (h1 : (∏ i ∈ s, q i).derivative.eval u ≠ 0) :
    ∃! i, i ∈ s ∧ (q i).eval u = 0 := by
  classical
  rw [eval_prod, Finset.prod_eq_zero_iff] at h0
  obtain ⟨i, hi, hi0⟩ := h0
  refine ⟨i, ⟨hi, hi0⟩, ?_⟩
  rintro j ⟨hj, hj0⟩
  by_contra hji
  apply h1
  rw [derivative_prod_finset, eval_finsetSum]
  refine Finset.sum_eq_zero fun t ht ↦ ?_
  rw [eval_mul, eval_prod]
  suffices (∏ b ∈ s.erase t, (q b).eval u) = 0 by rw [this, zero_mul]
  by_cases hti : t = i
  · subst t
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hji, hj⟩) hj0
  · exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hti, hi⟩) hi0

end Polynomial

namespace MvPolynomial

section Relation

variable {k F L σ Γ ι κ : Type*} [CommRing k] [Field F] [Field L]
  [Algebra F L] [IsGalois F L] [Fintype ι] [Fintype κ]
  [MulAction (L ≃ₐ[F] L) ι] [MulAction (L ≃ₐ[F] L) κ]

/-- The factor-character argument after transport to a common Galois field. A rational
simple root of the product of target line restrictions fixes one target label. Its
neighbors are invariant, so their product descends to a divisor of character `χ ^ l`.
The group actions here act on actual geometric factor labels; they are not extra
assumptions of the companion's conclusion, and must be obtained by base change there. -/
theorem exists_character_factor_of_simple_root_relation (base : k →+* F)
    (a : Γ → σ → MvPolynomial σ k) (χ : Γ → k)
    (P : MvPolynomial σ F) (p : ι → MvPolynomial σ L) (q : κ → Polynomial L)
    (hp0 : ∀ i, p i ≠ 0)
    (hpsep : ∀ i j, Associated (p i) (p j) → i = j)
    (hpmap : ∀ (g : L ≃ₐ[F] L) i, Associated (map g.toRingHom (p i)) (p (g • i)))
    (hqmap : ∀ (g : L ≃ₐ[F] L) j,
      Associated ((q j).map g.toRingHom) (q (g • j)))
    (hpP : (∏ i, p i) ∣ map (algebraMap F L) P)
    (hpchar : ∀ i, HasPolynomialCharacter ((algebraMap F L).comp base) a χ (p i))
    (R : ι → κ → Prop) [DecidableRel R]
    (hR : ∀ (g : L ≃ₐ[F] L) i j, R (g • i) (g • j) ↔ R i j)
    (l : ℕ) (hcard : ∀ j, (Finset.univ.filter (fun i ↦ R i j)).card = l)
    (u : F) (h0 : (∏ j, q j).eval (algebraMap F L u) = 0)
    (h1 : (∏ j, q j).derivative.eval (algebraMap F L u) ≠ 0) :
    ∃ G H : MvPolynomial σ F, P = G * H ∧ G ≠ 0 ∧
      HasPolynomialCharacter base a (fun g ↦ χ g ^ l) G := by
  classical
  obtain ⟨j, ⟨_, hj0⟩, hjunique⟩ :=
    Polynomial.existsUnique_eval_eq_zero_of_simple_root_prod Finset.univ q _ h0 h1
  have hjfixed (g : L ≃ₐ[F] L) : g • j = j := by
    apply hjunique
    refine ⟨Finset.mem_univ _, ?_⟩
    apply Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero (hqmap g j).dvd
    simpa [hj0] using Polynomial.eval_map_apply (f := g.toRingHom) (p := q j)
      (algebraMap F L u)
  let S := Finset.univ.filter (fun i ↦ R i j)
  let T := S.image p
  have hpinj : Function.Injective p := fun i j hij ↦ hpsep i j (hij ▸ Associated.refl _)
  have hTcard : T.card = l := by
    rw [Finset.card_image_of_injective S hpinj]
    exact hcard j
  have hT0 : ∀ r ∈ T, r ≠ 0 := by
    simp [T, hp0]
  have hTsep : ∀ r ∈ T, ∀ s ∈ T, Associated r s → r = s := by
    intro r hr s hs hrs
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hs
    exact congrArg p (hpsep i j hrs)
  have hTinv : ∀ (g : L ≃ₐ[F] L), ∀ r ∈ T,
      ∃ s ∈ T, Associated (map g.toRingHom r) s := by
    intro g r hr
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hr
    refine ⟨p (g • i), Finset.mem_image.mpr ⟨g • i, ?_, rfl⟩, hpmap g i⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [← hjfixed g]
    exact (hR g i j).mpr (Finset.mem_filter.mp hi).2
  have hTdiv : (∏ r ∈ T, r) ∣ map (algebraMap F L) P := by
    have hprod : (∏ r ∈ T, r) = ∏ i ∈ S, p i :=
      Finset.prod_image (fun _ _ _ _ hij ↦ hpinj hij)
    rw [hprod]
    exact (Finset.prod_dvd_prod_of_subset S Finset.univ p (Finset.subset_univ S)).trans hpP
  have hTchar : ∀ r ∈ T,
      HasPolynomialCharacter ((algebraMap F L).comp base) a χ r := by
    simp [T, hpchar]
  simpa only [hTcard] using
    exists_character_factor_of_invariant base a χ P T hT0 hTsep hTinv hTdiv hTchar

end Relation

section Deformation

variable {K H τ : Type*} [Field K] [Field H]
  [Algebra (MvPolynomial τ K) H] [IsFractionRing (MvPolynomial τ K) H]

/-- The generic affine deformation `Wᵢ ↦ W₀ᵢ + z Zᵢ`, before passing to power series.
The outer polynomial variable is `z` and the coefficient variables are the independent `Zᵢ`. -/
noncomputable def polynomialDeformation (W₀ : τ → K) :
    MvPolynomial τ K →+* Polynomial (MvPolynomial τ K) :=
  eval₂Hom (Polynomial.C.comp C) (fun i ↦
    Polynomial.C (C (W₀ i)) + Polynomial.X * Polynomial.C (X i))

omit [Field H] [Algebra (MvPolynomial τ K) H] [IsFractionRing (MvPolynomial τ K) H] in
/-- Recovering at `z = 1` and translating `Zᵢ ↦ Zᵢ - W₀ᵢ` proves injectivity.
This avoids any finiteness assumption on the parameter index type. -/
theorem polynomialDeformation_injective (W₀ : τ → K) :
    Function.Injective (polynomialDeformation W₀) := by
  let recover : Polynomial (MvPolynomial τ K) →+* MvPolynomial τ K :=
    (eval₂Hom C (fun i ↦ X i - C (W₀ i))).comp (Polynomial.evalRingHom 1)
  have he : recover.comp (polynomialDeformation W₀) = RingHom.id _ := by
    apply ringHom_ext <;> simp [recover, polynomialDeformation]
  exact (Function.LeftInverse.injective (g := recover) fun p ↦ DFunLike.congr_fun he p)

/-- The same deformation with values in `H[[z]]`, for `H = K(Z)`. -/
noncomputable def genericDeformation (W₀ : τ → K) : MvPolynomial τ K →+* PowerSeries H :=
  Polynomial.coeToPowerSeries.ringHom.comp
    ((Polynomial.mapRingHom (algebraMap (MvPolynomial τ K) H)).comp
      (polynomialDeformation W₀))

/-- Generic affine deformation embeds the parameter polynomial ring into the power
series ring. Composing with an injective base-field map and taking fraction fields
provides the companion's generic parameter embedding. -/
theorem genericDeformation_injective (W₀ : τ → K) :
    Function.Injective (genericDeformation (H := H) W₀) :=
  (Polynomial.coe_injective H).comp
    ((Polynomial.map_injective (algebraMap (MvPolynomial τ K) H)
      (IsFractionRing.injective (MvPolynomial τ K) H)).comp
      (polynomialDeformation_injective W₀))

omit [IsFractionRing (MvPolynomial τ K) H] in
/-- Each deformed coordinate has its prescribed value modulo `z`. -/
theorem constantCoeff_genericDeformation_X (W₀ : τ → K) (i : τ) :
    PowerSeries.constantCoeff (genericDeformation (H := H) W₀ (X i)) =
      algebraMap (MvPolynomial τ K) H (C (W₀ i)) := by
  simp [genericDeformation, polynomialDeformation]

end Deformation

section PowerSeriesReduction

variable {k H F σ Γ : Type*} [CommRing k] [Field H] [Field F]
  [Algebra (PowerSeries H) F] [IsFractionRing (PowerSeries H) F]

/-- The DVR reduction step expressed using actual power-series constant coefficients. -/
theorem exists_character_factor_of_powerSeries (base : k →+* H)
    (a : Γ → σ → MvPolynomial σ k) (χ : Γ → k)
    (P : MvPolynomial σ (PowerSeries H))
    (hP : map PowerSeries.constantCoeff P ≠ 0)
    (G J : MvPolynomial σ F) (h : map (algebraMap (PowerSeries H) F) P = G * J)
    (hG : HasPolynomialCharacter
      ((algebraMap (PowerSeries H) F).comp (PowerSeries.C.comp base)) a χ G) :
    ∃ G₀ J₀ : MvPolynomial σ H,
      map PowerSeries.constantCoeff P = G₀ * J₀ ∧ G₀ ≠ 0 ∧ J₀ ≠ 0 ∧
      HasPolynomialCharacter base a χ G₀ := by
  let e := (PowerSeries.residueFieldOfPowerSeries (k := H)).toRingHom
  have he : e.comp (IsLocalRing.residue (PowerSeries H)) = PowerSeries.constantCoeff :=
    rfl
  have hres : map (IsLocalRing.residue (PowerSeries H)) P ≠ 0 := by
    intro hz
    apply hP
    have hs := congrArg (map e) hz
    simpa only [map_map, he, map_zero] using hs
  obtain ⟨G₀, J₀, hfactor, hG₀, hJ₀, hchar⟩ :=
    exists_character_factor_of_reduction (PowerSeries.C.comp base) a χ P hres G J h hG
  have hinj := (PowerSeries.residueFieldOfPowerSeries (k := H)).injective
  refine ⟨map e G₀, map e J₀, ?_, ?_, ?_, ?_⟩
  · have hs := congrArg (map e) hfactor
    simpa only [map_map, he, map_mul] using hs
  · exact (map_ne_zero_iff (map e) (map_injective e hinj)).mpr hG₀
  · exact (map_ne_zero_iff (map e) (map_injective e hinj)).mpr hJ₀
  · have hc := hchar.map e
    have hbase : e.comp ((IsLocalRing.residue (PowerSeries H)).comp
        (PowerSeries.C.comp base)) = base := by
      rw [← RingHom.comp_assoc, he]
      ext c
      exact PowerSeries.constantCoeff_C _
    simpa only [hbase] using hc

end PowerSeriesReduction

section AssociateReflection

variable {F L σ : Type*} [Field F] [Field L]

/-- An injective field map does not identify distinct polynomial associate classes.
This does not require irreducibility to be preserved after extending the field. -/
theorem associated_of_map_associated (f : F →+* L) {p q : MvPolynomial σ F}
    (hp : p ≠ 0) (h : Associated (map f p) (map f q)) : Associated p q := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨c, hc, hcu⟩ := isUnit_iff_eq_C_of_isReduced.mp u.isUnit
  have hq : map f q = C c * map f p := by
    rw [← hu, hcu, mul_comm]
  obtain ⟨d, hd⟩ := exists_coeff_ne_zero hp
  have hcoeff : f (q.coeff d) = c * f (p.coeff d) := by
    simpa [coeff_map, coeff_C_mul] using congrArg (fun r ↦ r.coeff d) hq
  have hqd : q.coeff d ≠ 0 := by
    intro hz
    rw [hz, map_zero] at hcoeff
    exact mul_ne_zero hc.ne_zero ((map_ne_zero f).mpr hd) hcoeff.symm
  have hc' : f (q.coeff d / p.coeff d) = c := by
    rw [map_div₀, hcoeff]
    exact mul_div_cancel_right₀ c ((map_ne_zero f).mpr hd)
  have heq : q = C (q.coeff d / p.coeff d) * p := by
    apply map_injective f f.injective
    rw [map_mul, map_C, hc']
    exact hq
  rw [heq]
  exact (associated_unit_mul_left _ _
    ((isUnit_iff_ne_zero.mpr (div_ne_zero hqd hd)).map C)).symm

end AssociateReflection

section NormalTransport

variable {E M F L σ : Type*} [Field E] [Field M] [Field F] [Field L]
  [Algebra E M] [Normal E M] [Algebra E F] [Algebra F L] [Algebra E L]
  [IsScalarTower E F L] [Algebra M L] [IsScalarTower E M L]

/-- Automorphisms over the deformed base restrict to the original normal coefficient
field. Surjectivity is unnecessary for transporting an invariant relation. -/
noncomputable def factorLabelRestriction : (L ≃ₐ[F] L) →* (M ≃ₐ[E] M) :=
  (AlgEquiv.restrictNormalHom M).comp (AlgEquiv.restrictScalarsHom E)

/-- Mapping factor equations commutes with the restricted Galois action. Thus factor
labels and their invariant relation can be transported without proving a separate
absolute-irreducibility theorem. -/
theorem map_factorLabelRestriction (g : L ≃ₐ[F] L) (p : MvPolynomial σ M) :
    map g.toRingHom (map (algebraMap M L) p) =
      map (algebraMap M L) (map (factorLabelRestriction (E := E) (M := M) g).toRingHom p) := by
  ext d
  simp only [coeff_map]
  exact (AlgEquiv.restrictNormal_commutes (g.restrictScalars E) M (p.coeff d)).symm

end NormalTransport

end MvPolynomial

namespace PowerSeries

/-- The simple-root lift stays simple: its derivative has the prescribed nonzero
constant coefficient. This supplies the uniqueness used to select a target label. -/
theorem exists_simple_root_of_simple_root_reduction {H : Type*} [Field H]
    (q : Polynomial (PowerSeries H)) (u₀ : H)
    (h0 : (q.map constantCoeff).eval u₀ = 0)
    (h1 : (q.map constantCoeff).derivative.eval u₀ ≠ 0) :
    ∃ u : PowerSeries H, q.eval u = 0 ∧ constantCoeff u = u₀ ∧
      q.derivative.eval u ≠ 0 := by
  obtain ⟨u, hu, hu₀⟩ := exists_eval_eq_zero_of_simple_root q u₀ h0 h1
  refine ⟨u, hu, hu₀, fun hz ↦ ?_⟩
  have hc : constantCoeff (q.derivative.eval u) =
      (q.map constantCoeff).derivative.eval u₀ := by
    rw [← Polynomial.eval_map_apply, hu₀, ← Polynomial.derivative_map]
  apply h1
  rw [← hc, hz, map_zero]

end PowerSeries

namespace MvPolynomial

section Assembly

variable {k K H F L σ τ Γ ι κ : Type*} [CommRing k] [Field K] [CharZero K]
  [Field H] [Algebra (MvPolynomial τ K) H] [IsFractionRing (MvPolynomial τ K) H]
  [Field F] [Algebra (PowerSeries H) F] [IsFractionRing (PowerSeries H) F]
  [Field L] [Algebra F L] [IsGalois F L] [Fintype ι] [Fintype κ]
  [MulAction (L ≃ₐ[F] L) ι] [MulAction (L ≃ₐ[F] L) κ]

/-- The local factor-character wrapper: after geometric labels have been transported
through the generic parameter embedding, the rational simple root selects neighbors,
Galois descent gives the character factor, and DVR reduction followed by finite
specialization produces a factor over `K`. The compatibility equation identifies the
constant-coefficient reduction with the original specialized polynomial.

This theorem does not construct the transported label data from a factorization over
an algebraic closure of the original parameter field. -/
theorem exists_character_factor_of_deformed_relation (base : k →+* K)
    (a : Γ → σ → MvPolynomial σ k) (χ : Γ → k)
    (P₀ : MvPolynomial σ K) (hP₀ : P₀ ≠ 0)
    (P : MvPolynomial σ (PowerSeries H))
    (hred : map PowerSeries.constantCoeff P =
      map ((algebraMap (MvPolynomial τ K) H).comp C) P₀)
    (p : ι → MvPolynomial σ L) (q : κ → Polynomial L)
    (hp0 : ∀ i, p i ≠ 0)
    (hpsep : ∀ i j, Associated (p i) (p j) → i = j)
    (hpmap : ∀ (g : L ≃ₐ[F] L) i, Associated (map g.toRingHom (p i)) (p (g • i)))
    (hqmap : ∀ (g : L ≃ₐ[F] L) j,
      Associated ((q j).map g.toRingHom) (q (g • j)))
    (hpP : (∏ i, p i) ∣ map (algebraMap F L)
      (map (algebraMap (PowerSeries H) F) P))
    (hpchar : ∀ i, HasPolynomialCharacter
      ((algebraMap F L).comp ((algebraMap (PowerSeries H) F).comp
        (PowerSeries.C.comp ((algebraMap (MvPolynomial τ K) H).comp (C.comp base)))))
      a χ (p i))
    (R : ι → κ → Prop) [DecidableRel R]
    (hR : ∀ (g : L ≃ₐ[F] L) i j, R (g • i) (g • j) ↔ R i j)
    (l : ℕ) (hcard : ∀ j, (Finset.univ.filter (fun i ↦ R i j)).card = l)
    (u : F) (h0 : (∏ j, q j).eval (algebraMap F L u) = 0)
    (h1 : (∏ j, q j).derivative.eval (algebraMap F L u) ≠ 0) :
    ∃ G J : MvPolynomial σ K, P₀ = G * J ∧ G ≠ 0 ∧ J ≠ 0 ∧
      HasPolynomialCharacter base a (fun g ↦ χ g ^ l) G := by
  let baseH : k →+* H := (algebraMap (MvPolynomial τ K) H).comp (C.comp base)
  let baseF : k →+* F := (algebraMap (PowerSeries H) F).comp (PowerSeries.C.comp baseH)
  obtain ⟨G, J, hfactor, _, hchar⟩ :=
    exists_character_factor_of_simple_root_relation baseF a χ
      (map (algebraMap (PowerSeries H) F) P) p q hp0 hpsep hpmap hqmap hpP hpchar
      R hR l hcard u h0 h1
  have hP : map PowerSeries.constantCoeff P ≠ 0 := by
    rw [hred]
    exact (map_ne_zero_iff _ (map_injective ((algebraMap (MvPolynomial τ K) H).comp
      (C : K →+* MvPolynomial τ K))
      ((IsFractionRing.injective (MvPolynomial τ K) H).comp (C_injective τ K)))).mpr hP₀
  obtain ⟨G₀, J₀, hfactor₀, _, _, hchar₀⟩ :=
    exists_character_factor_of_powerSeries baseH a (fun g ↦ χ g ^ l) P hP G J hfactor hchar
  rw [hred] at hfactor₀
  exact exists_character_factor_of_fraction_mvPolynomial base a (fun g ↦ χ g ^ l)
    P₀ hP₀ G₀ J₀ hfactor₀ hchar₀

end Assembly

end MvPolynomial
