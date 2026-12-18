/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.FintypeOpposite

public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.SpanningComparison
import AFPublic.Shared.RepresentationTheory.Quiver.SemiInvariant.PrimeFactor
import all AFPublic.Shared.RepresentationTheory.Quiver.Reduction.Reciprocity
import Mathlib.Tactic
import AFPublic.Shared.RepresentationTheory.Quiver.SemiInvariant.PrimeOrder
import AFPublic.Shared.RepresentationTheory.Quiver.FixedDivisor.EqualDimensional
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.CharZero.Infinite

/-!
# Effective double decompositions from squared factors

## Main declarations

* `exists_effective_double_decomposition_of_sq_dvd`: a squared nonunit divisor of a
  nonzero semi-invariant gives an effective decomposition `b = C + 2 • e`, with `e ≠ 0`.
* `ReciprocalFultonAt`: the proposition expressing the source-stretch conclusion of B7.
* `semiInvariantsOppositeEquiv`: complete weight spaces under transpose and arrow reversal.
* `reciprocalFultonAt_of_spanning_comparison`: B7 under DS and comparison on both orientations.

Source: companion `reduction-squarefreeness-of-unit-sections`; Derksen--Weyman,
arXiv:math/0608288v2, Theorem 2.3. This is the affine step B1 of the proposed blueprint.
The affine theorem uses no stability, local-quiver slice, or squarefreeness assumption.
The affine theorem does not use reciprocal Fulton. The latter is proved below under explicit
determinantal spanning and supported span comparison hypotheses on both orientations.
-/

@[expose] public section

noncomputable section

namespace Quiver.RepSpace.Reduction

variable {k : Type*} [Field k] [Infinite k] {Q : Type*} [Fintype Q] [Quiver Q]
variable [∀ i j : Q, Fintype (i ⟶ j)]

/-- The nonzero sections in an arbitrary effective weight have an effective target dimension.
Sincerity upgrades the supported weight equality supplied by determinantal spanning. -/
theorem exists_effective_dimension_of_mem {a : Q → ℕ} (hDS : DeterminantalSpanning k a)
    (ha : ∀ i, 0 < a i) {θ : Q → ℤ} {s : MvPolynomial (RepVar a) k}
    (hs : s ∈ semiInvariants k a θ) (hs0 : s ≠ 0) :
    ∃ d : Q → ℕ, θ = eulerWeightRight d ∧ 0 < circ k a d := by
  have hne : semiInvariants k a θ ≠ ⊥ := fun hz ↦
    hs0 (by simpa only [hz, Submodule.mem_bot] using hs)
  obtain ⟨d, _, hd, _, _, _⟩ := hDS.exists_data hne
  have hw : θ = eulerWeightRight d := funext fun i ↦ hd i (Nat.ne_of_gt (ha i))
  refine ⟨d, hw, (circ_pos_iff_semiInvariants_ne_bot hDS d).mpr ?_⟩
  simpa only [hw] using hne

/-- A nonzero section with a squared nonunit factor gives a nonzero doubled effective
summand and an effective complement. In fact the complement is positive even when zero. -/
theorem exists_effective_double_decomposition_of_sq_dvd {a b : Q → ℕ}
    {height : Q → ℕ} (hQ : IsAcyclicBy height)
    (hDS : DeterminantalSpanning k a) (ha : ∀ i, 0 < a i)
    {s f : MvPolynomial (RepVar a) k}
    (hs : s ∈ semiInvariants k a (eulerWeightRight b)) (hs0 : s ≠ 0)
    (hf : ¬ IsUnit f) (hdiv : f ^ 2 ∣ s) :
    ∃ e C : Q → ℕ, e ≠ 0 ∧ b = C + 2 • e ∧
      0 < circ k a e ∧ 0 < circ k a C := by
  classical
  have hf0 : f ≠ 0 := by
    intro hz
    simp only [hz, zero_pow (by decide : 2 ≠ 0), zero_dvd_iff] at hdiv
    exact hs0 hdiv
  obtain ⟨p, hp, hpf⟩ := WfDvdMonoid.exists_irreducible_factor hf hf0
  have hps : p ^ 2 ∣ s := (pow_dvd_pow_of_dvd hpf 2).trans hdiv
  obtain ⟨ε, hpε⟩ := exists_weight_of_irreducible_dvd hs hs0 hp
    ((dvd_pow_self p (by decide : 2 ≠ 0)).trans hps)
  obtain ⟨e, heε, he⟩ := exists_effective_dimension_of_mem hDS ha hpε hp.ne_zero
  have he0 : e ≠ 0 := by
    intro hz
    have hpzero : p ∈ semiInvariants k a 0 := by
      simpa only [heε, hz, eulerWeightRight_zero] using hpε
    change p ∈ (semiInvariants k a 0 : Set (MvPolynomial (RepVar a) k)) at hpzero
    rw [semiInvariants_zero_eq_range_C hQ] at hpzero
    obtain ⟨c, hc⟩ := hpzero
    have hc0 : c ≠ 0 := fun hz ↦ hp.ne_zero (by simpa [hz] using hc.symm)
    exact hp.not_isUnit (hc ▸ hc0.isUnit.map MvPolynomial.C)
  obtain ⟨q, hq⟩ := hps
  have hq0 : q ≠ 0 := fun hz ↦ hs0 (by simp [hq, hz])
  have hqmem : q ∈ semiInvariants k a (eulerWeightRight b - 2 • ε) := by
    apply semiInvariants_of_mul_mem (pow_mem_semiInvariants hpε 2)
      (pow_ne_zero 2 hp.ne_zero)
    simpa only [add_sub_cancel, ← hq] using hs
  obtain ⟨C, hCε, hC⟩ := exists_effective_dimension_of_mem hDS ha hqmem hq0
  refine ⟨e, C, he0, eulerWeightRight_injective_of_acyclic hQ ?_, he, hC⟩
  rw [eulerWeightRight_add, eulerWeightRight_nsmul, ← heε, ← hCε]
  abel

/-- The source-stretch half of DW Theorem 2.23 at a fixed pair.
The existing theorem `circ_nsmul_eq_one` proves `circ k a (N • b) = 1`, which stretches
the other argument. The theorem below discharges this proposition by transposition under
faithfully stated determinantal spanning and supported comparison hypotheses. -/
def ReciprocalFultonAt (a b : Q → ℕ) : Prop :=
  circ k a b = 1 → ∀ N : ℕ, 0 < N → circ k (N • a) b = 1

/-- Inverse transposition preserves the corresponding complete semi-invariant space. -/
theorem rename_symm_mem_semiInvariants_opposite {b : Q → ℕ} {θ : Q → ℤ}
    {p : MvPolynomial (RepVar (fun i : Qᵒᵖ ↦ b i.unop)) k}
    (hp : p ∈ semiInvariants k (fun i : Qᵒᵖ ↦ b i.unop) (fun i ↦ -θ i.unop)) :
    MvPolynomial.rename (oppositeRepVarEquiv b).symm p ∈ semiInvariants k b θ := by
  classical
  let q := MvPolynomial.rename (oppositeRepVarEquiv b).symm p
  have hq : MvPolynomial.rename (oppositeRepVarEquiv b) q = p := by
    simp [q, MvPolynomial.rename_rename]
  have heval (A : CoordRep k Q b) :
      MvPolynomial.eval (arrowCoords b b k A) q =
        MvPolynomial.eval (arrowCoords _ _ k (opCoordRep A)) p := by
    rw [← hq, eval_rename_opposite, unopCoordRep_opCoordRep]
  intro g
  refine MvPolynomial.funext fun x ↦ ?_
  let A : CoordRep k Q b := (arrowCoords b b k).symm x
  let gop : GaugeGroup k Qᵒᵖ (fun i ↦ Fin (b i.unop) → k) :=
    fun i ↦ transposeCoordEquiv ((g i.unop).symm)
  have hcomm : opCoordRep (g⁻¹ • A) = gop⁻¹ • opCoordRep A := by
    ext i j f y
    simp only [opCoordRep, gaugeSmul_apply, Pi.inv_apply, transposeCoordMap_comp]
    rfl
  have hchar : weightCharacter (fun i : Qᵒᵖ ↦ -θ i.unop) gop =
      weightCharacter θ g := by
    unfold weightCharacter
    rw [← Equiv.prod_comp (Opposite.equivToOpposite (α := Q))]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    change LinearEquiv.det (transposeCoordEquiv (g i).symm) ^ (-θ i) = _
    rw [det_transposeCoordEquiv]
    simp
  have h := congrArg (MvPolynomial.eval (arrowCoords _ _ k (opCoordRep A))) (hp gop)
  rw [eval_polynomialGaugePullback, inverseGaugeCoords_apply, MvPolynomial.smul_eval,
    hchar, ← hcomm, ← heval, ← heval] at h
  have hx : arrowCoords b b k A = x := LinearEquiv.apply_symm_apply _ x
  rw [← hx, eval_polynomialGaugePullback, inverseGaugeCoords_apply, MvPolynomial.smul_eval]
  exact h

/-- Reversal and transposition give an equivalence of complete weight spaces. -/
def semiInvariantsOppositeEquiv (b : Q → ℕ) (θ : Q → ℤ) :
    semiInvariants k b θ ≃ₗ[k]
      semiInvariants k (fun i : Qᵒᵖ ↦ b i.unop) (fun i ↦ -θ i.unop) where
  toFun p := ⟨_, rename_mem_semiInvariants_opposite p.property⟩
  invFun p := ⟨_, rename_symm_mem_semiInvariants_opposite p.property⟩
  left_inv p := Subtype.ext (by simp [MvPolynomial.rename_rename])
  right_inv p := Subtype.ext (by simp [MvPolynomial.rename_rename])
  map_add' p q := by apply Subtype.ext; simp
  map_smul' c p := by apply Subtype.ext; simp

/-- Complete reciprocity followed by transposition identifies the reversed circle pairing. -/
theorem circ_eq_circ_opposite (hR : CircleReciprocityInput k Q) (a b : Q → ℕ) :
    circ k a b = circ k (fun i : Qᵒᵖ ↦ b i.unop) (fun i ↦ a i.unop) := by
  rw [hR]
  have hw : (fun i : Qᵒᵖ ↦ -coordLeftEulerWeight a i.unop) =
      eulerWeightRight (fun i : Qᵒᵖ ↦ a i.unop) :=
    funext fun i ↦ (eulerWeightRight_op a i.unop).symm
  exact ((semiInvariantsOppositeEquiv (k := k) b (coordLeftEulerWeight a)).finrank_eq).trans
    (by rw [hw]; rfl)

/-- Reciprocal Fulton from honest determinant spanning and comparison on both orientations.
Only the target-stretch Fulton theorem on the opposite quiver is used. -/
theorem reciprocalFultonAt_of_spanning_comparison [IsAlgClosed k] [CharZero k]
    {height : Q → ℕ} (hQ : IsAcyclicBy height)
    (hD : ∀ a : Q → ℕ, DeterminantalSpanning k a)
    (hDop : ∀ b : Qᵒᵖ → ℕ, DeterminantalSpanning k b)
    (hC : SupportedDeterminantSpanComparison k Q)
    (hCop : SupportedDeterminantSpanComparison k Qᵒᵖ) (a b : Q → ℕ) :
    ReciprocalFultonAt (k := k) a b := by
  let hR := circleReciprocityInput_of_determinantalSpanning_comparison hD hDop hC hCop
  have hopp : IsAcyclicBy (fun i : Qᵒᵖ ↦ (Finset.univ.sup height) - height i.unop) := by
    intro i j hf
    obtain ⟨f⟩ := hf
    have hij := hQ j.unop i.unop ⟨f.unop⟩
    have hi : height i.unop ≤ Finset.univ.sup height :=
      Finset.le_sup (Finset.mem_univ _)
    lia
  intro h1 N hN
  rw [circ_eq_circ_opposite hR]
  have hbase : circ k (fun i : Qᵒᵖ ↦ b i.unop) (fun i ↦ a i.unop) = 1 :=
    (circ_eq_circ_opposite hR a b).symm.trans h1
  exact circ_nsmul_eq_one hopp (hDop _) hbase hN

end Quiver.RepSpace.Reduction
