/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.ExceptionalTransport
import Mathlib.Tactic
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.ExceptionalStability
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.ExceptionalExtension
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.EulerBookkeeping
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# One exceptional reduction step

## Main declarations

* `StableNegativePair`: the Shared version of reciprocal stable negativity.
* `ProjectedSourceControl`: generic semistability and the finite-length factor condition.
* `exceptionalReductionStep`: the conditional coefficient, degree, stability, primitive-target,
  vertex-decrease, quotient-on-points and LR conclusions.

Source: companion `models-proposition-1` and the P4 reduced-pair construction;
round-12 blueprint §6. The theorem does not assert existence of its projection data.
Its two additional transport premises are visible: generic source factor control and
transport of the presenting open. They cannot be deduced from numerical DW data alone.
Neither the divisor input nor the coefficient input is declared as an assumption.
-/

@[expose] public section

noncomputable section

namespace Quiver.RepSpace.Reduction

variable {k : Type*} [Field k]
variable {Q : Type} [Fintype Q] [Quiver Q] [∀ i j : Q, Fintype (i ⟶ j)]

/-- The nonzero stable, negative, positive-pair conditions used at an intermediate step.
Degrees are integral; the final theorem also provides their natural truncations. -/
def StableNegativePair (k : Type*) [Field k] (a b : Q → ℕ) : Prop :=
  eulerForm Q (fun v ↦ (a v : ℤ)) (fun v ↦ (b v : ℤ)) = 0 ∧
  genericHom a b k = 0 ∧
  (MvPolynomial.Generically k fun x : RepVar a → k ↦
    IsDimensionStable (eulerWeightRight b) ((arrowCoords a a k).symm x)) ∧
  (MvPolynomial.Generically k fun x : RepVar b → k ↦
    IsDimensionStable (coordLeftEulerWeight a) ((arrowCoords b b k).symm x)) ∧
  1 < eulerDegree a ∧ 1 < eulerDegree b

/-- The exact generic finite-length obligation left after constructing the universal
extension and transporting its subobjects. It does not assert generic stability itself. -/
def ProjectedSourceControl {e : Q → ℕ} (L : PerpendicularLatticeData k e)
    (a' b' : L.reduced.Vertex → ℕ) : Prop :=
  MvPolynomial.Generically k fun x : RepVar a' → k ↦
    (∀ d, HasSubrepOfDim ((arrowCoords a' a' k).symm x) d →
      weight (eulerWeightRight b') d ≤ 0) ∧
    UniversalExtensionFactorControl L ((arrowCoords a' a' k).symm x) (eulerWeightRight b')

/-- A stable representation automatically supplies the semistability and factor-control
certificate: its only zero-weight subdimensions are zero and the whole dimension. -/
theorem projectedSourceControl_of_generically_stable {e : Q → ℕ}
    (L : PerpendicularLatticeData k e) (a' b' : L.reduced.Vertex → ℕ)
    (h : MvPolynomial.Generically k fun x : RepVar a' → k ↦
      IsDimensionStable (eulerWeightRight b') ((arrowCoords a' a' k).symm x)) :
    ProjectedSourceControl L a' b' := by
  refine MvPolynomial.Generically.mono h fun x hx ↦ ⟨fun d hd ↦ ?_, fun d hd hw ↦ ?_⟩
  · by_cases hd0 : d = 0
    · simp [hd0, weight]
    by_cases hda : d = a'
    · rw [hda, hx.2.1]
    exact (hx.2.2 d hd0 hda hd).le
  · by_cases hd0 : d = 0
    · exact Or.inl ⟨0, by simp [hd0]⟩
    have hda : d = a' := by
      by_contra hn
      have := hx.2.2 d hd0 hn hd
      lia
    exact Or.inr ⟨0, by simp [hda]⟩

/-- A single transported universal extension with the finite-length certificate suffices.
Openness proves generic stability, so no dominant family of universal extensions is assumed. -/
theorem projectedSourceControl_of_exists [IsAlgClosed k] {e : Q → ℕ}
    (L : PerpendicularLatticeData k e) (a' b' : L.reduced.Vertex → ℕ)
    (ha' : a' ≠ 0) (hw : weight (eulerWeightRight b') a' = 0)
    (hee : eulerForm Q (fun v ↦ (e v : ℤ)) (fun v ↦ (e v : ℤ)) = 1)
    (h : ∃ A' : CoordRep k L.reduced.Vertex a',
      (∀ d, HasSubrepOfDim A' d → weight (eulerWeightRight b') d ≤ 0) ∧
      UniversalExtensionFactorControl L A' (eulerWeightRight b')) :
    ProjectedSourceControl L a' b' := by
  apply projectedSourceControl_of_generically_stable L a' b'
  apply generically_isDimensionStable_of_exists
  obtain ⟨A', hsemi, hfactors⟩ := h
  exact ⟨A', universalExtension_stable_in_perp L A' _ ha' hw hsemi hee hfactors⟩

/-- The old balanced pair remains balanced when the source is extended by the root. -/
theorem projected_pair_euler_zero {e a b : Q → ℕ} (L : PerpendicularLatticeData k e)
    (a' b' : L.reduced.Vertex → ℕ) (m : ℕ)
    (ha' : L.dimMap a' = a + m • e) (hb' : L.dimMap b' = b)
    (horth : eulerForm Q (fun v ↦ (a v : ℤ)) (fun v ↦ (b v : ℤ)) = 0) :
    eulerForm L.reduced.Vertex (fun v ↦ (a' v : ℤ)) (fun v ↦ (b' v : ℤ)) = 0 := by
  have he := L.euler_exceptional_map b'
  rw [hb'] at he
  rw [L.euler_map, ha', hb']
  have hcast : (fun v ↦ ((a + m • e) v : ℤ)) =
      (fun v ↦ (a v : ℤ)) + (fun v ↦ (m : ℤ) * (e v : ℤ)) := by
    ext v
    simp
  rw [hcast, eulerForm_add_left, eulerForm_mul_left, he, horth, mul_zero, add_zero]

/-- One step, with every non-numerical premise visible. `U` is the chosen old source;
its universal extension has the dimension prescribed by `ha'`. The Hom vanishings give
the Euler inequality. Source factor control supplies stability, while open transport
supplies the target stability and the unchanged closed-point orbit quotient.
The coefficient comparison and the arbitrary-pair LR bridge are independent inputs. -/
theorem exceptionalReductionStep [Infinite k] {a b : Q → ℕ}
    {f : MvPolynomial (RepVar b) k}
    (O : StablePresentingOpen (k := k) b (coordLeftEulerWeight a))
    {S : Type*} (presentation : OrbitPresentation O.points S)
    (W : ExceptionalDivisorWitness b O.points f)
    (L : PerpendicularLatticeData k W.e)
    (U : CoordRep k Q a)
    [Subsingleton (homSpace W.E U)] [Subsingleton (homSpace U W.E)]
    (a' b' : L.reduced.Vertex → ℕ)
    (ha' : L.dimMap a' = a + Module.finrank k (extSpace W.E U) • W.e)
    (hb' : L.dimMap b' = b)
    (hOld : StableNegativePair k a b) (hcoeff : 0 < circ k a b)
    (hprim : IsPrimitiveDimension b)
    (hDS : DeterminantalSpanning k a')
    (hsource : ProjectedSourceControl L a' b')
    (hopen : PerpendicularProjectionOpen L O presentation b' (coordLeftEulerWeight a'))
    (hcirc : PerpendicularProjectionCirc L a b a' b')
    (hLR : AllPositivePairsHaveLRRealizations k Q) :
    ∃ O' : StablePresentingOpen (k := k) b' (coordLeftEulerWeight a'),
      Nonempty (OrbitPresentation O'.points S) ∧
      circ k a' b' = circ k a b ∧ StableNegativePair k a' b' ∧
      eulerDegree a ≤ eulerDegree a' ∧ eulerDegree b' = eulerDegree b ∧
      (eulerDegree a).toNat ≤ (eulerDegree a').toNat ∧
      (eulerDegree b').toNat = (eulerDegree b).toNat ∧
      IsPrimitiveDimension b' ∧
      Fintype.card L.reduced.Vertex < Fintype.card Q ∧
      AllPositivePairsHaveLRRealizations k L.reduced.Vertex := by
  classical
  let _ := W.ext_self
  have hsourceDeg : eulerDegree a ≤ eulerDegree a' := by
    rw [L.degree_map, ha']
    exact sourceDegree_le_universalExtension_of_hom U W.E W.hom_self
  have htargetDeg : eulerDegree b' = eulerDegree b := by
    rw [L.degree_map, hb']
  have hsourceNeg : 1 < eulerDegree a' := lt_of_lt_of_le hOld.2.2.2.2.1 hsourceDeg
  have htargetNeg : 1 < eulerDegree b' := by rw [htargetDeg]; exact hOld.2.2.2.2.2
  have ha0 : a' ≠ 0 := by
    intro h
    have hz : eulerDegree a' = 1 := by simp [h, eulerDegree, eulerForm]
    lia
  have hEuler := projected_pair_euler_zero L a' b' _ ha' hb' hOld.1
  have hweight : weight (eulerWeightRight b') a' = 0 := by
    rw [weight_eulerWeightRight, hEuler, neg_zero]
  have hstableSource : MvPolynomial.Generically k fun x : RepVar a' → k ↦
      IsDimensionStable (eulerWeightRight b') ((arrowCoords a' a' k).symm x) :=
    MvPolynomial.Generically.mono hsource fun _ hx ↦
      universalExtension_stable_in_perp L _ _ ha0 hweight hx.1 W.selfEuler hx.2
  obtain ⟨O', hquotient⟩ := hopen
  have hcard := card_VIdx_sub_card_AIdx a' b'
  rw [hEuler] at hcard
  let τ : AIdx a' b' ≃ VIdx a' b' := Fintype.equivOfCardEq (by lia)
  have hHom : genericHom a' b' k = 0 :=
    (circ_pos_iff hDS τ).mp ((show circ k a' b' = circ k a b from hcirc) ▸ hcoeff)
  refine ⟨O', hquotient, hcirc, ?_, hsourceDeg, htargetDeg,
    Int.toNat_le_toNat hsourceDeg, congrArg Int.toNat htargetDeg,
    ?_, L.vertex_lt, hasLRSubpairRealizations_perpendicular L hLR⟩
  · exact ⟨hEuler, hHom, hstableSource, O'.generically_stable, hsourceNeg, htargetNeg⟩
  · apply L.primitive_map
    rwa [hb']

end Quiver.RepSpace.Reduction
