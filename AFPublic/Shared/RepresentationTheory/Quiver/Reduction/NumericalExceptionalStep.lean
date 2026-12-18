/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.FintypeOpposite

public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularProfileCovers
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularSourceControl
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularSourceRealization
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.ExceptionalStability
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularAffineExistence
import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.SincereSpanningProof
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.InjectiveStabilization
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.BoundaryBasicPresentation
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.ExceptionalDivisorConstruction
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Tactic

/-! # Actual exceptional reduction from a fresh numerical open -/

public section

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

namespace Quiver.RepSpace.Reduction

attribute [local instance] Fintype.ofFinite

variable {k Q : Type} [Field k] [IsAlgClosed k] [CharZero k]
variable [Finite Q] [Quiver.{0} Q] [∀ i j : Q, Finite (i ⟶ j)]

namespace PerpendicularBasicPresentation

variable {a b : Q → ℕ}
variable (C : NumericalEulerCharacter (k := k) a b)
variable (hstable : ∃ B : CoordRep k Q b, IsDimensionStable (coordLeftEulerWeight a) B)
variable {f : MvPolynomial (RepVar b) k}
variable (W : ExceptionalDivisorWitness b (C.presentingOpen hstable).points f)
variable {T : ∀ v, UniversalProjectiveExtension W.E v}
variable (P : PerpendicularBasicPresentation W.E T)
variable (hT : ∀ v, Subsingleton (homSpace W.E (T v).total) ∧
  Subsingleton (extSpace W.E (T v).total)) {height : Q → ℕ} (hQ : IsAcyclicBy height)

/-- The source and target stability proofs use actual transported representations. Auxiliary
opens can be rebuilt afterwards; no old quotient is part of the output. -/
theorem exists_numerical_exceptional_step
    (hD : ∀ d : Q → ℕ, DeterminantalSpanning k d)
    (hDop : ∀ d : Qᵒᵖ → ℕ, DeterminantalSpanning k d)
    (hf : Irreducible f)
    (hmiss : ∀ B ∈ (C.presentingOpen hstable).points,
      MvPolynomial.eval (arrowCoords b b k B) f ≠ 0)
    (hOld : StableNegativePair k a b) (hcoeff : 0 < circ k a b)
    (hprim : IsPrimitiveDimension b) (hLR : AllPositivePairsHaveLRRealizations k Q) :
    let L := P.latticeData hT hQ W.nonzero W.hom_self W.ext_self
    ∃ a' b' : P.Vertex → ℕ,
      L.dimMap b' = b ∧ circ k a' b' = circ k a b ∧ StableNegativePair k a' b' ∧
      eulerDegree a ≤ eulerDegree a' ∧ eulerDegree b' = eulerDegree b ∧
      IsPrimitiveDimension b' ∧ Fintype.card P.Vertex < Fintype.card Q ∧
      AllPositivePairsHaveLRRealizations k P.Vertex ∧
      (∀ level, EulerLevelCover k a b level → EulerLevelCover k a' b' level) := by
  classical
  let L := P.latticeData hT hQ W.nonzero W.hom_self W.ext_self
  let O := C.presentingOpen hstable
  obtain ⟨x, hx, hxstable⟩ := (O.generic_mem.and O.generically_euler_stable).exists_point
  let B : CoordRep k Q b := (arrowCoords b b k).symm x
  have hBmem : B ∈ O.points := hx
  have hBstable : IsDimensionStable (coordLeftEulerWeight a) B := hxstable
  let BP : PerpendicularRepresentation W.E := {
    dimension := b
    representation := B
    hom_zero := (W.perp_open B hBmem).1
    ext_zero := (W.perp_open B hBmem).2 }
  let b' := P.transportDimension hT hQ BP
  have hb' : L.dimMap b' = b := P.simpleDimensionMap_transportDimension hT hQ BP
  obtain ⟨U, hU, hHom, hHom', a', ha', hsource⟩ :=
    P.exists_projectedSourceControl_of_stablePair hT hQ W.nonzero W.hom_self W.ext_self
      hOld W.stable b' hb'
  let _ := hHom
  let _ := hHom'
  let m := Module.finrank k (extSpace W.E U)
  have ha'' : L.dimMap a' = a + m • W.e := ha'
  have htstable : IsDimensionStable (coordLeftEulerWeight a')
      (P.coordinateTransport hT hQ BP) :=
    target_stable_of_subrepresentation_lift L a' b' m ha'' hb' B
      (P.coordinateTransport hT hQ BP) hBstable (P.coordinateTransport_subrep_lift hT hQ BP)
  have hc : circ k a' b' = circ k a b :=
    C.perpendicularProjection_circ hstable W hD
      (circleReciprocityInput_of_determinantalSpanning_acyclic hQ hD hDop)
      hcoeff hOld.1 hf hmiss L a' b' m ha'' hb'
  have hsdeg : eulerDegree a ≤ eulerDegree a' := by
    rw [show eulerDegree a' = eulerDegree (L.dimMap a') from L.degree_map a', ha'']
    let _ := W.ext_self
    exact sourceDegree_le_universalExtension_of_hom U W.E W.hom_self
  have htdeg : eulerDegree b' = eulerDegree b := by
    rw [show eulerDegree b' = eulerDegree (L.dimMap b') from L.degree_map b', hb']
  have hsneg : 1 < eulerDegree a' := lt_of_lt_of_le hOld.2.2.2.2.1 hsdeg
  have htneg : 1 < eulerDegree b' := by rw [htdeg]; exact hOld.2.2.2.2.2
  have ha0 : a' ≠ 0 := by
    intro hz
    have hzero : eulerDegree a' = 1 := by simp [hz, eulerDegree, eulerForm]
    lia
  have heuler : eulerForm P.Vertex (fun v ↦ (a' v : ℤ))
      (fun v ↦ (b' v : ℤ)) = 0 :=
    projected_pair_euler_zero L a' b' m ha'' hb' hOld.1
  have hweight : weight (eulerWeightRight b') a' = 0 := by
    rw [weight_eulerWeightRight, heuler, neg_zero]
  have hsgen : MvPolynomial.Generically k fun y : RepVar a' → k ↦
      IsDimensionStable (eulerWeightRight b') ((arrowCoords a' a' k).symm y) :=
    hsource.mono fun _ hy ↦
      universalExtension_stable_in_perp L _ _ ha0 hweight hy.1 W.selfEuler hy.2
  have htgen := generically_isDimensionStable_of_exists b' _ ⟨_, htstable⟩
  have hcard := card_VIdx_sub_card_AIdx a' b'
  rw [heuler] at hcard
  let tau : AIdx a' b' ≃ VIdx a' b' := Fintype.equivOfCardEq (by lia)
  have hgHom : genericHom a' b' k = 0 := by
    apply (circ_pos_iff
      (Spanning.determinantalSpanning_charZero_of_acyclic a' (P.acyclicBy hT hQ)) tau).mp
    rwa [hc]
  refine ⟨a', b', hb', hc, ⟨heuler, hgHom, hsgen, htgen, hsneg, htneg⟩,
    hsdeg, htdeg, ?_, L.vertex_lt, hasLRSubpairRealizations_perpendicular L hLR, ?_⟩
  · apply L.primitive_map
    rwa [hb']
  · intro level hcov
    apply P.affineExtFamily_levelCover hT hQ a' b' heuler
    rw [show P.simpleDimensionMap hT hQ a' = a + m • W.e from ha'',
      show P.simpleDimensionMap hT hQ b' = b from hb']
    exact C.levelCover_add_boundary hstable W hf hmiss m hcov

end PerpendicularBasicPresentation

namespace NumericalEulerCharacter

variable {a b : Q → ℕ} (C : NumericalEulerCharacter (k := k) a b)

/-- DW spanning, numerical rigidity and the actual basic presentation discharge all
representation-theoretic inputs of an omitted-boundary step. -/
theorem exists_numerical_step_with_profiles {height : Q → ℕ} (hQ : IsAcyclicBy height)
    (hb : ∀ v, 0 < b v) (hOld : StableNegativePair k a b)
    (hprim : IsPrimitiveDimension b) (hLR : AllPositivePairsHaveLRRealizations k Q)
    {f : MvPolynomial (RepVar b) k} (hf : Irreducible f)
    (hmiss : ∀ B : CoordRep k Q b, IsSemistable C.character B →
      MvPolynomial.eval (arrowCoords b b k B) f ≠ 0) :
    ∃ (e : Q → ℕ) (L : PerpendicularLatticeData k e)
      (a' b' : L.reduced.Vertex → ℕ),
      L.dimMap b' = b ∧ circ k a' b' = circ k a b ∧ StableNegativePair k a' b' ∧
      eulerDegree a ≤ eulerDegree a' ∧ eulerDegree b' = eulerDegree b ∧
      (eulerDegree a).toNat ≤ (eulerDegree a').toNat ∧
      (eulerDegree b').toNat = (eulerDegree b).toNat ∧
      IsPrimitiveDimension b' ∧ Fintype.card L.reduced.Vertex < Fintype.card Q ∧
      AllPositivePairsHaveLRRealizations k L.reduced.Vertex ∧
      (∀ level, EulerLevelCover k a b level → EulerLevelCover k a' b' level) ∧
      (∀ R m, EulerProfileCovers k Q R m → EulerProfileCovers k L.reduced.Vertex R m) := by
  classical
  have hD (d : Q → ℕ) :=
    Spanning.determinantalSpanning_charZero_of_acyclic (k := k) d hQ
  have hDop (d : Qᵒᵖ → ℕ) :=
    Spanning.determinantalSpanning_charZero_of_acyclic (k := k) d (isAcyclicBy_opposite hQ)
  obtain ⟨x, hx⟩ := hOld.2.2.2.1.exists_point
  have hstable : ∃ B : CoordRep k Q b, IsDimensionStable (coordLeftEulerWeight a) B := ⟨_, hx⟩
  let O := C.presentingOpen hstable
  obtain ⟨W⟩ := exceptionalDivisorWitness_eulerOpen hD hDop hQ O hb
    (C.presentingOpen_rigidity hQ hstable) hf hmiss
  obtain ⟨z, hz⟩ := O.generic_mem.exists_point
  obtain ⟨T, hT, ⟨P⟩⟩ := W.exists_basic_presentation hQ hb ⟨_, hz⟩
  have hcard := card_VIdx_sub_card_AIdx a b
  rw [hOld.1] at hcard
  let τ : AIdx a b ≃ VIdx a b := Fintype.equivOfCardEq (by lia)
  have hcoeff : 0 < circ k a b := (circ_pos_iff (hD a) τ).mpr hOld.2.1
  obtain ⟨a', b', hb', hc, hnew, hsdeg, htdeg, hp, hsize, hnewLR, hcov⟩ :=
    PerpendicularBasicPresentation.exists_numerical_exceptional_step
      (C := C) (hstable := hstable) (W := W) (P := P) (hT := hT) (hQ := hQ)
      hD hDop hf hmiss hOld hcoeff hprim hLR
  exact ⟨W.e, P.latticeData hT hQ W.nonzero W.hom_self W.ext_self, a', b',
    hb', hc, hnew, hsdeg, htdeg, Int.toNat_le_toNat hsdeg,
    congrArg Int.toNat htdeg, hp, hsize, hnewLR, hcov,
    fun _ _ h => P.affineExtFamily_profileCovers hT hQ h⟩

/-- DW spanning, numerical rigidity and the actual basic presentation discharge all
representation-theoretic inputs of an omitted-boundary step. -/
theorem exists_numerical_step_of_boundary {height : Q → ℕ} (hQ : IsAcyclicBy height)
    (hb : ∀ v, 0 < b v) (hOld : StableNegativePair k a b)
    (hprim : IsPrimitiveDimension b) (hLR : AllPositivePairsHaveLRRealizations k Q)
    {f : MvPolynomial (RepVar b) k} (hf : Irreducible f)
    (hmiss : ∀ B : CoordRep k Q b, IsSemistable C.character B →
      MvPolynomial.eval (arrowCoords b b k B) f ≠ 0) :
    ∃ (e : Q → ℕ) (L : PerpendicularLatticeData k e)
      (a' b' : L.reduced.Vertex → ℕ),
      L.dimMap b' = b ∧ circ k a' b' = circ k a b ∧ StableNegativePair k a' b' ∧
      eulerDegree a ≤ eulerDegree a' ∧ eulerDegree b' = eulerDegree b ∧
      (eulerDegree a).toNat ≤ (eulerDegree a').toNat ∧
      (eulerDegree b').toNat = (eulerDegree b).toNat ∧
      IsPrimitiveDimension b' ∧ Fintype.card L.reduced.Vertex < Fintype.card Q ∧
      AllPositivePairsHaveLRRealizations k L.reduced.Vertex ∧
      (∀ level, EulerLevelCover k a b level → EulerLevelCover k a' b' level) := by
  obtain ⟨e, L, x, y, he, hc, hs, hd, ht, hu, hv, hp, hn, hl, hcov, _⟩ :=
    C.exists_numerical_step_with_profiles hQ hb hOld hprim hLR hf hmiss
  exact ⟨e, L, x, y, he, hc, hs, hd, ht, hu, hv, hp, hn, hl, hcov⟩

end NumericalEulerCharacter

end Quiver.RepSpace.Reduction
