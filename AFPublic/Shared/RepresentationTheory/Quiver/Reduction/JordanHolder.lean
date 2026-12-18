/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.ExceptionalReduction
public import Mathlib.Order.Sublattice
public import Mathlib.Order.Cover
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic
public import Mathlib.RingTheory.Coalgebra.IsFrobenius
public import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! # Universal-extension factor multiplicities -/

@[expose] public section

noncomputable section

namespace Quiver.RepSpace.Reduction

variable {k : Type*} [Field k]
variable {Q : Type} [Fintype Q] [Quiver Q] [∀ i j : Q, Fintype (i ⟶ j)]

section LatticeArgument

variable {X I : Type*} [Lattice X] [OrderBot X]

/-- A composition flag starting with one factor of dimension `a` and followed by `m`
factors of dimension `e`. Covers express simplicity in the chosen subobject lattice. -/
inductive TwoFactorFlag (D : X → I → ℕ) (a e : I → ℕ) : X → ℕ → Prop
  | first (S : X) (cover : (⊥ : X) ⋖ S) (dimension : D S = a) :
      TwoFactorFlag D a e S 0
  | step {S T : X} {m : ℕ} (previous : TwoFactorFlag D a e S m)
      (cover : S ⋖ T) (dimension : D T = D S + e) : TwoFactorFlag D a e T (m + 1)

omit [OrderBot X] in
private theorem inf_dimension_of_covBy (D : X → I → ℕ)
    (hmod : ∀ S T, D (S ⊔ T) + D (S ⊓ T) = D S + D T)
    {S T : X} (hST : S ⋖ T) (f : I → ℕ) (hdim : D T = D S + f) (K : X) :
    D (K ⊓ T) = D (K ⊓ S) ∨ D (K ⊓ T) = D (K ⊓ S) + f := by
  rcases hST.eq_or_eq le_sup_left (sup_le hST.le inf_le_right) with h | h
  · left
    have hle : K ⊓ T ≤ S := le_sup_right.trans_eq h
    rw [le_antisymm (le_inf inf_le_left hle) (inf_le_inf_left K hST.le)]
  · right
    have hi : S ⊓ (K ⊓ T) = K ⊓ S := by rw [inf_left_comm, inf_eq_left.mpr hST.le]
    have hm := hmod S (K ⊓ T)
    rw [h, hi, hdim] at hm
    funext v
    have hv := congrFun hm v
    simp only [Pi.add_apply] at hv ⊢
    lia

theorem TwoFactorFlag.dimension {D : X → I → ℕ} {a e : I → ℕ} {S : X} {m : ℕ}
    (h : TwoFactorFlag D a e S m) : D S = a + m • e := by
  induction h with
  | first _ _ hdim => simpa using hdim
  | step _ _ hdim ih =>
    rw [hdim, ih, add_nsmul, one_smul]
    simp only [add_assoc]

private theorem TwoFactorFlag.inf_dimension {D : X → I → ℕ} {a e : I → ℕ}
    (hzero : D ⊥ = 0)
    (hmod : ∀ S T, D (S ⊔ T) + D (S ⊓ T) = D S + D T)
    {S : X} {m : ℕ} (h : TwoFactorFlag D a e S m) (K : X) :
    ∃ c r : ℕ, c ≤ 1 ∧ r ≤ m ∧ D (K ⊓ S) = c • a + r • e := by
  induction h with
  | first S hcover hdim =>
    have hdim' : D S = D ⊥ + a := by simpa only [hzero, zero_add] using hdim
    rcases inf_dimension_of_covBy D hmod hcover a hdim' K with h | h
    · refine ⟨0, 0, by lia, by lia, ?_⟩
      simpa [hzero] using h
    · refine ⟨1, 0, by lia, by lia, ?_⟩
      simpa [hzero] using h
  | @step S T m _previous hcover hdim ih =>
    obtain ⟨c, r, hc, hr, hK⟩ := ih
    rcases inf_dimension_of_covBy D hmod hcover e hdim K with h | h
    · exact ⟨c, r, hc, by lia, h.trans hK⟩
    · refine ⟨c, r + 1, hc, by lia, ?_⟩
      rw [h, hK, add_nsmul, one_smul]
      simp only [add_assoc]

/-- Intersecting with the composition flag partitions its one distinguished factor
and its `m` repeated factors between a subobject and its quotient. -/
theorem TwoFactorFlag.multiplicities {D : X → I → ℕ} {a e : I → ℕ}
    (hzero : D ⊥ = 0)
    (hmod : ∀ S T, D (S ⊔ T) + D (S ⊓ T) = D S + D T)
    {S : X} {m : ℕ} (h : TwoFactorFlag D a e S m) (K : X) (hKS : K ≤ S) :
    ∃ c t r s : ℕ, c + t = 1 ∧ r + s = m ∧
      D K = c • a + r • e ∧ D S = D K + (t • a + s • e) := by
  obtain ⟨c, r, hc, hr, hd⟩ := TwoFactorFlag.inf_dimension hzero hmod h K
  rw [inf_eq_left.mpr hKS] at hd
  have hct : c + (1 - c) = 1 := by lia
  have hrs : r + (m - r) = m := by lia
  refine ⟨c, 1 - c, r, m - r, hct, hrs, hd, ?_⟩
  rw [h.dimension, hd, add_add_add_comm, ← add_nsmul, ← add_nsmul, hct, hrs, one_smul]

end LatticeArgument

section SubobjectLattice

variable {V : Q → Type*} [∀ v, AddCommGroup (V v)] [∀ v, Module k (V v)]
variable [∀ v, FiniteDimensional k (V v)]
variable (A : RepSpace k Q V) (θ : Q → ℤ)

/-- Every arrow map preserves the indicated family of vertex subspaces. -/
def Invariant (S : ∀ v, Submodule k (V v)) : Prop :=
  ∀ i j (b : i ⟶ j), (S i).map (A i j b) ≤ S j

omit [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] [∀ v, FiniteDimensional k (V v)] in
private theorem invariant_sup {S T : ∀ v, Submodule k (V v)}
    (hS : Invariant A S) (hT : Invariant A T) : Invariant A (S ⊔ T) := by
  intro i j b
  change (S i ⊔ T i).map _ ≤ S j ⊔ T j
  rw [Submodule.map_sup]
  exact sup_le ((hS i j b).trans le_sup_left) ((hT i j b).trans le_sup_right)

omit [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] [∀ v, FiniteDimensional k (V v)] in
private theorem invariant_inf {S T : ∀ v, Submodule k (V v)}
    (hS : Invariant A S) (hT : Invariant A T) : Invariant A (S ⊓ T) := by
  intro i j b
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨hS i j b ⟨x, hx.1, rfl⟩, hT i j b ⟨x, hx.2, rfl⟩⟩

omit [Quiver Q] [∀ i j : Q, Fintype (i ⟶ j)] in
private theorem weight_sup_add_inf (S T : ∀ v, Submodule k (V v)) :
    weight θ (fun v ↦ Module.finrank k ((S ⊔ T) v)) +
        weight θ (fun v ↦ Module.finrank k ((S ⊓ T) v)) =
      weight θ (fun v ↦ Module.finrank k (S v)) +
        weight θ (fun v ↦ Module.finrank k (T v)) := by
  unfold weight
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [← mul_add, ← mul_add]
  congr 1
  exact_mod_cast Submodule.finrank_sup_add_finrank_inf_eq (S v) (T v)

omit [∀ i j : Q, Fintype (i ⟶ j)] in
private theorem zero_weight_sup_inf (hA : IsSemistable θ A)
    {S T : ∀ v, Submodule k (V v)}
    (hS : Invariant A S ∧ weight θ (fun v ↦ Module.finrank k (S v)) = 0)
    (hT : Invariant A T ∧ weight θ (fun v ↦ Module.finrank k (T v)) = 0) :
    weight θ (fun v ↦ Module.finrank k ((S ⊔ T) v)) = 0 ∧
      weight θ (fun v ↦ Module.finrank k ((S ⊓ T) v)) = 0 := by
  have hsup := hA (⟨S ⊔ T, invariant_sup A hS.1 hT.1⟩ : Subrep A)
  have hinf := hA (⟨S ⊓ T, invariant_inf A hS.1 hT.1⟩ : Subrep A)
  have hsum := weight_sup_add_inf θ S T
  rw [hS.2, hT.2] at hsum
  change weight θ (fun v ↦ Module.finrank k ((S ⊔ T) v)) ≤ 0 at hsup
  change weight θ (fun v ↦ Module.finrank k ((S ⊓ T) v)) ≤ 0 at hinf
  constructor <;> lia

/-- The invariant families of subspaces having weight zero form a sublattice when the
ambient representation is semistable. No ambient total-weight hypothesis is needed. -/
def zeroWeightSubobjectLattice (hA : IsSemistable θ A) :
    Sublattice (∀ v, Submodule k (V v)) where
  carrier := {S | Invariant A S ∧ weight θ (fun v ↦ Module.finrank k (S v)) = 0}
  supClosed' := by
    intro S hS T hT
    exact ⟨invariant_sup A hS.1 hT.1, (zero_weight_sup_inf A θ hA hS hT).1⟩
  infClosed' := by
    intro S hS T hT
    exact ⟨invariant_inf A hS.1 hT.1, (zero_weight_sup_inf A θ hA hS hT).2⟩

/-- Zero-weight subobjects, ordered by inclusion at every vertex. -/
abbrev ZeroWeightSubobject (hA : IsSemistable θ A) := ↥(zeroWeightSubobjectLattice A θ hA)

instance zeroWeightSubobjectOrderBot (hA : IsSemistable θ A) :
    OrderBot (ZeroWeightSubobject A θ hA) where
  bot := ⟨⊥, by constructor <;> simp [Invariant, weight]⟩
  bot_le := fun _ _ ↦ bot_le

/-- Dimension vector of a zero-weight subobject. -/
def zeroWeightDimension {hA : IsSemistable θ A} (S : ZeroWeightSubobject A θ hA) : Q → ℕ :=
  fun v ↦ Module.finrank k (S.val v)

omit [∀ i j : Q, Fintype (i ⟶ j)] in
@[simp] theorem zeroWeightDimension_bot (hA : IsSemistable θ A) :
    zeroWeightDimension A θ (⊥ : ZeroWeightSubobject A θ hA) = 0 := by
  funext v
  exact finrank_bot k (V v)

omit [∀ i j : Q, Fintype (i ⟶ j)] in
theorem zeroWeightDimension_sup_add_inf {hA : IsSemistable θ A}
    (S T : ZeroWeightSubobject A θ hA) :
    zeroWeightDimension A θ (S ⊔ T) + zeroWeightDimension A θ (S ⊓ T) =
      zeroWeightDimension A θ S + zeroWeightDimension A θ T := by
  funext v
  exact Submodule.finrank_sup_add_finrank_inf_eq (S.val v) (T.val v)

end SubobjectLattice

/-- The whole coordinate representation as a zero-weight subobject. -/
def zeroWeightTop {b : Q → ℕ} (A : CoordRep k Q b) (θ : Q → ℤ)
    (hA : IsSemistable θ A) (hw : weight θ b = 0) : ZeroWeightSubobject A θ hA :=
  ⟨⊤, by
    refine ⟨fun _ _ _ ↦ le_top, ?_⟩
    simpa only [Pi.top_apply, finrank_top, Module.finrank_fintype_fun_eq_card,
        Fintype.card_fin] using hw⟩

omit [∀ i j : Q, Fintype (i ⟶ j)] in
@[simp] theorem zeroWeightDimension_top {b : Q → ℕ} (A : CoordRep k Q b) (θ : Q → ℤ)
    (hA : IsSemistable θ A) (hw : weight θ b = 0) :
    zeroWeightDimension A θ (zeroWeightTop A θ hA hw) = b := by
  funext v
  change Module.finrank k (⊤ : Submodule k (Fin (b v) → k)) = b v
  rw [finrank_top]
  simp

/-- Source transport into an actual semistable representation with the explicit stable
composition flag of a universal extension. It contains subobject lifting, weight transport,
and the flag itself, rather than a conclusion about factor multiplicities. -/
structure UniversalExtensionSourceFlag {e : Q → ℕ} (L : PerpendicularLatticeData k e)
    {a' : L.reduced.Vertex → ℕ} (A' : CoordRep k L.reduced.Vertex a')
    (θ' : L.reduced.Vertex → ℤ) (a : Q → ℕ) (m : ℕ) where
  ambient : CoordRep k Q (L.dimMap a')
  oldWeight : Q → ℤ
  semistable : IsSemistable oldWeight ambient
  weight_zero : weight oldWeight (L.dimMap a') = 0
  flag : TwoFactorFlag (zeroWeightDimension ambient oldWeight) a e
    (zeroWeightTop ambient oldWeight semistable weight_zero) m
  weight_map : ∀ d, weight θ' d = weight oldWeight (L.dimMap d)
  lift : SubrepresentationDimensionLift L ambient A'

theorem UniversalExtensionSourceFlag.subrep_weight_nonpos {e : Q → ℕ}
    {L : PerpendicularLatticeData k e} {a' : L.reduced.Vertex → ℕ}
    {A' : CoordRep k L.reduced.Vertex a'} {θ' : L.reduced.Vertex → ℤ}
    {a : Q → ℕ} {m : ℕ} (F : UniversalExtensionSourceFlag L A' θ' a m) :
    ∀ d, HasSubrepOfDim A' d → weight θ' d ≤ 0 := by
  intro d hd
  obtain ⟨K, hK⟩ := F.lift d hd
  have hdim : (fun v ↦ Module.finrank k (K.carrier v)) = L.dimMap d := funext hK
  have h := F.semistable K
  rwa [hdim, ← F.weight_map] at h

/-- The finite-length uniqueness consequence, proved by intersecting with the actual
composition flag. Source transport remains explicit in `F`. -/
theorem UniversalExtensionSourceFlag.multiplicities {e : Q → ℕ}
    {L : PerpendicularLatticeData k e} {a' : L.reduced.Vertex → ℕ}
    {A' : CoordRep k L.reduced.Vertex a'} {θ' : L.reduced.Vertex → ℤ}
    {a : Q → ℕ} {m : ℕ} (F : UniversalExtensionSourceFlag L A' θ' a m) :
    UniversalExtensionFactorMultiplicities L A' θ' a m := by
  intro d hd hw
  obtain ⟨K, hK⟩ := F.lift d hd
  have hdim : (fun v ↦ Module.finrank k (K.carrier v)) = L.dimMap d := funext hK
  let S : ZeroWeightSubobject F.ambient F.oldWeight F.semistable :=
    ⟨K.carrier, K.map_le, by rw [hdim, ← F.weight_map, hw]⟩
  have hS : zeroWeightDimension F.ambient F.oldWeight S = L.dimMap d := hdim
  obtain ⟨c, t, r, s, hct, hrs, hsub, hquot⟩ := TwoFactorFlag.multiplicities
    (zeroWeightDimension_bot F.ambient F.oldWeight F.semistable)
    (zeroWeightDimension_sup_add_inf F.ambient F.oldWeight) F.flag S (fun _ ↦ le_top)
  refine ⟨c, t, r, s, hct, hrs, ?_, ?_⟩
  · simpa only [hS] using hsub
  · simpa only [zeroWeightDimension_top, hS] using hquot

/-- One transported source flag suffices: stability is open, so a generic family of
universal extensions is unnecessary. -/
theorem projectedSourceControl_of_exists_sourceFlag [IsAlgClosed k] {e : Q → ℕ}
    (L : PerpendicularLatticeData k e) (a' b' : L.reduced.Vertex → ℕ)
    (a : Q → ℕ) (m : ℕ) (ha' : a' ≠ 0) (hw : weight (eulerWeightRight b') a' = 0)
    (hee : eulerForm Q (fun v ↦ (e v : ℤ)) (fun v ↦ (e v : ℤ)) = 1)
    (h : ∃ A' : CoordRep k L.reduced.Vertex a',
      Nonempty (UniversalExtensionSourceFlag L A' (eulerWeightRight b') a m)) :
    ProjectedSourceControl L a' b' := by
  obtain ⟨A', ⟨F⟩⟩ := h
  exact projectedSourceControl_of_exists L a' b' ha' hw hee ⟨A', F.subrep_weight_nonpos,
    universalExtensionFactorControl_of_multiplicities L A' _ a m F.multiplicities⟩

/-- Exceptional reduction from transported source composition flags. Neither numerical
factor multiplicities nor zero-weight factor control is an input. The geometric source
transport, presenting-open transport, coefficient comparison and LR bridge remain explicit. -/
theorem exceptionalReductionStep_of_sourceFlag [IsAlgClosed k] {a b : Q → ℕ}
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
    (hsource : ∃ A' : CoordRep k L.reduced.Vertex a',
      Nonempty (UniversalExtensionSourceFlag L A' (eulerWeightRight b') a
        (Module.finrank k (extSpace W.E U))))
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
  let _ := W.ext_self
  have hdeg : eulerDegree a ≤ eulerDegree a' := by
    rw [L.degree_map, ha']
    exact sourceDegree_le_universalExtension_of_hom U W.E W.hom_self
  have ha0 : a' ≠ 0 := by
    intro h
    have hz : eulerDegree a' = 1 := by simp [h, eulerDegree, eulerForm]
    have hn := hOld.2.2.2.2.1
    lia
  have hw : weight (eulerWeightRight b') a' = 0 := by
    rw [weight_eulerWeightRight,
      projected_pair_euler_zero L a' b' _ ha' hb' hOld.1, neg_zero]
  exact exceptionalReductionStep O presentation W L U a' b' ha' hb' hOld hcoeff hprim hDS
    (projectedSourceControl_of_exists_sourceFlag L a' b' a _ ha0 hw W.selfEuler hsource)
    hopen hcirc hLR

/-- A stable object has only the zero and whole zero-weight subdimensions. The prescribed
total dimension then determines their multiplicities directly. -/
theorem universalExtensionFactorMultiplicities_of_stable {e : Q → ℕ}
    (L : PerpendicularLatticeData k e) {a' : L.reduced.Vertex → ℕ}
    (A' : CoordRep k L.reduced.Vertex a') (θ' : L.reduced.Vertex → ℤ)
    (a : Q → ℕ) (m : ℕ) (hdim : L.dimMap a' = a + m • e)
    (hstable : IsDimensionStable θ' A') :
    UniversalExtensionFactorMultiplicities L A' θ' a m := by
  intro d hd hw
  by_cases hd0 : d = 0
  · refine ⟨0, 1, 0, m, by simp, by simp, ?_, ?_⟩
    · simp [hd0]
    · simpa [hd0] using hdim
  have hda : d = a' := by
    by_contra hn
    have := hstable.2.2 d hd0 hn hd
    lia
  refine ⟨1, 0, m, 0, by simp, by simp, ?_, ?_⟩
  · simpa [hda] using hdim
  · simp [hda]

/-- Under the usual numerical and semistability premises, the missing finite-length
certificate is exactly as strong as pointwise stability of the reduced source. -/
theorem universalExtensionFactorMultiplicities_iff_stable {e : Q → ℕ}
    (L : PerpendicularLatticeData k e) {a' : L.reduced.Vertex → ℕ}
    (A' : CoordRep k L.reduced.Vertex a') (θ' : L.reduced.Vertex → ℤ)
    (a : Q → ℕ) (m : ℕ) (hdim : L.dimMap a' = a + m • e)
    (ha' : a' ≠ 0) (hweight : weight θ' a' = 0)
    (hsemi : ∀ d, HasSubrepOfDim A' d → weight θ' d ≤ 0)
    (hee : eulerForm Q (fun v ↦ (e v : ℤ)) (fun v ↦ (e v : ℤ)) = 1) :
    UniversalExtensionFactorMultiplicities L A' θ' a m ↔
      IsDimensionStable θ' A' :=
  ⟨fun h ↦ universalExtension_stable_in_perp L A' θ' ha' hweight hsemi hee
      (universalExtensionFactorControl_of_multiplicities L A' θ' a m h),
    universalExtensionFactorMultiplicities_of_stable L A' θ' a m hdim⟩

/-- Already for `m = 0`, a proper zero-weight subobject rules out the proposed certificate.
No assertion about exceptional extensions is available for an arbitrary reduced object. -/
theorem not_universalExtensionFactorMultiplicities_of_proper_subrep {e : Q → ℕ}
    (L : PerpendicularLatticeData k e) {a' : L.reduced.Vertex → ℕ}
    (A' : CoordRep k L.reduced.Vertex a') (θ' : L.reduced.Vertex → ℤ)
    (a : Q → ℕ) (d : L.reduced.Vertex → ℕ)
    (hd : HasSubrepOfDim A' d) (hd0 : d ≠ 0) (hda : d ≠ a')
    (hw : weight θ' d = 0) :
    ¬ UniversalExtensionFactorMultiplicities L A' θ' a 0 := by
  intro h
  obtain ⟨c, t, r, s, hct, hrs, hdim, hquot⟩ := h d hd hw
  have hr : r = 0 := by lia
  have hs : s = 0 := by lia
  rcases (by lia : c = 0 ∨ t = 0) with hc | ht
  · apply hd0
    apply L.dimMap_injective
    simpa [hc, hr] using hdim
  · apply hda
    apply L.dimMap_injective
    simpa [ht, hs] using hquot.symm

/-- The zero-arrow representation of dimension two at every reduced vertex is semistable
for the zero character. Despite the correct total dimension, it does not have the
asserted single-factor multiplicities. This applies to every nonempty reduced quiver. -/
theorem zero_not_universalExtensionFactorMultiplicities {e : Q → ℕ}
    (L : PerpendicularLatticeData k e) [Nonempty L.reduced.Vertex] :
    ¬ UniversalExtensionFactorMultiplicities L
      (0 : CoordRep k L.reduced.Vertex (fun _ ↦ 2)) 0
      (L.dimMap (fun _ ↦ 2)) 0 := by
  classical
  let line : Submodule k (Fin 2 → k) := k ∙ (1 : Fin 2 → k)
  let K : Subrep (0 : CoordRep k L.reduced.Vertex (fun _ ↦ 2)) := {
    carrier := fun _ ↦ line
    map_le := by
      intro i j b
      change line.map 0 ≤ line
      simp }
  have hsub : HasSubrepOfDim
      (0 : CoordRep k L.reduced.Vertex (fun _ ↦ 2)) (fun _ ↦ 1) := by
    exact ⟨K, fun _ ↦ finrank_span_singleton one_ne_zero⟩
  apply not_universalExtensionFactorMultiplicities_of_proper_subrep L _ 0
    (L.dimMap (fun _ ↦ 2)) (fun _ ↦ 1) hsub
  · intro h
    have := congrFun h (Classical.choice (inferInstance : Nonempty L.reduced.Vertex))
    norm_num at this
  · intro h
    have := congrFun h (Classical.choice (inferInstance : Nonempty L.reduced.Vertex))
    norm_num at this
  · simp [weight]

end Quiver.RepSpace.Reduction
