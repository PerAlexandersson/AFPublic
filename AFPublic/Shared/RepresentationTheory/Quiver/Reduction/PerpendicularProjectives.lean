/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.ProjectiveVertex
import all AFPublic.Shared.RepresentationTheory.Quiver.Reduction.InjectiveStabilization
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Tactic
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableRayAlgebraicLower
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.ExceptionalExtension
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.Reciprocity
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.ZeroSupportProjection
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.UniversalExtension
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.SliceInput
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.DirectSum
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.EulerBookkeeping
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableDecomposition
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.CharZero.Infinite

/-! # Perpendicular projectives and direct deletion -/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

namespace Quiver.RepSpace.Reduction

variable {k : Type} [Field k]
variable {Q : Type} [Fintype Q] [Quiver.{0} Q] [∀ i j : Q, Fintype (i ⟶ j)]

section Deletion

variable [DecidableEq Q] {a : Q → ℕ} (v : Q) (A : CoordRep k Q a)

/-- Restriction to the full subquiver. -/
def restrictDeleted : CoordRep k (DeletedVertex v) (fun i ↦ a i.val) :=
  fun i j f ↦ A i.val j.val f

/-- A subrepresentation on the deleted quiver extends by zero at a zero ambient vertex. -/
def extendDeletedSubrep (hv : a v = 0) (K : Subrep (restrictDeleted v A)) : Subrep A where
  carrier i := if hi : i ≠ v then K.carrier ⟨i, hi⟩ else ⊥
  map_le := by
    intro i j f
    by_cases hi : i ≠ v
    · by_cases hj : j ≠ v
      · rw [dite_eq_left hi, dite_eq_left hj]
        exact K.map_le ⟨i, hi⟩ ⟨j, hj⟩ f
      · have hjv : j = v := by simpa using hj
        subst j
        have : Subsingleton (Fin (a v) → k) := coordinate_subsingleton_of_eq_zero a v hv
        have hcar : (if hi : v ≠ v then K.carrier ⟨v, hi⟩ else ⊥) =
            (⊥ : Submodule k (Fin (a v) → k)) := dite_eq_right (by simp)
        rw [hcar]
        intro x _
        exact Subsingleton.elim x 0
    · simp [hi]

omit [∀ i j : Q, Fintype (i ⟶ j)] in
/-- The strict stability inequalities transfer by extending subrepresentations by zero.
This theorem does not assume the character is an Euler character. -/
theorem stable_delete_zero_vertex {θ : Q → ℤ} (hv : a v = 0)
    (hA : IsDimensionStable θ A) :
    IsDimensionStable (fun i : DeletedVertex v ↦ θ i.val) (restrictDeleted v A) := by
  have hnonzero : (fun i : DeletedVertex v ↦ a i.val) ≠ 0 := by
    intro hz
    apply hA.1
    ext i
    by_cases hi : i ≠ v
    · exact congrFun hz ⟨i, hi⟩
    · have hiv : i = v := by simpa using hi
      simpa [hiv] using hv
  refine ⟨hnonzero, ?_, ?_⟩
  · rw [weight, sum_deleteVertex v (fun i ↦ θ i * a i) (by simp [hv])]
    exact hA.2.1
  · intro d hd0 hda hsub
    obtain ⟨K, hK⟩ := hsub
    let L := extendDeletedSubrep v A hv K
    let e : Q → ℕ := fun i ↦ Module.finrank k (L.carrier i)
    have hev : e v = 0 := by
      change Module.finrank k (L.carrier v) = 0
      change Module.finrank k ↥(if hi : v ≠ v then K.carrier ⟨v, hi⟩ else
        (⊥ : Submodule k (Fin (a v) → k))) = 0
      rw [dite_eq_right (by simp)]
      exact finrank_bot _ _
    have hei (i : DeletedVertex v) : e i.val = d i := by
      change Module.finrank k ↥(if hi : i.val ≠ v then K.carrier ⟨i.val, hi⟩ else
        (⊥ : Submodule k (Fin (a i.val) → k))) = d i
      rw [dite_eq_left i.property]
      exact hK i
    have he0 : e ≠ 0 := by
      intro hz
      apply hd0
      ext i
      rw [← hei i, hz]
      rfl
    have hea : e ≠ a := by
      intro hz
      apply hda
      ext i
      rw [← hei i, hz]
    have hh := hA.2.2 e he0 hea ⟨L, fun _ ↦ rfl⟩
    have hew : weight (fun i : DeletedVertex v ↦ θ i.val) d = weight θ e := by
      unfold weight
      simp_rw [← hei]
      exact sum_deleteVertex v (fun i ↦ θ i * e i) (by simp [hev])
    rwa [hew]

/-- Both independently scaled coefficient rays are unchanged by simultaneous zero deletion. -/
theorem circ_delete_zero_vertex_scaled [Infinite k] {b : Q → ℕ}
    (ha : a v = 0) (hb : b v = 0) (m n : ℕ) :
    circ k (m • fun i : DeletedVertex v ↦ a i.val)
      (n • fun i : DeletedVertex v ↦ b i.val) = circ k (m • a) (n • b) :=
  circ_deleteVertex (a := m • a) (b := n • b) v
    (by simp [Pi.smul_apply, ha]) (by simp [Pi.smul_apply, hb])

end Deletion

/-- The still separate support theorem of blueprint §1. Once proved, literal deletion
above applies directly, without exceptional-divisor extraction at zero target vertices. -/
def StableNegativeSupportInput (k : Type) [Field k] (Q : Type) [Fintype Q]
    [Quiver.{0} Q] [∀ i j : Q, Fintype (i ⟶ j)] : Prop :=
  ∀ (height : Q → ℕ), IsAcyclicBy height → ∀ (a b : Q → ℕ) (A : CoordRep k Q a),
    IsDimensionStable (eulerWeightRight b) A →
    eulerForm Q (fun i ↦ (a i : ℤ)) (fun i ↦ (a i : ℤ)) < 0 →
    ∀ v, b v = 0 → a v = 0

section PrimeExtraction

variable [Infinite k]

/-- Source short-exact multiplicativity, using the same zero-weight splitting proof as
`schofieldPolyLeft_mul_of_subrep`, with the two slots interchanged. The private splitting
helpers in `InjectiveStabilization` are imported explicitly rather than duplicated. -/
theorem schofieldPolyRight_mul_of_subrep {d r b : Q → ℕ}
    (E : CoordRep k Q (d + r)) (K : Subrep E)
    (hK : ∀ i, Module.finrank k (K.carrier i) = d i)
    (τ : AIdx (d + r) b ≃ VIdx (d + r) b)
    (τU : AIdx d b ≃ VIdx d b) (τV : AIdx r b ≃ VIdx r b) :
    ∃ (U : CoordRep k Q d) (V : CoordRep k Q r) (z : kˣ),
      schofieldPolyRight τ E =
        (z : k) • (schofieldPolyRight τU U * schofieldPolyRight τV V) := by
  classical
  choose L hL using fun i ↦ (K.carrier i).exists_isCompl
  let p (i : Q) := (K.carrier i).prodEquivOfIsCompl (L i) (hL i)
  let s (i : Q) : (Fin (d i) → k) ≃ₗ[k] K.carrier i :=
    LinearEquiv.ofFinrankEq _ _ (by simpa using (hK i).symm)
  have hr (i : Q) : Module.finrank k (L i) = r i := by
    have he := (p i).finrank_eq
    simp only [Module.finrank_prod, hK, Module.finrank_fintype_fun_eq_card,
      Fintype.card_fin] at he
    change d i + Module.finrank k (L i) = d i + r i at he
    lia
  let t (i : Q) : (Fin (r i) → k) ≃ₗ[k] L i :=
    LinearEquiv.ofFinrankEq _ _ (by simpa using (hr i).symm)
  let e (i : Q) := ((s i).prodCongr (t i)).trans (p i)
  have htri : ∀ (i j : Q) (f : i ⟶ j) (x : Fin (d i) → k),
      (Quiver.RepSpace.splitArrow e E i j f (x, 0)).2 = 0 := by
    intro i j f x
    have hx : e i (x, 0) = (s i x : Fin ((d + r) i) → k) := by simp [e, p]
    have hm : E i j f (e i (x, 0)) ∈ K.carrier j := by
      rw [hx]
      exact K.map_le i j f ⟨s i x, (s i x).property, rfl⟩
    have hz := (Submodule.prodEquivOfIsCompl_symm_apply_snd_eq_zero
      (K.carrier j) (L j) (hL j)).mpr hm
    simpa [Quiver.RepSpace.splitArrow, e, p, LinearMap.comp_apply, hz] using
      congrArg (t j).symm hz
  let U : CoordRep k Q d := fun i j f ↦
    ((LinearMap.fst k _ _).comp (Quiver.RepSpace.splitArrow e E i j f)).comp
      (LinearMap.inl k _ _)
  let V : CoordRep k Q r := fun i j f ↦
    ((LinearMap.snd k _ _).comp (Quiver.RepSpace.splitArrow e E i j f)).comp
      (LinearMap.inr k _ _)
  let g : GaugeGroup k Q (fun i ↦ Fin ((d + r) i) → k) :=
    fun i ↦ (coordinatePairEquiv (d i) (r i)).symm.trans (e i)
  have hsplit : Quiver.RepSpace.splitConstant e E = g • coordProd U V := by
    apply Quiver.RepSpace.ext
    intro i j f
    apply LinearMap.ext
    intro x
    apply (e j).symm.injective
    simp only [Quiver.RepSpace.splitConstant, gaugeSmul_apply, g,
      LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.trans_apply,
      LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm,
      LinearEquiv.symm_apply_apply]
    rw [coordinatePairEquiv_coordProd]
    simp [U, V, LinearMap.prodMap_apply]
  obtain ⟨ε, hε⟩ := schofieldDet_prod_left (k := k) τ τU τV
  let z : kˣ := Units.mk0 (χ_left b g) (Units.ne_zero _)
  let u : kˣ := z * (ε.map (Int.castRingHom k))
  refine ⟨U, V, u, ?_⟩
  apply MvPolynomial.funext
  intro x
  let W : CoordRep k Q b := (arrowCoords b b k).symm x
  have hx : arrowCoords b b k W = x := LinearEquiv.apply_symm_apply _ x
  rw [← hx, MvPolynomial.smul_eval, map_mul, eval_schofieldPolyRight,
    eval_schofieldPolyRight, eval_schofieldPolyRight]
  have hw : weight (eulerWeightRight b) d = 0 := by
    rw [weight_eulerWeightRight]
    have hc := card_VIdx_sub_card_AIdx (d := d) (e := b)
    have hcard := Fintype.card_congr τU
    lia
  have he := eval_splitConstant_of_weight_zero e E htri
    (schofieldPolyLeft_mem_semiInvariants τ W)
    (by simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using hw)
  rw [eval_schofieldPolyLeft, eval_schofieldPolyLeft, hsplit,
    schofieldDet_smul_left, hε] at he
  simpa [u, z, Units.smul_def, zsmul_eq_mul, smul_eq_mul, mul_assoc] using he

/-- On an acyclic quiver, the left Euler character also detects every nonzero dimension. -/
theorem coordLeftEulerWeight_ne_zero_of_acyclic {height : Q → ℕ}
    (hQ : IsAcyclicBy height) {d : Q → ℕ} (hd : d ≠ 0) : coordLeftEulerWeight d ≠ 0 := by
  classical
  intro hw
  let S := Finset.univ.filter fun i ↦ d i ≠ 0
  have hS : S.Nonempty := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hd
    exact ⟨i, by simpa [S] using hi⟩
  obtain ⟨i, hi, hmin⟩ := S.exists_min_image height hS
  have hsum : (∑ j, (Fintype.card (j ⟶ i) : ℤ) * d j) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : d j = 0
    · simp [hj]
    · have hji := hmin j (by simp [S, hj])
      have : IsEmpty (j ⟶ i) := ⟨fun f ↦ by have := hQ j i ⟨f⟩; lia⟩
      simp
  have hh := congrFun hw i
  simp only [coordLeftEulerWeight, Pi.zero_apply, hsum, sub_zero] at hh
  exact (Finset.mem_filter.mp hi).2 (by exact_mod_cast hh)

/-- A balanced nonzero source has a nonunit determinant on a sincere target, independently
of whether that determinant vanishes identically. -/
theorem schofieldPolyRight_not_isUnit_of_sincere {height : Q → ℕ}
    (hQ : IsAcyclicBy height) {d b : Q → ℕ} (hd : d ≠ 0) (hb : ∀ i, 0 < b i)
    (τ : AIdx d b ≃ VIdx d b) (U : CoordRep k Q d) :
    ¬ IsUnit (schofieldPolyRight τ U) := by
  intro hu
  obtain ⟨c, hc, heq⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp hu
  have hmem := schofieldPolyRight_mem_semiInvariants τ U
  rw [heq] at hmem
  exact coordLeftEulerWeight_ne_zero_of_acyclic hQ hd
    (eq_zero_of_C_mem_semiInvariants (IsUnit.ne_zero hc) hmem hb)

/-- Exact polynomial input for the one-subobject prime test, blueprint §2.2.
Only zero-weight nonzero proper subobjects enter; a full stable filtration is unnecessary.
The factors are required to be actual right Schofield polynomials of the two dimensions. -/
def ProperSourceDeterminantFactorization {e b : Q → ℕ} (E : CoordRep k Q e)
    (τ : AIdx e b ≃ VIdx e b) : Prop :=
  ∀ (K : Subrep E),
    let d := fun i ↦ Module.finrank k (K.carrier i)
    d ≠ 0 → d ≠ e → weight (eulerWeightRight b) d = 0 →
    ∃ (U : CoordRep k Q d) (V : CoordRep k Q (e - d))
      (τU : AIdx d b ≃ VIdx d b) (τV : AIdx (e - d) b ≃ VIdx (e - d) b),
      Associated (schofieldPolyRight τ E)
        (schofieldPolyRight τU U * schofieldPolyRight τV V) ∧
      ¬ IsUnit (schofieldPolyRight τU U) ∧ ¬ IsUnit (schofieldPolyRight τV V)

/-- Source short-exact multiplicativity and sincerity discharge the one-subobject
factorization input on an acyclic quiver. -/
theorem properSourceDeterminantFactorization_of_sincere_acyclic {height : Q → ℕ}
    (hQ : IsAcyclicBy height) {e b : Q → ℕ} (hb : ∀ i, 0 < b i)
    (E : CoordRep k Q e) (τ : AIdx e b ≃ VIdx e b) :
    ProperSourceDeterminantFactorization E τ := by
  classical
  intro K
  let d := fun i ↦ Module.finrank k (K.carrier i)
  change d ≠ 0 → d ≠ e → weight (eulerWeightRight b) d = 0 → _
  intro hd0 hde hw
  have hle (i : Q) : d i ≤ e i := by
    simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using
      Submodule.finrank_le (K.carrier i)
  have hsum : d + (e - d) = e := by
    ext i
    have := hle i
    simp only [Pi.add_apply, Pi.sub_apply]
    lia
  have hr0 : e - d ≠ 0 := by
    intro hz
    apply hde
    simpa only [hz, add_zero] using hsum
  have hwe : weight (eulerWeightRight b) e = 0 := by
    rw [weight_eulerWeightRight]
    have hc := card_VIdx_sub_card_AIdx (d := e) (e := b)
    have hcard := Fintype.card_congr τ
    lia
  have hwr : weight (eulerWeightRight b) (e - d) = 0 := by
    have hadd : weight (eulerWeightRight b) (d + (e - d)) =
        weight (eulerWeightRight b) d + weight (eulerWeightRight b) (e - d) := by
      simp only [weight, Pi.add_apply, Nat.cast_add, mul_add, Finset.sum_add_distrib]
    rw [hsum, hwe, hw, zero_add] at hadd
    exact hadd.symm
  have hidx (x : Q → ℕ) (hx : weight (eulerWeightRight b) x = 0) :
      Fintype.card (AIdx x b) = Fintype.card (VIdx x b) := by
    rw [weight_eulerWeightRight] at hx
    have hc := card_VIdx_sub_card_AIdx (d := x) (e := b)
    lia
  let τU : AIdx d b ≃ VIdx d b := Fintype.equivOfCardEq (hidx d hw)
  let τV : AIdx (e - d) b ≃ VIdx (e - d) b := Fintype.equivOfCardEq (hidx (e - d) hwr)
  have hmul : ∀ (a : Q → ℕ) (A : CoordRep k Q a) (L : Subrep A)
      (τA : AIdx a b ≃ VIdx a b), a = d + (e - d) →
      (∀ i, Module.finrank k (L.carrier i) = d i) →
      ∃ (U : CoordRep k Q d) (V : CoordRep k Q (e - d)) (z : kˣ),
        schofieldPolyRight τA A =
          (z : k) • (schofieldPolyRight τU U * schofieldPolyRight τV V) := by
    intro a A L τA ha hL
    subst a
    exact schofieldPolyRight_mul_of_subrep A L hL τA τU τV
  obtain ⟨U, V, z, hz⟩ := hmul e E K τ hsum.symm (fun _ ↦ rfl)
  refine ⟨U, V, τU, τV, ?_, ?_, ?_⟩
  · rw [hz, MvPolynomial.smul_eq_C_mul]
    exact associated_unit_mul_left _ _ (z.isUnit.map MvPolynomial.C)
  · exact schofieldPolyRight_not_isUnit_of_sincere hQ hd0 hb τU U
  · exact schofieldPolyRight_not_isUnit_of_sincere hQ hr0 hb τV V

omit [Infinite k] in
/-- Primality plus the displayed short-exact factorization forces strict stability.
Semistability comes from an actual perpendicular target, not a GIT assertion. -/
theorem stable_of_prime_sourceDeterminant {e b : Q → ℕ}
    (E : CoordRep k Q e) (W : CoordRep k Q b) (he : e ≠ 0)
    (τ : AIdx e b ≃ VIdx e b) (hprime : Irreducible (schofieldPolyRight τ E))
    (hH : homSpace E W = ⊥) (hExt : Subsingleton (extSpace E W))
    (hfactor : ProperSourceDeterminantFactorization E τ) :
    IsDimensionStable (eulerWeightRight b) E := by
  have hss : IsSemistable (eulerWeightRight b) E := by
    simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using
      isSemistable_of_perp E W hH hExt
  have hw : weight (eulerWeightRight b) e = 0 := by
    simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using
      weight_eq_zero_of_perp E W hH hExt
  refine ⟨he, hw, ?_⟩
  intro d hd0 hde hsub
  obtain ⟨K, hK⟩ := hsub
  have hle : weight (eulerWeightRight b) d ≤ 0 := by simpa only [hK] using hss K
  by_contra hn
  have hz : weight (eulerWeightRight b) d = 0 := by lia
  have hdim : (fun i ↦ Module.finrank k (K.carrier i)) = d := funext hK
  obtain ⟨U, V, τU, τV, hassoc, hU, hV⟩ := hfactor K
    (by simpa only [hdim] using hd0) (by simpa only [hdim] using hde)
    (by simpa only [hdim] using hz)
  exact ((hassoc.irreducible hprime).isUnit_or_isUnit rfl).elim hU hV

/-- The prime-determinant stability step of blueprint §2, with no stable decomposition or
Jordan--Hölder input. An actual perpendicular target provides the weak inequalities. -/
theorem stable_of_prime_sourceDeterminant_of_sincere_acyclic {height : Q → ℕ}
    (hQ : IsAcyclicBy height) {e b : Q → ℕ} (hb : ∀ i, 0 < b i)
    (E : CoordRep k Q e) (W : CoordRep k Q b) (he : e ≠ 0)
    (τ : AIdx e b ≃ VIdx e b) (hprime : Irreducible (schofieldPolyRight τ E))
    (hH : homSpace E W = ⊥) (hExt : Subsingleton (extSpace E W)) :
    IsDimensionStable (eulerWeightRight b) E :=
  stable_of_prime_sourceDeterminant E W he τ hprime hH hExt
    (properSourceDeterminantFactorization_of_sincere_acyclic hQ hb E τ)

end PrimeExtraction

section Transport

variable {V : Q → Type*} {W : Q → Type*} {V' : Q → Type*} {W' : Q → Type*}
variable [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
variable [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)]
variable [∀ i, AddCommGroup (V' i)] [∀ i, Module k (V' i)]
variable [∀ i, AddCommGroup (W' i)] [∀ i, Module k (W' i)]
variable [∀ i, FiniteDimensional k (V i)] [∀ i, FiniteDimensional k (W i)]
variable [∀ i, FiniteDimensional k (V' i)] [∀ i, FiniteDimensional k (W' i)]

omit [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] in
/-- Hom transport and the Euler identity preserve the cokernel dimension. -/
theorem finrank_extSpace_transport (s : ∀ i, V i ≃ₗ[k] V' i)
    (t : ∀ i, W i ≃ₗ[k] W' i) (A : RepSpace k Q V) (B : RepSpace k Q W)
    [Finite Q] [∀ i j : Q, Finite (i ⟶ j)] :
    Module.finrank k (extSpace A B) =
      Module.finrank k (extSpace (transport s A) (transport t B)) := by
  let _ : Fintype Q := Fintype.ofFinite Q
  let _ : ∀ i j : Q, Fintype (i ⟶ j) := fun _ _ ↦ Fintype.ofFinite _
  have hH := (homSpaceTransport s t A B).finrank_eq
  have hE := finrank_homSpace_sub_finrank_extSpace A B
  have hE' := finrank_homSpace_sub_finrank_extSpace (transport s A) (transport t B)
  have hV (i : Q) := (s i).finrank_eq
  have hW (i : Q) := (t i).finrank_eq
  simp_rw [← hV, ← hW] at hE'
  lia

end Transport

/-- An actual extension `0 → P_v → T_v → E^m → 0`, including the chosen quotient
coordinates and universal connecting isomorphism. The record asserts no existence theorem. -/
structure UniversalProjectiveExtension {e : Q → ℕ} (E : CoordRep k Q e) (v : Q) where
  q : Q → ℕ
  total : CoordRep k Q q
  subobject : Subrep total
  base : ∀ i, subobject.carrier i ≃ₗ[k] (Path v i →₀ k)
  base_eq : transport base subobject.restrict = vertexProjective v
  multiplicity : ℕ
  quotientBasis : ∀ i, ((Fin (q i) → k) ⧸ subobject.carrier i) ≃ₗ[k]
    (Fin multiplicity → (Fin (e i) → k))
  quotient_eq : transport quotientBasis subobject.quotient = piRep (fun _ ↦ E)
  connecting_bijective : Function.Bijective (covariantConnecting E subobject)

namespace UniversalProjectiveExtension

variable {e : Q → ℕ} {E : CoordRep k Q e} {v : Q}
variable (T : UniversalProjectiveExtension E v)
variable {b : Q → ℕ} (M : CoordRep k Q b)

/-- The old projective's representing property, after the recorded actual change of basis. -/
def baseHomEquiv : homSpace T.subobject.restrict M ≃ₗ[k] (Fin (b v) → k) := by
  have h := homSpaceTransport T.base (fun i ↦ LinearEquiv.refl k (Fin (b i) → k))
    T.subobject.restrict M
  change homSpace T.subobject.restrict M ≃ₗ[k] homSpace
    (transport T.base T.subobject.restrict) M at h
  rw [T.base_eq] at h
  exact h.trans (vertexProjectiveHomEquiv v M)

omit [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] in
/-- Copies of the exceptional object remain perpendicular to any perpendicular target. -/
theorem quotient_perpendicular
    [Finite Q] [∀ i j : Q, Finite (i ⟶ j)]
    (hH : Subsingleton (homSpace E M)) (hE : Subsingleton (extSpace E M)) :
    Subsingleton (homSpace T.subobject.quotient M) ∧
      Subsingleton (extSpace T.subobject.quotient M) := by
  let _ := hH
  let _ := hE
  have h := homSpaceTransport T.quotientBasis
    (fun i ↦ LinearEquiv.refl k (Fin (b i) → k)) T.subobject.quotient M
  change homSpace T.subobject.quotient M ≃ₗ[k]
    homSpace (transport T.quotientBasis T.subobject.quotient) M at h
  rw [T.quotient_eq] at h
  have hsum : Subsingleton (homSpace (piRep (fun _ : Fin T.multiplicity ↦ E)) M) :=
    (homSpacePiSourceEquiv (fun _ : Fin T.multiplicity ↦ E) M).injective.subsingleton
  have hd := finrank_extSpace_transport T.quotientBasis
    (fun i ↦ LinearEquiv.refl k (Fin (b i) → k)) T.subobject.quotient M
  change Module.finrank k (extSpace T.subobject.quotient M) =
    Module.finrank k (extSpace (transport T.quotientBasis T.subobject.quotient) M) at hd
  rw [T.quotient_eq, finrank_extSpace_pi_source] at hd
  have hz : Module.finrank k (extSpace T.subobject.quotient M) = 0 := by
    simpa only [Module.finrank_zero_of_subsingleton, Finset.sum_const_zero] using hd
  exact ⟨h.injective.subsingleton, (Module.finrank_zero_iff (R := k)).mp hz⟩

/-- Restriction along the explicit extension represents vertex evaluation in `Eᗮ`. -/
def homEquiv (hH : Subsingleton (homSpace E M)) (hE : Subsingleton (extSpace E M)) :
    homSpace T.total M ≃ₗ[k] (Fin (b v) → k) := by
  obtain ⟨hQH, hQE⟩ := T.quotient_perpendicular M hH hE
  let _ := hQH
  let _ := hQE
  exact (homRestrictEquivOfPerp T.subobject M).trans (T.baseHomEquiv M)

omit [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] in
/-- The extension is projective inside the perpendicular category. -/
theorem ext_subsingleton [∀ i : Q, Finite (Path v i)]
    [Finite Q] [∀ i j : Q, Finite (i ⟶ j)]
    (hH : Subsingleton (homSpace E M)) (hE : Subsingleton (extSpace E M)) :
    Subsingleton (extSpace T.total M) := by
  obtain ⟨_, hQE⟩ := T.quotient_perpendicular M hH hE
  let _ := hQE
  have hd := finrank_extSpace_transport T.base
    (fun i ↦ LinearEquiv.refl k (Fin (b i) → k)) T.subobject.restrict M
  change Module.finrank k (extSpace T.subobject.restrict M) =
    Module.finrank k (extSpace (transport T.base T.subobject.restrict) M) at hd
  rw [T.base_eq, vertexProjective_ext_finrank_eq_zero] at hd
  let _ := (Module.finrank_zero_iff (R := k)).mp hd
  exact (extRestrictEquivOfPerp T.subobject M).injective.subsingleton

omit [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] in
/-- The universal connecting isomorphism proves that the constructed object lies in `Eᗮ`.
The two vanishing hypotheses refer to the old projective and repeated exceptional object. -/
theorem perpendicular (hH : Subsingleton (homSpace E T.subobject.restrict))
    (hE : Subsingleton (extSpace E T.subobject.quotient)) :
    Subsingleton (homSpace E T.total) ∧ Subsingleton (extSpace E T.total) := by
  let _ := hH
  let _ := hE
  exact universalExtension_perp_of_connecting_bijective T.subobject E T.connecting_bijective

end UniversalProjectiveExtension

/-- Precise remaining construction in blueprint §4.2. This supplies actual extensions,
not an abstract numerical dimension lift. It is not assumed as an assumption. -/
def UniversalProjectiveExtensionsExist (k : Type) [Field k] (Q : Type) [Fintype Q]
    [Quiver.{0} Q] [∀ i j : Q, Fintype (i ⟶ j)] : Prop :=
  ∀ (height : Q → ℕ), IsAcyclicBy height → ∀ (e : Q → ℕ) (E : CoordRep k Q e),
    Module.finrank k (homSpace E E) = 1 → Subsingleton (extSpace E E) →
    (∀ v, Subsingleton (homSpace E (vertexProjective v))) →
    ∀ v, Nonempty (UniversalProjectiveExtension E v)

section Rigidity

variable [IsAlgClosed k] [CharZero k]

/-- The coefficient-one case follows from the already implemented finite trace calculation:
`Ext+1` independent sections cannot fit inside a one-dimensional complete space. -/
theorem stable_rigid_of_one_dimensional_character_ray {a b : Q → ℕ}
    (hDS : DeterminantalSpanning k b) (τ : AIdx a b ≃ VIdx a b)
    (A : CoordRep k Q a) (B : CoordRep k Q b)
    (hB : IsDimensionStable (leftEulerWeight a) B) (hs : schofieldDet τ A B ≠ 0)
    (hray : ∀ M : ℕ, 0 < M →
      Module.finrank k (semiInvariants k b (M • leftEulerWeight a)) = 1) :
    Subsingleton (extSpace B B) := by
  have hs0 : schofieldPolyRight τ A ≠ 0 := by
    intro hz
    apply hs
    rw [← eval_schofieldPolyRight, hz, map_zero]
  obtain ⟨M, p, hM, hp, hind⟩ := exists_independent_stable_ray_sections τ A B hB hs hs0
  let H : MvPolynomial (RepVar b) k →ₗ[k] MvPolynomial (Option (RepVar b)) k :=
    (LinearMap.mulLeft k (MvPolynomial.X none)).comp
      (MvPolynomial.rename (R := k) some).toLinearMap
  have hpind : LinearIndependent k p := LinearIndependent.of_comp H hind.linearIndependent
  let S := semiInvariants k b (M • leftEulerWeight a)
  let _ := hDS.finiteDimensional (M • leftEulerWeight a)
  have hsub : LinearIndependent k (fun i ↦ (⟨p i, hp i⟩ : S)) :=
    LinearIndependent.of_comp S.subtype hpind
  have hdim := hsub.fintype_card_le_finrank
  simp only [Fintype.card_fin, S] at hdim
  rw [hray M hM] at hdim
  apply (Module.finrank_zero_iff (R := k)).mp
  lia

end Rigidity

/-- The integral perpendicular projection `x ↦ x-E(e,x)e`, with no saturation step. -/
def exceptionalProjection (e : Q → ℤ) : (Q → ℤ) →ₗ[ℤ] (Q → ℤ) where
  toFun x := x - eulerForm Q e x • e
  map_add' x y := by
    rw [eulerForm_add_right, add_smul]
    abel
  map_smul' c x := by
    change c • x - eulerForm Q e (c • x) • e = c • (x - eulerForm Q e x • e)
    have hh : eulerForm Q e (c • x) = c * eulerForm Q e x :=
      eulerForm_mul_right c e x
    rw [hh, smul_sub, smul_smul]

/-- Every projected lattice vector is perpendicular to `e`. -/
theorem exceptionalProjection_perpendicular (e x : Q → ℤ) (he : eulerForm Q e e = 1) :
    eulerForm Q e (exceptionalProjection e x) = 0 := by
  change eulerForm Q e (x - (fun i ↦ eulerForm Q e x * e i)) = 0
  have hsub (x y : Q → ℤ) : eulerForm Q e (x - y) =
      eulerForm Q e x - eulerForm Q e y := by
    simp only [eulerForm, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    ring
  rw [hsub, eulerForm_mul_right, he, mul_one, sub_self]

/-- Every integral perpendicular vector is fixed, so the image is the full integer kernel. -/
theorem exceptionalProjection_fixed (e x : Q → ℤ) (hx : eulerForm Q e x = 0) :
    exceptionalProjection e x = x := by
  simp [exceptionalProjection, hx]

end Quiver.RepSpace.Reduction
