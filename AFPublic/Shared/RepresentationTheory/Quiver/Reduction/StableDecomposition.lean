/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.SliceInput
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.Reciprocity
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Tactic
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.ExtVanishing
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.Closed
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.ExtFormulaRight
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# The explicit stable-decomposition input and stable Schur lemma

## Main declarations

* `EffectiveStableDecomposition`: the unproved polystable-decomposition proposition.
* `bijective_of_ne_zero_of_isDimensionStable`: nonzero maps between stable objects are isomorphisms.
* `finrank_homSpace_stable_self`: a stable object's endomorphism space is one-dimensional.
* `finrank_homSpace_stable_family`: Schur's delta for pairwise nonisomorphic stable objects.
* `euler_hom_eq_zero_of_stable`, `circ_pos_of_stable`: effectivity of stable factors.
* `merge_stable_families`: merging dimensions and choosing stable representatives.

Sources: companion `reduction-squarefreeness-of-unit-sections`; King, *Moduli of
representations of finite-dimensional algebras* (1994), Section 3 (Jordan--Hölder equivalence
and closed orbits); Derksen--Weyman, arXiv:math/0608288v2, Theorem 2.3 and
Proposition 3.3(2).
The decomposition proposition is an explicit hypothesis, not a theorem asserted here.
The nonzero-dimension premise is necessary, since the positive zero target has no nonempty
stable decomposition. Schur's lemma below is proved directly in the coordinate model.
Mathlib's categorical Schur lemma does not directly apply to this model.
-/

@[expose] public section

noncomputable section

namespace Quiver.RepSpace.Reduction

variable {Q : Type} [Fintype Q] [Quiver Q] [∀ i j : Q, Fintype (i ⟶ j)]

/-- The DW/King input: a nonzero effective dimension has a polystable representative.
No Schur, connectivity, LR, multiplicity estimate, or Fulton conclusion is included.
The Euler and generic Hom premises spell out positivity without importing a paper module. -/
def EffectiveStableDecomposition (a : Q → ℕ) : Prop :=
  ∀ d : Q → ℕ, d ≠ 0 →
    eulerForm Q (fun v ↦ (a v : ℤ)) (fun v ↦ (d v : ℤ)) = 0 →
    genericHom a d ℂ = 0 →
    ∃ (n : ℕ) (u : Fin n → Q → ℕ) (U : ∀ i, CoordRep ℂ Q (u i))
      (m : Fin n → ℕ),
      0 < n ∧ (∀ i, 0 < m i) ∧ FactorsPairwiseNonisomorphic u U ∧
      (∀ i, IsDimensionStable (leftEulerWeight a) (U i)) ∧
      d = fun v ↦ ∑ i, m i * u i v

section StableSchur

omit [∀ i j : Q, Fintype (i ⟶ j)]

variable {k : Type*} [Field k] {a b : Q → ℕ} {θ : Q → ℤ}
variable {A : CoordRep k Q a} {B : CoordRep k Q b}

/-- Stability implies the weak inequality for every subrepresentation. -/
theorem IsDimensionStable.subrep_weight_nonpos (hA : IsDimensionStable θ A)
    (K : Subrep A) : weight θ (fun v ↦ Module.finrank k (K.carrier v)) ≤ 0 := by
  let d : Q → ℕ := fun v ↦ Module.finrank k (K.carrier v)
  change weight θ d ≤ 0
  by_cases hd : d = 0
  · simp [hd, weight]
  by_cases hda : d = a
  · rw [hda, hA.2.1]
  exact (hA.2.2 d hd hda ⟨K, fun _ ↦ rfl⟩).le

/-- A weight-zero subobject of a stable object has dimension zero or full dimension. -/
theorem IsDimensionStable.subrep_dimension_eq (hA : IsDimensionStable θ A)
    (K : Subrep A) (hw : weight θ (fun v ↦ Module.finrank k (K.carrier v)) = 0) :
    (fun v ↦ Module.finrank k (K.carrier v)) = 0 ∨
      (fun v ↦ Module.finrank k (K.carrier v)) = a := by
  by_cases hd : (fun v ↦ Module.finrank k (K.carrier v)) = 0
  · exact Or.inl hd
  right
  by_contra hda
  have := hA.2.2 _ hd hda ⟨K, fun _ ↦ rfl⟩
  lia

/-- The kernel/image stability argument: a nonzero morphism between stable objects
of the same character is bijective at every vertex. -/
theorem bijective_of_ne_zero_of_isDimensionStable
    (hA : IsDimensionStable θ A) (hB : IsDimensionStable θ B)
    (f : homSpace A B) (hf : f ≠ 0) : ∀ v, Function.Bijective (f.val v) := by
  let K := Subrep.ker f
  let R := Subrep.range f
  have hrank (v : Q) : Module.finrank k (R.carrier v) +
      Module.finrank k (K.carrier v) = a v := by
    change Module.finrank k (LinearMap.range (f.val v)) +
      Module.finrank k (LinearMap.ker (f.val v)) = a v
    simpa using (f.val v).finrank_range_add_finrank_ker
  have hw : weight θ (fun v ↦ Module.finrank k (R.carrier v)) +
      weight θ (fun v ↦ Module.finrank k (K.carrier v)) = 0 := by
    rw [weight, weight, ← Finset.sum_add_distrib]
    simp_rw [← mul_add, ← Nat.cast_add, hrank]
    exact hA.2.1
  have hK := hA.subrep_weight_nonpos K
  have hR := hB.subrep_weight_nonpos R
  have hRne : (fun v ↦ Module.finrank k (R.carrier v)) ≠ 0 := by
    intro h
    apply hf
    apply Subtype.ext
    funext v
    exact LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp (congrFun h v))
  have hKzero : (fun v ↦ Module.finrank k (K.carrier v)) = 0 := by
    rcases hA.subrep_dimension_eq K (by lia) with h | h
    · exact h
    exfalso
    apply hRne
    funext v
    have hv := congrFun h v
    have hr := hrank v
    change Module.finrank k (R.carrier v) = 0
    lia
  have hRfull := (hB.subrep_dimension_eq R (by lia)).resolve_left hRne
  intro v
  constructor
  · apply LinearMap.ker_eq_bot.mp
    exact Submodule.finrank_eq_zero.mp (congrFun hKzero v)
  · apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    have hr := congrFun hRfull v
    change Module.finrank k (R.carrier v) = _
    simpa using hr

/-- Vertexwise bijectivity yields the explicit coordinate isomorphism used by
`FactorsPairwiseNonisomorphic`. -/
theorem exists_equiv_of_ne_zero_of_isDimensionStable
    (hA : IsDimensionStable θ A) (hB : IsDimensionStable θ B)
    (f : homSpace A B) (hf : f ≠ 0) :
    ∃ e : ∀ v, (Fin (a v) → k) ≃ₗ[k] (Fin (b v) → k),
      ∀ v w (c : v ⟶ w),
        (B v w c).comp (e v).toLinearMap = (e w).toLinearMap.comp (A v w c) := by
  exact ⟨fun v ↦ LinearEquiv.ofBijective (f.val v)
    (bijective_of_ne_zero_of_isDimensionStable hA hB f hf v),
    (mem_homSpace A B f.val).mp f.property⟩

/-- The identity morphism in the coordinate Hom space. -/
def homSpaceId (A : CoordRep k Q a) : homSpace A A :=
  ⟨fun _ ↦ LinearMap.id, (mem_homSpace _ _ _).mpr (by intros; simp)⟩

/-- Scalar endomorphisms are all the endomorphisms of a stable representation.
Choose an eigenvalue at a nonzero vertex and apply the kernel/image argument to
`f - c id`; that map cannot be both bijective and have an eigenvector in its kernel. -/
theorem exists_smul_id_of_isDimensionStable [IsAlgClosed k]
    (hA : IsDimensionStable θ A) (f : homSpace A A) :
    ∃ c : k, f = c • homSpaceId A := by
  classical
  obtain ⟨v, hv⟩ : ∃ v, a v ≠ 0 := by
    by_contra! h
    exact hA.1 (funext h)
  let : Nonempty (Fin (a v)) := ⟨⟨0, Nat.pos_of_ne_zero hv⟩⟩
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (f.val v)
  refine ⟨c, ?_⟩
  by_contra hne
  have hg : f - c • homSpaceId A ≠ 0 := sub_ne_zero.mpr hne
  have hi := (bijective_of_ne_zero_of_isDimensionStable hA hA _ hg v).1
  have hk : LinearMap.ker ((f - c • homSpaceId A).val v) = ⊥ :=
    LinearMap.ker_eq_bot.mpr hi
  apply (Module.End.hasEigenvalue_iff.mp hc)
  convert hk using 1
  simp [Module.End.eigenspace_def, homSpaceId, Module.End.one_eq_id]

/-- Schur's lemma on a stable object's endomorphism space. -/
theorem finrank_homSpace_stable_self [IsAlgClosed k]
    (hA : IsDimensionStable θ A) : Module.finrank k (homSpace A A) = 1 := by
  have hid : homSpaceId A ≠ 0 := by
    intro hz
    apply hA.1
    funext v
    have hv : (LinearMap.id : Module.End k (Fin (a v) → k)) = 0 :=
      congrFun (congrArg Subtype.val hz) v
    change a v = 0
    by_contra hn
    let j : Fin (a v) := ⟨0, Nat.pos_of_ne_zero hn⟩
    have hvalue := congrFun (LinearMap.congr_fun hv (Pi.single j (1 : k))) j
    simp at hvalue
  apply (finrank_eq_one_iff_of_ne_zero' (homSpaceId A) hid).mpr
  intro f
  obtain ⟨c, hc⟩ := exists_smul_id_of_isDimensionStable hA f
  exact ⟨c, hc.symm⟩

/-- Schur's off-diagonal vanishing for the stable coordinate family. -/
theorem finrank_homSpace_stable_of_ne {I : Type} (u : I → Q → ℕ)
    (U : ∀ i, CoordRep k Q (u i)) (hstable : ∀ i, IsDimensionStable θ (U i))
    (hnoniso : ∀ i j, i ≠ j →
      ¬ ∃ e : ∀ v, (Fin (u i v) → k) ≃ₗ[k] (Fin (u j v) → k),
        ∀ v w (c : v ⟶ w),
          (U j v w c).comp (e v).toLinearMap = (e w).toLinearMap.comp (U i v w c))
    {i j : I} (hij : i ≠ j) : Module.finrank k (homSpace (U i) (U j)) = 0 := by
  apply Submodule.finrank_eq_zero.mpr
  apply eq_bot_iff.mpr
  intro f hf
  change f = 0
  by_contra hne
  exact hnoniso i j hij (exists_equiv_of_ne_zero_of_isDimensionStable
    (hstable i) (hstable j) ⟨f, hf⟩ (fun he ↦ hne (congrArg Subtype.val he)))

/-- The delta identity required by `RepeatedFactorNumerics.hom_delta`. -/
theorem finrank_homSpace_stable_family {I : Type} (u : I → Q → ℕ)
    (U : ∀ i, CoordRep ℂ Q (u i)) (hstable : ∀ i, IsDimensionStable θ (U i))
    (hnoniso : FactorsPairwiseNonisomorphic u U) :
    letI : DecidableEq I := Classical.decEq I
    ∀ i j, (Module.finrank ℂ (homSpace (U i) (U j)) : ℤ) =
      if i = j then 1 else 0 := by
  classical
  intro i j
  split_ifs with hij
  · subst j
    simp [finrank_homSpace_stable_self (hstable i)]
  · simp [finrank_homSpace_stable_of_ne u U hstable hnoniso hij]

end StableSchur

/-- Evaluation of the left Euler character is the Euler pairing. -/
theorem weight_leftEulerWeight (a d : Q → ℕ) :
    weight (leftEulerWeight a) d =
      eulerForm Q (fun v ↦ (a v : ℤ)) (fun v ↦ (d v : ℤ)) := by
  classical
  have hw : leftEulerWeight a = coordLeftEulerWeight a := by
    funext v
    exact (coordLeftEulerWeight_eq_eulerForm a v).symm
  rw [hw, weight_coordLeftEulerWeight]

/-- A stable object for the left Euler character gives a perpendicular dimension pair.
Schofield's target-quotient criterion proves this without the converse of King's GIT theorem. -/
theorem euler_hom_eq_zero_of_stable {a d : Q → ℕ} (U : CoordRep ℂ Q d)
    (hU : IsDimensionStable (leftEulerWeight a) U) :
    eulerForm Q (fun v ↦ (a v : ℤ)) (fun v ↦ (d v : ℤ)) = 0 ∧
      genericHom a d ℂ = 0 := by
  have hE : eulerForm Q (fun v ↦ (a v : ℤ)) (fun v ↦ (d v : ℤ)) = 0 := by
    rw [← weight_leftEulerWeight]
    exact hU.2.1
  have hExt : genericExt a d ℂ = 0 := by
    apply genericExt_eq_zero_of_generalSub_quotient_nonneg
    intro ε hε
    obtain ⟨K, hK⟩ := hε.forall_hasSubrepOfDim U
    have hw : weight (leftEulerWeight a) ε ≤ 0 := by
      simpa only [hK] using hU.subrep_weight_nonpos K
    have heq : weight (leftEulerWeight a) (d - ε) =
        weight (leftEulerWeight a) d - weight (leftEulerWeight a) ε := by
      simp only [weight, Pi.sub_apply, Nat.cast_sub (hε.le _), mul_sub,
        Finset.sum_sub_distrib]
    rw [← weight_leftEulerWeight, heq, hU.2.1]
    lia
  have he := genericHom_sub_genericExt a d ℂ
  exact ⟨hE, by lia⟩

/-- Perpendicular dimensions are effective under determinantal spanning. -/
theorem circ_pos_of_euler_hom_eq_zero {a d : Q → ℕ} (hDS : DeterminantalSpanning ℂ a)
    (hE : eulerForm Q (fun v ↦ (a v : ℤ)) (fun v ↦ (d v : ℤ)) = 0)
    (hH : genericHom a d ℂ = 0) : 0 < circ ℂ a d := by
  classical
  have hc := card_VIdx_sub_card_AIdx (d := a) (e := d)
  let τ : AIdx a d ≃ VIdx a d := Fintype.equivOfCardEq (by lia)
  exact (circ_pos_iff hDS τ).mpr hH

/-- In particular, every stable factor is effective; no extra field is added to B2. -/
theorem circ_pos_of_stable {a d : Q → ℕ} (hDS : DeterminantalSpanning ℂ a)
    (U : CoordRep ℂ Q d) (hU : IsDimensionStable (leftEulerWeight a) U) :
    0 < circ ℂ a d := by
  obtain ⟨hE, hH⟩ := euler_hom_eq_zero_of_stable U hU
  exact circ_pos_of_euler_hom_eq_zero hDS hE hH

/-- A stable finite family with positive multiplicities, after merging equal dimensions. -/
structure StableMultiplicityFamily (a b : Q → ℕ) where
  Index : Type
  indexFintype : Fintype Index
  u : Index → Q → ℕ
  U : ∀ i, CoordRep ℂ Q (u i)
  m : Index → ℕ
  positive : ∀ i, 0 < m i
  stable : ∀ i, IsDimensionStable (leftEulerWeight a) (U i)
  nonisomorphic : FactorsPairwiseNonisomorphic u U
  total : letI := indexFintype
    b = fun v ↦ ∑ i, m i * u i v
  repeated : ∃ i, 2 ≤ m i

/-- Equal-dimensional stable factors can all be replaced by a single stable representative.
The companion explicitly allows this replacement, including when nonisomorphic factors
originally have the same dimension. Multiplicities are summed over the dimension fibers. -/
theorem merge_stable_families {I : Type} [Fintype I] {a b : Q → ℕ}
    (u : I → Q → ℕ) (U : ∀ i, CoordRep ℂ Q (u i)) (m : I → ℕ)
    (hm : ∀ i, 0 < m i) (hU : ∀ i, IsDimensionStable (leftEulerWeight a) (U i))
    (htotal : b = fun v ↦ ∑ i, m i * u i v) (hrepeated : ∃ i, 2 ≤ m i) :
    Nonempty (StableMultiplicityFamily a b) := by
  classical
  let s : Finset (Q → ℕ) := Finset.univ.image u
  let J := {d // d ∈ s}
  have hj : ∀ j : J, ∃ i : I, u i = j.val := by
    intro j
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp j.property
    exact ⟨i, hi⟩
  have hv : ∀ j : J, ∃ V : CoordRep ℂ Q j.val,
      IsDimensionStable (leftEulerWeight a) V := by
    rintro ⟨d, hd⟩
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hd
    exact ⟨U i, hU i⟩
  let V := fun j : J ↦ (hv j).choose
  let n := fun j : J ↦ ∑ i : I, if u i = j.val then m i else 0
  have hn (j : J) : 0 < n j := by
    obtain ⟨i, hi⟩ := hj j
    have hle := Finset.single_le_sum (s := Finset.univ)
      (f := fun i ↦ if u i = j.val then m i else 0)
      (fun i _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    have hmi := hm i
    simp only [hi, ite_true] at hle
    exact lt_of_lt_of_le hmi hle
  have hsum (v : Q) : (∑ j : J, n j * j.val v) = ∑ i, m i * u i v := by
    simp only [n, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    let j : J := ⟨u i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
    rw [Finset.sum_eq_single j]
    · simp [j]
    · intro j' _ hne
      have hu : u i ≠ j'.val := by
        intro he
        exact hne (Subtype.ext he.symm)
      simp [hu]
    · simp
  refine ⟨{
    Index := J
    indexFintype := inferInstance
    u := fun j ↦ j.val
    U := V
    m := n
    positive := hn
    stable := fun j ↦ (hv j).choose_spec
    nonisomorphic := ?_
    total := ?_
    repeated := ?_ }⟩
  · intro i j hij ⟨e, _⟩
    apply hij
    apply Subtype.ext
    funext v
    simpa using (e v).finrank_eq
  · rw [htotal]
    exact funext fun v ↦ (hsum v).symm
  · obtain ⟨i, hi⟩ := hrepeated
    let j : J := ⟨u i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
    refine ⟨j, hi.trans ?_⟩
    have hle := Finset.single_le_sum (s := Finset.univ)
      (f := fun i ↦ if u i = j.val then m i else 0)
      (fun i _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    simpa only [j, ite_true] using hle

end Quiver.RepSpace.Reduction
