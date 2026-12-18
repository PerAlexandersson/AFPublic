/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.FintypeOpposite

import AFPublic.Shared.RepresentationTheory.Quiver.FixedDivisor.Reduction

public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.RepeatedAssembly
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.ExtVanishing
import Mathlib.Tactic
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.InjectiveStabilization
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableDecomposition
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! # Effective stable decompositions by finite-length recursion -/

@[expose] public section

noncomputable section

namespace Quiver.RepSpace.Reduction

variable {Q : Type} [Fintype Q] [Quiver Q]
variable {k : Type} [Field k]

section VertexSpaces

variable {V W : Q → Type}
variable [∀ v, AddCommGroup (V v)] [∀ v, Module k (V v)]
variable [∀ v, AddCommGroup (W v)] [∀ v, Module k (W v)]
variable {A : RepSpace k Q V} {B : RepSpace k Q W} {θ : Q → ℤ}

/-- Semistability is preserved by a change of vertex bases. -/
theorem isSemistable_transport (hA : IsSemistable θ A)
    (s : ∀ v, V v ≃ₗ[k] W v) : IsSemistable θ (transport s A) := by
  apply IsSemistable.of_injective hA
    (f := ⟨fun v ↦ (s v).symm.toLinearMap, (mem_homSpace _ _ _).mpr ?_⟩)
    (fun v ↦ (s v).symm.injective)
  intro v w a
  ext x
  simp [transport, LinearMap.comp_apply]

variable [∀ v, FiniteDimensional k (V v)]

/-- Quotient semistability follows by pulling subrepresentations back to the source.
The definition of `IsSemistable` only records inequalities, so total weight zero
of the ambient representation is not needed here. -/
theorem Subrep.isSemistable_quotient_of_weight_zero (hA : IsSemistable θ A)
    (K : Subrep A) (hK : weight θ (fun v ↦ Module.finrank k (K.carrier v)) = 0) :
    IsSemistable θ K.quotient := by
  intro L
  let P := L.comap K.projection
  have hd (v : Q) : Module.finrank k (P.carrier v) =
      Module.finrank k (K.carrier v) + Module.finrank k (L.carrier v) := by
    have h₁ := (P.carrier v).finrank_quotient_add_finrank
    have h₂ := (K.carrier v).finrank_quotient_add_finrank
    have h₃ := (L.carrier v).finrank_quotient_add_finrank
    have hq := L.finrank_quotient_comap_of_surjective K.projection
      (fun w ↦ (K.carrier w).mkQ_surjective) v
    change Module.finrank k (V v ⧸ P.carrier v) = _ at hq
    rw [hq] at h₁
    lia
  have hw : weight θ (fun v ↦ Module.finrank k (P.carrier v)) =
      weight θ (fun v ↦ Module.finrank k (K.carrier v)) +
        weight θ (fun v ↦ Module.finrank k (L.carrier v)) := by
    simp only [weight, hd, Nat.cast_add, mul_add, Finset.sum_add_distrib]
  have hP := hA P
  rw [hw, hK, zero_add] at hP
  exact hP

end VertexSpaces

variable {a d : Q → ℕ} {θ : Q → ℤ}

/-- The target version of the easy perpendicularity criterion. -/
theorem isSemistable_left_of_perp [∀ i j : Q, Fintype (i ⟶ j)]
    (A : CoordRep k Q a) (B : CoordRep k Q d)
    (hH : homSpace A B = ⊥) (hE : Subsingleton (extSpace A B)) :
    IsSemistable (leftEulerWeight a) B := by
  have htotal : eulerForm Q (fun v ↦ (a v : ℤ)) (fun v ↦ (d v : ℤ)) = 0 := by
    let := hE
    have he := finrank_homSpace_sub_finrank_extSpace A B
    rw [hH, finrank_bot, Module.finrank_zero_of_subsingleton] at he
    simpa using he.symm
  intro K
  let := subsingleton_extSpace_quotient hE K
  have he := finrank_homSpace_sub_finrank_extSpace A K.quotient
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin,
    Module.finrank_zero_of_subsingleton, Nat.cast_zero, sub_zero] at he
  have hdim (v : Q) : (Module.finrank k (K.carrier v) : ℤ) +
      Module.finrank k ((Fin (d v) → k) ⧸ K.carrier v) = d v := by
    exact_mod_cast (by simpa [add_comm] using
      (K.carrier v).finrank_quotient_add_finrank)
  have hsum : eulerForm Q (fun v ↦ (a v : ℤ))
      (fun v ↦ (Module.finrank k (K.carrier v) : ℤ)) +
      eulerForm Q (fun v ↦ (a v : ℤ))
        (fun v ↦ (Module.finrank k ((Fin (d v) → k) ⧸ K.carrier v) : ℤ)) = 0 := by
    have hadd : ∀ x y : Q → ℤ, eulerForm Q (fun v ↦ (a v : ℤ)) x +
        eulerForm Q (fun v ↦ (a v : ℤ)) y =
          eulerForm Q (fun v ↦ (a v : ℤ)) (x + y) := by
      intros
      simp only [eulerForm, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      ring
    rw [hadd]
    convert htotal using 2
    funext v
    exact hdim v
  rw [weight_leftEulerWeight]
  have hn := Int.natCast_nonneg (Module.finrank k (homSpace A K.quotient))
  lia

/-- Failure of stability supplies a nonzero proper subrepresentation of weight zero. -/
theorem exists_proper_weight_zero_subrep_of_not_stable (U : CoordRep k Q d)
    (hd : d ≠ 0) (hss : IsSemistable θ U) (htotal : weight θ d = 0)
    (hnot : ¬ IsDimensionStable θ U) :
    ∃ K : Subrep U,
      (fun v ↦ Module.finrank k (K.carrier v)) ≠ 0 ∧
      (fun v ↦ Module.finrank k (K.carrier v)) ≠ d ∧
      weight θ (fun v ↦ Module.finrank k (K.carrier v)) = 0 := by
  have hfail : ¬ ∀ e : Q → ℕ, e ≠ 0 → e ≠ d →
      HasSubrepOfDim U e → weight θ e < 0 := fun h ↦ hnot ⟨hd, htotal, h⟩
  push Not at hfail
  obtain ⟨e, he0, hed, ⟨K, hK⟩, hw⟩ := hfail
  refine ⟨K, ?_, ?_, ?_⟩
  · simpa only [hK] using he0
  · simpa only [hK] using hed
  · have hs : weight θ e ≤ 0 := by simpa only [hK] using hss K
    simpa only [hK] using (show weight θ e = 0 by lia)

/-- Coordinate model for a finite-dimensional representation. -/
def coordinateModel {V : Q → Type} [∀ v, AddCommGroup (V v)] [∀ v, Module k (V v)]
    [∀ v, FiniteDimensional k (V v)] (A : RepSpace k Q V) :
    CoordRep k Q (fun v ↦ Module.finrank k (V v)) :=
  transport (fun v ↦ LinearEquiv.ofFinrankEq (V v)
    (Fin (Module.finrank k (V v)) → k) (by simp)) A

/-- The coordinate model preserves the subrepresentation inequalities. -/
theorem isSemistable_coordinateModel {V : Q → Type}
    [∀ v, AddCommGroup (V v)] [∀ v, Module k (V v)]
    [∀ v, FiniteDimensional k (V v)] {A : RepSpace k Q V}
    (hA : IsSemistable θ A) : IsSemistable θ (coordinateModel A) :=
  isSemistable_transport hA _

/-- A finite family of stable factors; multiplicities have not yet been merged. -/
def StableFactorization (θ : Q → ℤ) (d : Q → ℕ) : Prop :=
  ∃ (n : ℕ) (u : Fin n → Q → ℕ) (U : ∀ i, CoordRep k Q (u i)),
    (∀ i, IsDimensionStable θ (U i)) ∧ d = fun v ↦ ∑ i, u i v

/-- Concatenation of two finite stable families. -/
theorem StableFactorization.add {b c : Q → ℕ}
    (hb : StableFactorization (k := k) θ b) (hc : StableFactorization (k := k) θ c) :
    StableFactorization (k := k) θ (b + c) := by
  classical
  obtain ⟨n, u, U, hu, hb⟩ := hb
  obtain ⟨m, v, V, hv, hc⟩ := hc
  let I := Fin n ⊕ Fin m
  let w : I → Q → ℕ := Sum.elim u v
  let W : ∀ i, CoordRep k Q (w i) := fun i ↦ Sum.casesOn i U V
  let e := (Fintype.equivFin I).symm
  refine ⟨Fintype.card I, fun i ↦ w (e i), fun i ↦ W (e i), ?_, ?_⟩
  · intro i
    beta_reduce
    rcases e i with j | j
    exacts [hu j, hv j]
  · funext x
    have he := e.sum_comp (fun i ↦ w i x)
    simpa [I, w, hb, hc, Fintype.sum_sum_type] using he.symm

/-- Finite-length recursion: stable factors of a semistable representation of weight zero. -/
theorem exists_stable_factorization (U : CoordRep k Q d)
    (hss : IsSemistable θ U) (htotal : weight θ d = 0) :
    StableFactorization (k := k) θ d := by
  classical
  induction hn : ∑ v, d v using Nat.strong_induction_on generalizing d with
  | ind n ih =>
    by_cases hd : d = 0
    · exact ⟨0, Fin.elim0, (fun i ↦ Fin.elim0 i), (fun i ↦ Fin.elim0 i),
        by funext v; simpa using congrFun hd v⟩
    by_cases hstable : IsDimensionStable θ U
    · exact ⟨1, fun _ ↦ d, fun _ ↦ U, fun _ ↦ hstable, by funext v; simp⟩
    obtain ⟨K, hK0, hKd, hKw⟩ :=
      exists_proper_weight_zero_subrep_of_not_stable U hd hss htotal hstable
    let b : Q → ℕ := fun v ↦ Module.finrank k (K.carrier v)
    let c : Q → ℕ := fun v ↦ Module.finrank k ((Fin (d v) → k) ⧸ K.carrier v)
    have hdim (v : Q) : c v + b v = d v := by
      simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using
        (K.carrier v).finrank_quotient_add_finrank
    have hble (v : Q) : b v ≤ d v := by have := hdim v; lia
    have hclt : (∑ v, c v) < ∑ v, d v := by
      apply Finset.sum_lt_sum (fun v _ ↦ by have := hdim v; lia)
      obtain ⟨v, hv⟩ := Function.ne_iff.mp hK0
      exact ⟨v, Finset.mem_univ _, by have := hdim v; change b v ≠ 0 at hv; lia⟩
    have hblt : (∑ v, b v) < ∑ v, d v := by
      apply Finset.sum_lt_sum (fun v _ ↦ hble v)
      obtain ⟨v, hv⟩ := Function.ne_iff.mp hKd
      exact ⟨v, Finset.mem_univ _, lt_of_le_of_ne (hble v) hv⟩
    have hcw : weight θ c = 0 := by
      have hw : weight θ c + weight θ b = weight θ d := by
        simp only [weight, ← Finset.sum_add_distrib, ← mul_add, ← Nat.cast_add, hdim]
      change weight θ b = 0 at hKw
      lia
    have hb := ih _ (hblt.trans_eq hn) (coordinateModel K.restrict)
      (isSemistable_coordinateModel (IsSemistable.restrict hss K)) hKw rfl
    have hc := ih _ (hclt.trans_eq hn) (coordinateModel K.quotient)
      (isSemistable_coordinateModel
        (Subrep.isSemistable_quotient_of_weight_zero hss K hKw)) hcw rfl
    have hbc : b + c = d := funext fun v ↦ by have := hdim v; change b v + c v = d v; lia
    change StableFactorization (k := k) θ b at hb
    change StableFactorization (k := k) θ c at hc
    rw [← hbc]
    exact hb.add hc

/-- A perpendicular generic dimension pair has a semistable target of weight zero. -/
theorem exists_semistable_left_of_genericHom_zero [∀ i j : Q, Fintype (i ⟶ j)]
    [Infinite k]
    (hE : eulerForm Q (fun v ↦ (a v : ℤ)) (fun v ↦ (d v : ℤ)) = 0)
    (hH : genericHom a d k = 0) :
    ∃ U : CoordRep k Q d, IsSemistable (leftEulerWeight a) U ∧
      weight (leftEulerWeight a) d = 0 := by
  have he := genericHom_sub_genericExt a d k
  have hExt : genericExt a d k = 0 := by lia
  obtain ⟨A, U, hA, hU⟩ := exists_pair_finrank_homSpace_extSpace_eq a d k
  have hhom : homSpace A U = ⊥ := Submodule.finrank_eq_zero.mp (hA.trans hH)
  have hext : Subsingleton (extSpace A U) :=
    (Module.finrank_zero_iff (R := k)).mp (hU.trans hExt)
  exact ⟨U, isSemistable_left_of_perp A U hhom hext, by rwa [weight_leftEulerWeight]⟩

/-- Merge a nonempty stable family by its dimension vectors. Distinct selected dimensions
cannot be isomorphic, even if the original family had nonisomorphic factors of equal dimension. -/
theorem merge_stable_families_general [∀ i j : Q, Fintype (i ⟶ j)]
    {I : Type} [Fintype I] [Nonempty I]
    {a b : Q → ℕ} (u : I → Q → ℕ) (U : ∀ i, CoordRep ℂ Q (u i)) (m : I → ℕ)
    (hm : ∀ i, 0 < m i) (hU : ∀ i, IsDimensionStable (leftEulerWeight a) (U i))
    (htotal : b = fun v ↦ ∑ i, m i * u i v) :
    ∃ (n : ℕ) (u : Fin n → Q → ℕ) (U : ∀ i, CoordRep ℂ Q (u i))
      (m : Fin n → ℕ),
      0 < n ∧ (∀ i, 0 < m i) ∧ FactorsPairwiseNonisomorphic u U ∧
      (∀ i, IsDimensionStable (leftEulerWeight a) (U i)) ∧
      b = fun v ↦ ∑ i, m i * u i v := by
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
    simp only [hi, ite_true] at hle
    exact (hm i).trans_le hle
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
  have hJ : Nonempty J := ⟨⟨u (Classical.arbitrary I),
    Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩⟩⟩
  let e := (Fintype.equivFin J).symm
  refine ⟨Fintype.card J, fun i ↦ (e i).val, fun i ↦ V (e i), fun i ↦ n (e i),
    Fintype.card_pos_iff.mpr hJ, fun i ↦ hn (e i), ?_, fun i ↦ (hv (e i)).choose_spec, ?_⟩
  · intro i j hij ⟨f, _⟩
    apply hij
    apply e.injective
    apply Subtype.ext
    funext v
    simpa using (f v).finrank_eq
  · funext v
    change b v = ∑ i, (fun j : J ↦ n j * j.val v) (e i)
    exact (congrFun htotal v).trans ((hsum v).symm.trans
      (e.sum_comp (fun j : J ↦ n j * j.val v)).symm)

/-- The effective stable-decomposition input is an elementary finite-length theorem.
In particular no determinantal spanning, acyclicity, or GIT hypothesis is needed. -/
theorem effectiveStableDecomposition_of_genericHom_zero
    [∀ i j : Q, Fintype (i ⟶ j)] (a : Q → ℕ) : EffectiveStableDecomposition a := by
  intro d hd hE hH
  obtain ⟨U, hU, hw⟩ := exists_semistable_left_of_genericHom_zero (k := ℂ) hE hH
  obtain ⟨n, u, V, hV, ht⟩ := exists_stable_factorization U hU hw
  have hn : 0 < n := by
    rw [Nat.pos_iff_ne_zero]
    rintro rfl
    exact hd (funext fun v ↦ by simpa using congrFun ht v)
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact merge_stable_families_general u V (fun _ ↦ 1) (fun _ ↦ by decide) hV
    (by simpa only [one_mul] using ht)

/-- Repeated numerics with the elementary decomposition theorem substituted for the old input. -/
theorem squaredFactorHasRepeatedNumerics_of_reciprocalFulton
    [∀ i j : Q, Fintype (i ⟶ j)] {a b : Q → ℕ}
    {height : Q → ℕ} (hQ : IsAcyclicBy height)
    (hDS : DeterminantalSpanning ℂ a) (ha : ∀ v, 0 < a v)
    (hgcd : ∀ p : MvPolynomial (RepVar a) ℂ, Irreducible p →
      ∃ s ∈ semiInvariants ℂ a (eulerWeightRight b), ¬ p ∣ s)
    (hstable : ∃ B : CoordRep ℂ Q b, IsDimensionStable (leftEulerWeight a) B)
    (hLR : HasReciprocalLRSubpairRealizations a)
    (hFulton : ∀ d : Q → ℕ, ReciprocalFultonAt (k := ℂ) a d) :
    SquaredFactorHasRepeatedNumerics a b :=
  squaredFactorHasRepeatedNumerics_of_stableDecomposition hQ hDS ha hgcd hstable
    hLR (effectiveStableDecomposition_of_genericHom_zero a) hFulton

/-- P4 repeated numerics with both span comparison and effective stable decomposition proved.
Only the original existential spanning and LR-realization inputs remain. -/
theorem squaredFactorHasRepeatedNumerics_of_determinantalSpanning_acyclic
    [∀ i j : Q, Fintype (i ⟶ j)] {a b : Q → ℕ}
    {height : Q → ℕ} (hQ : IsAcyclicBy height)
    (hD : ∀ d : Q → ℕ, DeterminantalSpanning ℂ d)
    (hDop : ∀ d : Qᵒᵖ → ℕ, DeterminantalSpanning ℂ d)
    (ha : ∀ v, 0 < a v)
    (hgcd : ∀ p : MvPolynomial (RepVar a) ℂ, Irreducible p →
      ∃ s ∈ semiInvariants ℂ a (eulerWeightRight b), ¬ p ∣ s)
    (hstable : ∃ B : CoordRep ℂ Q b, IsDimensionStable (leftEulerWeight a) B)
    (hLR : HasReciprocalLRSubpairRealizations a) : SquaredFactorHasRepeatedNumerics a b :=
  squaredFactorHasRepeatedNumerics_of_reciprocalFulton hQ (hD a) ha hgcd hstable hLR
    (fun d ↦ reciprocalFultonAt_of_determinantalSpanning_acyclic hQ hD hDop a d)

/-- The large-degree obstruction with both formerly explicit inputs discharged. -/
theorem no_squared_factor_of_large_degree_of_determinantalSpanning_acyclic
    [∀ i j : Q, Fintype (i ⟶ j)]
    {a b : Q → ℕ} {D : ℕ} {height : Q → ℕ} (hQ : IsAcyclicBy height)
    (hD : ∀ d : Q → ℕ, DeterminantalSpanning ℂ d)
    (hDop : ∀ d : Qᵒᵖ → ℕ, DeterminantalSpanning ℂ d)
    (ha : ∀ v, 0 < a v)
    (hgcd : ∀ p : MvPolynomial (RepVar a) ℂ, Irreducible p →
      ∃ s ∈ semiInvariants ℂ a (eulerWeightRight b), ¬ p ∣ s)
    (hstable : ∃ B : CoordRep ℂ Q b, IsDimensionStable (leftEulerWeight a) B)
    (hLR : HasReciprocalLRSubpairRealizations a)
    (hslice : localQuiver_cycleDimension_le_lrDim (Q := Q))
    (hsmall : SmallerLRDegreeBound (circ ℂ a b) D)
    (hq : eulerForm Q (fun v ↦ (b v : ℤ)) (fun v ↦ (b v : ℤ)) < 0)
    (hlarge : 1 + ((circ ℂ a b : ℤ) - 1) ^ 2 * ((D : ℤ) - 1) <
      1 - eulerForm Q (fun v ↦ (b v : ℤ)) (fun v ↦ (b v : ℤ))) :
    ∀ s ∈ semiInvariants ℂ a (eulerWeightRight b), s ≠ 0 →
      ∀ f : MvPolynomial (RepVar a) ℂ, ¬ IsUnit f → ¬ f ^ 2 ∣ s :=
  no_squared_factor_of_large_degree hslice
    (squaredFactorHasRepeatedNumerics_of_determinantalSpanning_acyclic hQ hD hDop ha hgcd
      hstable hLR) hsmall hq hlarge

end Quiver.RepSpace.Reduction
