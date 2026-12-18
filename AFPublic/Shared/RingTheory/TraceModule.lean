/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.RingTheory.Derivation.Lie
public import Mathlib.RingTheory.Nilpotent.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
public import Mathlib.RingTheory.Noetherian.Basic
public import AFPublic.Shared.RingTheory.Derivation.StableIdeal
public import Mathlib.LinearAlgebra.Alternating.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Finsupp.Defs
public import Mathlib.LinearAlgebra.Quotient.Defs
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-! # Formal derivatives and differential presentations -/

@[expose] public section

noncomputable section

namespace DifferentialModule

universe u v

variable {K : Type*} [Field K] {ι J : Type*}

/-- The free space on formal derivatives of generators. -/
abbrev Free (K : Type*) [Field K] (ι J : Type*) := (J × (ι →₀ ℕ)) →₀ K

/-- Add one formal derivative in direction `i`. -/
def shift (i : ι) : Free K ι J →+ Free K ι J :=
  Finsupp.mapDomain.addMonoidHom fun a ↦ (a.1, a.2 + Finsupp.single i 1)

/-- Apply a coefficient derivation and increment the formal derivative index. -/
def connection (δ : ι → Derivation ℤ K K) (i : ι) : Free K ι J →+ Free K ι J :=
  Finsupp.mapRange.addMonoidHom (δ i).toLinearMap.toAddMonoidHom + shift i

@[simp] theorem connection_single (δ : ι → Derivation ℤ K K) (i : ι)
    (a : J × (ι →₀ ℕ)) (c : K) :
    connection δ i (Finsupp.single a c) =
      Finsupp.single a (δ i c) +
        Finsupp.single (a.1, a.2 + Finsupp.single i 1) c := by
  simp [connection, shift]

/-- A connection differentiates scalars; it is not a `K`-linear endomorphism. -/
theorem connection_smul (δ : ι → Derivation ℤ K K) (i : ι) (c : K) (f : Free K ι J) :
    connection δ i (c • f) = δ i c • f + c • connection δ i f := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [smul_add, map_add, hf, hg]; abel
  | single a b =>
    simp only [Finsupp.smul_single, smul_eq_mul, connection_single,
      Derivation.leibniz, Finsupp.single_add, smul_add]
    simp only [mul_comm]
    abel

/-- Commuting derivations induce commuting connections on the free module. -/
theorem connection_commute (δ : ι → Derivation ℤ K K)
    (hδ : ∀ i j c, δ i (δ j c) = δ j (δ i c)) (i j : ι) :
    Function.Commute (connection δ i : Free K ι J → Free K ι J) (connection δ j) := by
  have h : (connection δ i : Free K ι J →+ Free K ι J).comp (connection δ j) =
      (connection δ j).comp (connection δ i) := by
    apply Finsupp.addHom_ext
    intro a c
    simp only [AddMonoidHom.comp_apply, connection_single, map_add, hδ]
    simp only [add_comm, add_left_comm]
  exact fun f ↦ DFunLike.congr_fun h f

/-- A subspace stable under all connections. -/
def IsStable (δ : ι → Derivation ℤ K K) (N : Submodule K (Free K ι J)) : Prop :=
  ∀ i f, f ∈ N → connection δ i f ∈ N

/-- The intersection of all stable subspaces containing the given relations. -/
def differentialClosure (δ : ι → Derivation ℤ K K) (R : Set (Free K ι J)) :
    Submodule K (Free K ι J) :=
  sInf {N | R ⊆ N ∧ IsStable δ N}

/-- Every relation belongs to its differential closure. -/
theorem subset_differentialClosure (δ : ι → Derivation ℤ K K) (R : Set (Free K ι J)) :
    R ⊆ differentialClosure δ R :=
  fun _ hf ↦ Submodule.mem_sInf.mpr fun _ hN ↦ hN.1 hf

/-- Minimality of differential closure. -/
theorem differentialClosure_le (δ : ι → Derivation ℤ K K) (R : Set (Free K ι J))
    (N : Submodule K (Free K ι J)) (hR : R ⊆ N) (hN : IsStable δ N) :
    differentialClosure δ R ≤ N :=
  sInf_le ⟨hR, hN⟩

/-- Differential closure is stable under every connection. -/
theorem differentialClosure_stable (δ : ι → Derivation ℤ K K) (R : Set (Free K ι J)) :
    IsStable δ (differentialClosure δ R) := fun i _ hf ↦
  Submodule.mem_sInf.mpr fun N hN ↦ hN.2 i _ ((Submodule.mem_sInf.mp hf) N hN)

/-- Only the linear span of the initial relations matters. -/
theorem differentialClosure_span (δ : ι → Derivation ℤ K K) (R : Set (Free K ι J)) :
    differentialClosure δ (Submodule.span K R : Set (Free K ι J)) =
      differentialClosure δ R := by
  apply le_antisymm
  · exact differentialClosure_le δ _ _
      (Submodule.span_le.mpr (subset_differentialClosure δ R))
      (differentialClosure_stable δ R)
  · exact differentialClosure_le δ _ _
      (fun f hf ↦ subset_differentialClosure δ _ (Submodule.subset_span hf))
      (differentialClosure_stable δ _)

/-- The differential module presented by `R`, as a genuine vector-space quotient. -/
abbrev Presented (δ : ι → Derivation ℤ K K) (R : Set (Free K ι J)) :=
  Free K ι J ⧸ differentialClosure δ R

/-- Iteration along a word of derivative directions. Commutation is not needed to
construct differential closure. -/
def prolong (δ : ι → Derivation ℤ K K) : List ι → Free K ι J →+ Free K ι J
  | [] => AddMonoidHom.id _
  | i :: w => (connection δ i).comp (prolong δ w)

/-- Differential closure is the linear span of all finite prolongations of relations. -/
theorem differentialClosure_eq_span_prolong (δ : ι → Derivation ℤ K K)
    (R : Set (Free K ι J)) :
    differentialClosure δ R = Submodule.span K
      {f | ∃ w : List ι, ∃ r ∈ R, f = prolong δ w r} := by
  apply le_antisymm
  · apply differentialClosure_le
    · intro r hr
      exact Submodule.subset_span ⟨[], r, hr, rfl⟩
    · intro i f hf
      induction hf using Submodule.span_induction with
      | mem f hf =>
        obtain ⟨w, r, hr, rfl⟩ := hf
        exact Submodule.subset_span ⟨i :: w, r, hr, rfl⟩
      | zero => simpa only [map_zero] using Submodule.zero_mem _
      | add f g _ _ hf hg =>
        simpa only [map_add] using Submodule.add_mem _ hf hg
      | smul c f hf hdf =>
        rw [connection_smul]
        exact Submodule.add_mem _ (Submodule.smul_mem _ _ hf) (Submodule.smul_mem _ _ hdf)
  · apply Submodule.span_le.mpr
    rintro f ⟨w, r, hr, rfl⟩
    induction w with
    | nil => exact subset_differentialClosure δ R hr
    | cons i w ih => exact differentialClosure_stable δ R i _ ih

/-- Connections descend through the actual additive quotient. -/
def quotientConnection (δ : ι → Derivation ℤ K K) (N : Submodule K (Free K ι J))
    (hN : IsStable δ N) (i : ι) : (Free K ι J ⧸ N) →+ (Free K ι J ⧸ N) :=
  QuotientAddGroup.map N.toAddSubgroup N.toAddSubgroup (connection δ i)
    (fun f hf ↦ hN i f hf)

@[simp] theorem quotientConnection_mk (δ : ι → Derivation ℤ K K)
    (N : Submodule K (Free K ι J)) (hN : IsStable δ N) (i : ι) (f : Free K ι J) :
    quotientConnection δ N hN i (Submodule.Quotient.mk f) =
      Submodule.Quotient.mk (connection δ i f) := rfl

section Intersections

variable {E Λ : Type*} [AddCommGroup E] [Module K E]

/-- Intersection over a finite label set. -/
def finiteIntersection (L : Λ → Submodule K E) (S : Finset Λ) : Submodule K E :=
  ⨅ i : S, L i.val

/-- Enlarging the label set shrinks its intersection. -/
theorem finiteIntersection_antitone (L : Λ → Submodule K E) {S T : Finset Λ}
    (h : S ⊆ T) : finiteIntersection L T ≤ finiteIntersection L S := by
  intro x hx
  simp only [finiteIntersection, Submodule.mem_iInf] at hx ⊢
  exact fun i ↦ hx ⟨i.val, h i.property⟩

private theorem iInf_le_finiteIntersection (L : Λ → Submodule K E) (S : Finset Λ) :
    (⨅ i, L i) ≤ finiteIntersection L S := fun x hx ↦ by
  simp only [finiteIntersection, Submodule.mem_iInf] at hx ⊢
  exact fun i ↦ hx i.val

/-- In a cardinality-symmetric intersection family, one equal consecutive dimension
forces the entire intersection. This is the plateau argument in the trace blueprint. -/
theorem finiteIntersection_eq_total_of_plateau [FiniteDimensional K E] [DecidableEq Λ]
    (L : Λ → Submodule K E)
    (hsym : ∀ S T : Finset Λ, S.card = T.card →
      Module.finrank K (finiteIntersection L S) =
        Module.finrank K (finiteIntersection L T))
    (S : Finset Λ) (j : Λ) (hj : j ∉ S)
    (hplateau : Module.finrank K (finiteIntersection L (insert j S)) =
      Module.finrank K (finiteIntersection L S)) :
    finiteIntersection L S = ⨅ i, L i := by
  refine le_antisymm (fun x hx ↦ ?_) (iInf_le_finiteIntersection L S)
  · simp only [Submodule.mem_iInf]
    intro k
    by_cases hk : k ∈ S
    · exact (iInf_le (fun i : S ↦ L i.val) ⟨k, hk⟩) hx
    · have hdim : Module.finrank K (finiteIntersection L (insert k S)) =
          Module.finrank K (finiteIntersection L S) :=
        (hsym _ _ (by simp [hk, hj])).trans hplateau
      have heq : finiteIntersection L (insert k S) = finiteIntersection L S :=
        Submodule.eq_of_le_of_finrank_eq
          (finiteIntersection_antitone L (Finset.subset_insert k S)) hdim
      rw [← heq] at hx
      exact (iInf_le (fun i : {i // i ∈ insert k S} ↦ L i.val)
        ⟨k, Finset.mem_insert_self _ _⟩) hx

/-- At most `dim(intersection of two labels) + 2` labels suffice for the full
intersection when intersection dimensions depend only on cardinality. -/
theorem finiteIntersection_eq_total_of_pair_bound [FiniteDimensional K E]
    (L : Λ → Submodule K E)
    (hsym : ∀ S T : Finset Λ, S.card = T.card →
      Module.finrank K (finiteIntersection L S) =
        Module.finrank K (finiteIntersection L T))
    (P S : Finset Λ) (hP : P.card = 2)
    (hS : Module.finrank K (finiteIntersection L P) + 2 ≤ S.card) :
    finiteIntersection L S = ⨅ i, L i := by
  classical
  by_contra hfull
  have hnotfull (T : Finset Λ) (hTS : T ⊆ S) :
      finiteIntersection L T ≠ ⨅ i, L i := by
    intro heq
    apply hfull
    apply le_antisymm _ (iInf_le_finiteIntersection L S)
    rw [← heq]
    exact finiteIntersection_antitone L hTS
  have hdrop (T : Finset Λ) (hTS : T ⊆ S) (k : Λ) (hk : k ∉ T) :
      Module.finrank K (finiteIntersection L (insert k T)) <
        Module.finrank K (finiteIntersection L T) := by
    have hle := Submodule.finrank_mono
      (finiteIntersection_antitone L (Finset.subset_insert k T))
    by_contra hlt
    have heq : Module.finrank K (finiteIntersection L (insert k T)) =
        Module.finrank K (finiteIntersection L T) := by lia
    exact hnotfull T hTS (finiteIntersection_eq_total_of_plateau L hsym T k hk heq)
  have hcalc (T : Finset Λ) : T ⊆ S → 2 ≤ T.card →
      Module.finrank K (finiteIntersection L T) + T.card ≤
        Module.finrank K (finiteIntersection L P) + 2 := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert k T hk ih =>
      intro hTS hcard
      by_cases hT : 2 ≤ T.card
      · have hTS' : T ⊆ S := (Finset.subset_insert k T).trans hTS
        have hi := ih hTS' hT
        have hd := hdrop T hTS' k hk
        rw [Finset.card_insert_of_notMem hk]
        lia
      · have hc : (insert k T).card = 2 := by
          rw [Finset.card_insert_of_notMem hk] at hcard ⊢
          lia
        have hd := hsym (insert k T) P (hc.trans hP.symm)
        rw [hd, hc]
  have hdim := hcalc S (Finset.Subset.refl S) (by lia)
  have hmono := Submodule.finrank_mono (iInf_le_finiteIntersection L S)
  have heq : Module.finrank K (⨅ i, L i : Submodule K E) =
      Module.finrank K (finiteIntersection L S) := by lia
  exact hfull (Submodule.eq_of_le_of_finrank_eq (iInf_le_finiteIntersection L S) heq).symm

/-- The selected increment inequality `2a > u` gives the `a+1`-label bound of the
trace-module blueprint. The pair-intersection dimension is `u-a`. -/
theorem finiteIntersection_eq_total_of_increment [FiniteDimensional K E]
    (L : Λ → Submodule K E)
    (hsym : ∀ S T : Finset Λ, S.card = T.card →
      Module.finrank K (finiteIntersection L S) =
        Module.finrank K (finiteIntersection L T))
    (P S : Finset Λ) (hP : P.card = 2) {u a : ℕ} (hu : u < 2 * a)
    (hpair : Module.finrank K (finiteIntersection L P) = u - a)
    (hS : a + 1 ≤ S.card) : finiteIntersection L S = ⨅ i, L i := by
  apply finiteIntersection_eq_total_of_pair_bound L hsym P S hP
  rw [hpair]
  lia

/-- Dual images of two equal-rank maps intersect in dimension `u-a` when their joint
rank is `u+a`. This supplies the pair dimension in the symmetric-intersection lemma. -/
theorem finrank_inf_dual_ranges {U : Type*} [AddCommGroup U] [Module K U]
    [FiniteDimensional K E] (f g : E →ₗ[K] U) {u a : ℕ}
    (hf : Module.finrank K (LinearMap.range f) = u)
    (hg : Module.finrank K (LinearMap.range g) = u)
    (hfg : Module.finrank K (LinearMap.range (f.prod g)) = u + a) :
    Module.finrank K (LinearMap.range f.dualMap ⊓ LinearMap.range g.dualMap :
      Submodule K (Module.Dual K E)) = u - a := by
  rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker,
    LinearMap.range_dualMap_eq_dualAnnihilator_ker, ← Submodule.dualAnnihilator_sup_eq]
  have h₁ := f.finrank_range_add_finrank_ker
  have h₂ := g.finrank_range_add_finrank_ker
  have h₃ := (f.prod g).finrank_range_add_finrank_ker
  have h₄ := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker f) (LinearMap.ker g)
  have h₅ := Subspace.finrank_add_finrank_dualAnnihilator_eq
    (LinearMap.ker f ⊔ LinearMap.ker g)
  rw [hf] at h₁
  rw [hg] at h₂
  rw [hfg, LinearMap.ker_prod] at h₃
  lia

/-- The kernel-span conclusion of the trace blueprint follows from symmetric dual
intersections and the selected rank increment. -/
theorem kernel_span_of_symmetric_intersections {U : Type*} [AddCommGroup U] [Module K U]
    [FiniteDimensional K E] {n u a : ℕ} (b : Fin n → E →ₗ[K] U)
    (hsym : ∀ S T : Finset (Fin n), S.card = T.card →
      Module.finrank K (finiteIntersection (fun i ↦ LinearMap.range (b i).dualMap) S) =
        Module.finrank K (finiteIntersection (fun i ↦ LinearMap.range (b i).dualMap) T))
    (ha : 1 ≤ a) (hu : u < 2 * a)
    (hsingle : ∀ i, Module.finrank K (LinearMap.range (b i)) = u)
    (hpair : ∀ i j, i ≠ j → Module.finrank K (LinearMap.range ((b i).prod (b j))) = u + a)
    (S : Finset (Fin n)) (hS : a + 1 ≤ S.card) :
    (⨆ i : S, LinearMap.ker (b i.val)) = ⨆ i, LinearMap.ker (b i) := by
  classical
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (show 1 < S.card by lia)
  have hP : ({i, j} : Finset (Fin n)).card = 2 := by simp [hij]
  have hd : Module.finrank K (finiteIntersection
      (fun i ↦ LinearMap.range (b i).dualMap) {i, j}) = u - a := by
    have hinter : finiteIntersection (fun i ↦ LinearMap.range (b i).dualMap) {i, j} =
        LinearMap.range (b i).dualMap ⊓ LinearMap.range (b j).dualMap := by
      ext x
      simp only [finiteIntersection, Submodule.mem_iInf, Submodule.mem_inf]
      constructor
      · intro hx
        exact ⟨hx ⟨i, by simp⟩, hx ⟨j, by simp⟩⟩
      · rintro ⟨hi, hj⟩ k
        have hk : k.val = i ∨ k.val = j := by
          simpa only [Finset.mem_insert, Finset.mem_singleton] using k.property
        rcases hk with h | h
        · simpa only [h] using hi
        · simpa only [h] using hj
    rw [hinter]
    exact finrank_inf_dual_ranges (b i) (b j) (hsingle i) (hsingle j) (hpair i j hij)
  have heq := finiteIntersection_eq_total_of_increment
    (fun i ↦ LinearMap.range (b i).dualMap) hsym {i, j} S hP hu hd hS
  apply Subspace.dualAnnihilator_inj.mp
  simp only [Submodule.dualAnnihilator_iSup_eq]
  simpa only [finiteIntersection, LinearMap.range_dualMap_eq_dualAnnihilator_ker] using heq

end Intersections

section Trace

variable {m n : ℕ} {V : Type*} [AddCommGroup V] [Module K V]

/-- The order-zero formal generator. -/
def generator (j : Fin n) : Free K (Fin m) (Fin n) :=
  Finsupp.single (j, 0) 1

/-- Its formal first derivative. -/
def firstDerivative (j : Fin n) (i : Fin m) : Free K (Fin m) (Fin n) :=
  Finsupp.single (j, Finsupp.single i 1) 1

/-- The space of first-order relations, including order zero. -/
def firstOrder : Submodule K (Free K (Fin m) (Fin n)) :=
  Submodule.span K (Set.range generator ∪
    Set.range (fun ji : Fin n × Fin m ↦ firstDerivative ji.1 ji.2))

/-- A finite family spanning all first-order relations. -/
def firstOrderGenerator (ji : Fin n × Option (Fin m)) : Free K (Fin m) (Fin n) :=
  match ji.2 with
  | none => generator ji.1
  | some i => firstDerivative ji.1 i

/-- The order-one space has `n(m+1)` explicit spanning vectors. -/
theorem firstOrder_eq_span_range :
    (firstOrder : Submodule K (Free K (Fin m) (Fin n))) =
      Submodule.span K (Set.range firstOrderGenerator) := by
  unfold firstOrder
  congr 1
  ext f
  constructor
  · rintro (⟨j, rfl⟩ | ⟨⟨j, i⟩, rfl⟩)
    · exact ⟨(j, none), rfl⟩
    · exact ⟨(j, some i), rfl⟩
  · rintro ⟨⟨j, i⟩, rfl⟩
    cases i with
    | none => exact Or.inl (Set.mem_range_self j)
    | some i => exact Or.inr (Set.mem_range_self (j, i))

/-- Finite dimensionality of the first-order relation space is independent of the target
space of the maps `b_i`. It says nothing about the dimension of the differential quotient. -/
theorem firstOrder_finiteDimensional :
    FiniteDimensional K (firstOrder : Submodule K (Free K (Fin m) (Fin n))) := by
  rw [firstOrder_eq_span_range]
  exact FiniteDimensional.span_of_finite K (Set.finite_range _)

/-- The linear span of all displayed order-one relations has dimension at most `n(m+1)`. -/
theorem finrank_firstOrder_le :
    Module.finrank K (firstOrder : Submodule K (Free K (Fin m) (Fin n))) ≤ n * (m + 1) := by
  rw [firstOrder_eq_span_range]
  simpa only [Set.finrank, Fintype.card_prod, Fintype.card_option, Fintype.card_fin] using
    (finrank_range_le_card (R := K) (firstOrderGenerator (K := K) (m := m) (n := n)))

/-- A finite basis of the linear relation span presents the same differential module.
The basis elements need not be members of the original set of displayed relations. -/
theorem exists_finite_relations (δ : Fin m → Derivation ℤ K K)
    (R : Set (Free K (Fin m) (Fin n)))
    (hR : R ⊆ (firstOrder : Submodule K (Free K (Fin m) (Fin n)))) :
    ∃ s : Finset (Free K (Fin m) (Fin n)), s.card ≤ n * (m + 1) ∧
      Submodule.span K (s : Set _) = Submodule.span K R ∧
      differentialClosure δ (s : Set _) = differentialClosure δ R := by
  classical
  let : FiniteDimensional K (firstOrder : Submodule K (Free K (Fin m) (Fin n))) :=
    firstOrder_finiteDimensional
  have hle : Submodule.span K R ≤ firstOrder := Submodule.span_le.mpr hR
  let : FiniteDimensional K (Submodule.span K R) := Submodule.finiteDimensional_of_le hle
  let b := Module.finBasis K (Submodule.span K R)
  let s : Finset (Free K (Fin m) (Fin n)) := Finset.univ.image fun i ↦ (b i).val
  have hs : (s : Set _) = Set.range (fun i ↦ (b i).val) := by simp [s]
  have hspan : Submodule.span K (s : Set _) = Submodule.span K R := by
    rw [hs]
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro x ⟨i, rfl⟩
      exact (b i).property
    · intro x hx
      have he := congrArg (fun y : Submodule.span K R ↦ y.val) (b.sum_repr ⟨x, hx⟩)
      simp only [Submodule.coe_sum, Submodule.coe_smul] at he
      rw [← he]
      exact Submodule.sum_mem _ (fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i)))
  refine ⟨s, ?_, hspan, ?_⟩
  · calc
      s.card ≤ Module.finrank K (Submodule.span K R) := by
        simpa only [s, Finset.card_univ, Fintype.card_fin] using
          (Finset.card_image_le (s := Finset.univ) (f := fun i ↦ (b i).val))
      _ ≤ Module.finrank K (firstOrder : Submodule K (Free K (Fin m) (Fin n))) :=
        Submodule.finrank_mono hle
      _ ≤ n * (m + 1) := finrank_firstOrder_le
  · calc
      differentialClosure δ (s : Set (Free K (Fin m) (Fin n))) =
          differentialClosure δ (Submodule.span K (s : Set (Free K (Fin m) (Fin n)))) :=
        (differentialClosure_span δ _).symm
      _ = differentialClosure δ (Submodule.span K R) := by rw [hspan]
      _ = differentialClosure δ R := differentialClosure_span δ R

/-- The vector-field relation `X e_j`. -/
def kernelRelation (j : Fin n) (X : Fin m → K) : Free K (Fin m) (Fin n) :=
  ∑ i, X i • firstDerivative j i

/-- One coordinate of `sum_j d(e_j) wedge b_j^* beta`.
The alternating deletion of one coordinate fixes the wedge signs. -/
def wedgeRelation (b : Fin n → (Fin m → K) →ₗ[K] V) {q : ℕ}
    (β : V [⋀^Fin q]→ₗ[K] K) (dirs : Fin (q + 1) → Fin m) :
    Free K (Fin m) (Fin n) :=
  ∑ j, ∑ k : Fin (q + 1),
    ((-1 : K) ^ k.val * β (fun l ↦ b j (Pi.single (dirs (k.succAbove l)) 1))) •
      firstDerivative j (dirs k)

/-- The actual order-zero, tangent-kernel and trace-form relations of the blueprint. -/
def traceRelations (b : Fin n → (Fin m → K) →ₗ[K] V) (a : ℕ) :
    Set (Free K (Fin m) (Fin n)) :=
  {∑ j, generator j} ∪
    {f | ∃ j X, b j X = 0 ∧ f = kernelRelation j X} ∪
    {f | ∃ q : ℕ, q < a ∧ ∃ (β : V [⋀^Fin q]→ₗ[K] K)
      (dirs : Fin (q + 1) → Fin m), f = wedgeRelation b β dirs}

/-- The trace module is a quotient by the *differential* closure of these relations. -/
abbrev Trace (δ : Fin m → Derivation ℤ K K)
    (b : Fin n → (Fin m → K) →ₗ[K] V) (a : ℕ) :=
  Presented δ (traceRelations b a)

/-- Each displayed trace relation has order at most one. -/
theorem traceRelations_le_firstOrder (b : Fin n → (Fin m → K) →ₗ[K] V) (a : ℕ) :
    traceRelations b a ⊆ (firstOrder : Submodule K (Free K (Fin m) (Fin n))) := by
  have hgen (j : Fin n) : (generator j : Free K (Fin m) (Fin n)) ∈ firstOrder :=
    Submodule.subset_span (Or.inl (Set.mem_range_self j))
  have hder (j : Fin n) (i : Fin m) :
      (firstDerivative j i : Free K (Fin m) (Fin n)) ∈ firstOrder :=
    Submodule.subset_span (Or.inr (Set.mem_range_self (j, i)))
  rintro f ((hf | ⟨j, X, _, rfl⟩) | ⟨q, _, β, dirs, rfl⟩)
  · obtain rfl := Set.mem_singleton_iff.mp hf
    exact Submodule.sum_mem _ (fun j _ ↦ hgen j)
  · exact Submodule.sum_mem _ (fun i _ ↦ Submodule.smul_mem _ _ (hder j i))
  · exact Submodule.sum_mem _ (fun j _ ↦ Submodule.sum_mem _
      (fun k _ ↦ Submodule.smul_mem _ _ (hder j (dirs k))))

/-- The vector field corresponding to tangent coordinates in a commuting frame. -/
def vectorField (δ : Fin m → Derivation ℤ K K) (X : Fin m → K) : Derivation ℤ K K :=
  ∑ i, X i • δ i

structure TraceKernelGeometry (δ : Fin m → Derivation ℤ K K)
    (b : Fin n → (Fin m → K) →ₗ[K] V) (u a : ℕ) : Prop where
  increment_pos : 1 ≤ a
  increment_le : a ≤ u
  twice_increment : u < 2 * a
  single_rank : ∀ i, Module.finrank K (LinearMap.range (b i)) = u
  pair_rank : ∀ i j, i ≠ j →
    Module.finrank K (LinearMap.range ((b i).prod (b j))) = u + a
  kernel_span : ∀ S : Finset (Fin n), a + 1 ≤ S.card →
    (⨆ i : S, LinearMap.ker (b i.val)) = ⨆ i, LinearMap.ker (b i)
  bracket_generate : ∀ W : Submodule K (Derivation ℤ K K),
    (∀ i X, b i X = 0 → vectorField δ X ∈ W) →
    (∀ X ∈ W, ∀ Y ∈ W, ⁅X, Y⁆ ∈ W) → ∀ i, δ i ∈ W

end Trace

def TraceFiniteDimensionalInput : Prop :=
  ∀ (K : Type u) (V : Type v) [Field K] [CharZero K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (m n u a : ℕ)
    (δ : Fin m → Derivation ℤ K K)
    (b : Fin n → (Fin m → K) →ₗ[K] V),
    LinearIndependent K δ →
    (∀ i j c, δ i (δ j c) = δ j (δ i c)) →
    TraceKernelGeometry δ b u a → FiniteDimensional K (Trace δ b a)

end DifferentialModule
