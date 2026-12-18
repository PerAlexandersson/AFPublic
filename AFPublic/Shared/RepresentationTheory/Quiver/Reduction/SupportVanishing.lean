/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularProjectives
import Mathlib.LinearAlgebra.Finsupp.Span
import Mathlib.Tactic
import AFPublic.Shared.Quiver.FiniteRank
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableDecomposition
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.ZeroSupportProjection

/-! # Support vanishing for stable negative sources -/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

namespace Quiver.RepSpace.Reduction

variable {k Q : Type} [Field k] [Fintype Q] [Quiver.{0} Q]
variable [∀ i j : Q, Fintype (i ⟶ j)]

omit [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] in
/-- Increasing heights become decreasing bounded ranks. -/
theorem finite_paths_of_height {height : Q → ℕ} (hQ : IsAcyclicBy height) (v i : Q)
    [Finite Q] [∀ i j : Q, Finite (i ⟶ j)] : Finite (Path v i) := by
  classical
  let _ : Fintype Q := Fintype.ofFinite Q
  let rank := fun j ↦ Finset.univ.sup height - height j
  have hdec : ∀ {a b : Q}, (a ⟶ b) → rank b < rank a := by
    intro a b f
    have ha := Finset.le_sup (f := height) (Finset.mem_univ a)
    have hb := Finset.le_sup (f := height) (Finset.mem_univ b)
    have hab := hQ a b ⟨f⟩
    dsimp [rank]
    lia
  exact Quiver.finite_path_of_rank_of_finite_stars rank hdec v i

omit [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] in
/-- Heights weakly increase along all paths. -/
theorem height_le_of_path {height : Q → ℕ} (hQ : IsAcyclicBy height)
    {v i : Q} (p : Path v i) : height v ≤ height i := by
  induction p with
  | nil => exact le_rfl
  | cons p f ih => exact ih.trans (hQ _ _ ⟨f⟩).le

omit [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] in
/-- A path between different endpoints strictly increases height. -/
theorem height_lt_of_path_ne {height : Q → ℕ} (hQ : IsAcyclicBy height)
    {v i : Q} (p : Path v i) (hi : i ≠ v) : height v < height i := by
  cases p with
  | nil => exact (hi rfl).elim
  | cons p f => exact lt_of_le_of_lt (height_le_of_path hQ p) (hQ _ _ ⟨f⟩)

omit [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] in
/-- There is only the empty loop at a vertex of a height-acyclic quiver. -/
theorem path_self_subsingleton {height : Q → ℕ} (hQ : IsAcyclicBy height) (v : Q) :
    Subsingleton (Path v v) := by
  have hn (p : Path v v) : p = Path.nil := by
    cases p with
    | nil => rfl
    | cons p f =>
      have h := lt_of_le_of_lt (height_le_of_path hQ p) (hQ _ _ ⟨f⟩)
      exact (lt_irrefl _ h).elim
  exact ⟨fun p q ↦ (hn p).trans (hn q).symm⟩

section Projectives

variable {height : Q → ℕ} (hQ : IsAcyclicBy height)

/-- Vertex projective coordinates use the actual path-basis vector spaces. -/
def projectiveBasis (v : Q) (i : Q) [Finite (Path v i)] :
    (Path v i →₀ k) ≃ₗ[k] (Fin (Module.finrank k (Path v i →₀ k)) → k) :=
  LinearEquiv.ofFinrankEq _ _ (by simp)

omit [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] in
include hQ in
/-- The starting vertex has dimension one. -/
theorem vertexProjective_start_finrank (v : Q) [Finite (Path v v)] :
    Module.finrank k (Path v v →₀ k) = 1 := by
  let _ : Fintype (Path v v) := Fintype.ofFinite _
  let _ := path_self_subsingleton hQ v
  rw [Module.finrank_finsupp_self]
  exact Fintype.card_eq_one_iff.mpr ⟨Path.nil, fun _ ↦ Subsingleton.elim _ _⟩

omit [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] in
include hQ in
/-- A proper projective subobject has zero space at its generating vertex. -/
theorem vertexProjective_subrep_start_zero (v : Q)
    [∀ i, Finite (Path v i)] (K : Subrep (vertexProjective (k := k) v))
    (hproper : (fun i ↦ Module.finrank k (K.carrier i)) ≠
      (fun i ↦ Module.finrank k (Path v i →₀ k))) :
    Module.finrank k (K.carrier v) = 0 := by
  classical
  by_contra hn
  have hle := Submodule.finrank_le (K.carrier v)
  rw [vertexProjective_start_finrank hQ v] at hle
  have hv : K.carrier v = ⊤ := Submodule.eq_top_of_finrank_eq (by
    rw [vertexProjective_start_finrank hQ v]
    lia)
  have hs : ∀ {i : Q} (p : Path v i), Finsupp.single p (1 : k) ∈ K.carrier i := by
    intro i p
    induction p with
    | nil => rw [hv]; trivial
    | cons p f ih =>
      have hm := K.map_le _ _ f (Submodule.mem_map_of_mem ih)
      simpa [vertexProjective] using hm
  have htop (i : Q) : K.carrier i = ⊤ := by
    apply eq_top_iff.mpr
    rw [← Finsupp.span_single_eq_top (R := k) (M := k)]
    apply Submodule.span_le.mpr
    rintro _ ⟨p, c, rfl⟩
    have hm := (K.carrier i).smul_mem c (hs p)
    simpa using hm
  apply hproper
  ext i
  rw [htop, finrank_top]

end Projectives

section EulerPositivity

variable [DecidableEq Q]

variable {V : Q → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
variable [∀ i, FiniteDimensional k (V i)]

/-- A representation with no Ext to vertex simples has nonnegative Euler coefficients. -/
theorem leftEulerWeight_nonneg_of_projective (A : RepSpace k Q V)
    (hExt : ∀ i, Subsingleton (extSpace A (0 : CoordRep k Q (Pi.single i (1 : ℕ)))))
    (i : Q) : 0 ≤ coordLeftEulerWeight (fun j ↦ Module.finrank k (V j)) i := by
  classical
  let _ := hExt i
  let ε : Q → ℕ := Pi.single i 1
  have he := finrank_homSpace_sub_finrank_extSpace A (0 : CoordRep k Q ε)
  have heq : (fun j ↦ (Module.finrank k (Fin (ε j) → k) : ℤ)) =
      Pi.single i 1 := by
    ext j
    simp [ε, Pi.single_apply, Module.finrank_fintype_fun_eq_card]
  rw [Module.finrank_zero_of_subsingleton (R := k) (M := extSpace A (0 : CoordRep k Q ε)),
    Nat.cast_zero, sub_zero, heq,
    ← coordLeftEulerWeight_eq_eulerForm] at he
  exact he ▸ Int.natCast_nonneg _

/-- Projective subobjects supported where the target is sincere have positive Euler pairing.
Testing against all vertex simples replaces a choice of a nonzero morphism. -/
theorem projective_euler_pos_on_support {height : Q → ℕ} (hQ : IsAcyclicBy height)
    (A : RepSpace k Q V) (b : Q → ℕ)
    (hne : (fun i ↦ Module.finrank k (V i)) ≠ 0)
    (hsupport : ∀ i, Module.finrank k (V i) ≠ 0 → 0 < b i)
    (hExt : ∀ i, Subsingleton (extSpace A (0 : CoordRep k Q (Pi.single i (1 : ℕ))))) :
    0 < eulerForm Q (fun i ↦ (Module.finrank k (V i) : ℤ)) (fun i ↦ (b i : ℤ)) := by
  classical
  let d := fun i ↦ Module.finrank k (V i)
  have hnonneg := leftEulerWeight_nonneg_of_projective A hExt
  obtain ⟨i, hi⟩ := Function.ne_iff.mp (coordLeftEulerWeight_ne_zero_of_acyclic hQ hne)
  have hip : 0 < coordLeftEulerWeight d i := by have := hnonneg i; change _ ≠ 0 at hi; lia
  have hdi : d i ≠ 0 := by
    intro hz
    have hsum : 0 ≤ ∑ j, (Fintype.card (j ⟶ i) : ℤ) * d j := by positivity
    simp only [coordLeftEulerWeight, hz, Nat.cast_zero, zero_sub] at hip
    lia
  rw [← weight_coordLeftEulerWeight]
  exact Finset.sum_pos' (fun j _ ↦ mul_nonneg (hnonneg j) (Int.natCast_nonneg _))
    ⟨i, Finset.mem_univ i, mul_pos hip (by exact_mod_cast hsupport i hdi)⟩

end EulerPositivity

omit [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] in
/-- A proper subobject of the maximal-zero-vertex projective is supported where `b` is
positive. No source representation or quotient geometry is involved. -/
theorem vertexProjective_subrep_supported {height : Q → ℕ} (hQ : IsAcyclicBy height)
    (b : Q → ℕ) (v : Q) [∀ i, Finite (Path v i)]
    (hmax : ∀ i, b i = 0 → height i ≤ height v)
    (K : Subrep (vertexProjective (k := k) v))
    (hproper : (fun i ↦ Module.finrank k (K.carrier i)) ≠
      (fun i ↦ Module.finrank k (Path v i →₀ k))) :
    ∀ i, Module.finrank k (K.carrier i) ≠ 0 → 0 < b i := by
  intro i hi
  by_contra hb
  have hbi : b i = 0 := by lia
  by_cases hiv : i = v
  · subst i
    exact hi (vertexProjective_subrep_start_zero hQ v K hproper)
  · have : IsEmpty (Path v i) := ⟨fun p ↦
      (not_lt_of_ge (hmax i hbi)) (height_lt_of_path_ne hQ p hiv)⟩
    exact hi Module.finrank_zero_of_subsingleton

/-- An actual coordinate projective stable at a maximal zero target vertex. The Euler
self-pairing and representing Hom dimensions are retained for the stable-morphism test. -/
theorem vertexProjective_stable_at_maximal_zero {height : Q → ℕ}
    (hQ : IsAcyclicBy height) (b : Q → ℕ) (v : Q) (hbv : b v = 0)
    (hmax : ∀ i, b i = 0 → height i ≤ height v) :
    ∃ P : CoordRep k Q (fun i ↦ Module.finrank k (Path v i →₀ k)),
      IsDimensionStable (eulerWeightRight b) P ∧
      eulerForm Q (fun i ↦ (Module.finrank k (Path v i →₀ k) : ℤ))
        (fun i ↦ (Module.finrank k (Path v i →₀ k) : ℤ)) = 1 ∧
      ∀ (a : Q → ℕ) (A : CoordRep k Q a), Module.finrank k (homSpace P A) = a v := by
  classical
  let _ : ∀ i, Finite (Path v i) := fun i ↦ finite_paths_of_height hQ v i
  let s := fun i ↦ projectiveBasis (k := k) v i
  let P := transport s (vertexProjective (k := k) v)
  refine ⟨P, ?_, ?_, ?_⟩
  · have hdim : (fun i ↦ Module.finrank k (Path v i →₀ k)) ≠ 0 := by
      intro hz
      have hh := congrFun hz v
      rw [vertexProjective_start_finrank hQ v] at hh
      exact Nat.one_ne_zero hh
    obtain ⟨hH, hE⟩ := vertexProjective_perp_of_dimension_zero (k := k) b v hbv
      (0 : CoordRep k Q b)
    have hHbot : homSpace (vertexProjective (k := k) v) (0 : CoordRep k Q b) = ⊥ := by
      let _ := hH
      exact Submodule.finrank_eq_zero.mp Module.finrank_zero_of_subsingleton
    have hw := weight_eq_zero_of_perp (vertexProjective (k := k) v)
      (0 : CoordRep k Q b) hHbot hE
    refine ⟨hdim, by simpa only [Module.finrank_fintype_fun_eq_card,
      Fintype.card_fin] using hw, ?_⟩
    intro d hd0 hdP hsub
    let f : homSpace P (vertexProjective (k := k) v) :=
      ⟨fun i ↦ (s i).symm.toLinearMap, by
        rw [mem_homSpace]
        intro i j a
        ext x
        simp [P, transport]⟩
    obtain ⟨K, hK⟩ := hsub.of_injective f (fun i ↦ (s i).symm.injective)
    have hKd : (fun i ↦ Module.finrank k (K.carrier i)) = d := funext hK
    have hproper : (fun i ↦ Module.finrank k (K.carrier i)) ≠
        (fun i ↦ Module.finrank k (Path v i →₀ k)) := by rwa [hKd]
    have hpos := projective_euler_pos_on_support hQ K.restrict b
      (by rwa [hKd]) (vertexProjective_subrep_supported hQ b v hmax K hproper)
      (fun i ↦ subsingleton_extSpace_restrict
        (vertexProjective_ext_subsingleton v (0 : CoordRep k Q (Pi.single i 1))) K)
    rw [weight_eulerWeightRight]
    simpa only [hK] using neg_neg_of_pos hpos
  · let _ := vertexProjective_ext_subsingleton v (vertexProjective (k := k) v)
    have he := finrank_homSpace_sub_finrank_extSpace
      (vertexProjective (k := k) v) (vertexProjective (k := k) v)
    rw [(vertexProjectiveHomEquiv v (vertexProjective (k := k) v)).finrank_eq,
      vertexProjective_start_finrank hQ v, Module.finrank_zero_of_subsingleton,
      Nat.cast_one, Nat.cast_zero, sub_zero] at he
    exact he.symm
  · intro a A
    have h := homSpaceTransport s (fun i ↦ LinearEquiv.refl k (Fin (a i) → k))
      (vertexProjective (k := k) v) A
    change homSpace (vertexProjective (k := k) v) A ≃ₗ[k] homSpace P A at h
    rw [← h.finrank_eq, (vertexProjectiveHomEquiv v A).finrank_eq]
    simp

/-- The stable negative source cannot receive a nonzero morphism from the stable
maximal-zero-vertex projective, whose self-Euler form is one. -/
theorem stable_source_zero_at_maximal_zero {height : Q → ℕ} (hQ : IsAcyclicBy height)
    {a b : Q → ℕ} (A : CoordRep k Q a)
    (hA : IsDimensionStable (eulerWeightRight b) A)
    (hneg : eulerForm Q (fun i ↦ (a i : ℤ)) (fun i ↦ (a i : ℤ)) < 0)
    (v : Q) (hbv : b v = 0) (hmax : ∀ i, b i = 0 → height i ≤ height v) : a v = 0 := by
  obtain ⟨P, hP, hself, hHom⟩ :=
    vertexProjective_stable_at_maximal_zero (k := k) hQ b v hbv hmax
  by_contra hav
  have hpos : 0 < Module.finrank k (homSpace P A) := by rw [hHom]; lia
  have : Nontrivial (homSpace P A) := Module.nontrivial_of_finrank_pos hpos
  obtain ⟨f, hf⟩ := exists_ne (0 : homSpace P A)
  have hbij := bijective_of_ne_zero_of_isDimensionStable hP hA f hf
  have hd : a = fun i ↦ Module.finrank k (Path v i →₀ k) := by
    ext i
    have hi := (LinearEquiv.ofBijective (f.val i) (hbij i)).finrank_eq
    simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using hi.symm
  rw [hd, hself] at hneg
  lia

/-- The direct support-vanishing input, proved by finite deletion of maximal zero vertices.
It applies over every field and needs no determinantal spanning or fine moduli input. -/
theorem stableNegativeSupportInput : StableNegativeSupportInput k Q := by
  classical
  suffices hall : ∀ n : ℕ, ∀ (Q' : Type) [Fintype Q'] [Quiver.{0} Q']
      [∀ i j : Q', Fintype (i ⟶ j)],
      Fintype.card Q' = n → StableNegativeSupportInput k Q' from hall _ Q rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro Q' _ _ _ hcard height hQ a b A hA hneg v hbv
    let Z := Finset.univ.filter fun i ↦ b i = 0
    obtain ⟨w, hw, hmax⟩ := Z.exists_max_image height ⟨v, by simp [Z, hbv]⟩
    have hbw : b w = 0 := (Finset.mem_filter.mp hw).2
    have haw : a w = 0 := stable_source_zero_at_maximal_zero hQ A hA hneg w hbw
      (fun i hi ↦ hmax i (by simp [Z, hi]))
    by_cases hvw : v = w
    · simpa only [hvw] using haw
    · let A' := restrictDeleted w A
      have hA' : IsDimensionStable
          (eulerWeightRight (fun i : DeletedVertex w ↦ b i.val)) A' := by
        have hc : eulerWeightRight (fun i : DeletedVertex w ↦ b i.val) =
            fun i : DeletedVertex w ↦ eulerWeightRight b i.val :=
          funext (eulerWeightRight_deleteVertex w hbw)
        rw [hc]
        exact stable_delete_zero_vertex w A haw hA
      have hQ' : IsAcyclicBy (fun i : DeletedVertex w ↦ height i.val) :=
        fun i j hf ↦ hQ i.val j.val hf
      have hneg' : eulerForm (DeletedVertex w)
          (fun i ↦ (a i.val : ℤ)) (fun i ↦ (a i.val : ℤ)) < 0 := by
        rw [eulerForm_deleteVertex w (fun i ↦ (a i : ℤ)) (fun i ↦ (a i : ℤ))
          (by simp [haw]) (by simp [haw])]
        exact hneg
      have hless : Fintype.card (DeletedVertex w) < n := by
        have hc := deleteVertex_card w
        lia
      exact ih _ hless (DeletedVertex w) rfl _ hQ' _ _ A' hA' hneg' ⟨v, hvw⟩ hbv

end Quiver.RepSpace.Reduction
