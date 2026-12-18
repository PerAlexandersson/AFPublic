/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.ExceptionalTransport
import Mathlib.Tactic
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.ExceptionalStability
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.GcdCodimension
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.ExceptionalOpen
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableDecomposition
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.CharZero.Infinite

/-! # Presentations with separate stability and Euler characters -/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

namespace Quiver.RepSpace.Reduction

variable {k : Type*} [Field k]
variable {Q : Type} [Fintype Q] [Quiver Q] [∀ i j : Q, Fintype (i ⟶ j)]

/-- Data retained during transport. The Euler character is not required to be a
presenting stability character. Balance is explicit because `IsSemistable` only records
the weak subobject inequalities. -/
structure EulerPresentingOpen (b : Q → ℕ) (ψ : Q → ℤ) where
  points : Set (CoordRep k Q b)
  isOpen : @IsOpen (RepVar b → k) (AlgebraicGeometry.affineZariskiTopology k (RepVar b))
    {x | (arrowCoords b b k).symm x ∈ points}
  generic_mem : MvPolynomial.Generically k fun x : RepVar b → k ↦
    (arrowCoords b b k).symm x ∈ points
  gauge_invariant : ∀ g : GaugeGroup k Q (fun v ↦ Fin (b v) → k),
    ∀ B ∈ points, g • B ∈ points
  balanced : weight ψ b = 0
  semistable : ∀ B ∈ points, IsSemistable ψ B
  schur : ∀ B ∈ points, Module.finrank k (homSpace B B) = 1
  generically_euler_stable : MvPolynomial.Generically k fun x : RepVar b → k ↦
    IsDimensionStable ψ ((arrowCoords b b k).symm x)

def BoundarySemiInvariantCharacterInput (b : Q → ℕ) (ψ : Q → ℤ)
    (O : EulerPresentingOpen (k := k) b ψ) : Prop :=
  ∀ f : MvPolynomial (RepVar b) k, Irreducible f →
    (∀ B ∈ O.points, MvPolynomial.eval (arrowCoords b b k B) f ≠ 0) →
    ∃ χ : Q → ℤ, f ∈ semiInvariants k b χ

/-- A final presentation has its own generic stability character `χ`. Its Euler character
`ψ` remains an independent parameter. Stability and semistability loci for `χ` coincide. -/
structure TwoCharacterFinalPresentation (b : Q → ℕ) (ψ : Q → ℤ) where
  presentingOpen : EulerPresentingOpen (k := k) b ψ
  χ : Q → ℤ
  presenting_balanced : weight χ b = 0
  generic_character : ∀ d : Q → ℕ, d ≤ b → d ≠ 0 → d ≠ b → weight χ d ≠ 0
  stable_locus : ∀ B, B ∈ presentingOpen.points ↔ IsDimensionStable χ B
  semistable_locus : ∀ B, B ∈ presentingOpen.points ↔ IsSemistable χ B
  quotient : Type
  orbit : OrbitPresentation presentingOpen.points quotient
  rigidity : DivisorWeightRigidity presentingOpen.points
  codim_two : ComplementCodimensionAtLeastTwo presentingOpen.points

/-- Corrected reciprocal endpoints, with the two appropriate Euler characters. -/
structure TwoCharacterFinalModel (a b : Q → ℕ) where
  target : TwoCharacterFinalPresentation (k := k) b (coordLeftEulerWeight a)
  source : TwoCharacterFinalPresentation (k := k) a (eulerWeightRight b)

/-- Corrected closed-point open-transport input. In contrast with
`PerpendicularProjectionOpen`, this requires only Euler semistability on every point;
generic Euler stability and Schur stabilizers are retained in the transported open.
An actual family equivalence, torsor descent, and complete-section comparison are stronger. -/
def EulerPerpendicularProjectionOpen {e b : Q → ℕ} (L : PerpendicularLatticeData k e)
    {ψ : Q → ℤ} (O : EulerPresentingOpen (k := k) b ψ) {S : Type*}
    (_presentation : OrbitPresentation O.points S) (b' : L.reduced.Vertex → ℕ)
    (ψ' : L.reduced.Vertex → ℤ) : Prop :=
  ∃ O' : EulerPresentingOpen (k := k) b' ψ', Nonempty (OrbitPresentation O'.points S)

/-- The endpoint gcd proof consumes the stored Euler semistability directly. -/
theorem unitGcdOne_of_twoCharacterPresentation [IsAlgClosed k] [CharZero k]
    {b : Q → ℕ} {ψ : Q → ℤ} (M : TwoCharacterFinalPresentation (k := k) b ψ)
    (hDS : DeterminantalSpanning k b) (hψ : semiInvariants k b ψ ≠ ⊥) :
    ∀ f : MvPolynomial (RepVar b) k, Irreducible f →
      ∃ s ∈ semiInvariants k b ψ, ¬ f ∣ s :=
  unitGcdOne_of_codimension hDS hψ M.presentingOpen.points
    M.presentingOpen.semistable M.codim_two

namespace TwoCharacterExample

/-- Two arrows `0 → 1`, two arrows `1 → 2`, and one arrow `0 → 2`. -/
instance exampleQuiver : Quiver (Fin 3) :=
  ⟨fun i j ↦ Fin (if i = 0 ∧ j = 1 then 2 else
    if i = 1 ∧ j = 2 then 2 else if i = 0 ∧ j = 2 then 1 else 0)⟩

instance exampleArrowFintype (i j : Fin 3) : Fintype (i ⟶ j) :=
  inferInstanceAs (Fintype (Fin _))

/-- The sincere primitive target. -/
abbrev β : Fin 3 → ℕ := fun _ ↦ 1

/-- Source dimension in the reciprocal stable-negative example. -/
def α : Fin 3 → ℕ := ![1, 2, 4]

/-- The reciprocal target Euler character. -/
def ψ : Fin 3 → ℤ := ![1, 0, -1]

/-- Generic integral perturbations approaching `ψ` after division by `N`. -/
def χ (N : ℕ) : Fin 3 → ℤ := ![(N : ℤ), 1, -(N : ℤ) - 1]

private theorem weight_χ (N : ℕ) (d : Fin 3 → ℕ) :
    weight (χ N) d = (N : ℤ) * d 0 + d 1 - ((N : ℤ) + 1) * d 2 := by
  simp [weight, χ, Fin.sum_univ_succ]
  ring

private theorem weight_ψ (d : Fin 3 → ℕ) :
    weight ψ d = (d 0 : ℤ) - d 2 := by
  simp [weight, ψ, Fin.sum_univ_succ, sub_eq_add_neg]

/-- A thin representation with `a = 0`, `b₁ = b₂ = c = 1`. -/
def boundaryPoint : CoordRep k (Fin 3) β :=
  fun i j _ ↦ if i = 0 ∧ j = 1 then 0 else
    { toFun := fun x _ ↦ x 0
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

private theorem thin_bound (K : Subrep (boundaryPoint (k := k))) (i : Fin 3) :
    Module.finrank k (K.carrier i) ≤ 1 := by
  simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using
    Submodule.finrank_le (K.carrier i)

private theorem thin_mono (K : Subrep (boundaryPoint (k := k))) (i : Fin 3)
    (hi : i = 0 ∨ i = 1) :
    Module.finrank k (K.carrier i) ≤ Module.finrank k (K.carrier 2) := by
  have hle : K.carrier i ≤ K.carrier 2 := by
    intro x hx
    have a : i ⟶ (2 : Fin 3) := ⟨0, by rcases hi with rfl | rfl <;> decide⟩
    have hm := K.map_le i 2 a (Submodule.mem_map_of_mem hx)
    have hid : boundaryPoint (k := k) i 2 a x = x := by
      ext t
      have ht : t = 0 := Subsingleton.elim _ _
      subst t
      simp [boundaryPoint]
    rwa [hid] at hm
  exact Submodule.finrank_mono hle

/-- Every perturbation in the blueprint is genuinely generic for the thin target. -/
theorem perturbation_generic {N : ℕ} (hN : 0 < N) :
    ∀ d : Fin 3 → ℕ, d ≤ β → d ≠ 0 → d ≠ β → weight (χ N) d ≠ 0 := by
  intro d hle hd0 hdβ hz
  have h0 : d 0 ≤ 1 := hle 0
  have h1 : d 1 ≤ 1 := hle 1
  have h2 : d 2 ≤ 1 := hle 2
  have h0c : d 0 = 0 ∨ d 0 = 1 := by lia
  have h1c : d 1 = 0 ∨ d 1 = 1 := by lia
  have h2c : d 2 = 0 ∨ d 2 = 1 := by lia
  rcases h0c with h0d | h0d <;> rcases h1c with h1d | h1d <;>
    rcases h2c with h2d | h2d
  all_goals first
    | solve | apply hd0; ext v; fin_cases v <;> simp_all
    | solve | apply hdβ; ext v; fin_cases v <;> simp_all [β]
    | solve
      | norm_num [weight_χ, h0d, h1d, h2d] at hz
      | norm_num [weight_χ, h0d, h1d, h2d] at hz; lia

theorem boundaryPoint_stable {N : ℕ} (hN : 0 < N) :
    IsDimensionStable (χ N) (boundaryPoint (k := k)) := by
  refine ⟨by intro h; have := congrFun h 0; simp [β] at this, ?_, ?_⟩
  · simp [weight, χ, β, Fin.sum_univ_succ]
  · intro d hd0 hdβ hsub
    obtain ⟨K, hK⟩ := hsub
    have hb (i : Fin 3) : d i ≤ 1 := by rw [← hK i]; exact thin_bound K i
    have hm0 : d 0 ≤ d 2 := by
      simpa only [hK] using thin_mono K 0 (Or.inl rfl)
    have hm1 : d 1 ≤ d 2 := by
      simpa only [hK] using thin_mono K 1 (Or.inr rfl)
    have hw : weight (χ N) d ≤ 0 := by
      have hN' : (0 : ℤ) ≤ N := by positivity
      have h0' : (d 0 : ℤ) ≤ d 2 := by exact_mod_cast hm0
      have h1' : (d 1 : ℤ) ≤ d 2 := by exact_mod_cast hm1
      rw [weight_χ]
      nlinarith
    exact lt_of_le_of_ne hw (perturbation_generic hN d (fun i ↦ hb i) hd0 hdβ)

/-- The same point satisfies all weak Euler inequalities. -/
theorem boundaryPoint_semistable : IsSemistable ψ (boundaryPoint (k := k)) := by
  intro K
  have hm := thin_mono K 0 (Or.inl rfl)
  rw [weight_ψ]
  exact sub_nonpos.mpr (by exact_mod_cast hm)

/-- The zero middle space gives a nonzero proper Euler-weight-zero subrepresentation. -/
def zeroMiddle : Subrep (boundaryPoint (k := k)) where
  carrier i := if i = 1 then ⊥ else ⊤
  map_le := by
    intro i j a
    fin_cases i <;> fin_cases j
    all_goals first
      | exact le_top
      | solve | simp [boundaryPoint]
      | exact Fin.elim0 a

theorem boundaryPoint_not_euler_stable :
    ¬ IsDimensionStable ψ (boundaryPoint (k := k)) := by
  intro hs
  let d : Fin 3 → ℕ := ![1, 0, 1]
  have hsub : HasSubrepOfDim (boundaryPoint (k := k)) d := by
    refine ⟨zeroMiddle, ?_⟩
    intro i
    fin_cases i
    · change Module.finrank k (⊤ : Submodule k (Fin 1 → k)) = 1
      rw [finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    · change Module.finrank k (⊥ : Submodule k (Fin 1 → k)) = 0
      exact finrank_bot k (Fin 1 → k)
    · change Module.finrank k (⊤ : Submodule k (Fin 1 → k)) = 1
      rw [finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hd0 : d ≠ 0 := by intro h; have := congrFun h 0; simp [d] at this
  have hdβ : d ≠ β := by intro h; have := congrFun h 1; simp [d, β] at this
  have hh := hs.2.2 d hd0 hdβ hsub
  norm_num [weight, ψ, d, Fin.sum_univ_succ] at hh

/-- Requiring Euler stability on every point of the perturbed stable open is false. -/
theorem character_separation {N : ℕ} (hN : 0 < N) :
    ∃ B : CoordRep k (Fin 3) β, IsDimensionStable (χ N) B ∧
      IsSemistable ψ B ∧ ¬ IsDimensionStable ψ B :=
  ⟨boundaryPoint, boundaryPoint_stable hN, boundaryPoint_semistable,
    boundaryPoint_not_euler_stable⟩

/-- Nonzero adjacent arrows give an Euler-stable target, so the Euler-stable locus is
nonempty even though it does not contain the whole perturbed stable locus. -/
def interiorPoint : CoordRep k (Fin 3) β := fun _ _ _ ↦ LinearMap.id

theorem interiorPoint_stable : IsDimensionStable ψ (interiorPoint (k := k)) := by
  refine ⟨by intro h; have := congrFun h 0; simp at this, ?_, ?_⟩
  · simp [weight, ψ, Fin.sum_univ_succ]
  · intro d hd0 hdβ hsub
    obtain ⟨K, hK⟩ := hsub
    have hb (i : Fin 3) : d i ≤ 1 := by
      rw [← hK i]
      simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using
        Submodule.finrank_le (K.carrier i)
    have h01 : d 0 ≤ d 1 := by
      rw [← hK 0, ← hK 1]
      apply Submodule.finrank_mono
      intro x hx
      exact K.map_le 0 1 (⟨0, by decide⟩ : (0 : Fin 3) ⟶ 1)
        (Submodule.mem_map_of_mem hx)
    have h12 : d 1 ≤ d 2 := by
      rw [← hK 1, ← hK 2]
      apply Submodule.finrank_mono
      intro x hx
      exact K.map_le 1 2 (⟨0, by decide⟩ : (1 : Fin 3) ⟶ 2)
        (Submodule.mem_map_of_mem hx)
    have hstrict : d 0 < d 2 := by
      by_contra hn
      by_cases hz : d 0 = 0
      · apply hd0
        have h1 : d 1 = 0 := by lia
        have h2 : d 2 = 0 := by lia
        ext i
        fin_cases i <;> simp [hz, h1, h2]
      · apply hdβ
        have h0 : d 0 = 1 := by have := hb 0; lia
        have h1 : d 1 = 1 := by have := hb 1; lia
        have h2 : d 2 = 1 := by have := hb 2; lia
        ext i
        fin_cases i <;> simp [h0, h1, h2]
    rw [weight_ψ]
    exact sub_neg.mpr (by exact_mod_cast hstrict)

/-- The generic Euler-stability field of the corrected model is compatible with the example. -/
theorem generically_euler_stable [IsAlgClosed k] :
    MvPolynomial.Generically k fun x : RepVar β → k ↦
      IsDimensionStable ψ ((arrowCoords β β k).symm x) :=
  generically_isDimensionStable_of_exists β ψ ⟨interiorPoint, interiorPoint_stable⟩

end TwoCharacterExample

end Quiver.RepSpace.Reduction
