/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.EulerCharacterCoordinates
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.FiniteCharacterPerturbation
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.CharacterStabilityFrontier
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.ExtVanishing
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.Closed
import Mathlib.Tactic
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.FiniteWallPerturbation
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.ExceptionalOpen
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.ExceptionalLattice
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.TargetZeroProjection

/-! # Effective generic presenting characters from Schofield's quotient criterion -/

public section

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

namespace Quiver.RepSpace.Reduction

variable {k Q : Type} [Field k] [IsAlgClosed k] [Fintype Q] [Quiver.{0} Q]
variable [∀ i j : Q, Fintype (i ⟶ j)]

/-- Schofield's numerical quotient criterion constructs a nonzero complete Euler-character
section. The resulting nonvanishing point need not be the given semistable point. -/
theorem completeCharacterOpen_nonempty_of_euler_semistable {a b : Q → ℕ}
    (hbalance : weight (coordLeftEulerWeight a) b = 0)
    (B : CoordRep k Q b) (hB : IsSemistable (coordLeftEulerWeight a) B) :
    {C : CoordRep k Q b | CharacterNonvanishing b (coordLeftEulerWeight a) C}.Nonempty := by
  classical
  have hExt : genericExt a b k = 0 := by
    refine genericExt_eq_zero_of_generalSub_quotient_nonneg fun d hd ↦ ?_
    obtain ⟨K, hK⟩ := hd.forall_hasSubrepOfDim B
    have hle (v : Q) : d v ≤ b v := by
      rw [← hK v]
      simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using
        Submodule.finrank_le (K.carrier v)
    have hnonpos := hB K
    have hdim : (fun v ↦ Module.finrank k (K.carrier v)) = d := funext hK
    rw [hdim] at hnonpos
    rw [← weight_coordLeftEulerWeight]
    have hw : weight (coordLeftEulerWeight a) (b - d) =
        weight (coordLeftEulerWeight a) b - weight (coordLeftEulerWeight a) d := by
      simp only [weight, Pi.sub_apply, Nat.cast_sub (hle _), mul_sub, Finset.sum_sub_distrib]
    rw [hw, hbalance, zero_sub]
    exact neg_nonneg.mpr hnonpos
  have hEuler : eulerForm Q (fun v ↦ (a v : ℤ)) (fun v ↦ (b v : ℤ)) = 0 := by
    rwa [weight_coordLeftEulerWeight] at hbalance
  have hHom : genericHom a b k = 0 := by
    have h := genericHom_sub_genericExt a b k
    rw [hExt, Nat.cast_zero, sub_zero, hEuler] at h
    exact_mod_cast h
  have hc := card_VIdx_sub_card_AIdx a b
  rw [hEuler] at hc
  let tau : AIdx a b ≃ VIdx a b := Fintype.equivOfCardEq (by lia)
  obtain ⟨A, C, hA, _⟩ := exists_pair_finrank_homSpace_extSpace_eq a b k
  have hdet := (schofieldDet_ne_zero_iff tau A C).mpr
    (Submodule.finrank_eq_zero.mp (hA.trans hHom))
  refine ⟨C, 1, Nat.zero_lt_one, schofieldPolyRight tau A, ?_, ?_⟩
  · simpa only [one_nsmul] using schofieldPolyRight_mem_semiInvariants tau A
  · rwa [eval_schofieldPolyRight]

/-- The finite perturbation is effective, generic and sincere in inverse Euler coordinates.
Its complete character open is nonempty and every point there is numerically stable. -/
theorem exists_effective_generic_character_preserving {height : Q → ℕ}
    (hQ : IsAcyclicBy height) (a b : Q → ℕ) (ha : ∀ v, 0 < a v)
    (hb : IsPrimitiveDimension b) (hbalance : weight (coordLeftEulerWeight a) b = 0)
    (B : CoordRep k Q b) (hB : IsDimensionStable (coordLeftEulerWeight a) B)
    (T : Finset ((Q → ℤ) →+ ℤ)) :
    ∃ (χ : Q → ℤ) (A : Q → ℕ),
      (∀ v, 0 < A v) ∧ coordLeftEulerWeight A = χ ∧ weight χ b = 0 ∧
      (∀ d : Q → ℕ, d ≤ b → d ≠ 0 → d ≠ b → weight χ d ≠ 0) ∧
      (∀ d : Q → ℕ, d ≤ b → weight χ d ≤ 0 → weight (coordLeftEulerWeight a) d ≤ 0) ∧
      (∀ ell ∈ T, 0 < ell (coordLeftEulerWeight a) → 0 < ell χ) ∧
      {C : CoordRep k Q b | CharacterNonvanishing b χ C}.Nonempty ∧
      (∀ C : CoordRep k Q b, CharacterNonvanishing b χ C → IsDimensionStable χ C) := by
  classical
  let U := T ∪ Finset.univ.image (fun v : Q ↦ eulerSourceCoordinate v)
  obtain ⟨χ, hχ, hgeneric, hneg, hnonpos, hsign⟩ :=
    exists_generic_integral_perturbation_preserving b hb (coordLeftEulerWeight a) hbalance U
  have hcoords (v : Q) : 0 < eulerSourceCoordinate v χ := by
    apply hsign _ (Finset.mem_union_right T (Finset.mem_image_of_mem _ (Finset.mem_univ v)))
    rw [eulerSourceCoordinate_left hQ]
    exact_mod_cast ha v
  obtain ⟨A, hA, hAχ⟩ := exists_sincere_euler_source_of_positive_coordinates hQ χ hcoords
  have hBχ : IsDimensionStable χ B := by
    refine ⟨hB.1, hχ, ?_⟩
    intro d hd0 hdb hd
    have hle (v : Q) : d v ≤ b v := by
      obtain ⟨K, hK⟩ := hd
      rw [← hK v]
      simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using
        Submodule.finrank_le (K.carrier v)
    exact hneg d hle (hB.2.2 d hd0 hdb hd)
  have hnonempty : {C : CoordRep k Q b | CharacterNonvanishing b χ C}.Nonempty := by
    rw [← hAχ]
    apply completeCharacterOpen_nonempty_of_euler_semistable
    · rwa [hAχ]
    · rw [hAχ]
      exact hBχ.isSemistable
  refine ⟨χ, A, hA, hAχ, hχ, hgeneric, hnonpos,
    fun ell hell ↦ hsign ell (Finset.mem_union_left _ hell), hnonempty, ?_⟩
  intro C hC
  exact (stable_iff_semistable_of_generic_character hb.1 χ hχ hgeneric C).mpr
    (semistable_and_balanced_of_characterNonvanishing b χ C hC).1

end Quiver.RepSpace.Reduction
