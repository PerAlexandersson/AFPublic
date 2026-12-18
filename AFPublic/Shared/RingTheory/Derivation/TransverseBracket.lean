/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.RingTheory.Derivation.Lie
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.Ring

/-! # Bracket generation on a transverse submodule -/

public section

namespace Derivation

variable {K : Type*} [Field K]

local notation "D" => Derivation ℤ K K

/-- A submodule of derivations is involutive when it is closed under the commutator. -/
@[expose] def IsInvolutive (V : Submodule K D) : Prop :=
  ∀ X ∈ V, ∀ Y ∈ V, ⁅X, Y⁆ ∈ V

private theorem smul_commutator (a : K) (X Y : D) :
    ⁅a • X, Y⁆ = a • ⁅X, Y⁆ - Y a • X := by
  ext x
  simp only [commutator_apply, _root_.sub_apply, _root_.smul_apply, smul_eq_mul, leibniz]
  ring

/-- The smallest subspace closed under brackets and containing the given family
exists, even when the space of all derivations is infinite-dimensional. -/
theorem exists_involutive_span {ι : Type} (A : ι → Submodule K D) :
    ∃ U : Submodule K D, IsInvolutive U ∧ (∀ i, A i ≤ U) ∧
      ∀ P : Submodule K D, IsInvolutive P → (∀ i, A i ≤ P) → U ≤ P := by
  let T : Set (Submodule K D) := {P | IsInvolutive P ∧ ∀ i, A i ≤ P}
  refine ⟨sInf T, fun X hx Y hy ↦ Submodule.mem_sInf.mpr fun P hp ↦
    hp.1 X (Submodule.mem_sInf.mp hx P hp) Y (Submodule.mem_sInf.mp hy P hp),
    fun i ↦ le_sInf fun _ hp ↦ hp.2 i, fun P hp h ↦ sInf_le (show P ∈ T from ⟨hp, h⟩)⟩

/-- The fields in a subspace that preserve it under brackets form an involutive
subspace. We use this both on the transverse frame and on the linear symbols
in a prime ideal in the proof of `lem:symbol`. -/
theorem exists_involutive_normalizer (S : Submodule K D) :
    ∃ N : Submodule K D, IsInvolutive N ∧
      ∀ X, X ∈ N ↔ X ∈ S ∧ ∀ Y ∈ S, ⁅X, Y⁆ ∈ S := by
  let N : Submodule K D :=
    { carrier := {X | X ∈ S ∧ ∀ Y ∈ S, ⁅X, Y⁆ ∈ S}
      zero_mem' := ⟨S.zero_mem, fun _ _ ↦ by rw [zero_lie]; exact S.zero_mem⟩
      add_mem' := fun hX hY ↦ ⟨S.add_mem hX.1 hY.1, fun Z hZ ↦ by
        rw [add_lie]
        exact S.add_mem (hX.2 Z hZ) (hY.2 Z hZ)⟩
      smul_mem' := fun a _ hX ↦ ⟨S.smul_mem a hX.1, fun Y hY ↦ by
        rw [smul_commutator]
        exact S.sub_mem (S.smul_mem a (hX.2 Y hY)) (S.smul_mem (Y a) hX.1)⟩ }
  refine ⟨N, fun X hX Y hY ↦ ⟨hX.2 Y hY.1, fun Z hZ ↦ ?_⟩, fun _ ↦ Iff.rfl⟩
  rw [eq_sub_of_add_eq (leibniz_lie X Y Z).symm]
  exact S.sub_mem (hX.2 _ (hY.2 Z hZ)) (hY.2 _ (hX.2 Z hZ))

/-- To show that the sum of two involutive subspaces is involutive, it suffices
to check the mixed brackets on generators of the second subspace. -/
theorem IsInvolutive.sup_of_generators {ι : Type} {C U : Submodule K D}
    (hC : IsInvolutive C) (hU : IsInvolutive U) (A : ι → Submodule K D)
    (hAU : ∀ i, A i ≤ U)
    (hmin : ∀ P : Submodule K D, IsInvolutive P → (∀ i, A i ≤ P) → U ≤ P)
    (hmix : ∀ i, ∀ X ∈ A i, ∀ Y ∈ C, ⁅X, Y⁆ ∈ C ⊔ U) : IsInvolutive (C ⊔ U) := by
  let S := C ⊔ U
  have hCS : C ≤ S := le_sup_left
  have hUS : U ≤ S := le_sup_right
  obtain ⟨N, hN, hmem⟩ := exists_involutive_normalizer S
  have hAN (i : ι) : A i ≤ N := by
    refine fun X hX ↦ (hmem X).mpr ⟨hUS (hAU i hX), fun Y hY ↦ ?_⟩
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hY
    rw [lie_add]
    exact S.add_mem (hmix i X hX y hy) (hUS (hU X (hAU i hX) z hz))
  have hnorm (X : D) (hX : X ∈ U) : ∀ Y ∈ S, ⁅X, Y⁆ ∈ S :=
    ((hmem X).mp (hmin N hN hAN hX)).2
  intro X hX Y hY
  obtain ⟨x, hx, u, hu, rfl⟩ := Submodule.mem_sup.mp hX
  rw [add_lie]
  refine S.add_mem ?_ (hnorm u hu Y hY)
  obtain ⟨y, hy, v, hv, rfl⟩ := Submodule.mem_sup.mp hY
  rw [lie_add]
  refine S.add_mem (hCS (hC x hx y hy)) ?_
  rw [← lie_skew x v]
  exact S.neg_mem (hnorm v hv x (hCS hx))

/-- Intersecting bracket generators with an involutive complement yields bracket
generators for that complement when the other summand is common to all generators. -/
theorem transverse_bracket {ι : Type} (W C H : Submodule K D) (A : ι → Submodule K D)
    (hc : ∀ i, C ≤ A i) (ha : ∀ i, A i ≤ W) (hinv : ∀ i, IsInvolutive (A i))
    (hC : IsInvolutive C) (hH : IsInvolutive H) (hs : W = C ⊔ H) (hi : Disjoint C H)
    (hg : ∀ B : Submodule K D, IsInvolutive B → (∀ i, A i ≤ B) → W ≤ B)
    (B : Submodule K D) (hb : IsInvolutive B) (hle : ∀ i, H ⊓ A i ≤ B) : H ≤ B := by
  obtain ⟨U, hU, hAU, hmin⟩ := exists_involutive_span (fun i ↦ H ⊓ A i)
  have hUH : U ≤ H := hmin H hH fun _ ↦ inf_le_left
  let S := C ⊔ U
  have hAS (i : ι) : A i ≤ S := by
    calc
      A i = (C ⊔ H) ⊓ A i := by rw [← hs, inf_eq_right.mpr (ha i)]
      _ = C ⊔ (H ⊓ A i) := sup_inf_assoc_of_le H (hc i)
      _ ≤ S := sup_le_sup_left (hAU i) C
  have hS : IsInvolutive S := hC.sup_of_generators hU _ hAU hmin
    fun i X hx Y hy ↦ hAS i (hinv i X hx.2 Y (hc i hy))
  have hHS : H ≤ S := (show H ≤ W by rw [hs]; exact le_sup_right).trans (hg S hS hAS)
  have hSU : S ⊓ H = U := by
    change (C ⊔ U) ⊓ H = U
    rw [sup_comm C U, sup_inf_assoc_of_le C hUH, hi.eq_bot, sup_bot_eq]
  exact (le_inf hHS le_rfl).trans (hSU.le.trans (hmin B hb hle))

end Derivation
