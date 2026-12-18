/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.Derivation.ClosedRestriction
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.SplitIfs

/-! # Commuting derivations transverse to a common kernel -/

public section

namespace Derivation

/-- In a bracket-closed space of derivations, a common kernel of closed forms has
a commuting complementary frame whose derivations normalize the kernel. -/
theorem exists_commuting_frame {K σ : Type} [Field K] [Finite σ]
    (W C : Submodule K (Derivation ℤ K K)) [FiniteDimensional K W]
    (hC : C ≤ W) (hW : ∀ X ∈ W, ∀ Y ∈ W, ⁅X, Y⁆ ∈ W)
    (θ : σ → Module.Dual K (Derivation ℤ K K)) (ht : ∀ i, IsClosedFormOn W (θ i))
    (hw : ∀ X ∈ W, X ∈ C ↔ ∀ i, θ i X = 0) :
    ∃ (m : ℕ) (δ : Fin m → Derivation ℤ K K), LinearIndependent K δ ∧
      (∀ i j x, δ i (δ j x) = δ j (δ i x)) ∧ (∀ X ∈ C, ∀ i, ⁅X, δ i⁆ ∈ C) ∧
      W = C ⊔ Submodule.span K (Set.range δ) ∧
      Disjoint C (Submodule.span K (Set.range δ)) := by
  classical
  let η (a : K) : Module.Dual K (Derivation ℤ K K) :=
    { toFun := fun X ↦ X a, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hη (a : K) : IsClosedFormOn W (η a) := fun _ _ _ _ ↦ (commutator_apply a).symm
  let θW (i : σ) : Module.Dual K W := (θ i).comp W.subtype
  let ηW (a : K) : Module.Dual K W := (η a).comp W.subtype
  have hspan : Submodule.span K (Set.range ηW) = ⊤ := by
    let T := Submodule.span K (Set.range ηW)
    have hbot : T.dualCoannihilator = ⊥ := by
      refine (Submodule.eq_bot_iff _).mpr fun X hX ↦ Subtype.ext ?_
      ext a
      exact (Submodule.mem_dualCoannihilator X).mp hX (ηW a)
        (Submodule.subset_span (Set.mem_range_self a))
    change T = ⊤
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := T), hbot,
      Submodule.dualAnnihilator_bot]
  obtain ⟨S, hS, hspanS, hiS⟩ := exists_linearIndependent K (Set.range θW)
  obtain ⟨B, hB, hSB, hspanB, hiB⟩ :=
    exists_linearIndepOn_id_extension (show LinearIndepOn K id S from hiS)
      (show S ⊆ S ∪ Set.range ηW from Set.subset_union_left)
  have htop : Submodule.span K B = ⊤ := by
    apply top_unique
    rw [← hspan]
    exact Submodule.span_le.mpr fun _ hf ↦ hspanB (Or.inr hf)
  let bD : Module.Basis B K (Module.Dual K W) := Module.Basis.mk
    (show LinearIndependent K ((↑) : B → Module.Dual K W) from hiB)
    (by rw [Subtype.range_coe, htop])
  have hbD (i : B) : bD i = i.val := Module.Basis.mk_apply _ _ _
  let _ : Finite B := bD.linearIndependent.finite
  let e := Module.evalEquiv K W
  let b := bD.dualBasis.map e.symm
  let d (i : B) : Derivation ℤ K K := b i
  have hbi (j i : B) : j.val (b i) = if j = i then 1 else 0 := by
    have hval := congrArg (fun f : Module.Dual K (Module.Dual K W) ↦ f (bD j))
      (e.apply_symm_apply (bD.dualBasis i))
    simpa only [b, Module.Basis.map_apply, e, Module.evalEquiv_apply, Module.Dual.eval_apply,
      hbD] using hval.trans (bD.dualBasis_apply_self i j)
  have hsep (z : W) (hz : ∀ j : B, j.val z = 0) : z = 0 := by
    refine e.injective (bD.ext fun j ↦ ?_)
    change (bD j) z = (bD j) 0
    rw [hbD, map_zero]
    exact hz j
  have hclosed (j : B) : ∃ α, IsClosedFormOn W α ∧ ∀ X : W, j.val X = α X := by
    rcases hB j.2 with hs | he
    · obtain ⟨i, hi⟩ := hS hs
      exact ⟨θ i, ht i, fun X ↦ congrArg (fun f : Module.Dual K W ↦ f X) hi.symm⟩
    · obtain ⟨a, ha⟩ := he
      exact ⟨η a, hη a, fun X ↦ congrArg (fun f : Module.Dual K W ↦ f X) ha.symm⟩
  have hconstant (X : Derivation ℤ K K) (p : Prop) [Decidable p] :
      X (if p then 1 else 0) = 0 := by
    split_ifs
    · exact X.map_one_eq_zero
    · exact X.map_zero
  have hbr (i j : B) : ⁅d i, d j⁆ = 0 := by
    let z : W := ⟨⁅d i, d j⁆, hW (d i) (b i).2 (d j) (b j).2⟩
    have hz : z = 0 := hsep z fun l ↦ by
      obtain ⟨α, hα, hαW⟩ := hclosed l
      rw [hαW z]
      change α ⁅d i, d j⁆ = 0
      rw [← hα (d i) (b i).2 (d j) (b j).2, ← hαW (b j), ← hαW (b i), hbi, hbi]
      simp only [hconstant, sub_self]
    exact congrArg Subtype.val hz
  have hmemC (X : W) : (X : Derivation ℤ K K) ∈ C ↔ ∀ i : S, i.val X = 0 := by
    rw [hw X X.2]
    refine ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩
    · obtain ⟨j, hj⟩ := hS i.2
      rw [← hj]
      exact h j
    · have hle : Submodule.span K S ≤ (Module.Dual.eval K W X).ker :=
        Submodule.span_le.mpr fun s hs ↦ h ⟨s, hs⟩
      have hm : θW i ∈ Submodule.span K S := by
        rw [hspanS]
        exact Submodule.subset_span (Set.mem_range_self i)
      exact LinearMap.mem_ker.mp (hle hm)
  let _ : Fintype S := ((Set.finite_range θW).subset hS).fintype
  let E := Fintype.equivFin S
  let idx (s : S) : B := ⟨s.val, hSB s.2⟩
  let t (i : Fin (Fintype.card S)) := idx (E.symm i)
  let δ (i : Fin (Fintype.card S)) := d (t i)
  have htinj : Function.Injective t := fun i j h ↦
    E.symm.injective (Subtype.ext (congrArg (fun a : B ↦ a.val) h))
  let H := Submodule.span K (Set.range δ)
  have hH : H ≤ W := Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact (b (t i)).2)
  have hselected (s : S) : d (idx s) ∈ H := by
    refine Submodule.subset_span ⟨E s, ?_⟩
    change d (idx (E.symm (E s))) = d (idx s)
    rw [E.symm_apply_apply]
  have hli : LinearIndependent K δ :=
    (b.linearIndependent.comp t htinj).map' W.subtype W.ker_subtype
  refine ⟨_, δ, hli, fun i j x ↦ ?_, fun X hX i ↦ ?_, ?_, ?_⟩
  · apply sub_eq_zero.mp
    rw [← commutator_apply]
    exact congrArg (fun X : Derivation ℤ K K ↦ X x) (hbr (t i) (t j))
  · have hb : ⁅X, δ i⁆ ∈ W := hW X (hC hX) (δ i) (b (t i)).2
    refine (hmemC ⟨⁅X, δ i⁆, hb⟩).mpr fun s ↦ ?_
    obtain ⟨j, hj⟩ := hS s.2
    rw [← hj]
    change θ j ⁅X, δ i⁆ = 0
    rw [← ht j X (hC hX) (δ i) (b (t i)).2, (hw X (hC hX)).mp hX j, map_zero, sub_zero]
    change X (θW j (b (t i))) = 0
    rw [hj]
    change X ((idx s).val (b (t i))) = 0
    rw [hbi, hconstant]
  · have hWspan : Submodule.span K (Set.range d) = W := by
      change Submodule.span K (Set.range (W.subtype ∘ b)) = W
      rw [Set.range_comp, ← Submodule.map_span, Module.Basis.span_eq,
        Submodule.map_top, Submodule.range_subtype]
    apply le_antisymm _ (sup_le hC hH)
    rw [← hWspan]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    by_cases hi : i.val ∈ S
    · exact (le_sup_right : H ≤ C ⊔ H) (hselected ⟨i.val, hi⟩)
    · refine (le_sup_left : C ≤ C ⊔ H) ?_
      refine (hmemC (b i)).mpr fun s ↦ ?_
      have hne : i ≠ idx s := fun he ↦ hi ((congrArg (fun a : B ↦ a.val) he).symm ▸ s.2)
      change (idx s).val (b i) = 0
      simp [hbi, Ne.symm hne]
  · refine Submodule.disjoint_def.mpr fun X hXC hXH ↦ ?_
    let z : W := ⟨X, hC hXC⟩
    have hz : z = 0 := hsep z fun j ↦ by
      by_cases hj : j.val ∈ S
      · exact (hmemC z).mp hXC ⟨j.val, hj⟩
      · obtain ⟨α, _, hαW⟩ := hclosed j
        rw [hαW z]
        have hle : H ≤ LinearMap.ker α := by
          apply Submodule.span_le.mpr
          rintro _ ⟨i, rfl⟩
          change α (δ i) = 0
          rw [← hαW (b (t i))]
          have hne : t i ≠ j := fun he ↦ hj (congrArg (fun a : B ↦ a.val) he ▸ (E.symm i).2)
          simp [hbi, Ne.symm hne]
        exact hle hXH
    exact congrArg Subtype.val hz

end Derivation
