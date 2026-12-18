/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.TraceModuleGraded
public import AFPublic.Shared.RingTheory.TraceModuleFrame
public import AFPublic.Shared.RingTheory.TraceModuleOrder
import AFPublic.Shared.RingTheory.Derivation.TransverseBracket
import Mathlib.Tactic

/-!
# Vector fields on derivative spaces in Lemma 9.2 (`lem:symbol`)

A field preserving the generating space preserves every derivative space.
Hence its commutators preserve the saving condition for any equivalent filtration.
-/

public section

noncomputable section

namespace DifferentialModule.OrderFiltration

variable {K : Type*} [Field K] {m n : ℕ}

abbrev Expressions (K : Type*) [Field K] (m n : ℕ) := Free K (Fin m) (Fin n)

variable (δ : Fin m → Derivation ℤ K K)

/-- Differentiate in a direction of the frame. -/
@[expose] def along (x : Fin m → K) : AddMonoid.End (Expressions K m n) where
  toFun v := ∑ i, x i • connection δ i v
  map_zero' := by simp
  map_add' v w := by simp [smul_add, Finset.sum_add_distrib]

@[simp] theorem along_apply (x : Fin m → K) (v : Expressions K m n) :
    along δ x v = ∑ i, x i • connection δ i v := rfl

@[simp] theorem along_single (i : Fin m) :
    along (n := n) δ (Pi.single i 1) = connection δ i := by
  ext v : 1
  simp [Pi.single_apply]
  rfl

theorem along_smul (x : Fin m → K) (c : K) (v : Expressions K m n) :
    along δ x (c • v) = vectorField δ x c • v + c • along δ x v := by
  simp only [along_apply, connection_smul, smul_add, Finset.sum_add_distrib, vectorField_apply,
    Finset.sum_smul, Finset.smul_sum, smul_smul, mul_comm c]

theorem along_bracket (hδ : ∀ i j c, δ i (δ j c) = δ j (δ i c)) (x y : Fin m → K) :
    along (n := n) δ x * along δ y - along δ y * along δ x =
      along δ (vectorBracket δ x y) := by
  ext v : 1
  have act (p q : Fin m → K) :
      along δ p (along δ q v) =
        ∑ j, vectorField δ p (q j) • connection δ j v +
          ∑ i, ∑ j, (p i * q j) • connection δ i (connection δ j v) := by
    rw [along_apply δ q, map_sum]
    simp_rw [along_smul, Finset.sum_add_distrib, along_apply, Finset.smul_sum, smul_smul]
    congr 1
    rw [Finset.sum_comm]
    simp [mul_comm]
  change along δ x (along δ y v) - along δ y (along δ x v) = _
  rw [act, act, along_apply]
  have e : (∑ i, ∑ j, (x i * y j) • connection δ i (connection δ j v)) =
      ∑ i, ∑ j, (y i * x j) • connection δ i (connection δ j v) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_comm, connection_commute δ hδ i j v]
  simp only [e, vectorBracket, sub_smul, Finset.sum_sub_distrib]
  abel

variable (U : Submodule K (Expressions K m n))

/-- Adjoin all first derivatives. -/
@[expose] def step : Submodule K (Expressions K m n) :=
  U ⊔ Submodule.span K {v | ∃ i w, w ∈ U ∧ v = connection δ i w}

theorem le_step : U ≤ step δ U := le_sup_left

theorem mem_step (i : Fin m) {v} (h : v ∈ U) : connection δ i v ∈ step δ U :=
  Submodule.mem_sup_right (Submodule.subset_span ⟨i, v, h, rfl⟩)

theorem step_le {W : Submodule K (Expressions K m n)} (h : U ≤ W)
    (hd : ∀ i v, v ∈ U → connection δ i v ∈ W) : step δ U ≤ W :=
  sup_le h (Submodule.span_le.mpr fun _ ⟨i, v, hv, e⟩ ↦ e ▸ hd i v hv)

theorem step_mono : Monotone (step (n := n) δ) :=
  fun _ _ h ↦ step_le δ _ (h.trans (le_step δ _)) (fun i _ hv ↦ mem_step δ _ i (h hv))

/-- Generate the filtration by successive differentiation. -/
@[expose] def tower (d : ℕ) := (step δ)^[d] U

theorem tower_succ (d : ℕ) : tower δ U (d + 1) = step δ (tower δ U d) :=
  Function.iterate_succ_apply' _ _ _

theorem tower_mono : Monotone (tower δ U) :=
  monotone_nat_of_le_succ fun d ↦ by rw [tower_succ]; exact le_step δ _

theorem raises_along (x : Fin m → K) : Raises (tower δ U) 1 (along δ x) := by
  intro d v hv
  rw [tower_succ, along_apply]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (mem_step δ _ i hv)

theorem tower_stable (hδ : ∀ i j c, δ i (δ j c) = δ j (δ i c)) (x : Fin m → K)
    (hx : ∀ v ∈ U, along δ x v ∈ U) : Raises (tower δ U) 0 (along δ x) := by
  intro d
  induction d with
  | zero => exact hx
  | succ d ih =>
    rw [Nat.add_zero, tower_succ]
    intro v hv
    let W := tower δ U d
    obtain ⟨w, hw, t, ht, rfl⟩ := Submodule.mem_sup.mp hv
    rw [map_add]
    refine Submodule.add_mem _ (le_step δ W (ih w hw)) ?_
    clear hv
    induction ht using Submodule.span_induction with
    | zero => simp
    | add f g _ _ hf hg => rw [map_add]; exact Submodule.add_mem _ hf hg
    | smul c f hf h =>
      rw [along_smul]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _
        (show f ∈ step δ W from Submodule.mem_sup_right hf)) (Submodule.smul_mem _ _ h)
    | mem f hf =>
      obtain ⟨i, t, ht, rfl⟩ := hf
      have e := DFunLike.congr_fun (along_bracket (n := n) δ hδ x (Pi.single i 1)) t
      rw [along_single] at e
      change along δ x (connection δ i t) - connection δ i (along δ x t) = _ at e
      rw [sub_eq_iff_eq_add.mp e]
      exact Submodule.add_mem _ (by rw [← tower_succ]; exact raises_along δ U _ d t ht)
        (mem_step δ W i (ih t ht))

/-- Directions with nilpotent action on the successive quotients form a subspace. -/
@[expose] def directions (hδ : ∀ i j c, δ i (δ j c) = δ j (δ i c)) :
    Submodule K (Fin m → K) where
  carrier := {x | Slow (tower δ U) (along δ x)}
  zero_mem' := by
    refine ⟨1, fun d v _ ↦ ?_⟩
    simp
  add_mem' {x y} hx hy := by
    have e : along (n := n) δ (x + y) = along δ x + along δ y := by
      ext v : 1
      change along δ (x + y) v = along δ x v + along δ y v
      simp [add_smul, Finset.sum_add_distrib]
    change Slow (tower δ U) (along δ _)
    rw [e]
    apply Slow.add (raises_along δ U x) (raises_along δ U y) _ hx hy
    rw [along_bracket δ hδ]
    exact raises_along δ U _
  smul_mem' c x hx := by
    let C : AddMonoid.End (Expressions K m n) := c • AddMonoidHom.id _
    have e : along (n := n) δ (c • x) = C * along δ x := by
      ext v : 1
      change along δ (c • x) v = c • along δ x v
      simp [Finset.smul_sum, smul_smul]
    change Slow (tower δ U) (along δ _)
    rw [e]
    apply Slow.mul (fun d v hv ↦ (tower δ U d).smul_mem c hv) (raises_along δ U x) _ hx
    intro d v hv
    change c • along δ x v - along δ x (c • v) ∈ tower δ U d
    rw [along_smul, sub_add_cancel_right]
    exact Submodule.neg_mem _ (Submodule.smul_mem _ _ hv)

end DifferentialModule.OrderFiltration
