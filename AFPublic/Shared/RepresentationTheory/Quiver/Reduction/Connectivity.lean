/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Stability
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.DirectSum
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.Closed
public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.Chart
public import AFPublic.Shared.RepresentationTheory.Quiver.GenericHomExt
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.CharZero.Infinite

/-!
# Strong connectivity from stability of the total dimension

## Main declarations

* `IsDimensionStable`: stability phrased using dimensions of subrepresentations.
* `CutStronglyConnected`: the finite directed cut criterion for strong connectivity.
* `cutStronglyConnected_of_stable_sum`: the Ext-cut argument of `reduction-theorem-2`.

The summands may already include their full multiplicities. Only weight zero, nonzero
summands, and vanishing of Ext across absent arrows are needed. No Luna theorem is used.
-/

@[expose] public section

noncomputable section

namespace Quiver.RepSpace.Reduction

universe u v w t s

variable {k : Type u} [Field k] {Q : Type v} [Quiver.{w} Q] [Fintype Q]
variable [∀ i j : Q, Finite (i ⟶ j)]

/-- King's strict inequalities in terms of subrepresentation dimensions. -/
def IsDimensionStable {b : Q → ℕ} (θ : Q → ℤ) (A : CoordRep k Q b) : Prop :=
  b ≠ 0 ∧ weight θ b = 0 ∧ ∀ d : Q → ℕ, d ≠ 0 → d ≠ b →
    HasSubrepOfDim A d → weight θ d < 0

/-- Strong connectivity expressed by the nonempty proper cut criterion. -/
def CutStronglyConnected {I : Type*} [Fintype I] (R : I → I → Prop) : Prop :=
  ∀ s : Finset I, s.Nonempty → s ≠ Finset.univ →
    ∃ i ∈ s, ∃ j, j ∉ s ∧ R i j

omit [Fintype Q] [∀ i j : Q, Finite (i ⟶ j)] in
/-- The cut criterion implies the usual reachability definition of strong connectivity. -/
theorem CutStronglyConnected.reachable {J : Type*} [Fintype J] {R : J → J → Prop}
    (hc : CutStronglyConnected R) (i j : J) : Relation.ReflTransGen R i j := by
  classical
  by_contra hn
  let s := Finset.univ.filter (Relation.ReflTransGen R i)
  have hi : i ∈ s := by simp [s, Relation.ReflTransGen.refl]
  have hj : j ∉ s := by simpa [s] using hn
  have hs : s ≠ Finset.univ := by
    intro he
    exact hj (he.symm ▸ Finset.mem_univ j)
  obtain ⟨a, ha, b, hb, hab⟩ := hc s ⟨i, hi⟩ hs
  have hia : Relation.ReflTransGen R i a := (Finset.mem_filter.mp ha).2
  exact hb (by simp [s, hia.tail hab])

variable {I : Type s} [Fintype I]
variable {V : I → Q → Type t}
variable [∀ a i, AddCommGroup (V a i)] [∀ a i, Module k (V a i)]
variable [∀ a i, FiniteDimensional k (V a i)]

/-- A zero-weight proper subdimension that occurs everywhere contradicts a stable point. -/
theorem not_genericExt_eq_zero_of_stable [IsAlgClosed k] [CharZero k]
    {d e : Q → ℕ} {θ : Q → ℤ}
    (A : CoordRep k Q (fun i ↦ d i + e i)) (hA : IsDimensionStable θ A)
    (hd : d ≠ 0) (he : e ≠ 0) (hw : weight θ d = 0) :
    genericExt d e k ≠ 0 := by
  intro h
  have hs := (forall_hasSubrepOfDim_iff_genericExt_eq_zero (α := d) (β := e)).mpr h A
  have hproper : d ≠ (fun i ↦ d i + e i) := by
    intro hd'
    apply he
    funext i
    have hi := congrFun hd' i
    simp only [Pi.zero_apply]
    lia
  have hn := hA.2.2 d hd hproper hs
  lia

/-- The Ext-cut proof, valid for summands with their full multiplicities already included.
`R` can be the Ext-arrow relation on the distinct stable factors: repeating factors
preserves Ext vanishing by `finrank_extSpace_pi` and `finrank_extSpace_pi_source`. -/
theorem cutStronglyConnected_of_stable_sum [IsAlgClosed k] [CharZero k]
    (B : ∀ a, RepSpace k Q (V a)) (θ : Q → ℤ) (R : I → I → Prop)
    (hzero : ∀ a, weight θ (fun i ↦ Module.finrank k (V a i)) = 0)
    (hnonzero : ∀ a, ∃ i, 0 < Module.finrank k (V a i))
    (hExt : ∀ a b, ¬ R a b → Module.finrank k (extSpace (B a) (B b)) = 0)
    (hstable : ∃ A : CoordRep k Q (fun i ↦ ∑ a, Module.finrank k (V a i)),
      IsDimensionStable θ A) : CutStronglyConnected R := by
  classical
  intro s hs hproper
  by_contra hcut
  have hc : ∀ a ∈ s, ∀ b, b ∉ s → ¬ R a b := by
    grind
  let d : Q → ℕ := fun i ↦ ∑ a : {a // a ∈ s}, Module.finrank k (V a.val i)
  let e : Q → ℕ := fun i ↦ ∑ a : {a // a ∉ s}, Module.finrank k (V a.val i)
  have hde : (fun i ↦ d i + e i) = (fun i ↦ ∑ a, Module.finrank k (V a i)) := by
    funext i
    dsimp [d, e]
    convert Fintype.sum_subtype_add_sum_subtype (fun a ↦ a ∈ s)
      (fun a ↦ Module.finrank k (V a i)) using 1
    congr 2
    ext x
    simp
  have hsum_ne_zero (p : I → Prop) [Fintype {a // p a}] (hp : ∃ a, p a) :
      (fun i ↦ ∑ a : {a // p a}, Module.finrank k (V a.val i)) ≠ 0 := by
    obtain ⟨a, ha⟩ := hp
    obtain ⟨i, hi⟩ := hnonzero a
    have hb := Finset.single_le_sum (fun b _ ↦ Nat.zero_le
      (Module.finrank k (V b.val i))) (Finset.mem_univ (⟨a, ha⟩ : {a // p a}))
    intro hz
    have hh := congrFun hz i
    change (∑ a : {a // p a}, Module.finrank k (V a.val i)) = 0 at hh
    lia
  have hd : d ≠ 0 := hsum_ne_zero (· ∈ s) hs
  have he : e ≠ 0 := hsum_ne_zero (· ∉ s) (by
    by_contra! h
    exact hproper (Finset.eq_univ_of_forall h))
  have hw : weight θ d = 0 := by
    unfold weight d
    simp only [Nat.cast_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun a _ ↦ hzero a.val
  let C := piRep (fun a : {a // a ∈ s} ↦ B a.val)
  let D := piRep (fun a : {a // a ∉ s} ↦ B a.val)
  have hCD : Module.finrank k (extSpace C D) = 0 := by
    dsimp [C, D]
    rw [finrank_extSpace_pi_source]
    apply Finset.sum_eq_zero
    intro a _
    rw [finrank_extSpace_pi]
    exact Finset.sum_eq_zero fun b _ ↦ hExt a.val b.val (hc a.val a.property b.val b.property)
  have hgen : genericExt d e k = 0 := by
    have hl := genericExt_le_of_finrank (α := d) (β := e) C D
      (fun i ↦ by simp only [Module.finrank_pi_fintype, d])
      (fun i ↦ by simp only [Module.finrank_pi_fintype, e])
    lia
  have hstable' : ∃ A : CoordRep k Q (fun i ↦ d i + e i),
      IsDimensionStable θ A := hde.symm ▸ hstable
  obtain ⟨A, hA⟩ := hstable'
  exact not_genericExt_eq_zero_of_stable A hA hd he hw hgen

/-- The local Ext quiver on distinct factors is strongly connected even when the total
stable dimension uses arbitrary positive multiplicities. -/
theorem localExt_cutStronglyConnected [IsAlgClosed k] [CharZero k]
    (u : I → Q → ℕ) (U : ∀ i, CoordRep k Q (u i)) (m : I → ℕ)
    (θ : Q → ℤ) (hm : ∀ i, 0 < m i) (hu : ∀ i, ∃ v, 0 < u i v)
    (hzero : ∀ i, weight θ (u i) = 0)
    (hstable : ∃ A : CoordRep k Q (fun v ↦ ∑ i, m i * u i v), IsDimensionStable θ A) :
    CutStronglyConnected (fun i j ↦ 0 < Module.finrank k (extSpace (U i) (U j))) := by
  classical
  let B := fun i ↦ piRep (fun _ : Fin (m i) ↦ U i)
  have hdim : ∀ i v,
      Module.finrank k (Fin (m i) → (Fin (u i v) → k)) = m i * u i v := by
    intro i v
    rw [Module.finrank_pi_fintype]
    simp
  apply cutStronglyConnected_of_stable_sum B θ
    (fun i j ↦ 0 < Module.finrank k (extSpace (U i) (U j)))
  · intro i
    simp_rw [hdim]
    have heq : weight θ (fun v ↦ m i * u i v) = (m i : ℤ) * weight θ (u i) := by
      simp only [weight, Nat.cast_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      ring
    rw [heq, hzero, mul_zero]
  · intro i
    obtain ⟨v, hv⟩ := hu i
    exact ⟨v, by rw [hdim]; exact Nat.mul_pos (hm i) hv⟩
  · intro i j hn
    have he : Module.finrank k (extSpace (U i) (U j)) = 0 := by lia
    dsimp [B]
    rw [finrank_extSpace_repeated, he, mul_zero]
  · have hdimtot : (fun v ↦ ∑ i,
        Module.finrank k (Fin (m i) → (Fin (u i v) → k))) =
        (fun v ↦ ∑ i, m i * u i v) := by
      funext v
      simp only [hdim]
    exact hdimtot.symm ▸ hstable

omit [∀ i j : Q, Finite (i ⟶ j)] in
/-- The strict carrier inequalities imply the dimension formulation used above. -/
theorem isDimensionStable_of_subrep_inequalities {b : Q → ℕ} (θ : Q → ℤ)
    (A : CoordRep k Q b) (hb : b ≠ 0) (hw : weight θ b = 0)
    (hstrict : ∀ K : Subrep A, (∃ i, K.carrier i ≠ ⊥) →
      (∃ i, K.carrier i ≠ ⊤) → weight θ (fun i ↦ Module.finrank k (K.carrier i)) < 0) :
    IsDimensionStable θ A := by
  refine ⟨hb, hw, fun d hd hdb hsub ↦ ?_⟩
  obtain ⟨K, hK⟩ := hsub
  have hbot : ∃ i, K.carrier i ≠ ⊥ := by
    by_contra! hn
    apply hd
    funext i
    change d i = 0
    rw [← hK i, hn i]
    simp
  have htop : ∃ i, K.carrier i ≠ ⊤ := by
    by_contra! hn
    apply hdb
    funext i
    rw [← hK i, hn i]
    simp
  simpa only [hK] using hstrict K hbot htop

end Quiver.RepSpace.Reduction
