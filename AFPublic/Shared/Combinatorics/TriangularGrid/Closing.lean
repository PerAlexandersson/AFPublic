/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.Combinatorics.TriangularGrid.Defs
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.List.Cycle
import Mathlib.Data.List.Nodup
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-!
# Closing the hive walk

We close the walk abstractly from its eight local invariants. A finite invariant
set supplies a periodic orbit. We excise repeated darts by retaining the segment
whose terminal incoming turn permits the initial outgoing turn. In particular a
counterclockwise arrival permits every continuation of a clockwise arrival.

A strictly increasing coordinate weight under a clockwise-counterclockwise pair
excludes strict alternation and gives the support majority. Boundary containment
follows from the zero-boundary variation and the local swerve conditions.

## Main declarations

* `TriGrid.Closing.NoNegative`: the two forbidden flat-rhombus passes, including the seam.
* `TriGrid.exists_closedWalk`: abstract closing, conditional on the eight WP5 invariants
  and the WP3 height/nonnegative-slack interface supplied as explicit arguments.
-/

namespace TriGrid

private theorem split_repeat {α β : Type*} (p : α → β) (l : List α)
    (h : ¬ (l.map p).Nodup) :
    ∃ a b xs ys zs, l = xs ++ (a :: (ys ++ (b :: zs))) ∧ p a = p b := by
  classical
  induction l with
  | nil => simp at h
  | cons a l ih =>
    by_cases hn : (l.map p).Nodup
    · have ha : p a ∈ l.map p := by simpa [hn] using h
      obtain ⟨b, hb, hab⟩ := List.mem_map.mp ha
      obtain ⟨ys, zs, rfl⟩ := List.append_of_mem hb
      exact ⟨a, b, [], ys, zs, by simp, hab.symm⟩
    · grind

private theorem cyclic_rotate {α : Type*} {R : α → α → Prop} (xs ys : List α)
    (h : Cycle.Chain R (xs ++ ys : List α)) :
    Cycle.Chain R (ys ++ xs : List α) := by
  have he : (↑(xs ++ ys) : Cycle α) = ↑(ys ++ xs) :=
    Quot.sound ⟨xs.length, List.rotate_append_length_eq xs ys⟩
  exact he ▸ h

private theorem replace_head {α : Type*} {R : α → α → Prop}
    {a b : α} {xs : List α} (h : (a :: xs).IsChain R)
    (hab : ∀ t, R a t → R b t) : (b :: xs).IsChain R := by
  cases xs with
  | nil => exact .singleton _
  | cons t xs =>
    exact List.isChain_cons_cons.mpr
      ⟨hab t (List.isChain_cons_cons.mp h).1, (List.isChain_cons_cons.mp h).2⟩

/-- Source neighbourhoods of vertices with the same projection are comparable. -/
private theorem simple_projected_cycle {α β : Type*} (p : α → β)
    (R : α → α → Prop)
    (hcomp : ∀ a b, p a = p b →
      (∀ t, R a t → R b t) ∨ (∀ t, R b t → R a t))
    (hex : ∃ l : List α, l ≠ [] ∧ Cycle.Chain R l) :
    ∃ l : List α, l ≠ [] ∧ Cycle.Chain R l ∧ (l.map p).Nodup := by
  classical
  have hex' : ∃ m : ℕ, ∃ l : List α,
      l.length = m ∧ l ≠ [] ∧ Cycle.Chain R l :=
    let ⟨l, hn, hc⟩ := hex
    ⟨l.length, l, rfl, hn, hc⟩
  obtain ⟨l, hlen, hn, hc⟩ := Nat.find_spec hex'
  refine ⟨l, hn, hc, ?_⟩
  by_contra hnd
  obtain ⟨a, b, xs, ys, zs, rfl, hab⟩ := split_repeat p l hnd
  have hrot := cyclic_rotate xs (a :: (ys ++ (b :: zs))) hc
  have hh : (a :: (ys ++ b :: (zs ++ xs ++ [a]))).IsChain R := by
    simpa only [List.cons_append, List.append_assoc, Cycle.chain_coe_cons] using hrot
  have hparts := (List.isChain_cons_split (a := a) (c := b) (l₁ := ys)
    (l₂ := zs ++ xs ++ [a])).mp hh
  rcases hcomp a b hab with hcomp | hcomp
  · have hsmall : Cycle.Chain R (b :: ys) := replace_head hparts.1 hcomp
    have hmin := Nat.find_min' hex' ⟨b :: ys, rfl, by simp, hsmall⟩
    simp only [List.length_append, List.length_cons] at hlen hmin
    lia
  · have hsmall : Cycle.Chain R (a :: (zs ++ xs)) := replace_head hparts.2 hcomp
    have hmin := Nat.find_min' hex' ⟨a :: (zs ++ xs), rfl, by simp, hsmall⟩
    simp only [List.length_append, List.length_cons] at hlen hmin
    lia

private def prevCW (D : Dart) : Dart := ⟨D.p - u (D.k + 2), D.k + 1⟩

private theorem prevCW_cw (D : Dart) : prevCW D.cw = D := by
  cases D with
  | mk p k =>
    have hk : k - 1 + 2 = k + 1 := by ring
    simp [prevCW, Dart.cw, hk]

/-- The pair constraints retained during excision. The incoming turn is stored at its
target. In particular the two-clockwise constraint is attached to the preceding dart. -/
private def SafeEdge {n : ℕ} (W : WalkData n) (a b : State) : Prop :=
  (Supp W.d a.D ∨ a.cw = true) ∧
  b.D = (if b.cw then a.D.cw else a.D.ccw) ∧
  (b.cw = false → ¬ Flat n W.f a.D.negRhomb.1 a.D.negRhomb.2) ∧
  (a.cw = true → b.cw = true →
    ¬ Flat n W.f (prevCW a.D).negRhomb.1 (prevCW a.D).negRhomb.2) ∧
  (¬ Supp W.d a.D → b.cw = false ∧ Supp W.d b.D)

private theorem safeEdge_cw {n : ℕ} {W : WalkData n} {a b : State}
    (h : SafeEdge W a b) (hb : b.cw = true) : b.D = a.D.cw := by
  simpa [hb] using h.2.1

private theorem safeEdge_ccw {n : ℕ} {W : WalkData n} {a b : State}
    (h : SafeEdge W a b) (hb : b.cw = false) : b.D = a.D.ccw := by
  simpa [hb] using h.2.1

private theorem safeEdge_comparable {n : ℕ} (W : WalkData n)
    (a b : State) (hab : a.D = b.D) :
    (∀ t, SafeEdge W a t → SafeEdge W b t) ∨
      (∀ t, SafeEdge W b t → SafeEdge W a t) := by
  unfold SafeEdge
  by_cases hs : Supp W.d a.D
  · cases ha : a.cw <;> cases hb : b.cw <;> simp_all
  · cases ha : a.cw <;> cases hb : b.cw <;> simp_all

private theorem good_iterate (step : State → State) (Good : State → Prop)
    (hstep : ∀ s, Good s → Good (step s)) {s : State} (hs : Good s) (i : ℕ) :
    Good (step^[i] s) := by
  induction i with
  | zero => exact hs
  | succ i ih => simpa [Function.iterate_succ_apply'] using hstep _ ih

private theorem good_periodic (step : State → State) (Good : State → Prop)
    (hex : ∃ s, Good s) (hstep : ∀ s, Good s → Good (step s))
    (hfinite : {s | Good s}.Finite) :
    ∃ s, Good s ∧ ∃ m : ℕ, 0 < m ∧ step^[m] s = s := by
  classical
  let : Fintype {s // Good s} := hfinite.fintype
  obtain ⟨s, hs⟩ := hex
  let orbit (i : ℕ) : {s // Good s} := ⟨step^[i] s, good_iterate step Good hstep hs i⟩
  obtain ⟨i, j, he, hij⟩ := Function.not_injective_iff.mp (not_injective_infinite_finite orbit)
  have he' : step^[i] s = step^[j] s := congrArg Subtype.val he
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · refine ⟨step^[i] s, good_iterate step Good hstep hs i, j - i, by lia, ?_⟩
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel (Nat.le_of_lt hlt)]
    exact he'.symm
  · refine ⟨step^[j] s, good_iterate step Good hstep hs j, i - j, by lia, ?_⟩
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel (Nat.le_of_lt hlt)]
    exact he'

private theorem orbit_safe {n : ℕ} (W : WalkData n)
    (step : State → State) (Good : State → Prop)
    (hstep : ∀ s, Good s → Good (step s))
    (hdart : ∀ s, (step s).D = if (step s).cw then s.D.cw else s.D.ccw)
    (hsupp : ∀ s, Good s → Supp W.d s.D ∨ (s.mid = true ∧ s.cw = true))
    (hmid : ∀ s, Good s → s.mid = true →
      (step s).cw = false ∧ Supp W.d (step s).D ∧ (step s).mid = false)
    (hccw : ∀ s, Good s → (step s).cw = false →
      ¬ Flat n W.f s.D.negRhomb.1 s.D.negRhomb.2)
    (hcwcw : ∀ s, Good s → (step s).cw = true → (step (step s)).cw = true →
      ¬ Flat n W.f s.D.negRhomb.1 s.D.negRhomb.2)
    {s : State} (hs : Good s) : SafeEdge W (step s) (step (step s)) := by
  have hs' := hstep s hs
  refine ⟨(hsupp _ hs').imp_right And.right, hdart _, hccw _ hs', ?_, ?_⟩
  · intro h₁ h₂
    have he : prevCW (step s).D = s.D := by
      simp [hdart, h₁, prevCW_cw]
    rw [he]
    exact hcwcw _ hs h₁ h₂
  · grind

private theorem rotate_val {m : ℕ} (i : Fin m) :
    (finRotate m i).val = (i.val + 1) % m := by
  let : NeZero m := i.neZero
  simp only [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod]

private theorem cyclic_get {α : Type*} {R : α → α → Prop}
    {l : List α} (hc : Cycle.Chain R l) (i : Fin l.length) :
    R l[i] l[finRotate l.length i] := by
  cases l with
  | nil => exact Fin.elim0 i
  | cons a xs =>
    have hh : ((a :: xs) ++ [a]).IsChain R := hc
    have hb : i.val + 1 < ((a :: xs) ++ [a]).length := by simp; lia
    have hi := hh.getElem i.val hb
    rw [List.getElem_append_left i.isLt] at hi
    change R ((a :: xs).get i) ((a :: xs).get (finRotate (a :: xs).length i))
    by_cases hlt : i.val + 1 < (a :: xs).length
    · have he : finRotate (a :: xs).length i = ⟨i.val + 1, hlt⟩ := by
        apply Fin.ext
        rw [rotate_val, Nat.mod_eq_of_lt hlt]
      rw [he]
      rw [List.getElem_append_left hlt] at hi
      exact hi
    · have he : i.val + 1 = (a :: xs).length := by lia
      have hr : finRotate (a :: xs).length i = ⟨0, by simp⟩ := by
        apply Fin.ext
        rw [rotate_val, he, Nat.mod_self]
      rw [hr]
      simpa only [he, List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
        List.getElem_cons_zero, List.get_eq_getElem] using hi

private def weight (D : Dart) : ℤ :=
  D.p.1 * (u (D.k + 1)).1 + D.p.2 * (u (D.k + 1)).2

private theorem weight_cw_ccw (D : Dart) : weight D < weight D.cw.ccw := by
  cases D with
  | mk p k =>
    have hk : k - 1 + 1 = k := by ring
    have hv : 0 < (u (k + 1)).1 ^ 2 + (u (k + 1)).2 ^ 2 := by
      fin_cases k <;> decide
    simp only [weight, Dart.cw, Dart.ccw, hk, Prod.add_def]
    nlinarith

private theorem turns_ne (D : Dart) : D.cw ≠ D.ccw := by
  intro he
  have hk := congrArg Dart.k he
  have hn : D.k - 1 ≠ D.k + 1 := by
    grind
  exact hn hk

private theorem safe_support_pair {n : ℕ} (W : WalkData n)
    {l : List State} (hn : l ≠ []) (hc : Cycle.Chain (SafeEdge W) l) :
    ∃ i : Fin l.length, Supp W.d l[i].D ∧ Supp W.d l[finRotate l.length i].D := by
  classical
  let r := finRotate l.length
  have hedge (i : Fin l.length) := cyclic_get hc i
  have hp (i : Fin l.length) (h : ¬ Supp W.d l[i].D) : Supp W.d l[r i].D :=
    ((hedge i).2.2.2.2 h).2
  have hnonempty : (Finset.univ.filter fun i : Fin l.length => Supp W.d l[i].D).Nonempty := by
    have hlen := List.length_pos_of_ne_nil hn
    let i : Fin l.length := ⟨0, hlen⟩
    by_cases hi : Supp W.d l[i].D
    · exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    · exact ⟨r i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp i hi⟩⟩
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun i : Fin l.length => Supp W.d l[i].D)
    (fun i => weight l[i].D) hnonempty
  have his : Supp W.d l[i].D := (Finset.mem_filter.mp hi).2
  by_contra hno
  have hnext : ¬ Supp W.d l[r i].D := fun h => hno ⟨i, his, h⟩
  have hnext' : Supp W.d l[r (r i)].D := hp (r i) hnext
  have hcw : l[r i].cw = true := (hedge (r i)).1.resolve_left hnext
  have hccw : l[r (r i)].cw = false := ((hedge (r i)).2.2.2.2 hnext).1
  have he₁ : l[r i].D = l[i].D.cw := safeEdge_cw (hedge i) hcw
  have he₂ : l[r (r i)].D = l[r i].D.ccw := safeEdge_ccw (hedge (r i)) hccw
  have hle := hmax (r (r i)) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnext'⟩)
  rw [he₂, he₁] at hle
  exact (not_lt_of_ge hle) (weight_cw_ccw l[i].D)

private theorem filter_length_card {α : Type*} (P : α → Prop) [DecidablePred P]
    (l : List α) :
    (l.filter fun a => decide (P a)).length =
      (Finset.univ.filter fun i : Fin l.length => P l[i]).card := by
  rw [Finset.card_filter]
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.length_cons, Fin.sum_univ_succ]
    by_cases ha : P a
    · simp_all [Nat.add_comm]
    · simp_all

open Classical in
private theorem safe_majority {n : ℕ} (W : WalkData n)
    {l : List State} (hn : l ≠ []) (hc : Cycle.Chain (SafeEdge W) l) :
    ((l.map State.D).filter fun D => decide (¬ Supp W.d D)).length <
      ((l.map State.D).filter fun D => decide (Supp W.d D)).length := by
  classical
  let r := finRotate l.length
  let outs := Finset.univ.filter fun i : Fin l.length => ¬ Supp W.d l[i].D
  let ins := Finset.univ.filter fun i : Fin l.length => Supp W.d l[i].D
  have hsub : outs.image r ⊆ ins := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    have hnots := (Finset.mem_filter.mp hi).2
    have hs := ((cyclic_get hc i).2.2.2.2 hnots).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩
  obtain ⟨i, hi, hri⟩ := safe_support_pair W hn hc
  have hstrict : outs.image r ⊂ ins := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub, ?_⟩
    intro he
    have hh : r i ∈ outs.image r := by
      grind
    obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp hh
    have hji' : j = i := r.injective hji
    subst j
    exact (Finset.mem_filter.mp hj).2 hi
  have hcard := Finset.card_lt_card hstrict
  rw [Finset.card_image_of_injective _ r.injective] at hcard
  simp only [List.filter_map, List.length_map, Function.comp_def]
  rw [filter_length_card, filter_length_card]
  exact hcard

private theorem cycle_of_periodic {α : Type*} (step : α → α) (R : α → α → Prop)
    {s : α} {m : ℕ} (hm : 0 < m) (hper : step^[m] s = s)
    (hedge : ∀ i : ℕ, R (step^[i] s) (step^[i + 1] s)) :
    ∃ l : List α, l ≠ [] ∧ Cycle.Chain R l := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  refine ⟨(List.range (k + 1)).map (fun i => step^[i] s), ?_, ?_⟩
  · simp
  · rw [← Cycle.map_coe, Cycle.chain_map, Cycle.chain_range_succ]
    refine ⟨?_, fun i _ => hedge i⟩
    simpa only [Function.iterate_zero_apply, hper] using hedge k

private theorem inner_neighbor {n : ℕ} {p : Vtx} (hp : p ∈ Inner n)
    (k : ZMod 6) : p + u k ∈ Tri n := by
  rcases p with ⟨x, y⟩
  fin_cases k <;> norm_num [u, Inner, Tri, Prod.add_def] at * <;> lia

private theorem inner_tri {n : ℕ} {p : Vtx} (hp : p ∈ Inner n) : p ∈ Tri n :=
  ⟨hp.1.le, hp.2.1.le, hp.2.2.le⟩

private theorem neighbor_back (D : Dart) : (D.p + u D.k) + u (D.k + 3) = D.p := by
  have hu : u (D.k + 3) = -u D.k := by
    generalize D.k = k
    fin_cases k <;> decide
  rw [hu, add_neg_cancel_right]

private theorem inner_edge {n : ℕ} (D : Dart)
    (hi : D.p ∈ Inner n ∨ D.p + u D.k ∈ Inner n) :
    D.p ∈ Tri n ∧ D.p + u D.k ∈ Tri n ∧
      (D.p ∈ Inner n ∨ D.p + u D.k ∈ Inner n) := by
  refine ⟨?_, ?_, hi⟩
  · rcases hi with h | h
    · exact inner_tri h
    · simpa only [neighbor_back] using inner_neighbor h (D.k + 3)
  · rcases hi with h | h
    · exact inner_neighbor h D.k
    · exact inner_tri h

private theorem supp_inner {n : ℕ} (W : WalkData n) {D : Dart}
    (hs : Supp W.d D) : D.p ∈ Inner n ∨ D.p + u D.k ∈ Inner n := by
  by_contra hn
  push Not at hn
  have h₁ := W.hd D.p hn.1
  have h₂ := W.hd (D.p + u D.k) hn.2
  simp only [Supp, h₁, h₂, lt_self_iff_false] at hs

private theorem u_shift_one (k : ZMod 6) :
    u (k + 1) = ![(1, 1), (1, 0), (0, -1), (-1, -1), (-1, 0), (0, 1)] k := by
  fin_cases k <;> decide

private theorem u_shift_two (k : ZMod 6) :
    u (k + 2) = ![(1, 0), (0, -1), (-1, -1), (-1, 0), (0, 1), (1, 1)] k := by
  fin_cases k <;> decide

private theorem opposite_inner {n : ℕ} (D : Dart)
    (h₁ : (prevCW D).p ∈ Inner n) (h₂ : D.p + u (D.k + 1) ∈ Inner n) :
    D.p ∈ Inner n ∨ D.p + u D.k ∈ Inner n := by
  cases D with
  | mk p k =>
    rcases p with ⟨x, y⟩
    simp only [prevCW, u_shift_one, u_shift_two] at h₁ h₂
    fin_cases k <;> norm_num [u, Inner, Prod.add_def, Prod.sub_def] at * <;> lia

private theorem safe_contained {n : ℕ} (W : WalkData n)
    {l : List State} (hc : Cycle.Chain (SafeEdge W) l) (i : Fin l.length) :
    l[i].D.p ∈ Tri n ∧ l[i].D.p + u l[i].D.k ∈ Tri n ∧
      (l[i].D.p ∈ Inner n ∨ l[i].D.p + u l[i].D.k ∈ Inner n) := by
  classical
  apply inner_edge
  by_cases hs : Supp W.d l[i].D
  · exact supp_inner W hs
  let r := finRotate l.length
  let j := r.symm i
  have hj : r j = i := r.apply_symm_apply i
  have hin : SafeEdge W (l.get j) (l.get i) := by
    have hh := cyclic_get hc j
    change SafeEdge W (l.get j) (l.get (r j)) at hh
    simpa only [hj] using hh
  have hout := cyclic_get hc i
  have hcw : l[i].cw = true := hout.1.resolve_left hs
  have he : l[i].D = l[j].D.cw := safeEdge_cw hin hcw
  have hprev : prevCW l[i].D = l[j].D := by rw [he, prevCW_cw]
  have hp : Supp W.d l[j].D := Classical.byContradiction fun h ↦ hs (hin.2.2.2.2 h).2
  have hsnext : Supp W.d l[r i].D := (hout.2.2.2.2 hs).2
  have henext : l[r i].D = l[i].D.ccw := safeEdge_ccw hout (hout.2.2.2.2 hs).1
  -- The only remaining case has both endpoints on the boundary. The supported
  -- predecessor and successor then force interior vertices on opposite sides.
  by_contra hnone
  push Not at hnone
  have hz₁ := W.hd l[i].D.p hnone.1
  have hz₂ := W.hd (l[i].D.p + u l[i].D.k) hnone.2
  have hprevSupp : Supp W.d (prevCW l[i].D) := by simpa only [hprev] using hp
  have hprevInner : (prevCW l[i].D).p ∈ Inner n := by
    by_contra hn
    have hz := W.hd _ hn
    have hright : (prevCW l[i].D).p + u (prevCW l[i].D).k =
        l[i].D.p + u l[i].D.k := by
      rw [hprev]
      rw [he]
      simp only [Dart.cw]
      have hu : u (l[j].D.k + 1) + u (l[j].D.k - 1) = u l[j].D.k := by
        generalize l[j].D.k = k
        fin_cases k <;> decide
      rw [add_assoc, hu]
    simp only [Supp, hright, hz, hz₂, lt_self_iff_false] at hprevSupp
  have hnextInner : l[i].D.p + u (l[i].D.k + 1) ∈ Inner n := by
    by_contra hn
    have hz := W.hd _ hn
    rw [henext] at hsnext
    simp only [Supp, Dart.ccw, hz₁, hz, lt_self_iff_false] at hsnext
  rcases opposite_inner l[i].D hprevInner hnextInner with h | h
  · exact hnone.1 h
  · exact hnone.2 h

private def walkOfCycle {n : ℕ} (W : WalkData n)
    (l : List State) (hn : l ≠ []) (hc : Cycle.Chain (SafeEdge W) l) : ClosedWalk where
  darts := l.map State.D
  ne_nil := by simpa using hn
  chain i := by
    let j : Fin l.length := ⟨i.val, by simpa using i.isLt⟩
    have he := (cyclic_get hc j).2.1
    have hval := rotate_val j
    cases hcw : l[finRotate l.length j].cw
    · apply Or.inl
      have he' := safeEdge_ccw (cyclic_get hc j) hcw
      simpa only [Fin.getElem_fin, List.getElem_map, List.length_map, hval, j] using he'
    · apply Or.inr
      have he' := safeEdge_cw (cyclic_get hc j) hcw
      simpa only [Fin.getElem_fin, List.getElem_map, List.length_map, hval, j] using he'

public section

namespace Closing

/-- Neither a counterclockwise turn nor two successive clockwise turns makes a
negative pass through a flat rhombus. Cyclic indexing includes the seam. -/
@[expose] def NoNegative {n : ℕ} (W : WalkData n) (c : ClosedWalk) : Prop :=
  (∀ i : Fin c.darts.length,
    c.darts[finRotate c.darts.length i] = c.darts[i].ccw →
      ¬ Flat n W.f c.darts[i].negRhomb.1 c.darts[i].negRhomb.2) ∧
  (∀ i : Fin c.darts.length,
    c.darts[finRotate c.darts.length i] = c.darts[i].cw →
    c.darts[finRotate c.darts.length (finRotate c.darts.length i)] = c.darts[i].cw.cw →
      ¬ Flat n W.f c.darts[i].negRhomb.1 c.darts[i].negRhomb.2)

end Closing

private theorem rotate_cast {m n : ℕ} (h : m = n) (i : Fin m) :
    Fin.cast h (finRotate m i) = finRotate n (Fin.cast h i) := by
  subst n
  rfl

private theorem state_map_get (l : List State) (i : Fin (l.map State.D).length) :
    (l.map State.D).get i = (l.get (Fin.cast (List.length_map ..) i)).D := by
  simp only [List.get_eq_getElem, List.getElem_map, Fin.val_cast]

private theorem walkOfCycle_noNegative {n : ℕ} (W : WalkData n)
    (l : List State) (hn : l ≠ []) (hc : Cycle.Chain (SafeEdge W) l) :
    Closing.NoNegative W (walkOfCycle W l hn hc) := by
  dsimp only [Closing.NoNegative, walkOfCycle]
  let r := finRotate l.length
  have hedge (i : Fin l.length) := cyclic_get hc i
  have hccw (i : Fin l.length) (he : (l.get (r i)).D = (l.get i).D.ccw) :
      (l.get (r i)).cw = false := by
    cases h : (l.get (r i)).cw
    · rfl
    · have hcw := safeEdge_cw (hedge i) h
      exact ((turns_ne (l.get i).D) (hcw.symm.trans he)).elim
  have hcw (i : Fin l.length) (he : (l.get (r i)).D = (l.get i).D.cw) :
      (l.get (r i)).cw = true := by
    cases h : (l.get (r i)).cw
    · have hcc := safeEdge_ccw (hedge i) h
      exact ((turns_ne (l.get i).D) (he.symm.trans hcc)).elim
    · rfl
  constructor
  · intro i he
    let j := Fin.cast (List.length_map (f := State.D) (as := l)) i
    change (l.map State.D).get (finRotate (l.map State.D).length i) =
      ((l.map State.D).get i).ccw at he
    have he' : (l.get (r j)).D = (l.get j).D.ccw := by
      simpa only [state_map_get, rotate_cast] using he
    change ¬ Flat n W.f ((l.map State.D).get i).negRhomb.1
      ((l.map State.D).get i).negRhomb.2
    rw [state_map_get]
    exact (hedge j).2.2.1 (hccw j he')
  · intro i he₁ he₂
    let j := Fin.cast (List.length_map (f := State.D) (as := l)) i
    change (l.map State.D).get (finRotate (l.map State.D).length i) =
      ((l.map State.D).get i).cw at he₁
    change (l.map State.D).get
      (finRotate (l.map State.D).length (finRotate (l.map State.D).length i)) =
      ((l.map State.D).get i).cw.cw at he₂
    have he₁' : (l.get (r j)).D = (l.get j).D.cw := by
      simpa only [state_map_get, rotate_cast] using he₁
    have he₂' : (l.get (r (r j))).D = (l.get (r j)).D.cw := by
      rw [he₁']
      simpa only [state_map_get, rotate_cast] using he₂
    have hf := (hedge (r j)).2.2.2.1 (hcw j he₁') (hcw (r j) he₂')
    change ¬ Flat n W.f (prevCW (l.get (r j)).D).negRhomb.1
      (prevCW (l.get (r j)).D).negRhomb.2 at hf
    rw [he₁', prevCW_cw] at hf
    change ¬ Flat n W.f ((l.map State.D).get i).negRhomb.1
      ((l.map State.D).get i).negRhomb.2
    rw [state_map_get]
    exact hf

open Classical in
/-- Abstract closing from the eight walk invariants. The height function and its
nonnegative-slack theorem are supplied by the closed-walk package. -/
theorem exists_closedWalk {n : ℕ} (W : WalkData n) (hne : W.d ≠ 0)
    (step : State → State) (Good : State → Prop)
    (hstart : W.d ≠ 0 → ∃ s, Good s)
    (hstep : ∀ s, Good s → Good (step s))
    (hfinite : {s | Good s}.Finite)
    (hdart : ∀ s, (step s).D = if (step s).cw then s.D.cw else s.D.ccw)
    (hsupp : ∀ s, Good s → Supp W.d s.D ∨ (s.mid = true ∧ s.cw = true))
    (hmid : ∀ s, Good s → s.mid = true →
      (step s).cw = false ∧ Supp W.d (step s).D ∧ (step s).mid = false)
    (hccw : ∀ s, Good s → (step s).cw = false →
      ¬ Flat n W.f s.D.negRhomb.1 s.D.negRhomb.2)
    (hcwcw : ∀ s, Good s → (step s).cw = true → (step (step s)).cw = true →
      ¬ Flat n W.f s.D.negRhomb.1 s.D.negRhomb.2)
    (height : ClosedWalk → Vtx → ℤ)
    (hslack : ∀ c, Closing.NoNegative W c →
      ∀ p k, Flat n W.f p k → 0 ≤ slack (height c) p k) :
    ∃ c : ClosedWalk, c.darts.Nodup ∧
      (∀ D ∈ c.darts, D.p ∈ Tri n ∧ D.p + u D.k ∈ Tri n ∧
        (D.p ∈ Inner n ∨ D.p + u D.k ∈ Inner n)) ∧
      (∀ p k, Flat n W.f p k → 0 ≤ slack (height c) p k) ∧
      (c.darts.filter fun D => decide (¬ Supp W.d D)).length <
        (c.darts.filter fun D => decide (Supp W.d D)).length := by
  classical
  obtain ⟨s, hs, m, hm, hper⟩ := good_periodic step Good (hstart hne) hstep hfinite
  have hper' : step^[m] (step s) = step s := by
    rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', hper]
  have hedge (i : ℕ) : SafeEdge W (step^[i] (step s)) (step^[i + 1] (step s)) := by
    have hi := good_iterate step Good hstep hs i
    have hh := orbit_safe W step Good hstep hdart hsupp hmid hccw hcwcw hi
    simpa only [← Function.iterate_succ_apply, Function.iterate_succ_apply'] using hh
  obtain ⟨l, hn, hc, hnd⟩ := simple_projected_cycle State.D (SafeEdge W)
    (safeEdge_comparable W) (cycle_of_periodic step (SafeEdge W) hm hper' hedge)
  let c := walkOfCycle W l hn hc
  refine ⟨c, hnd, ?_, hslack c (walkOfCycle_noNegative W l hn hc),
    safe_majority W hn hc⟩
  intro D hD
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hD
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hs
  simpa only [Fin.getElem_fin, he] using safe_contained W hc ⟨i, hi⟩

end

end TriGrid
