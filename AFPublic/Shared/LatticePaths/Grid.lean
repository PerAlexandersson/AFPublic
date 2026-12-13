/- Adapted for Lean 4.36 and the AFPublic module hierarchy. -/
/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.LatticePaths.Basic
public import LGV.Quiver.LGV
public import Mathlib.Combinatorics.Quiver.Path.Weight
public import Mathlib.Combinatorics.Quiver.Path.Vertices
public import Mathlib.Data.Fintype.Prod

/-!
# The lattice-path quiver

`LatticePath.Grid W H` is the box `{0, …, W - 1} × {0, …, H - 1}` with an arrow for each unit east
step `(x, y) → (x + 1, y)` and each unit north step `(x, y) → (x, y + 1)`.  A quiver path is
determined by the heights of its east steps (`LatticePath.eastHeights`):

* `LatticePath.valid_toLPath`: the heights form a valid `LPath` between the endpoints;
* `LatticePath.mem_vertices_iff`: the vertices of the path are the lattice points of that
  `LPath`;
* `LatticePath.eastHeights_injective`, `LatticePath.exists_path`: paths between two points
  correspond bijectively to valid height lists;
* `LatticePath.weight_eq`: with weight `w y` on an east step at height `y` and `1` on north steps,
  the weight of a path is `∏ w (heights)`.
-/

@[expose] public section

namespace LatticePath

/-- The lattice box `{0, …, W - 1} × {0, …, H - 1}`. -/
def Grid (W H : ℕ) : Type := Fin W × Fin H

variable {W H : ℕ}

instance : DecidableEq (Grid W H) := inferInstanceAs (DecidableEq (Fin W × Fin H))

instance : Fintype (Grid W H) := inferInstanceAs (Fintype (Fin W × Fin H))

/-- A unit east or north step. -/
def Step (u v : Grid W H) : Prop :=
  ((v.1 : ℕ) = u.1 + 1 ∧ (v.2 : ℕ) = u.2) ∨ ((v.1 : ℕ) = u.1 ∧ (v.2 : ℕ) = u.2 + 1)

instance : Quiver (Grid W H) := ⟨fun u v => PLift (Step u v)⟩

instance (u v : Grid W H) : Decidable (Step u v) := by unfold Step; infer_instance

instance (u v : Grid W H) : Subsingleton (u ⟶ v) :=
  inferInstanceAs (Subsingleton (PLift (Step u v)))

instance (u v : Grid W H) : Fintype (u ⟶ v) :=
  if h : Step u v then ⟨{⟨h⟩}, fun ⟨_⟩ => Finset.mem_singleton.2 rfl⟩
  else ⟨∅, fun e => absurd e.down h⟩

/-- The step is an east step. -/
def IsEast (u v : Grid W H) : Prop := (v.1 : ℕ) = u.1 + 1

instance (u v : Grid W H) : Decidable (IsEast u v) := by unfold IsEast; infer_instance

/-- A rank that decreases along every step. -/
def rank (v : Grid W H) : ℕ := W + H - (v.1 + v.2)

theorem rank_decreases {u v : Grid W H} (e : u ⟶ v) : rank v < rank u := by
  have hu1 := u.1.isLt
  have hv1 := v.1.isLt
  have hu2 := u.2.isLt
  have hv2 := v.2.isLt
  rcases e.down with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp only [rank] <;> lia

/-- Weight `w y` on an east step at height `y`, and `1` on a north step. -/
def edgeWeight {R : Type*} [One R] (w : ℕ → R) {u v : Grid W H} (_ : u ⟶ v) : R :=
  if IsEast u v then w u.2 else 1

/-- The heights of the east steps of a path, in order. -/
def eastHeights {u : Grid W H} : ∀ {v : Grid W H}, Quiver.Path u v → List ℕ
  | _, .nil => []
  | _, @Quiver.Path.cons _ _ _ b c p _ =>
    eastHeights p ++ if IsEast b c then [(b.2 : ℕ)] else []

@[simp] theorem eastHeights_nil (u : Grid W H) :
    eastHeights (Quiver.Path.nil : Quiver.Path u u) = [] :=
  rfl

theorem eastHeights_cons {u b c : Grid W H} (p : Quiver.Path u b) (e : b ⟶ c) :
    eastHeights (p.cons e) = eastHeights p ++ if IsEast b c then [(b.2 : ℕ)] else [] :=
  rfl

/-- The `LPath` of a quiver path. -/
def toLPath {u v : Grid W H} (p : Quiver.Path u v) : LPath :=
  ⟨u.1, u.2, v.1, v.2, eastHeights p⟩

theorem valid_toLPath {u v : Grid W H} (p : Quiver.Path u v) : (toLPath p).Valid := by
  induction p with
  | nil => simp [toLPath, LPath.Valid]
  | @cons b c p e ih =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih
    simp only [toLPath] at h1 h2 h3 h4 h5 ⊢
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [eastHeights_cons]
    · rcases e.down with ⟨e1, _⟩ | ⟨e1, _⟩ <;> lia
    · rcases e.down with ⟨_, e2⟩ | ⟨_, e2⟩ <;> lia
    · rcases e.down with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · have he : IsEast b c := e1
        simp only [he, ↓reduceIte, List.length_append, h3, List.length_singleton]
        lia
      · have he : ¬ IsEast b c := by unfold IsEast; lia
        simp only [he, ↓reduceIte, List.append_nil, h3, e1]
    · split_ifs
      · rw [List.pairwise_append]
        refine ⟨h4, by simp, fun y hy z hz => ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        subst hz
        exact (h5 y hy).2
      · simpa using h4
    · intro y hy
      rw [List.mem_append] at hy
      rcases hy with hy | hy
      · rcases e.down with ⟨_, e2⟩ | ⟨_, e2⟩ <;> have := h5 y hy <;> lia
      · split_ifs at hy with he
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          subst hy
          rcases e.down with ⟨_, e2⟩ | ⟨_, e2⟩ <;> lia
        · simp at hy

theorem le_of_path {u v : Grid W H} (p : Quiver.Path u v) :
    (u.1 : ℕ) ≤ v.1 ∧ (u.2 : ℕ) ≤ v.2 :=
  ⟨(valid_toLPath p).1, (valid_toLPath p).2.1⟩

theorem length_eastHeights {u v : Grid W H} (p : Quiver.Path u v) :
    (eastHeights p).length = v.1 - u.1 :=
  (valid_toLPath p).2.2.1

/-- The weight of a path is the product of `w` over its east-step heights. -/
theorem weight_eq {R : Type*} [CommMonoid R] (w : ℕ → R) {u v : Grid W H}
    (p : Quiver.Path u v) :
    Quiver.Path.weight (edgeWeight w) p = ((eastHeights p).map w).prod := by
  induction p with
  | nil => simp
  | @cons b c p e ih =>
    rw [Quiver.Path.weight, ih, eastHeights_cons, edgeWeight]
    split_ifs <;> simp

theorem grid_eq_iff {z c : Grid W H} : z = c ↔ (z.1 : ℕ) = c.1 ∧ (z.2 : ℕ) = c.2 := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩
    exact Prod.ext (Fin.ext h1) (Fin.ext h2)

/-- The vertices of a quiver path are the lattice points of its `LPath`. -/
theorem mem_vertices_iff {u v : Grid W H} (p : Quiver.Path u v) (z : Grid W H) :
    z ∈ p.vertices ↔ (toLPath p).Mem z.1 z.2 := by
  induction p with
  | nil =>
    rw [Quiver.Path.vertices_nil, List.mem_singleton, grid_eq_iff]
    exact (LPath.mem_single _ _ _ _).symm
  | @cons b c p e ih =>
    rw [Quiver.Path.mem_vertices_cons, ih, grid_eq_iff]
    have hv := valid_toLPath p
    rcases e.down with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · have hE : IsEast b c := e1
      have h : toLPath (p.cons e) = ⟨(toLPath p).x0, (toLPath p).y0, (toLPath p).x1 + 1,
          (toLPath p).y1, (toLPath p).L ++ [(toLPath p).y1]⟩ := by
        simp only [toLPath, eastHeights_cons, hE, ↓reduceIte, e1, e2]
      rw [h, LPath.mem_snoc_east _ hv, e1, e2]
      rfl
    · have hE : ¬ IsEast b c := by unfold IsEast; lia
      have h : toLPath (p.cons e) = ⟨(toLPath p).x0, (toLPath p).y0, (toLPath p).x1,
          (toLPath p).y1 + 1, (toLPath p).L⟩ := by
        simp only [toLPath, eastHeights_cons, hE, ↓reduceIte, e1, e2, List.append_nil]
      rw [h, LPath.mem_snoc_north _ hv, e1, e2]
      rfl

private theorem not_path_into_start {u b : Grid W H} (p : Quiver.Path u b) (e : b ⟶ u) :
    False := by
  have := le_of_path p
  rcases e.down with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> lia

/-- A path is determined by the heights of its east steps. -/
theorem eastHeights_injective {u v : Grid W H} (p q : Quiver.Path u v)
    (h : eastHeights p = eastHeights q) : p = q := by
  induction p with
  | nil =>
    cases q with
    | nil => rfl
    | cons q' e' => exact (not_path_into_start q' e').elim
  | @cons b c p e ih =>
    cases q with
    | nil => exact (not_path_into_start p e).elim
    | @cons b' _ q' e' =>
      rw [eastHeights_cons, eastHeights_cons] at h
      have hp := valid_toLPath p
      have hq := valid_toLPath q'
      simp only [toLPath] at hp hq
      have hb : b' = b := by
        rw [grid_eq_iff]
        rcases e.down with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rcases e'.down with ⟨f1, f2⟩ | ⟨f1, f2⟩
        · lia
        · -- `p` ends east at height `c.2`, `q'` stays below `c.2`
          have hE : IsEast b c := e1
          have hE' : ¬ IsEast b' c := by unfold IsEast; lia
          simp only [hE, hE', ↓reduceIte, List.append_nil] at h
          have hmem : (b.2 : ℕ) ∈ eastHeights q' := by rw [← h]; simp
          have := (hq.2.2.2.2 _ hmem).2
          lia
        · have hE : ¬ IsEast b c := by unfold IsEast; lia
          have hE' : IsEast b' c := f1
          simp only [hE, hE', ↓reduceIte, List.append_nil] at h
          have hmem : (b'.2 : ℕ) ∈ eastHeights p := by rw [h]; simp
          have := (hp.2.2.2.2 _ hmem).2
          lia
        · lia
      subst hb
      have he : e' = e := Subsingleton.elim _ _
      subst he
      rw [ih q' (List.append_cancel_right h)]

/-- Every valid height list is the list of a path. -/
theorem exists_path (u v : Grid W H) (L : List ℕ)
    (hL : (⟨u.1, u.2, v.1, v.2, L⟩ : LPath).Valid) :
    ∃ p : Quiver.Path u v, eastHeights p = L := by
  induction hn : ((v.1 : ℕ) - u.1) + ((v.2 : ℕ) - u.2) using Nat.strong_induction_on
    generalizing v L with
  | _ n ih =>
    obtain ⟨hx, hy, hlen, hsort, hrange⟩ := hL
    simp only at hx hy hlen hsort hrange
    by_cases hlast : ∃ h : L ≠ [], L.getLast h = v.2
    · obtain ⟨hne, hl⟩ := hlast
      have hpos : u.1 < v.1 := by
        have := List.length_pos_iff.2 hne
        rw [Fin.lt_def]; lia
      let b : Grid W H := (⟨v.1 - 1, by have := v.1.isLt; lia⟩, v.2)
      have hsplit := List.dropLast_append_getLast hne
      have hL0 : (⟨u.1, u.2, b.1, b.2, L.dropLast⟩ : LPath).Valid := by
        refine ⟨by simp only [b]; rw [Fin.lt_def] at hpos; lia, hy, ?_, ?_, ?_⟩
        · simp only [b, List.length_dropLast, hlen]; lia
        · exact hsort.sublist (List.dropLast_sublist L)
        · exact fun y hy' => hrange y (List.mem_of_mem_dropLast hy')
      obtain ⟨p0, hp0⟩ := ih _ (by rw [← hn]; simp only [b]; rw [Fin.lt_def] at hpos; lia) b
        L.dropLast hL0 rfl
      have hstep : Step b v := Or.inl ⟨by simp only [b]; rw [Fin.lt_def] at hpos; lia, rfl⟩
      refine ⟨p0.cons ⟨hstep⟩, ?_⟩
      have hE : IsEast b v := hstep.elim (fun h => h.1) fun h => by simp only [b] at h; lia
      simp only [eastHeights_cons, hp0, hE, ↓reduceIte]
      conv_rhs => rw [← hsplit, hl]
    · by_cases huv : v = u
      · subst huv
        have : L = [] := List.length_eq_zero_iff.1 (by rw [hlen]; simp)
        subst this
        exact ⟨Quiver.Path.nil, rfl⟩
      · have hlt : (u.2 : ℕ) < v.2 := by
          rcases Nat.lt_or_ge (u.2 : ℕ) v.2 with h | h
          · exact h
          · exfalso
            have hv2 : (v.2 : ℕ) = u.2 := le_antisymm (by lia) hy
            by_cases hne : L = []
            · apply huv
              rw [grid_eq_iff]
              refine ⟨?_, hv2⟩
              rw [hne] at hlen
              simp at hlen
              lia
            · apply hlast
              refine ⟨hne, ?_⟩
              have := hrange _ (List.getLast_mem hne)
              lia
        let b : Grid W H := (v.1, ⟨v.2 - 1, by have := v.2.isLt; lia⟩)
        have hbelow : ∀ y ∈ L, y ≤ b.2 := by
          intro y hy'
          simp only [b]
          have hle := hrange y hy'
          have hne : L ≠ [] := List.ne_nil_of_mem hy'
          have hlast' : L.getLast hne ≠ v.2 := fun h => hlast ⟨hne, h⟩
          have hmax : y ≤ L.getLast hne := by
            rcases List.mem_iff_getElem.1 hy' with ⟨k, hk, rfl⟩
            rw [List.getLast_eq_getElem]
            rcases Nat.lt_or_ge k (L.length - 1) with hk' | hk'
            · exact List.pairwise_iff_getElem.1 hsort k (L.length - 1) hk (by lia) hk'
            · have hkl : k = L.length - 1 := by lia
              subst hkl
              exact le_rfl
          have := (hrange _ (List.getLast_mem hne)).2
          lia
        have hL0 : (⟨u.1, u.2, b.1, b.2, L⟩ : LPath).Valid :=
          ⟨hx, by simp only [b]; lia, hlen, hsort, fun y hy' => ⟨(hrange y hy').1, hbelow y hy'⟩⟩
        obtain ⟨p0, hp0⟩ := ih _ (by rw [← hn]; simp only [b]; lia) b L hL0 rfl
        have hstep : Step b v := Or.inr ⟨rfl, by simp only [b]; lia⟩
        refine ⟨p0.cons ⟨hstep⟩, ?_⟩
        have hE : ¬ IsEast b v := by unfold IsEast; simp only [b]; lia
        simp only [eastHeights_cons, hp0, hE, ↓reduceIte, List.append_nil]

end LatticePath
