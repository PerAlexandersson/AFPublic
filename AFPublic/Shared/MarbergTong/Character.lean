module

public import AFPublic.Shared.MarbergTong.Insertion
public import AFPublic.Shared.MarbergTong.Words
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Lascoux positivity for square root Demazure characters

We prove the implication from the insertion theorems listed in
InsertionFacts. We use the reverse tableau definition of the Lascoux
polynomials (Shimozono–Yu, Theorem 1.1), at β = 1.
-/
@[expose] public section
namespace MarbergTong

variable {n m : Nat} {C : Finset Diagram} {D : Diagram}
  {w : Counts} {g : Key} {T : Tableau}

theorem member_iff (h : InsertionFacts n m) (hd : Rect n m D)
    (s : Sorts n (indexOf m (picked n m D)) w g) :
    Member m n (edge D n m) w ↔ Below (leftKey (recording n m D)) g n :=
  diagram_iff (history h hd) s

theorem Sorts.shape {a : Key} {c : Nat} (s : Sorts n a w g) :
    col g c n = col a c n := by
  induction s with
  | nil => rfl
  | step _ hi _ ih => rw [col_other (by lia), ih]

theorem height (h : InsertionFacts n m) (hd : Rect n m D) :
    col (rightKey (picked n m D)) 0 m ≤ n := by
  have eq := first_col (history h hd) (routes D n m) (Nat.le_refl m)
  exact eq.trans_le q_le

theorem index_shape (h : InsertionFacts n m) (hd : Rect n m D)
    (s : Sorts n (indexOf m (picked n m D)) w g) :
    cut g n = shape m (picked n m D) := by
  funext c
  unfold cut shape
  rw [s.shape]
  exact pack_const (height h hd)

/-- Rotating a full subcrystal gives every recording tableau in
each decreasing insertion fiber exactly once. -/
theorem whole_fiber (h : InsertionFacts n m)
    (rect : ∀ E ∈ C, Rect n m E) (full : Full n m (· ∈ C))
    (hD : D ∈ C) {U : Filling n m}
    (mem : U ∈ records n m (shape m (picked n m D))) :
    ∃! E, E ∈ C ∧ picked n m E = picked n m D ∧ recording n m E = U := by
  have hm := h.mt _ full.rotate
    (fun J hj => by simpa only [turn_twice] using (rect _ hj).rotate)
    (turn n m D) (by simpa only [turn_twice] using hD)
  rw [rotated_input] at hm
  obtain ⟨E, ⟨he, hP, hQ⟩, uniq⟩ := hm U mem
  refine ⟨turn n m E, ⟨he, hP, hQ⟩, ?_⟩
  rintro F ⟨hf, hp, hq⟩
  have eq : turn n m F = E := by
    apply uniq
    rw [rotated_input, turn_twice]
    exact ⟨hf, hp, hq⟩
  rw [← eq, turn_twice]

open Classical in
/-- Each fixed insertion tableau contributes one Lascoux polynomial. -/
theorem fiber (h : InsertionFacts n m)
    (rect : ∀ E ∈ C, Rect n m E) (full : Full n m (· ∈ C))
    (occurs : T ∈ C.image (picked n m)) (s : Sorts n (indexOf m T) w g) :
    (∑ E ∈ C with Member m n (edge E n m) w ∧ picked n m E = T,
      monomial n (content m E)) = lascoux n m g := by
  obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp occurs
  rw [lascoux, index_shape h (rect D hD) s]
  apply Finset.sum_bij (fun E _ => recording n m E)
  · intro E he
    obtain ⟨hE, hm, eq⟩ := Finset.mem_filter.mp he
    rw [← eq] at s
    rw [← eq]
    exact Finset.mem_filter.mpr
      ⟨h.valid _ (rect E hE), (member_iff h (rect E hE) s).mp hm⟩
  · intro E he F hf hrec
    obtain ⟨hE, _, eE⟩ := Finset.mem_filter.mp he
    obtain ⟨hF, _, eF⟩ := Finset.mem_filter.mp hf
    have mem := h.valid F (rect F hF)
    rw [eF] at mem
    exact (whole_fiber h rect full hD mem).unique ⟨hE, eE, hrec⟩ ⟨hF, eF, rfl⟩
  · intro U hu
    obtain ⟨mem, bound⟩ := Finset.mem_filter.mp hu
    obtain ⟨E, ⟨hE, eq, recEq⟩, _⟩ := whole_fiber h rect full hD mem
    rw [← eq] at s
    refine ⟨E, Finset.mem_filter.mpr ⟨hE, ?_, eq⟩, recEq⟩
    exact (member_iff h (rect E hE) s).mpr (recEq.symm ▸ bound)
  · intro E he
    rw [h.weight_eq _ (rect E (Finset.mem_filter.mp he).1)]

open Classical in
noncomputable def character (n m : Nat) (C : Finset Diagram) (w : Counts) : Poly n :=
  ∑ D ∈ C with Member m n (edge D n m) w, monomial n (content m D)

/-- Marberg–Tong Conjecture 4.12, conditional on the published insertion facts.
The sum runs over the distinct insertion tableaux of the full subcrystal.
Sorts.unique makes every index independent of the reduced expression. -/
theorem expansion (h : InsertionFacts n m)
    (rect : ∀ E ∈ C, Rect n m E) (full : Full n m (· ∈ C)) (hw : Symmetric n w) :
    ∃ index : Tableau → Key, (∀ T, Sorts n (indexOf m T) w (index T)) ∧
      character n m C w = ∑ T ∈ C.image (picked n m), lascoux n m (index T) := by
  classical
  choose f hf using fun T => reduced hw (indexOf m T)
  refine ⟨f, hf, ?_⟩
  have maps : ∀ E ∈ C.filter (fun E => Member m n (edge E n m) w),
      picked n m E ∈ C.image (picked n m) :=
    fun E he => Finset.mem_image_of_mem _ (Finset.mem_filter.mp he).1
  rw [character, ← Finset.sum_fiberwise_of_maps_to maps]
  apply Finset.sum_congr rfl
  intro T ht
  rw [Finset.filter_filter]
  exact fiber h rect full ht (hf T)

/-- A sum of Lascoux polynomials, with repetitions allowed. Every index
is supported on the n letters and its parts fit the tableau width. -/
def Positive (n m : Nat) (f : Poly n) : Prop :=
  ∃ (S : Finset Tableau) (g : Tableau → Key),
    (∀ T ∈ S, (∀ j, n ≤ j → g T j = 0) ∧ (∀ j, g T j ≤ m)) ∧
    f = ∑ T ∈ S, lascoux n m (g T)

theorem index_bounds (h : InsertionFacts n m) (hd : Rect n m D)
    (s : Sorts n (indexOf m (picked n m D)) w g) :
    (∀ j, n ≤ j → g j = 0) ∧ (∀ j, g j ≤ m) := by
  classical
  have supp (j : Nat) (hj : n ≤ j) : g j = 0 := by
    rw [s.support j hj]
    exact pack_zero (Nat.le_trans (height h hd) hj)
  refine ⟨supp, ?_⟩
  intro j
  by_cases hj : n ≤ j
  · rw [supp j hj]; exact Nat.zero_le _
  have mem := h.valid D hd
  rw [← index_shape h hd s] at mem
  have ht := (Finset.mem_filter.mp mem).2.1 m (Nat.le_refl m)
  change col g m n = 0 at ht
  have := col_inc g m (j+1) n (by lia)
  rw [col_step] at this
  split at this <;> lia

theorem positive (h : InsertionFacts n m)
    (rect : ∀ E ∈ C, Rect n m E) (full : Full n m (· ∈ C)) (hw : Symmetric n w) :
    Positive n m (character n m C w) := by
  obtain ⟨f, hf, he⟩ := expansion h rect full hw
  refine ⟨C.image (picked n m), f, ?_, he⟩
  intro T ht
  obtain ⟨E, hE, rfl⟩ := Finset.mem_image.mp ht
  exact index_bounds h (rect E hE) (hf _)

end MarbergTong
