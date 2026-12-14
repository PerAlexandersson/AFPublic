module

public import AFPublic.Shared.MarbergTong.Bruhat
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset

/-!
# The reverse tableau model at β = 1

We use Shimozono–Yu, arXiv:2106.13922, Theorem 1.1 as the definition
of a Lascoux polynomial. The alphabet has n letters and m bounds
the width. Keys are encoded by weights, shapes by column heights.
-/
@[expose] public section
namespace MarbergTong

abbrev Filling (n m : Nat) := Fin n → Fin m → Finset (Fin n)
abbrev Poly (n : Nat) := MvPolynomial (Fin n) ℕ

variable {n m : Nat}

def ReverseTableau (h : Counts) (Q : Filling n m) : Prop :=
  (∀ c, m ≤ c → h c = 0) ∧ (∀ c, h c ≤ n) ∧
  (∀ i j, (Q i j).Nonempty ↔ i.val < h j.val) ∧
  (∀ i j k, j < k → ∀ x ∈ Q i j, ∀ y ∈ Q i k, y ≤ x) ∧
  (∀ i k j, i < k → ∀ x ∈ Q i j, ∀ y ∈ Q k j, y < x)

open Classical in
noncomputable def records (n m : Nat) (h : Counts) : Finset (Filling n m) :=
  Finset.univ.filter (ReverseTableau h)

def weight (Q : Filling n m) : Key := fun x =>
  ∑ i : Fin n, ∑ j : Fin m, if ∃ y ∈ Q i j, y.val = x then 1 else 0

/-- Maxima of the nonempty boxes, in increasing order. -/
def maxima (Q : Filling n m) (j : Fin m) : List Nat :=
  (List.finRange n).reverse.filterMap fun i =>
    if h : (Q i j).Nonempty then some ((Q i j).max' h).val else none

/-- Match each requested letter to the least unused eligible letter
on its left. Both lists are increasing. -/
def matchLeft (available : List Nat) : List Nat → List Nat
  | [] => []
  | x :: xs =>
    match available.dropWhile (· < x) with
    | [] => []
    | y :: ys => y :: matchLeft ys xs

/-- SY Definition 3.11, with the nested matches associated to the right. -/
def leftColumn (Q : Filling n m) (j : Fin m) : List Nat :=
  ((List.finRange m).filter (· < j)).foldr
    (fun k u => matchLeft (maxima Q k) u) (maxima Q j)

def leftKey (Q : Filling n m) : Key := fun x =>
  ∑ j : Fin m, if x ∈ leftColumn Q j then 1 else 0

theorem left_empty (j : Nat) : leftKey (n := n) (m := m) (fun _ _ => ∅) j = 0 := by
  have he (k : Fin m) : maxima (n := n) (fun _ _ => ∅) k = [] := by
    simp [maxima]
  have hc (k : Fin m) : leftColumn (n := n) (fun _ _ => ∅) k = [] := by
    simp only [leftColumn, he]
    generalize (List.finRange m).filter _ = l
    induction l with
    | nil => rfl
    | cons i l ih => simp [ih, matchLeft]
  simp [leftKey, hc]

noncomputable def monomial (n : Nat) (a : Key) : Poly n :=
  ∏ i : Fin n, MvPolynomial.X i ^ a i.val

open Classical in
/-- The tableau sum for an index supported in [0,n) with parts at most m. -/
noncomputable def lascoux (n m : Nat) (a : Key) : Poly n :=
  ∑ Q ∈ records n m (cut a n) with Below (leftKey Q) a n, monomial n (weight Q)

end MarbergTong
