module

public import AFPublic.Shared.MarbergTong.Tableaux
public import AFPublic.Shared.MarbergTong.Rotation

/-!
# Decreasing Hecke column insertion

Read the bump coordinates from bottom to top, right to left within each
row. Insert the column number and record the row number. We follow the
order reversal of Marberg–Tong, Definition 3.1. In a decreasing column
the first entry strictly less than the incoming letter is bumped.
-/
@[expose] public section
namespace MarbergTong

/-- Columns from left to right, each from top to bottom. -/
abbrev Tableau := List (List Nat)

structure Result where
  tab : Tableau
  row : Nat
  column : Nat
  deriving Repr

/-- Test the two neighbours which can obstruct a replacement or append.
The left neighbour is required exactly when there is a preceding column. -/
def fits (prev : Option (List Nat)) (col : List Nat) (r x : Nat) : Bool :=
  (r == 0 || col[r-1]? != some x) &&
    match prev with
    | none => true
    | some l => (l[r]?).any (x < ·)

/-- The returned column number is relative to the suffix being processed. -/
def insertAux (prev : Option (List Nat)) (x : Nat) : Tableau → Result
  | [] => ⟨[[x]], 0, 0⟩
  | c :: cs =>
    let r := (c.takeWhile (x ≤ ·)).length
    let ok := fits prev c r x
    match c[r]? with
    | none =>
      if ok then ⟨(c ++ [x]) :: cs, r, 0⟩
      else ⟨c :: cs, r-1, (cs.takeWhile (fun l => r ≤ l.length)).length⟩
    | some y =>
      let next := if ok then c.set r x else c
      let out := insertAux (some next) y cs
      ⟨next :: out.tab, out.row, out.column + 1⟩

def insert (x : Nat) (P : Tableau) : Result := insertAux none x P

abbrev Pair (n m : Nat) := Tableau × Filling n m

variable {n m : Nat}

/-- Record at the terminal box, including when there was no new box. -/
def put (U : Pair n m) (i : Fin n) (x : Nat) : Pair n m :=
  let v := insert x U.1
  (v.tab, fun r c => if r.val = v.row ∧ c.val = v.column then
      Insert.insert i (U.2 r c) else U.2 r c)

def insertRow (U : Pair n m) (D : Diagram) (i : Fin n) : Pair n m :=
  (List.range m).foldl (fun V x => if D i.val x then put V i x else V) U

/-- The state after processing the k bottom rows. -/
def after (n m : Nat) (D : Diagram) : Nat → Pair n m
  | 0 => ([], fun _ _ => ∅)
  | k+1 =>
    let U := after n m D k
    if h : k < n then insertRow U D ⟨n-1-k, by lia⟩ else U

def pair (n m : Nat) (D : Diagram) := after n m D n

/-- SY Definition 4.10. Apply the star action to the column reading
word of the suffix, reading each column from bottom to top. -/
def rightColumn (P : Tableau) (j : Nat) : Row :=
  (P.drop j).foldl (fun b c => c.reverse.foldl star b) (fun _ => false)

def rightKey (P : Tableau) : Key := fun x =>
  tally (fun j => rightColumn P j x) P.length

def Rect (n m : Nat) (D : Diagram) : Prop :=
  ∀ i j, D i j → i < n ∧ j < m

theorem Rect.rotate {D : Diagram} (h : Rect n m D) : Rect n m (turn n m D) := by
  intro i j hD
  have := h (mirror n i) (mirror m j) hD
  unfold mirror at this
  split at this <;> split at this <;> lia

def content (m : Nat) (D : Diagram) : Key := fun j => tally (D j) m

def picked (n m : Nat) (D : Diagram) := (pair n m D).1
def recording (n m : Nat) (D : Diagram) := (pair n m D).2
def shape (m : Nat) (P : Tableau) := cut (rightKey P) m
def indexOf (m : Nat) (P : Tableau) := pack (rightKey P) m

/-- The increasing insertion map, storing its two outputs in complemented
alphabets. Complementing the input and both outputs reverses each of
the comparisons in the column algorithm. -/
def increasingPair (n m : Nat) (D : Diagram) := pair n m (turn n m D)

theorem rotated_input (D : Diagram) :
    increasingPair n m (turn n m D) = pair n m D := by
  rw [increasingPair, turn_twice]

/-- The insertion results used in the proof, with arXiv numbering.
MT = Marberg–Tong, 2501.16640. SY = Shimozono–Yu, 2106.13922.
The first three fields are the unrestricted recording properties and
MT Theorem 3.14. The last two are SY's first-column identity (Proposition
2.18 and Lemma 4.8) and the box updates (Lemmas 4.14–15 and 4.18–19).
These are hypotheses about the algorithms above, independent of w. -/
structure InsertionFacts (n m : Nat) : Prop where
  valid : ∀ D, Rect n m D →
    recording n m D ∈ records n m (shape m (picked n m D))
  weight_eq : ∀ D, Rect n m D → weight (recording n m D) = content m D
  mt : ∀ B : Diagram → Prop, Full n m B → (∀ D, B D → Rect n m D) →
    ∀ D, B D → ∀ T ∈ records n m (shape m (increasingPair n m D).1),
    ∃! E, B E ∧ (increasingPair n m E).1 = (increasingPair n m D).1 ∧
      (increasingPair n m E).2 = T
  column : ∀ D, Rect n m D → ∀ i, i ≤ n → ∀ j, j < m →
    (0 < rightKey (after n m D (n-i)).1 j ↔
      action D m i (n-i) (fun _ => false) j = true)
  steps : ∀ D, Rect n m D → ∀ i, i < n →
    RowSteps i (rightKey (after n m D (n-(i+1))).1) (leftKey (after n m D (n-(i+1))).2)
      (rightKey (after n m D (n-i)).1) (leftKey (after n m D (n-i)).2)

def history (h : InsertionFacts n m) {D : Diagram} (hd : Rect n m D) : History D n m where
  R i := rightKey (after n m D (n-i)).1
  L i := leftKey (after n m D (n-i)).2
  column := h.column D hd
  empty j := by rw [Nat.sub_self, after]; exact left_empty j
  rows := h.steps D hd

end MarbergTong
