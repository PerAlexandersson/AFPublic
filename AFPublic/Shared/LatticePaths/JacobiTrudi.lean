/- Adapted for Lean 4.36 and the AFPublic module hierarchy. -/
/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module
import AFPublic.Shared.LatticePaths.Planar
import AFPublic.Shared.LatticePaths.PathSum
public import AFPublic.Shared.LatticePaths.Grid
public import AFPublic.Shared.LatticePaths.Complete
import AFPublic.Shared.LatticePaths.Columns
public import Mathlib.CategoryTheory.Category.Basic


/-!
# The flagged Jacobi–Trudi identity

Let `λ/μ` be a skew shape with `m` rows (`μ ≤ λ` weakly decreasing), and let `a, b` be weakly
increasing row flags with `a_i ≤ b_i`.  A *flagged tableau* fills row `i` (columns
`μ_i ≤ c < λ_i`) with entries in `[a_i, b_i]`, weakly increasing along rows and strictly
increasing down columns (`LatticePath.flaggedTableaux`; a row is recorded by the multiset of its
entries).  For weights `w : ℕ → R`, the flagged skew Schur polynomial is
`s_{λ/μ}(a, b) = ∑_T ∏_{entries e} w e` (`LatticePath.flaggedSkewSchur`).

**Theorem** (Gessel–Wachs, `LatticePath.flaggedSkewSchur_eq_det`):
`s_{λ/μ}(a, b) = det (h_{λ_i - μ_j - i + j}(a_j, b_i))`, with `h_r(a, b)` the complete homogeneous
polynomial in `w a, …, w b` (`LatticePath.hRange`) and `h_r = 0` for `r < 0`.

Proof (Lindström–Gessel–Viennot, with LeanLGV's ranked-quiver backend).  Row `i` is a lattice
path from `A_i = (μ_i + m - 1 - i, a_i)` to `B_i = (λ_i + m - 1 - i, b_i)`, whose east steps carry
the entries.  The path sum from `A_j` to `B_i` is the matrix entry
(`LatticePath.sum_weight_eq_hRange`; the hypothesis `a_i ≤ b_i` makes the empty-range
conventions agree).  Paths with crossed endpoints meet
(`LatticePath.LPath.exists_common_point`), so only identity families survive the
cancellation, and vertex-disjoint identity families are the flagged tableaux
(`LatticePath.LPath.disjoint_iff`, `LatticePath.LPath.pairwise_disjoint`).
-/

@[expose] public section

open Finset

namespace LatticePath

variable {m : ℕ}

/-- Flagged tableaux of shape `λ/μ` with row flags `a, b`: row `i` is a multiset of
`λ_i - μ_i` entries in `[a_i, b_i]`, placed in increasing order in the columns
`μ_i ≤ c < λ_i`, and the columns increase strictly. -/
def flaggedTableaux (lam μ a b : Fin m → ℕ) : Finset (∀ i : Fin m, Sym ℕ (lam i - μ i)) :=
  (Fintype.piFinset fun i => (Icc (a i) (b i)).sym (lam i - μ i)).filter fun T =>
    ∀ i j : Fin m, (j : ℕ) = i + 1 → ∀ c < lam j, μ i ≤ c → c < lam i → μ j ≤ c →
      ((T i : Multiset ℕ).sort (· ≤ ·)).getD (c - μ i) 0 <
        ((T j : Multiset ℕ).sort (· ≤ ·)).getD (c - μ j) 0

/-- The flagged skew Schur polynomial `s_{λ/μ}(a, b)` in the weights `w`. -/
def flaggedSkewSchur {R : Type*} [CommSemiring R] (w : ℕ → R) (lam μ a b : Fin m → ℕ) : R :=
  ∑ T ∈ flaggedTableaux lam μ a b, ∏ i, ((T i : Multiset ℕ).map w).prod

/-- The flagged Jacobi–Trudi matrix `(h_{λ_i - μ_j - i + j}(a_j, b_i))_{i,j}`. -/
def jtMatrix {R : Type*} [CommSemiring R] (w : ℕ → R) (lam μ a b : Fin m → ℕ) :
    Matrix (Fin m) (Fin m) R :=
  Matrix.of fun i j =>
    if μ j + i ≤ lam i + j then hRange w (lam i + j - μ j - i) (a j) (b i) else 0

section Network

variable (lam μ a b : Fin m → ℕ)

/-- The width of the lattice box. -/
def boxW : ℕ := univ.sup lam + univ.sup μ + m + 1

/-- The height of the lattice box. -/
def boxH : ℕ := univ.sup a + univ.sup b + 1

/-- The source `A_j = (μ_j + m - 1 - j, a_j)`. -/
def src (j : Fin m) : Grid (boxW lam μ) (boxH a b) :=
  (⟨μ j + (m - 1 - j), by
      have := le_sup (f := μ) (mem_univ j); have := j.isLt; simp only [boxW]; lia⟩,
    ⟨a j, by have := le_sup (f := a) (mem_univ j); simp only [boxH]; lia⟩)

/-- The sink `B_i = (λ_i + m - 1 - i, b_i)`. -/
def snk (i : Fin m) : Grid (boxW lam μ) (boxH a b) :=
  (⟨lam i + (m - 1 - i), by
      have := le_sup (f := lam) (mem_univ i); have := i.isLt; simp only [boxW]; lia⟩,
    ⟨b i, by have := le_sup (f := b) (mem_univ i); simp only [boxH]; lia⟩)

@[simp] theorem src_fst (j : Fin m) : ((src lam μ a b j).1 : ℕ) = μ j + (m - 1 - j) := rfl

@[simp] theorem src_snd (j : Fin m) : ((src lam μ a b j).2 : ℕ) = a j := rfl

@[simp] theorem snk_fst (i : Fin m) : ((snk lam μ a b i).1 : ℕ) = lam i + (m - 1 - i) := rfl

@[simp] theorem snk_snd (i : Fin m) : ((snk lam μ a b i).2 : ℕ) = b i := rfl

/-- The lattice-path network of the flagged Jacobi–Trudi identity. -/
def network {R : Type*} [One R] (w : ℕ → R) :
    LGV.RankedQuiverNetwork R (Grid (boxW lam μ) (boxH a b)) (Fin m) where
  source := src lam μ a b
  sink := snk lam μ a b
  rank := rank
  rank_decreases := rank_decreases
  edgeWeight := fun e => edgeWeight w e

end Network

variable {lam μ a b : Fin m → ℕ}

/-- The path matrix is the transpose of the Jacobi–Trudi matrix. -/
theorem pathMatrix_eq {R : Type*} [CommRing R] (w : ℕ → R) (hμ : Antitone μ)
    (hμlam : ∀ i, μ i ≤ lam i) (ha : Monotone a) (hab : ∀ i, a i ≤ b i) :
    (network lam μ a b w).pathMatrix = (jtMatrix w lam μ a b).transpose := by
  ext j i
  rw [LGV.RankedQuiverNetwork.pathMatrix_apply, LGV.RankedQuiverNetwork.pathSum,
    Matrix.transpose_apply, jtMatrix, Matrix.of_apply]
  simp only [network, weight_eq]
  have hi := i.isLt
  have hj := j.isLt
  by_cases hx : μ j + i ≤ lam i + j
  · simp only [hx, ↓reduceIte]
    by_cases hy : a j ≤ b i
    · refine (sum_weight_eq_hRange w (src lam μ a b j) (snk lam μ a b i) _
        (by simp only [src_fst, snk_fst]; lia) (by simpa using hy)).trans ?_
      simp only [src_fst, snk_fst]
      congr 1
      lia
    · -- no path, and the entry vanishes: the range is empty and the degree positive
      have hji : i < j := by
        by_contra h
        exact hy ((ha (not_lt.1 h)).trans (hab i))
      have hpos : 0 < lam i + j - μ j - i := by
        have := hμ (le_of_lt hji)
        have := hμlam i
        rw [Fin.lt_def] at hji
        lia
      rw [hRange_of_lt w hpos (not_le.1 hy)]
      exact sum_eq_zero fun p _ => absurd (le_of_path p).2 (by simpa using hy)
  · simp only [hx, ↓reduceIte]
    exact sum_eq_zero fun p _ => absurd (le_of_path p).1 (by simp only [src_fst, snk_fst]; lia)

open LGV

/-- Vertex-disjointness of quiver paths is disjointness of their `LPath`s. -/
theorem vertexDisjoint_iff {W H : ℕ} {u v u' v' : Grid W H} (p : Quiver.Path u v)
    (q : Quiver.Path u' v') :
    RankedQuiverNetwork.VertexDisjoint p q ↔ (toLPath p).Disj (toLPath q) := by
  unfold RankedQuiverNetwork.VertexDisjoint LPath.Disj
  constructor
  · intro hd x y ⟨hp, hq⟩
    obtain ⟨hx, hy⟩ := LPath.le_of_mem _ (valid_toLPath p) hp
    let z : Grid W H := (⟨x, lt_of_le_of_lt hx v.1.isLt⟩, ⟨y, lt_of_le_of_lt hy v.2.isLt⟩)
    have h1 : z ∈ RankedQuiverNetwork.vertexFinset p := by
      rw [RankedQuiverNetwork.mem_vertexFinset, mem_vertices_iff]
      exact hp
    have h2 : z ∈ RankedQuiverNetwork.vertexFinset q := by
      rw [RankedQuiverNetwork.mem_vertexFinset, mem_vertices_iff]
      exact hq
    exact Finset.disjoint_left.1 hd h1 h2
  · intro hd
    rw [Finset.disjoint_left]
    intro z h1 h2
    rw [RankedQuiverNetwork.mem_vertexFinset, mem_vertices_iff] at h1 h2
    exact hd _ _ ⟨h1, h2⟩

/-- Paths with crossed endpoints meet. -/
theorem hasTwoPathObstruction {R : Type*} [CommRing R] (w : ℕ → R) (hμ : Antitone μ)
    (hlam : Antitone lam) (ha : Monotone a) (hb : Monotone b) :
    FinitePathNetwork.HasTwoPathObstruction (network lam μ a b w).toFinitePathNetwork
      (fun p q => RankedQuiverNetwork.VertexDisjoint p q) := by
  intro s₁ t₁ s₂ t₂ p q hs ht hd
  rw [vertexDisjoint_iff] at hd
  have hs' := hμ hs.le
  have ht' := hlam ht.le
  have ha' := ha hs.le
  have hb' := hb ht.le
  have h1 := s₁.isLt
  have h2 := s₂.isLt
  have h3 := t₁.isLt
  have h4 := t₂.isLt
  rw [Fin.lt_def] at hs ht
  obtain ⟨x, y, hp, hq⟩ := LPath.exists_common_point (toLPath p) (toLPath q) (valid_toLPath p)
    (valid_toLPath q) (by simp only [toLPath, network, src_fst]; lia)
    (by simp only [toLPath, network, src_snd]; lia) (by simp only [toLPath, network, snk_fst]; lia)
    (by simp only [toLPath, network, snk_snd]; lia)
  exact hd x y ⟨hp, hq⟩

section Bijection

variable {R : Type*} [CommRing R] (w : ℕ → R)

/-- The type of vertex-disjoint signed path families of the network. -/
abbrev DisjFamily (lam μ a b : Fin m → ℕ) :=
  {family : (network lam μ a b w).toFinitePathNetwork.SignedPathFamily //
    (network lam μ a b w).SignedVertexDisjoint family}

/-- The sorted list of a multiset built from a sorted list is that list. -/
theorem sort_coe_of_pairwise {L : List ℕ} (hL : L.Pairwise (· ≤ ·)) :
    (L : Multiset ℕ).sort (· ≤ ·) = L := by
  rw [Multiset.coe_sort]
  exact List.mergeSort_eq_self _ (by simpa using hL)

variable {w}

theorem perm_eq_one (hc : FinitePathNetwork.HasTwoPathObstruction
      (network lam μ a b w).toFinitePathNetwork
      (fun p q => RankedQuiverNetwork.VertexDisjoint p q))
    (f : DisjFamily w lam μ a b) : f.1.1 = 1 :=
  FinitePathNetwork.signedPairwiseDisjoint_perm_eq_one _ _ hc f.2

/-- The rows of the tableau of a vertex-disjoint path family. -/
def familyRows (hc : FinitePathNetwork.HasTwoPathObstruction
      (network lam μ a b w).toFinitePathNetwork
      (fun p q => RankedQuiverNetwork.VertexDisjoint p q))
    (f : DisjFamily w lam μ a b) (k : Fin m) : Sym ℕ (lam k - μ k) :=
  ⟨(eastHeights (f.1.2 k) : Multiset ℕ), by
    rw [Multiset.coe_card, length_eastHeights]
    simp only [network, perm_eq_one hc f, Equiv.Perm.one_apply, snk_fst, src_fst]
    have := k.isLt
    lia⟩

/-- Shorthand for the obstruction hypothesis. -/
abbrev Obstr (w : ℕ → R) (lam μ a b : Fin m → ℕ) : Prop :=
  FinitePathNetwork.HasTwoPathObstruction (network lam μ a b w).toFinitePathNetwork
    (fun p q => RankedQuiverNetwork.VertexDisjoint p q)

theorem familyRows_mem (hμ : Antitone μ) (hlam : Antitone lam) (ha : Monotone a)
    (hc : Obstr w lam μ a b) (f : DisjFamily w lam μ a b) :
    familyRows hc f ∈ flaggedTableaux lam μ a b := by
  obtain ⟨⟨σ, F⟩, hF⟩ := f
  have hσ : σ = 1 := perm_eq_one hc ⟨⟨σ, F⟩, hF⟩
  subst hσ
  rw [flaggedTableaux, mem_filter, Fintype.mem_piFinset]
  refine ⟨fun k => mem_sym_iff.2 fun y hy => ?_, ?_⟩
  · have := (valid_toLPath (F k)).2.2.2.2 y (by simpa [familyRows, toLPath] using hy)
    simp only [toLPath, network, src_snd, snk_snd, Equiv.Perm.one_apply] at this
    exact mem_Icc.2 this
  · intro i j hij c hc4 hc1 hc2 hc3
    have hne : i ≠ j := fun h => by rw [h] at hij; lia
    have hdisj := hF i j hne
    simp only at hdisj
    rw [vertexDisjoint_iff] at hdisj
    have hj := j.isLt
    have hle : i ≤ j := Fin.le_def.2 (by lia)
    have key := (LPath.disjoint_iff (toLPath (F i)) (toLPath (F j))
      (valid_toLPath _) (m - 1 - j) (μ i) (lam i) (μ j) (lam j)
      (by simp only [toLPath, network, src_fst]; lia)
      (by simp only [toLPath, network, snk_fst, Equiv.Perm.one_apply]; lia)
      (by simp only [toLPath, network, src_fst])
      (by simp only [toLPath, network, snk_fst, Equiv.Perm.one_apply])
      (hμ hle) (hlam hle) (by simp only [toLPath, network, src_snd]; exact ha hle)).1 hdisj
      c hc1 hc2 hc3 hc4
    simp only [familyRows, Sym.coe_mk]
    rw [sort_coe_of_pairwise (L := eastHeights (F i)) (valid_toLPath (F i)).2.2.2.1,
      sort_coe_of_pairwise (L := eastHeights (F j)) (valid_toLPath (F j)).2.2.2.1]
    exact key

theorem familyRows_injective (hc : Obstr w lam μ a b) : Function.Injective (familyRows hc) := by
  intro f g h
  obtain ⟨⟨σ, F⟩, hF⟩ := f
  obtain ⟨⟨τ, G⟩, hG⟩ := g
  have hσ : σ = 1 := perm_eq_one hc ⟨⟨σ, F⟩, hF⟩
  have hτ : τ = 1 := perm_eq_one hc ⟨⟨τ, G⟩, hG⟩
  subst hσ hτ
  have hFG : ∀ k, F k = G k := fun k => by
    apply eastHeights_injective
    have := congrArg Subtype.val (congrFun h k)
    simp only [familyRows] at this
    rw [Multiset.coe_eq_coe] at this
    exact List.Perm.eq_of_pairwise' (valid_toLPath _).2.2.2.1 (valid_toLPath _).2.2.2.1 this
  exact Subtype.ext (Sigma.ext rfl (heq_of_eq (funext hFG)))

theorem exists_familyRows (hμ : Antitone μ) (hlam : Antitone lam) (hμlam : ∀ i, μ i ≤ lam i)
    (ha : Monotone a) (hab : ∀ i, a i ≤ b i) (hc : Obstr w lam μ a b)
    (T : ∀ i : Fin m, Sym ℕ (lam i - μ i)) (hT : T ∈ flaggedTableaux lam μ a b) :
    ∃ f : DisjFamily w lam μ a b, familyRows hc f = T := by
  rw [flaggedTableaux, mem_filter, Fintype.mem_piFinset] at hT
  obtain ⟨hrows, hcols⟩ := hT
  have hvalid : ∀ k, (⟨(src lam μ a b k).1, (src lam μ a b k).2, (snk lam μ a b k).1,
      (snk lam μ a b k).2, (T k : Multiset ℕ).sort (· ≤ ·)⟩ : LPath).Valid := by
    intro k
    have hk := k.isLt
    refine ⟨by simp only [src_fst, snk_fst]; have := hμlam k; lia,
      by simp only [src_snd, snk_snd]; exact hab k, ?_, Multiset.pairwise_sort _ _,
      fun y hy => ?_⟩
    · simp only [Multiset.length_sort, src_fst, snk_fst, Sym.card_coe]
      lia
    · have := mem_Icc.1 (mem_sym_iff.1 (hrows k) y ((Multiset.mem_sort _).1 hy))
      simpa using this
  choose P hP using fun k => exists_path (src lam μ a b k) (snk lam μ a b k) _ (hvalid k)
  have hL : ∀ k, (toLPath (P k)).L = (T k : Multiset ℕ).sort (· ≤ ·) := fun k => hP k
  have hdisj : (network lam μ a b w).SignedVertexDisjoint ⟨1, fun k => P k⟩ := by
    intro i j hij
    refine (vertexDisjoint_iff (P i) (P j)).2 ?_
    refine LPath.pairwise_disjoint (fun k => toLPath (P k)) (fun k => valid_toLPath _) μ lam a
      hμ hlam ha (fun k => rfl) (fun k => rfl) (fun k => rfl) (fun i' j' hij' => ?_) i j hij
    have hj := j'.isLt
    have hle : i' ≤ j' := Fin.le_def.2 (by lia)
    refine (LPath.disjoint_iff (toLPath (P i')) (toLPath (P j'))
      (valid_toLPath _) (m - 1 - j') (μ i') (lam i') (μ j') (lam j')
      (by simp only [toLPath, src_fst]; lia) (by simp only [toLPath, snk_fst]; lia)
      (by simp only [toLPath, src_fst]) (by simp only [toLPath, snk_fst])
      (hμ hle) (hlam hle) (by simp only [toLPath, src_snd]; exact ha hle)).2
      fun c h1 h2 h3 h4 => ?_
    rw [hL, hL]
    exact hcols i' j' hij' c h4 h1 h2 h3
  refine ⟨⟨⟨1, fun k => P k⟩, hdisj⟩, funext fun k => Subtype.ext ?_⟩
  simp only [familyRows]
  exact (congrArg (fun L : List ℕ => (L : Multiset ℕ)) (hP k)).trans (Multiset.sort_eq _ _)

theorem familyWeight_eq (hc : Obstr w lam μ a b) (f : DisjFamily w lam μ a b) :
    (network lam μ a b w).toFinitePathNetwork.familyWeight f.1.2 =
      ∏ k, ((familyRows hc f k : Multiset ℕ).map w).prod := by
  rw [FinitePathNetwork.familyWeight_apply]
  refine prod_congr rfl fun k _ => ?_
  simp only [network, weight_eq, familyRows, Sym.coe_mk, Multiset.map_coe, Multiset.prod_coe]

end Bijection

/-- **The flagged Jacobi–Trudi identity** (Gessel–Wachs): for a skew shape `λ/μ` and weakly
increasing row flags `a ≤ b`, `s_{λ/μ}(a, b) = det (h_{λ_i - μ_j - i + j}(a_j, b_i))`. -/
theorem flaggedSkewSchur_eq_det {R : Type*} [CommRing R] (w : ℕ → R) (hlam : Antitone lam)
    (hμ : Antitone μ) (hμlam : ∀ i, μ i ≤ lam i) (ha : Monotone a) (hb : Monotone b)
    (hab : ∀ i, a i ≤ b i) :
    flaggedSkewSchur w lam μ a b = (jtMatrix w lam μ a b).det := by
  have hc : Obstr w lam μ a b := hasTwoPathObstruction w hμ hlam ha hb
  rw [← Matrix.det_transpose, ← pathMatrix_eq w hμ hμlam ha hab,
    RankedQuiverNetwork.det_pathMatrix_eq_sum_vertexDisjoint _ hc, flaggedSkewSchur]
  symm
  refine sum_bij (fun f _ => familyRows hc f) (fun f _ => familyRows_mem hμ hlam ha hc f)
    (fun f _ g _ h => familyRows_injective hc h) (fun T hT => ?_)
    (fun f _ => familyWeight_eq hc f)
  obtain ⟨f, hf⟩ := exists_familyRows hμ hlam hμlam ha hab hc T hT
  exact ⟨f, mem_univ _, hf⟩

end LatticePath
