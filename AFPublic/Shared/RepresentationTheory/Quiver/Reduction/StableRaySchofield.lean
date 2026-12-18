/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableRayInverseBlocks
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.Reciprocity
public import Mathlib.LinearAlgebra.Trace
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.ExceptionalStability
import Mathlib.Tactic
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableRayBurnside
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableDecomposition
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! # Stable points with invertible copy-indexed Schofield maps -/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

namespace Quiver.RepSpace.Reduction

open Module

variable {k : Type*} {Q : Type} [Field k] [Fintype Q] [Quiver Q]
variable [∀ i j : Q, Fintype (i ⟶ j)]

/-- Vertex maps as copies of target vertex spaces indexed by source basis vectors. -/
def vertexColumns (a b : Q → ℕ) :
    VertexMaps k Q (fun i ↦ Fin (a i) → k) (fun i ↦ Fin (b i) → k) ≃ₗ[k]
      (∀ c : VertexCopy a, Fin (b c.1) → k) where
  toFun f c r := vertexCoords a b k f ⟨c.1, r, c.2⟩
  invFun F := (vertexCoords a b k).symm (fun c ↦ F ⟨c.1, c.2.2⟩ c.2.1)
  left_inv f := by apply (vertexCoords a b k).injective; ext c; simp
  right_inv F := by funext c r; simp
  map_add' f g := by ext c r; simp
  map_smul' c f := by ext d r; simp

omit [Fintype Q] [Quiver Q] [∀ i j : Q, Fintype (i ⟶ j)] in
@[simp]
theorem vertexColumns_apply (a b : Q → ℕ)
    (f : VertexMaps k Q (fun i ↦ Fin (a i) → k) (fun i ↦ Fin (b i) → k))
    (i : Q) (u : Fin (a i)) : vertexColumns a b f ⟨i, u⟩ = f i (Pi.single u 1) := rfl

/-- Arrow maps as copies of the arrow target spaces, keeping every source copy. -/
def arrowColumns (a b : Q → ℕ) :
    ArrowMaps k Q (fun i ↦ Fin (a i) → k) (fun i ↦ Fin (b i) → k) ≃ₗ[k]
      (∀ c : ArrowCopy a, Fin (b (arrowCopyVertex c)) → k) where
  toFun f c r := arrowCoords a b k f ⟨c.1, r, c.2⟩
  invFun F := (arrowCoords a b k).symm (fun c ↦ F ⟨c.1, c.2.2⟩ c.2.1)
  left_inv f := by apply (arrowCoords a b k).injective; ext c; simp
  right_inv F := by funext c r; simp
  map_add' f g := by ext c r; simp
  map_smul' c f := by ext d r; simp

omit [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] in
@[simp]
theorem arrowColumns_apply (a b : Q → ℕ)
    (f : ArrowMaps k Q (fun i ↦ Fin (a i) → k) (fun i ↦ Fin (b i) → k))
    (i j : Q) (e : i ⟶ j) (u : Fin (a i)) :
    arrowColumns a b f ⟨⟨i, j, e⟩, u⟩ = f i j e (Pi.single u 1) := rfl

/-- At a perpendicular pair the Schofield differential is an equivalence between
the distinct vertex-copy and arrow-copy spaces. -/
def schofieldColumnEquiv {a b : Q → ℕ} (tau : AIdx a b ≃ VIdx a b)
    (A : CoordRep k Q a) (B : CoordRep k Q b) (hdet : schofieldDet tau A B ≠ 0) :
    (∀ c : VertexCopy a, Fin (b c.1) → k) ≃ₗ[k]
      (∀ c : ArrowCopy a, Fin (b (arrowCopyVertex c)) → k) := by
  have hi : Function.Injective (homDifferential A B) :=
    LinearMap.ker_eq_bot.mp ((schofieldDet_ne_zero_iff tau A B).mp hdet)
  have hv := (vertexCoords a b k).finrank_eq
  have ha := (arrowCoords a b k).finrank_eq
  simp only [Module.finrank_fintype_fun_eq_card] at hv ha
  have hdim := hv.trans ((Fintype.card_congr tau).symm.trans ha.symm)
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hi
  exact (vertexColumns a b).symm.trans
    ((LinearEquiv.ofBijective (homDifferential A B) ⟨hi, hs⟩).trans (arrowColumns a b))

/-- The copy-indexed differential is `BF-FA`, with no change of the copy indices. -/
theorem schofieldColumnEquiv_apply {a b : Q → ℕ} (tau : AIdx a b ≃ VIdx a b)
    (A : CoordRep k Q a) (B : CoordRep k Q b) (hdet : schofieldDet tau A B ≠ 0)
    (F : ∀ c : VertexCopy a, Fin (b c.1) → k)
    (i j : Q) (e : i ⟶ j) (u : Fin (a i)) :
    schofieldColumnEquiv tau A B hdet F ⟨⟨i, j, e⟩, u⟩ =
      B i j e (F ⟨i, u⟩) -
        ∑ t : Fin (a j), (A i j e (Pi.single u 1) t) • F ⟨j, t⟩ := by
  classical
  let f := (vertexColumns a b).symm F
  have hf (v : Q) (t : Fin (a v)) : f v (Pi.single t 1) = F ⟨v, t⟩ := by
    have h := congrArg (fun G ↦ G ⟨v, t⟩) ((vertexColumns a b).apply_symm_apply F)
    simpa [f] using h
  have hfx (v : Q) (x : Fin (a v) → k) : f v x = ∑ t, x t • F ⟨v, t⟩ := by
    ext r
    rw [← LinearMap.toMatrix'_mulVec (f v) x]
    simp only [Matrix.mulVec, dotProduct, LinearMap.toMatrix'_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hf]
    exact Finset.sum_congr rfl fun t _ ↦ mul_comm _ _
  change (homDifferential A B f) i j e (Pi.single u 1) = _
  simp only [homDifferential_apply, LinearMap.sub_apply, LinearMap.comp_apply, hf, hfx]

/-- Stability supplies a nonzero Schofield determinant and a stable point in its
principal open. This initialization uses no DW spanning hypothesis. -/
theorem exists_stable_schofield_nonvanishing {Q : Type} [Fintype Q] [Quiver Q]
    [∀ i j : Q, Fintype (i ⟶ j)] {a b : Q → ℕ}
    (hstable : ∃ B : CoordRep ℂ Q b, IsDimensionStable (leftEulerWeight a) B) :
    ∃ (tau : AIdx a b ≃ VIdx a b) (A : CoordRep ℂ Q a) (B : CoordRep ℂ Q b),
      IsDimensionStable (leftEulerWeight a) B ∧ schofieldDet tau A B ≠ 0 ∧
      schofieldPolyRight tau A ≠ 0 ∧
      schofieldPolyRight tau A ∈ semiInvariants ℂ b (leftEulerWeight a) := by
  classical
  obtain ⟨B, hB⟩ := hstable
  obtain ⟨he, hH⟩ := euler_hom_eq_zero_of_stable B hB
  have hcard := card_VIdx_sub_card_AIdx a b
  rw [he] at hcard
  have hcards : Fintype.card (AIdx a b) = Fintype.card (VIdx a b) := by lia
  let tau := Fintype.equivOfCardEq hcards
  obtain ⟨A, B', hAB, _⟩ := exists_pair_finrank_homSpace_extSpace_eq a b ℂ
  have hdet : schofieldDet tau A B' ≠ 0 := (schofieldDet_ne_zero_iff tau A B').mpr
    (Submodule.finrank_eq_zero.mp (hAB.trans hH))
  have hs : schofieldPolyRight tau A ≠ 0 := fun hz ↦
    hdet (by simpa [hz] using (eval_schofieldPolyRight tau A B').symm)
  have hopen : MvPolynomial.Generically ℂ fun x : RepVar b → ℂ ↦
      MvPolynomial.eval x (schofieldPolyRight tau A) ≠ 0 := ⟨_, hs, fun _ hx ↦ hx⟩
  obtain ⟨x, hx, hsx⟩ := ((generically_isDimensionStable_of_exists b _ ⟨B, hB⟩).and
    hopen).exists_point
  let B0 : CoordRep ℂ Q b := (arrowCoords b b ℂ).symm x
  have hx0 : arrowCoords b b ℂ B0 = x := LinearEquiv.apply_symm_apply _ _
  have hw : coordLeftEulerWeight a = leftEulerWeight a :=
    funext (coordLeftEulerWeight_eq_eulerForm a)
  refine ⟨tau, A, B0, hx, ?_, hs, ?_⟩
  · rwa [← eval_schofieldPolyRight, hx0]
  · rw [← hw]
    exact schofieldPolyRight_mem_semiInvariants tau A

end Quiver.RepSpace.Reduction

namespace Quiver.RepSpace.Reduction

variable {k : Type*} {Q : Type} [Field k] [IsAlgClosed k] [Fintype Q] [Quiver Q]
variable [∀ i j : Q, Fintype (i ⟶ j)] [DecidableEq Q]
variable [∀ i j : Q, DecidableEq (i ⟶ j)]

/-- The projectors, arrows, and every ordered inverse-block index. -/
abbrev StableRayGeneratorIndex (a : Q → ℕ) :=
  Q ⊕ ((Σ i : Q, Σ j : Q, (i ⟶ j)) ⊕ (VertexCopy a × ArrowCopy a))

/-- The finite family used in the inverse-Schofield Burnside argument. -/
def stableRayGenerator {a b : Q → ℕ} (B : CoordRep k Q b)
    (S : (∀ c : VertexCopy a, Fin (b c.1) → k) ≃ₗ[k]
      (∀ c : ArrowCopy a, Fin (b (arrowCopyVertex c)) → k)) :
    StableRayGeneratorIndex a → Module.End k (∀ i : Q, Fin (b i) → k) :=
  Sum.elim (fun i ↦ (LinearMap.single k _ i).comp (LinearMap.proj i))
    (Sum.elim
      (fun e ↦ (LinearMap.single k _ e.2.1).comp
        ((B e.1 e.2.1 e.2.2).comp (LinearMap.proj e.1)))
      (fun cd ↦ (LinearMap.single k _ cd.1.1).comp
        ((LinearMap.proj cd.1).comp (S.symm.toLinearMap.comp
          ((LinearMap.single k _ cd.2).comp (LinearMap.proj (arrowCopyVertex cd.2)))))))

/-- Stable inverse Schofield blocks generate the full endomorphism algebra.
All copy-indexed inverse blocks occur; no path-indexed replacement is made. -/
theorem adjoin_stableRayGenerator_eq_top {a b : Q → ℕ}
    (A : CoordRep k Q a) (B : CoordRep k Q b)
    (hB : IsDimensionStable (leftEulerWeight a) B)
    (S : (∀ c : VertexCopy a, Fin (b c.1) → k) ≃ₗ[k]
      (∀ c : ArrowCopy a, Fin (b (arrowCopyVertex c)) → k))
    (hS : ∀ F (i j : Q) (e : i ⟶ j) (u : Fin (a i)),
      S F ⟨⟨i, j, e⟩, u⟩ = B i j e (F ⟨i, u⟩) -
        ∑ t : Fin (a j), (A i j e (Pi.single u 1) t) • F ⟨j, t⟩) :
    Algebra.adjoin k (Set.range (stableRayGenerator B S)) = ⊤ := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, b i ≠ 0 := by
    by_contra h
    push Not at h
    exact hB.1 (funext h)
  let u : Fin (b i) := ⟨0, Nat.pos_of_ne_zero hi⟩
  have hn : (Pi.single i (Pi.single u (1 : k)) : ∀ i : Q, Fin (b i) → k) ≠ 0 := by
    intro h
    have := congrFun (congrFun h i) u
    simp at this
  have : Nontrivial (∀ i : Q, Fin (b i) → k) := ⟨⟨_, 0, hn⟩⟩
  apply Subalgebra.eq_top_of_invariant_submodules
  intro K hK
  have hg (j : StableRayGeneratorIndex a) (x) (hx : x ∈ K) :
      stableRayGenerator B S j x ∈ K :=
    hK _ (Algebra.subset_adjoin ⟨j, rfl⟩) x hx
  apply eq_bot_or_eq_top_of_stable_inverse_blocks A B hB S hS K
  · exact fun j x hx ↦ hg (.inl j) x hx
  · exact fun j l e x hx ↦ hg (.inr (.inl ⟨j, l, e⟩)) x hx
  · intro c d y hy
    simpa [stableRayGenerator] using hg (.inr (.inr (c, d)))
      (Pi.single (arrowCopyVertex d) y) hy

end Quiver.RepSpace.Reduction

namespace Quiver.RepSpace.Reduction

variable {k : Type*} {Q : Type} [Field k] [Fintype Q] [Quiver Q]
variable [∀ i j : Q, Fintype (i ⟶ j)]

/-- The copy-indexed Schofield map is natural under a target change of bases. -/
theorem schofieldColumnEquiv_gauge {a b : Q → ℕ} (tau : AIdx a b ≃ VIdx a b)
    (A : CoordRep k Q a) (B : CoordRep k Q b)
    (g : GaugeGroup k Q (fun i ↦ Fin (b i) → k))
    (hdet : schofieldDet tau A B ≠ 0) (hdet' : schofieldDet tau A (g • B) ≠ 0)
    (F : ∀ c : VertexCopy a, Fin (b c.1) → k) :
    schofieldColumnEquiv tau A (g • B) hdet' (fun c ↦ g c.1 (F c)) =
      fun d ↦ g (arrowCopyVertex d) (schofieldColumnEquiv tau A B hdet F d) := by
  funext d
  rcases d with ⟨⟨i, j, e⟩, u⟩
  rw [schofieldColumnEquiv_apply, schofieldColumnEquiv_apply]
  simp only [gaugeSmul_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply, map_sub, map_sum, map_smul]

/-- The inverse is natural between the two distinct copy spaces as well. -/
theorem schofieldColumnEquiv_symm_gauge {a b : Q → ℕ} (tau : AIdx a b ≃ VIdx a b)
    (A : CoordRep k Q a) (B : CoordRep k Q b)
    (g : GaugeGroup k Q (fun i ↦ Fin (b i) → k))
    (hdet : schofieldDet tau A B ≠ 0) (hdet' : schofieldDet tau A (g • B) ≠ 0)
    (F : ∀ d : ArrowCopy a, Fin (b (arrowCopyVertex d)) → k) :
    (schofieldColumnEquiv tau A (g • B) hdet').symm
        (fun d ↦ g (arrowCopyVertex d) (F d)) =
      fun c ↦ g c.1 ((schofieldColumnEquiv tau A B hdet).symm F c) := by
  apply (schofieldColumnEquiv tau A (g • B) hdet').injective
  rw [LinearEquiv.apply_symm_apply,
    schofieldColumnEquiv_gauge tau A B g hdet hdet',
    LinearEquiv.apply_symm_apply]

private theorem pi_map_single {I : Type*} [DecidableEq I]
    {V : I → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    (g : ∀ i, V i ≃ₗ[k] V i) (i : I) (y : V i) :
    (fun j ↦ g j (Pi.single i y j)) = Pi.single i (g i y) := by
  funext j
  by_cases h : j = i
  · subst j
    simp
  · simp [Pi.single_eq_of_ne h]

variable [DecidableEq Q] [∀ i j : Q, DecidableEq (i ⟶ j)]

/-- Every generator transforms by the same block-diagonal conjugation. This
includes the copy-indexed inverse blocks, not merely the arrows and projectors. -/
theorem stableRayGenerator_gauge_apply {a b : Q → ℕ} (tau : AIdx a b ≃ VIdx a b)
    (A : CoordRep k Q a) (B : CoordRep k Q b)
    (g : GaugeGroup k Q (fun i ↦ Fin (b i) → k))
    (hdet : schofieldDet tau A B ≠ 0) (hdet' : schofieldDet tau A (g • B) ≠ 0)
    (j : StableRayGeneratorIndex a) (x : ∀ i : Q, Fin (b i) → k) :
    stableRayGenerator (g • B) (schofieldColumnEquiv tau A (g • B) hdet') j
        (fun i ↦ g i (x i)) =
      fun i ↦ g i (stableRayGenerator B (schofieldColumnEquiv tau A B hdet) j x i) := by
  classical
  rcases j with i | (e | ⟨c, d⟩)
  · exact (pi_map_single g i (x i)).symm
  · rcases e with ⟨i, j, e⟩
    change (Pi.single j ((g • B) i j e (g i (x i))) : ∀ l : Q, Fin (b l) → k) =
      fun l ↦ g l ((Pi.single j (B i j e (x i)) : ∀ l : Q, Fin (b l) → k) l)
    simp only [gaugeSmul_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply]
    exact (pi_map_single g j (B i j e (x i))).symm
  · have h := schofieldColumnEquiv_symm_gauge tau A B g hdet hdet'
      (Pi.single d (x (arrowCopyVertex d)))
    rw [pi_map_single (fun d : ArrowCopy a ↦ g (arrowCopyVertex d))] at h
    change (Pi.single c.1
      ((schofieldColumnEquiv tau A (g • B) hdet').symm
        (Pi.single d (g (arrowCopyVertex d) (x (arrowCopyVertex d)))) c) :
          ∀ l : Q, Fin (b l) → k) = _
    rw [h]
    exact (pi_map_single g c.1
      ((schofieldColumnEquiv tau A B hdet).symm
        (Pi.single d (x (arrowCopyVertex d))) c)).symm

end Quiver.RepSpace.Reduction

namespace Quiver.RepSpace.Reduction

variable {k : Type*} {Q : Type} [Field k] [Fintype Q] [Quiver Q]
variable [∀ i j : Q, Fintype (i ⟶ j)] [DecidableEq Q]
variable [∀ i j : Q, DecidableEq (i ⟶ j)]

/-- The rational word traces are invariant under every target change of bases
on the common Schofield principal open. -/
theorem trace_word_stableRayGenerator_gauge {a b : Q → ℕ}
    (tau : AIdx a b ≃ VIdx a b) (A : CoordRep k Q a) (B : CoordRep k Q b)
    (g : GaugeGroup k Q (fun i ↦ Fin (b i) → k))
    (hdet : schofieldDet tau A B ≠ 0) (hdet' : schofieldDet tau A (g • B) ≠ 0)
    (w : List (StableRayGeneratorIndex a)) :
    LinearMap.trace k (∀ i : Q, Fin (b i) → k)
      (w.map (stableRayGenerator (g • B) (schofieldColumnEquiv tau A (g • B) hdet'))).prod =
    LinearMap.trace k (∀ i : Q, Fin (b i) → k)
      (w.map (stableRayGenerator B (schofieldColumnEquiv tau A B hdet))).prod := by
  let D := LinearEquiv.piCongrRight (fun i ↦ g i)
  have hG (j : StableRayGeneratorIndex a) :
      stableRayGenerator (g • B) (schofieldColumnEquiv tau A (g • B) hdet') j =
        D.conjRingEquiv (stableRayGenerator B (schofieldColumnEquiv tau A B hdet) j) := by
    apply LinearMap.ext
    intro x
    have h := stableRayGenerator_gauge_apply tau A B g hdet hdet' j (D.symm x)
    have hx : (fun i ↦ g i (D.symm x i)) = x := D.apply_symm_apply x
    rwa [hx] at h
  have hw : (w.map
      (stableRayGenerator (g • B) (schofieldColumnEquiv tau A (g • B) hdet'))).prod =
      D.conjRingEquiv (w.map
        (stableRayGenerator B (schofieldColumnEquiv tau A B hdet))).prod := by
    induction w with
    | nil => simp
    | cons j w ih => simp only [List.map_cons, List.prod_cons, hG, ih, map_mul]
  rw [hw]
  exact LinearMap.trace_conj' _ D

end Quiver.RepSpace.Reduction
