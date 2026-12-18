/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.GeneralSub
public import AFPublic.Shared.LinearAlgebra.Matrix.PluckerSubspace
import AFPublic.Shared.AlgebraicGeometry.AffineVariety.ProjectiveElimination
import Mathlib.Tactic
import AFPublic.Shared.AlgebraicGeometry.AffineVariety.Generically
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.CharZero.Infinite

/-! # Closedness of the subrepresentation locus -/

public section

namespace Quiver.RepSpace

open Matrix.PluckerSubspace
open scoped BigOperators

universe u v w

variable {k : Type u} [Field k] {Q : Type v} [Quiver.{w} Q]
  {α β γ δ : Q → ℕ}

private theorem exists_plucker_subspace {a n : ℕ} (S : Submodule k (Fin n → k))
    (hS : Module.finrank k S = a) :
    ∃ p : (Fin a ↪ Fin n) → k, p ≠ 0 ∧ spanSub p = S ∧ ann p = S := by
  classical
  let b := Module.finBasisOfFinrankEq k S hS
  let B : Matrix (Fin n) (Fin a) k := fun r s ↦ (b s).val r
  have hB : LinearIndependent k B.col :=
    b.linearIndependent.map' S.subtype (LinearMap.ker_eq_bot.mpr S.subtype_injective)
  have heq : LinearMap.range B.mulVecLin = S := by
    rw [Matrix.range_mulVecLin]
    change Submodule.span k (Set.range (S.subtype ∘ b)) = S
    rw [Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top,
      Submodule.range_subtype]
  exact ⟨minors B, minors_ne_zero hB, (spanSub_minors hB).trans heq,
    (ann_minors hB).trans heq⟩

/-- Nonzero Plücker coordinates with the subspace and arrow incidence equations
are equivalent to a subrepresentation of the prescribed dimension. -/
theorem hasSubrepOfDim_iff_exists_plucker (M : CoordRep k Q γ) (α : Q → ℕ) :
    HasSubrepOfDim M α ↔
      ∃ p : ∀ i, (Fin (α i) ↪ Fin (γ i)) → k,
        (∀ i, p i ≠ 0) ∧
        (∀ i J s, spanVec (p i) J s ∈ ann (p i)) ∧
        ∀ i j (a : i ⟶ j) J s, M i j a (spanVec (p i) J s) ∈ ann (p j) := by
  classical
  constructor
  · rintro ⟨K, hK⟩
    choose p hp hs ha using fun i ↦ exists_plucker_subspace (K.carrier i) (hK i)
    refine ⟨p, hp, ?_, ?_⟩
    · intro i J s
      rw [ha i, ← hs i]
      exact spanVec_mem_spanSub _ _ _
    · intro i j a J s
      rw [ha j]
      apply K.map_le i j a
      refine ⟨spanVec (p i) J s, ?_, rfl⟩
      rw [← hs i]
      exact spanVec_mem_spanSub _ _ _
  · rintro ⟨p, hp, hs, hM⟩
    have hsub (i : Q) : spanSub (p i) ≤ ann (p i) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨J, s, rfl⟩
      exact hs i J s
    have heq (i : Q) := spanSub_eq_ann_of_le (hp i) (hsub i)
    refine ⟨{ carrier := fun i ↦ ann (p i), map_le := ?_ }, fun i ↦ (heq i).2⟩
    intro i j a
    rw [← (heq i).1, Submodule.map_le_iff_le_comap]
    apply Submodule.span_le.mpr
    rintro _ ⟨J, s, rfl⟩
    exact hM i j a J s

private abbrev PluckerEq (α γ : Q → ℕ) :=
  (Σ i : Q, (Fin (α i) ↪ Fin (γ i)) × Fin (α i) ×
    (Fin (α i) ↪ Fin (γ i)) × Fin (γ i)) ⊕
  (Σ a : (Σ i : Q, Σ j : Q, (i ⟶ j)),
    (Fin (α a.1) ↪ Fin (γ a.1)) × Fin (α a.1) ×
      (Fin (α a.2.1) ↪ Fin (γ a.2.1)) × Fin (γ a.2.1))

/-- Schofield Lemma 3.1: the locus of representations containing a subrepresentation
of a fixed dimension vector is Zariski closed. -/
theorem isClosed_setOf_hasSubrepOfDim [Finite Q] [∀ i j : Q, Finite (i ⟶ j)]
    [IsAlgClosed k] (α γ : Q → ℕ) :
    @IsClosed (RepVar γ → k) (AlgebraicGeometry.affineZariskiTopology k (RepVar γ))
      {y | HasSubrepOfDim ((arrowCoords γ γ k).symm y) α} := by
  classical
  let κ (i : Q) := Fin (α i) ↪ Fin (γ i)
  let ν := Σ i : Q, κ i
  let R := MvPolynomial (RepVar γ) k
  let P := MvPolynomial ν R
  let wgt : ν → Q → ℕ := fun t ↦ Pi.single t.1 1
  let deg (i : Q) : Q → ℕ := Pi.single i 1
  let x (i : Q) (J : κ i) : P := MvPolynomial.X ⟨i, J⟩
  let v (i : Q) (J : κ i) (s : Fin (α i)) (r : Fin (γ i)) : P :=
    spanVec (x i) J s r
  let A (i j : Q) (a : i ⟶ j) (r : Fin (γ j)) (t : Fin (γ i)) : P :=
    MvPolynomial.C (MvPolynomial.X (⟨⟨i, j, a⟩, r, t⟩ : RepVar γ))
  let av (i j : Q) (a : i ⟶ j) (J : κ i) (s : Fin (α i)) (r : Fin (γ j)) : P :=
    ∑ t, A i j a r t * v i J s t
  let f : PluckerEq α γ → P := Sum.elim
    (fun t ↦ annEqPoly (v t.1 t.2.1 t.2.2.1) (x t.1) t.2.2.2.1 t.2.2.2.2)
    (fun t ↦ annEqPoly (av t.1.1 t.1.2.1 t.1.2.2 t.2.1 t.2.2.1)
      (x t.1.2.1) t.2.2.2.1 t.2.2.2.2)
  let d : PluckerEq α γ → Q → ℕ := Sum.elim
    (fun t ↦ deg t.1 + deg t.1) (fun t ↦ deg t.1.1 + deg t.1.2.1)
  have hx (i : Q) (J : κ i) : (x i J).IsWeightedHomogeneous wgt (deg i) :=
    MvPolynomial.isWeightedHomogeneous_X R wgt ⟨i, J⟩
  have hv (i : Q) (J : κ i) (s : Fin (α i)) (r : Fin (γ i)) :
      (v i J s r).IsWeightedHomogeneous wgt (deg i) :=
    isWeightedHomogeneous_replace wgt (deg i) (x i) (hx i) J s r
  have hav (i j : Q) (a : i ⟶ j) (J : κ i) (s : Fin (α i)) (r : Fin (γ j)) :
      (av i j a J s r).IsWeightedHomogeneous wgt (deg i) := by
    apply MvPolynomial.IsWeightedHomogeneous.sum
    intro t _
    simpa only [zero_add] using
      (MvPolynomial.isWeightedHomogeneous_C wgt _).mul (hv i J s t)
  have hf (t : PluckerEq α γ) : (f t).IsWeightedHomogeneous wgt (d t) := by
    rcases t with t | t
    · exact isWeightedHomogeneous_annEqPoly wgt _ _ _ _
        (hv t.1 t.2.1 t.2.2.1) (hx t.1) _ _
    · exact isWeightedHomogeneous_annEqPoly wgt _ _ _ _
        (hav t.1.1 t.1.2.1 t.1.2.2 t.2.1 t.2.2.1) (hx t.1.2.1) _ _
  have hclosed :=
    AlgebraicGeometry.isClosed_affineZariski_setOf_exists_multihomogeneous_zero f d hf
  have heq : {y : RepVar γ → k | HasSubrepOfDim ((arrowCoords γ γ k).symm y) α} =
      {y : RepVar γ → k | ∃ p : ν → k,
        (∀ i, ∃ J, p ⟨i, J⟩ ≠ 0) ∧
        ∀ t, MvPolynomial.eval p (MvPolynomial.map (MvPolynomial.eval y) (f t)) = 0} := by
    ext y
    let M : CoordRep k Q γ := (arrowCoords γ γ k).symm y
    have heval (p : ν → k) :
        (∀ t, MvPolynomial.eval p (MvPolynomial.map (MvPolynomial.eval y) (f t)) = 0) ↔
          (∀ i J s, spanVec (fun I ↦ p ⟨i, I⟩) J s ∈ ann (fun I ↦ p ⟨i, I⟩)) ∧
          ∀ i j (a : i ⟶ j) J s,
            M i j a (spanVec (fun I ↦ p ⟨i, I⟩) J s) ∈ ann (fun I ↦ p ⟨j, I⟩) := by
      let ev : P →+* k := (MvPolynomial.eval p).comp
        (MvPolynomial.map (MvPolynomial.eval y))
      have hevx (i : Q) (J : κ i) : ev (x i J) = p ⟨i, J⟩ := by
        dsimp only [ev, x, P, R]
        rw [RingHom.comp_apply, MvPolynomial.map_X, MvPolynomial.eval_X]
      have hevv (i : Q) (J : κ i) (s : Fin (α i)) (r : Fin (γ i)) :
          ev (v i J s r) = spanVec (fun I ↦ p ⟨i, I⟩) J s r := by
        change ev (replace (x i) J s r) = _
        rw [map_replace]
        simp only [hevx, spanVec]
      have heva (i j : Q) (a : i ⟶ j) (J : κ i) (s : Fin (α i)) (r : Fin (γ j)) :
          ev (av i j a J s r) = M i j a (spanVec (fun I ↦ p ⟨i, I⟩) J s) r := by
        simp only [av, map_sum, map_mul, hevv]
        dsimp only [A, ev, P, R]
        simp only [RingHom.comp_apply, MvPolynomial.map_C, MvPolynomial.eval_C,
          MvPolynomial.eval_X]
        rfl
      have hei (i : Q) (J : κ i) (s : Fin (α i)) (I : κ i) (r : Fin (γ i)) :
          ev (f (.inl ⟨i, J, s, I, r⟩)) =
            spanVec (fun L ↦ p ⟨i, L⟩) J s r * p ⟨i, I⟩ -
              ∑ t, spanVec (fun L ↦ p ⟨i, L⟩) J s (I t) *
                replace (fun L ↦ p ⟨i, L⟩) I t r := by
        simp only [f, Sum.elim_inl, annEqPoly, map_sub, map_mul, map_sum,
          map_replace, hevv, hevx]
      have hea (i j : Q) (a : i ⟶ j) (J : κ i) (s : Fin (α i))
          (I : κ j) (r : Fin (γ j)) :
          ev (f (.inr ⟨⟨i, j, a⟩, J, s, I, r⟩)) =
            M i j a (spanVec (fun L ↦ p ⟨i, L⟩) J s) r * p ⟨j, I⟩ -
              ∑ t, M i j a (spanVec (fun L ↦ p ⟨i, L⟩) J s) (I t) *
                replace (fun L ↦ p ⟨j, L⟩) I t r := by
        simp only [f, Sum.elim_inr, annEqPoly, map_sub, map_mul, map_sum,
          map_replace, heva, hevx]
      change (∀ t, ev (f t) = 0) ↔ _
      simp only [mem_ann]
      constructor
      · intro h
        constructor
        · intro i J s I r
          exact sub_eq_zero.mp ((hei i J s I r).symm.trans (h _))
        · intro i j a J s I r
          exact sub_eq_zero.mp ((hea i j a J s I r).symm.trans (h _))
      · rintro ⟨hi, ha⟩ (t | t)
        · rw [hei, hi t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2, sub_self]
        · rw [hea, ha t.1.1 t.1.2.1 t.1.2.2 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2,
            sub_self]
    change HasSubrepOfDim M α ↔ _
    rw [hasSubrepOfDim_iff_exists_plucker]
    constructor
    · rintro ⟨p, hp, hi, ha⟩
      refine ⟨fun t ↦ p t.1 t.2, ?_, (heval _).mpr ⟨hi, ha⟩⟩
      intro i
      exact Function.ne_iff.mp (hp i)
    · rintro ⟨p, hp, hf⟩
      exact ⟨fun i J ↦ p ⟨i, J⟩, fun i ↦ Function.ne_iff.mpr (hp i),
        (heval p).mp hf⟩
  rw [heq]
  exact hclosed

/-- A subrepresentation dimension that occurs generally occurs at every point. -/
theorem GeneralSub.forall_hasSubrepOfDim [Finite Q] [∀ i j : Q, Finite (i ⟶ j)]
    [IsAlgClosed k] (h : GeneralSub k δ α) (M : CoordRep k Q α) :
    HasSubrepOfDim M δ := by
  let _ : TopologicalSpace (RepVar α → k) :=
    AlgebraicGeometry.affineZariskiTopology k (RepVar α)
  obtain ⟨U, _, hU, hP⟩ := MvPolynomial.generically_iff_exists_isOpen_dense.mp h
  have hc := isClosed_setOf_hasSubrepOfDim (k := k) δ α
  have hm := closure_minimal (fun y hy ↦ hP y hy) hc (hU (arrowCoords α α k M))
  change HasSubrepOfDim ((arrowCoords α α k).symm (arrowCoords α α k M)) δ at hm
  exact (arrowCoords α α k).symm_apply_apply M ▸ hm

/-- Schofield Lemma 3.1, with arbitrary ambient and subrepresentation dimensions. -/
theorem generalSub_iff_forall_hasSubrepOfDim [Finite Q] [∀ i j : Q, Finite (i ⟶ j)]
    [IsAlgClosed k] :
    GeneralSub k δ α ↔ ∀ M : CoordRep k Q α, HasSubrepOfDim M δ := by
  exact ⟨fun h M ↦ h.forall_hasSubrepOfDim M,
    fun h ↦ MvPolynomial.Generically.of_forall fun y ↦ h ((arrowCoords α α k).symm y)⟩

/-- Schofield Theorem 3.3(i) iff (iii); the existing generic criterion gives (ii).
Characteristic zero is needed only by that existing generic Ext criterion. -/
theorem forall_hasSubrepOfDim_iff_genericExt_eq_zero [Fintype Q]
    [∀ i j : Q, Finite (i ⟶ j)] [IsAlgClosed k] [CharZero k] :
    (∀ M : CoordRep k Q (fun i ↦ α i + β i), HasSubrepOfDim M α) ↔
      genericExt α β k = 0 := by
  rw [← generalSub_iff_forall_hasSubrepOfDim, generalSub_add_iff]
  exact generalSubrep_iff_genericExt_eq_zero α β k

/-- A general subrepresentation dimension gives a quotient of complementary dimension
at every point. The witness retains the kernel dimension for downstream use. -/
theorem forall_hasQuotientOfDim_of_generalSub [Finite Q]
    [∀ i j : Q, Finite (i ⟶ j)] [IsAlgClosed k] (h : GeneralSub k δ α) :
    ∀ M : CoordRep k Q α, ∃ K : Subrep M,
      (∀ i, Module.finrank k (K.carrier i) = δ i) ∧
      ∀ i, Module.finrank k ((Fin (α i) → k) ⧸ K.carrier i) = α i - δ i := by
  intro M
  obtain ⟨K, hK⟩ := h.forall_hasSubrepOfDim M
  refine ⟨K, hK, fun i ↦ ?_⟩
  have hd := (K.carrier i).finrank_quotient_add_finrank
  simp only [hK, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hd
  lia

end Quiver.RepSpace
