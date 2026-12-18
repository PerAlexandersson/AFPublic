/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.ReplicatedArrows
import Mathlib.Tactic
public import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.PathDeterminantCoefficient
import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.PathDeterminantCharacters

/-!
# Exact depolarization of actual paths and determinants

## Main declarations

* `universalPathMatrix_foldReplicated`
* `pathDeterminant_foldReplicated`
* `foldReplicated_mem_semiInvariants`

Worksheet A6, issue144-7597811277.md. Reference: Schofield--Van den Bergh,
arXiv:math/9907174v1, Section 2, the contraction and path-composition steps.
All previously committed Spanning modules remain frozen.
-/

@[expose] public section

noncomputable section

namespace Quiver.RepSpace.Spanning

open MvPolynomial

universe u v w

variable {k : Type u} [Field k] {Q : Type v} [Quiver.{w} Q] (a : Q → ℕ)
variable (δ : ArrowIndex Q → ℕ)

/-- Forget only the clone label on each arrow, preserving its original direction. -/
def replicatedForget : Prefunctor (ReplicatedVertex δ) Q where
  obj i := i.val
  map e := e.1

/-- The diagonal arrow folding commutes with the universal matrix of every cloned path. -/
theorem universalPathMatrix_foldReplicated {i j : ReplicatedVertex δ} (p : Path i j) :
    (universalPathMatrix (R := k) (replicatedDimension δ a) p).map
      (rename (foldReplicatedVar (a := a) δ)) =
        universalPathMatrix (R := k) a ((replicatedForget δ).mapPath p) := by
  induction p with
  | nil => exact Matrix.map_one _ (map_zero _) (map_one _)
  | @cons b j p e hp =>
    change ((representationMatrix (A := k) (α := replicatedDimension δ a) ⟨b, j, e⟩) *
      universalPathMatrix (R := k) (replicatedDimension δ a) p).map
        (rename (foldReplicatedVar (a := a) δ)) =
      representationMatrix (A := k) (α := a) ⟨b.val, j.val, e.1⟩ *
        (show Matrix (Fin (a b.val)) (Fin (a i.val)) (MvPolynomial (RepVar a) k) from
          universalPathMatrix (R := k) a ((replicatedForget δ).mapPath p))
    rw [Matrix.map_mul, hp]
    congr 1
    funext r c
    exact rename_X _ _

variable {S I J : Type v}

/-- Fold the directed paths while retaining the SAME source/target blocks and leg orders. -/
def foldPathStrandData (D : PathStrandData (replicatedDimension δ a) S I J) :
    PathStrandData a S I J where
  source := D.source
  target := D.target
  sourceVertex b := (D.sourceVertex b).val
  targetVertex b := (D.targetVertex b).val
  sourceCoordinate := D.sourceCoordinate
  targetCoordinate := D.targetCoordinate
  path s := (replicatedForget δ).mapPath (D.path s)

/-- Folding commutes with the literal embedded path matrices, including their index transports. -/
theorem pathStrandMatrices_foldReplicated (D : PathStrandData (replicatedDimension δ a) S I J)
    (s : S) :
    (pathStrandMatrices (R := k) (replicatedDimension δ a) D s).map
      (rename (foldReplicatedVar (a := a) δ)) =
        pathStrandMatrices a (foldPathStrandData a δ D) s := by
  classical
  funext r c
  change rename (foldReplicatedVar (a := a) δ)
    (pathStrandMatrices (replicatedDimension δ a) D s r c) = _
  dsimp only [pathStrandMatrices, foldPathStrandData]
  split_ifs with ht hs
  · exact congrFun (congrFun (universalPathMatrix_foldReplicated a δ (D.path s)) _) _
  all_goals exact map_zero _

variable [Fintype S]

/-- Every scalar specialization folds to a path matrix on the ORIGINAL quiver. -/
theorem specializedPathMatrix_foldReplicated
    (D : PathStrandData (replicatedDimension δ a) S I J) (c : S → k) :
    (specializedPathMatrix (replicatedDimension δ a) D c).map
      (rename (foldReplicatedVar (a := a) δ)) =
        specializedPathMatrix a (foldPathStrandData a δ D) c := by
  funext r t
  change rename (foldReplicatedVar (a := a) δ)
    (∑ s, C (c s) * pathStrandMatrices (replicatedDimension δ a) D s r t) =
      ∑ s, C (c s) * pathStrandMatrices a (foldPathStrandData a δ D) s r t
  rw [map_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [map_mul, rename_C]
  congr 1
  exact congrFun (congrFun (pathStrandMatrices_foldReplicated a δ D s) r) t

variable [DecidableEq S]

/-- Depolarization is an exact determinant identity, before producing any Schofield data. -/
theorem pathDeterminant_foldReplicated
    (D : PathStrandData (replicatedDimension δ a) S I J) (c : S → k) :
    rename (foldReplicatedVar (a := a) δ)
      (Matrix.det (specializedPathMatrix (replicatedDimension δ a) D c)) =
        Matrix.det (specializedPathMatrix a (foldPathStrandData a δ D) c) := by
  exact (RingHom.map_det _ _).trans
    (congrArg Matrix.det (specializedPathMatrix_foldReplicated a δ D c))

/-- The diagonal arrow folding intertwines the actual inverse matrix gauges. -/
theorem foldReplicated_matrixGauge
    (U : ∀ i, Matrix.GeneralLinearGroup (Fin (a i)) k)
    (q : MvPolynomial (RepVar (replicatedDimension δ a)) k) :
    rename (foldReplicatedVar (a := a) δ) (matrixGaugePullback (fun i ↦ U i.val) q) =
      matrixGaugePullback U (rename (foldReplicatedVar (a := a) δ) q) := by
  have he : (rename (foldReplicatedVar (a := a) δ)).comp
      (matrixGaugePullback (fun i : ReplicatedVertex δ ↦ U i.val)) =
      (matrixGaugePullback U).comp (rename (foldReplicatedVar (a := a) δ)) := by
    apply MvPolynomial.algHom_ext
    rintro ⟨⟨i, j, e, c⟩, r, s⟩
    simp only [AlgHom.comp_apply, matrixGaugePullback, aeval_X, map_sum, map_mul,
      rename_C, rename_X, Matrix.mul_apply, Matrix.map_apply, representationMatrix]
    rfl
  exact congrArg (fun F ↦ F q) he

variable [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]

omit [Fintype S] [DecidableEq S] in
/-- Folding preserves the selected original vertex character. -/
theorem foldReplicated_mem_semiInvariants [Infinite k] {θ : Q → ℤ}
    {q : MvPolynomial (RepVar (replicatedDimension δ a)) k}
    (hq : q ∈ semiInvariants k (replicatedDimension δ a) (fun i ↦ θ i.val)) :
    rename (foldReplicatedVar (a := a) δ) q ∈ semiInvariants k a θ := by
  intro g
  let U := matricesOfLinearGauge g
  have h : matrixGaugePullback U (rename (foldReplicatedVar (a := a) δ) q) =
      (weightCharacter θ (linearGaugeOfMatrices U) : k) •
        rename (foldReplicatedVar (a := a) δ) q := by
    rw [← foldReplicated_matrixGauge]
    have he := hq (linearGaugeOfMatrices (fun i : ReplicatedVertex δ ↦ U i.val))
    have he' := (matrixGaugePullback_eq_polynomialGaugePullback
      (α := replicatedDimension δ a) (fun i : ReplicatedVertex δ ↦ U i.val) q).trans he
    rw [he', map_smul]
    have hc := weightCharacter_unreplicateGauge (a := a) δ θ
      (linearGaugeOfMatrices (fun i : ReplicatedVertex δ ↦ U i.val))
    change weightCharacter θ (linearGaugeOfMatrices U) = _ at hc
    rw [hc]
  rw [matrixGaugePullback_eq_polynomialGaugePullback,
    linearGaugeOfMatrices_matricesOfLinearGauge] at h
  exact h

end Quiver.RepSpace.Spanning
