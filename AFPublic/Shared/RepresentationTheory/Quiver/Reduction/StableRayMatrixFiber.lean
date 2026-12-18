/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableRayBlockMatrices
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableRaySchofieldLocalization
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableRaySchofieldTraces

/-!
# Covariant matrix values on the Schofield principal open

At a stable target where the Schofield map is invertible, all matrix values
are attained by matrices on its principal open that respect target base changes.
This is the matrix-valued version of the inverse-Schofield word construction.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

namespace Quiver.RepSpace.Reduction

variable {k : Type*} {Q : Type} [Field k] [IsAlgClosed k] [Fintype Q] [Quiver Q]
variable [∀ i j : Q, Fintype (i ⟶ j)]

open Classical in
/-- Each endomorphism at a stable point lifts to a matrix on the Schofield
principal open whose values transform by block-diagonal conjugation. -/
public theorem exists_principalEval_covariant_matrix {a b : Q → ℕ}
    (tau : AIdx a b ≃ VIdx a b) (A : CoordRep k Q a) (B : CoordRep k Q b)
    (hB : IsDimensionStable (leftEulerWeight a) B) (hs : schofieldDet tau A B ≠ 0)
    (T : Module.End k (∀ i : Q, Fin (b i) → k)) :
    ∃ M : Matrix (VertexCopy b) (VertexCopy b) (SchofieldPrincipalRing tau A),
      M.map (MvPolynomial.principalEval (schofieldPolyRight tau A) (arrowCoords b b k B)
        (by rwa [eval_schofieldPolyRight])) = totalVertexMatrix k b T ∧
      ∀ (W : CoordRep k Q b) (g : GaugeGroup k Q (fun i ↦ Fin (b i) → k))
        (h : schofieldDet tau A W ≠ 0) (h' : schofieldDet tau A (g • W) ≠ 0)
        (x : ∀ i : Q, Fin (b i) → k),
        (totalVertexMatrix k b).symm
          (M.map (MvPolynomial.principalEval (schofieldPolyRight tau A)
            (arrowCoords b b k (g • W)) (by rwa [eval_schofieldPolyRight])))
          (fun i ↦ g i (x i)) =
          fun i ↦ g i ((totalVertexMatrix k b).symm
            (M.map (MvPolynomial.principalEval (schofieldPolyRight tau A)
              (arrowCoords b b k W) (by rwa [eval_schofieldPolyRight]))) x i) := by
  let evalAt (W : CoordRep k Q b) (h : schofieldDet tau A W ≠ 0) :
      Matrix (VertexCopy b) (VertexCopy b) (SchofieldPrincipalRing tau A) →ₐ[k]
        Module.End k (∀ i : Q, Fin (b i) → k) :=
    (totalVertexMatrix k b).symm.toAlgHom.comp
      (MvPolynomial.principalEval (schofieldPolyRight tau A) (arrowCoords b b k W)
        (by rwa [eval_schofieldPolyRight])).mapMatrix
  have hEval (W : CoordRep k Q b) (h : schofieldDet tau A W ≠ 0)
      (j : StableRayGeneratorIndex a) :
      evalAt W h (localTraceGenerators tau A j) =
        stableRayGenerator W (schofieldColumnEquiv tau A W h) j := by
    have he := congrArg (totalVertexMatrix k b).symm
      (principalEval_localTraceGenerators tau A W h j)
    simpa only [evalAt, AlgHom.comp_apply, AlgHom.mapMatrix_apply, AlgEquiv.toAlgHom_apply,
      AlgEquiv.symm_apply_apply] using he
  have hT : T ∈ Algebra.adjoin k
      (Set.range (stableRayGenerator B (schofieldColumnEquiv tau A B hs))) := by
    rw [adjoin_stableRayGenerator_eq_top A B hB _ (schofieldColumnEquiv_apply tau A B hs)]
    exact Algebra.mem_top
  have hLift : ∃ M, evalAt B hs M = T ∧
      ∀ (W : CoordRep k Q b) (g : GaugeGroup k Q (fun i ↦ Fin (b i) → k))
        (h : schofieldDet tau A W ≠ 0) (h' : schofieldDet tau A (g • W) ≠ 0)
        (x : ∀ i : Q, Fin (b i) → k),
        evalAt (g • W) h' M (fun i ↦ g i (x i)) = fun i ↦ g i (evalAt W h M x i) := by
    induction hT using Algebra.adjoin_induction with
    | mem F hF =>
        obtain ⟨j, rfl⟩ := hF
        refine ⟨localTraceGenerators tau A j, hEval B hs j, ?_⟩
        intro W g h h' x
        rw [hEval, hEval]
        exact stableRayGenerator_gauge_apply tau A W g h h' j x
    | algebraMap c =>
        refine ⟨algebraMap k _ c, (evalAt B hs).commutes c, ?_⟩
        intro W g h h' x
        simp only [AlgHom.commutes, Module.algebraMap_end_apply]
        funext i
        exact ((g i).map_smul c (x i)).symm
    | add F G _ _ hF hG =>
        obtain ⟨M, hM, hMcov⟩ := hF
        obtain ⟨N, hN, hNcov⟩ := hG
        refine ⟨M + N, by rw [map_add, hM, hN], ?_⟩
        intro W g h h' x
        simp only [map_add, LinearMap.add_apply]
        rw [hMcov W g h h' x, hNcov W g h h' x]
        funext i
        exact ((g i).map_add _ _).symm
    | mul F G _ _ hF hG =>
        obtain ⟨M, hM, hMcov⟩ := hF
        obtain ⟨N, hN, hNcov⟩ := hG
        refine ⟨M * N, by rw [map_mul, hM, hN], ?_⟩
        intro W g h h' x
        simp only [map_mul, mul_apply_eq_comp]
        rw [hNcov W g h h' x, hMcov W g h h' (evalAt W h N x)]
  obtain ⟨M, hM, hcov⟩ := hLift
  refine ⟨M, ?_, hcov⟩
  apply (totalVertexMatrix k b).symm.injective
  exact hM.trans ((totalVertexMatrix k b).symm_apply_apply T).symm

end Quiver.RepSpace.Reduction
