/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import Mathlib.Tactic
import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.PathDepolarization
import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.PathDeterminantCharacters
public import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.QuiverPathSpanning
public import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.ReplicatedArrows
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.CharZero.Infinite

/-!
# Full prescribed-character spanning by original-quiver path determinants

## Main declarations

* `finitePathMatrixDeterminants`
* `semiInvariants_eq_span_selected_finitePathDeterminants`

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

/-- Genuine finite path-matrix determinants on the original quiver. The finite coordinate
index types are retained when cloned arrows are forgotten, so no presentation data changes sides. -/
def finitePathMatrixDeterminants : Set (MvPolynomial (RepVar a) k) :=
  {P | ∃ (S I J : Type v) (fS : Fintype S) (dS : DecidableEq S)
    (fI : Fintype I) (fJ : Fintype J),
    let _ := fS
    let _ := dS
    let _ := fI
    let _ := fJ
    ∃ (D : PathStrandData a S I J) (c : S → k),
      Matrix.det (specializedPathMatrix a D c) = P}

/-- The vertex relabeling transports the existing equality decision to replicated vertices. -/
instance replicatedVertexDecidableEq [DecidableEq Q] (δ : ArrowIndex Q → ℕ) :
    DecidableEq (ReplicatedVertex δ) :=
  (replicatedVertexEquiv δ).symm.decidableEq

variable [Fintype Q] [DecidableEq Q] [∀ i j : Q, Fintype (i ⟶ j)]

omit [∀ i j : Q, Fintype (i ⟶ j)] in
/-- Folding a replicated path determinant is still a genuine original-quiver path determinant. -/
theorem fold_pathMatrixDeterminant_mem_finite (δ : ArrowIndex Q → ℕ)
    {P : MvPolynomial (RepVar (replicatedDimension δ a)) k}
    (hP : P ∈ pathMatrixDeterminants (k := k) (replicatedDimension δ a)) :
    rename (foldReplicatedVar (a := a) δ) P ∈ finitePathMatrixDeterminants (k := k) a := by
  classical
  obtain ⟨s, t, D, c, rfl⟩ := hP
  refine ⟨_, _, _, inferInstance, inferInstance, inferInstance, inferInstance,
    foldPathStrandData a δ D, c, (pathDeterminant_foldReplicated a δ D c).symm⟩

omit [DecidableEq Q] in
/-- The arrow-copy grading of the frozen polarization is the actual replicated-arrow grading. -/
theorem replicated_homogeneous_actual (δ : ArrowIndex Q → ℕ)
    {q : MvPolynomial (RepVar (replicatedDimension δ a)) k}
    (hq : q.IsWeightedHomogeneous (taggedArrowWeight (replicatedArrowEquiv δ)) (copyDegree δ)) :
    q.IsWeightedHomogeneous arrowWeight (squarefreeExponent (ArrowIndex (ReplicatedVertex δ))) := by
  classical
  intro m hm
  change Finsupp.weight (fun x : RepVar (replicatedDimension δ a) ↦
    Finsupp.single x.1 1) m = _
  rw [weight_single_labels]
  apply Finsupp.mapDomain_injective (replicatedArrowEquiv δ).injective
  rw [← Finsupp.mapDomain_comp]
  have he := hq hm
  change Finsupp.weight (fun x : RepVar (replicatedDimension δ a) ↦
    Finsupp.single (replicatedArrowEquiv δ x.1) 1) m = copyDegree δ at he
  rw [weight_single_labels] at he
  have hc : copyDegree δ =
      (squarefreeExponent (ArrowIndex (ReplicatedVertex δ))).mapDomain
        (replicatedArrowEquiv δ) := by
    rw [mapDomain_squarefree]
    ext x
    simp only [copyDegree_apply, squarefreeExponent_apply]
  exact he.trans hc

omit [DecidableEq Q] in
/-- A6: after normalized polarization and path assembly, the ENTIRE sincere semi-invariant
space lies in the prescribed-character span of original-quiver path determinants. -/
theorem semiInvariants_le_span_selected_finitePathDeterminants [CharZero k] [IsAlgClosed k]
    (height : Q → ℕ) (hh : ∀ i j : Q, (i ⟶ j) → height i < height j)
    (ha : ∀ i, 0 < a i) (θ : Q → ℤ) :
    semiInvariants k a θ ≤ Submodule.span k (finitePathMatrixDeterminants (k := k) a ∩
      (semiInvariants k a θ : Set (MvPolynomial (RepVar a) k))) := by
  classical
  let M := Submodule.span k (finitePathMatrixDeterminants (k := k) a ∩
    (semiInvariants k a θ : Set (MvPolynomial (RepVar a) k)))
  have hs : Submodule.span k (multilinearDiagonalGenerators (a := a) θ) ≤ M := by
    apply Submodule.span_le.mpr
    rintro f ⟨δ, q, hq, hml, hfold⟩
    have hml' := replicated_homogeneous_actual a δ hml
    have hqspan := quiverMultilinear_mem_selectedPathMatrixSpan
      (Q := ReplicatedVertex δ) (replicatedDimension δ a) (fun i ↦ height i.val)
      (fun (i j : ReplicatedVertex δ) (e : i ⟶ j) ↦ hh i.val j.val e.1)
      (fun i ↦ ha i.val) hq hml'
    have hle : Submodule.span k (pathMatrixDeterminants (k := k) (replicatedDimension δ a) ∩
        (semiInvariants k (replicatedDimension δ a) (fun i ↦ θ i.val) : Set _)) ≤
        M.comap (rename (foldReplicatedVar (a := a) δ)).toLinearMap := by
      apply Submodule.span_le.mpr
      intro P hP
      change rename (foldReplicatedVar (a := a) δ) P ∈ M
      exact Submodule.subset_span ⟨fold_pathMatrixDeterminant_mem_finite a δ hP.1,
        foldReplicated_mem_semiInvariants a δ hP.2⟩
    rw [← hfold]
    exact hle hqspan
  exact (semiInvariants_le_span_multilinearDiagonals (a := a) θ).trans hs

omit [DecidableEq Q] in
/-- Exact prescribed-character path-determinant spanning,
before the injective/Schofield comparison. -/
theorem semiInvariants_eq_span_selected_finitePathDeterminants [CharZero k] [IsAlgClosed k]
    (height : Q → ℕ) (hh : ∀ i j : Q, (i ⟶ j) → height i < height j)
    (ha : ∀ i, 0 < a i) (θ : Q → ℤ) :
    semiInvariants k a θ = Submodule.span k (finitePathMatrixDeterminants (k := k) a ∩
      (semiInvariants k a θ : Set (MvPolynomial (RepVar a) k))) := by
  apply le_antisymm (semiInvariants_le_span_selected_finitePathDeterminants a height hh ha θ)
  exact Submodule.span_le.mpr (fun _ h ↦ h.2)

end Quiver.RepSpace.Spanning
