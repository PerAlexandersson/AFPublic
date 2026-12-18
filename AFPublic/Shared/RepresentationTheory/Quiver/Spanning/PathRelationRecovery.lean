/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.ProjectiveVertex
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.LinearAlgebra.Isomorphisms
import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.PathFirstInduction
import Mathlib.Tactic

/-! # Recovering a source from its path-relation quotient -/

public section

noncomputable section

namespace Quiver.RepSpace.Spanning

open Reduction
open scoped DirectSum

variable {k Q : Type*} [Field k] [Quiver Q]
variable {U : Q → Type*} [∀ i, AddCommGroup (U i)] [∀ i, Module k (U i)]

/-- Path transport and concatenation, allowing arbitrary source universes. -/
theorem pathTransport_comp (A : RepSpace k Q U) {i j v : Q}
    (p : Path i j) (q : Path j v) :
    pathAction A (p.comp q) = (pathAction A q).comp (pathAction A p) := by
  induction q with
  | nil => rfl
  | cons q a ih =>
    simp only [Path.comp_cons, pathAction, ih, LinearMap.comp_assoc]

/-- The vertex-weight part of the free path presentation, with finite support. -/
abbrev PathGenerators (U : Q → Type*) [∀ i, AddCommGroup (U i)] (v : Q) :=
  ⨁ x : (Σ i, Path i v), U x.1

/-- Relation generators are an arrow followed by a path to the selected vertex. -/
abbrev PathRelationGenerators (U : Q → Type*) [∀ i, AddCommGroup (U i)] (v : Q) :=
  ⨁ x : (Σ i, Σ j, (i ⟶ j) × Path j v), U x.1

open scoped Classical in
/-- Include an actual source vector at a path generator. -/
@[expose]
def pathGenerator {v i : Q} (p : Path i v) : U i →ₗ[k] PathGenerators U v :=
  DirectSum.lof k (Σ i, Path i v) (fun x ↦ U x.1) ⟨i, p⟩

open scoped Classical in
/-- Evaluate every path on the source representation. -/
@[expose]
def pathGeneratorEvaluation (A : RepSpace k Q U) (v : Q) :
    PathGenerators U v →ₗ[k] U v :=
  DirectSum.toModule k _ _ fun x ↦ pathAction A x.2

open scoped Classical in
@[simp]
theorem pathGeneratorEvaluation_generator (A : RepSpace k Q U) {v i : Q}
    (p : Path i v) (u : U i) :
    pathGeneratorEvaluation A v (pathGenerator (k := k) p u) = pathAction A p u := by
  simp [pathGeneratorEvaluation, pathGenerator]

open scoped Classical in
/-- These are exactly `[i, a p, u] - [j, p, A_a u]`, with the actual arrow map. -/
@[expose]
def pathRelationDifferential (A : RepSpace k Q U) (v : Q) :
    PathRelationGenerators U v →ₗ[k] PathGenerators U v :=
  DirectSum.toModule k _ _ fun x ↦
    pathGenerator (x.2.2.1.toPath.comp x.2.2.2) -
      (pathGenerator x.2.2.2).comp (A x.1 x.2.1 x.2.2.1)

open scoped Classical in
@[simp]
theorem pathRelationDifferential_generator (A : RepSpace k Q U) {v i j : Q}
    (a : i ⟶ j) (p : Path j v) (u : U i) :
    pathRelationDifferential A v (DirectSum.lof k (Σ i, Σ j, (i ⟶ j) × Path j v)
        (fun x ↦ U x.1) ⟨i, j, a, p⟩ u) =
      pathGenerator (k := k) (a.toPath.comp p) u - pathGenerator (k := k) p (A i j a u) := by
  simp [pathRelationDifferential]

open scoped Classical in
/-- Evaluation kills the first-arrow relations, with no numerical hypotheses. -/
theorem pathRelation_evaluation (A : RepSpace k Q U) (v : Q) :
    (pathGeneratorEvaluation A v).comp (pathRelationDifferential A v) = 0 := by
  apply DirectSum.linearMap_ext
  rintro ⟨i, j, a, p⟩
  ext u
  simp only [LinearMap.comp_apply, pathRelationDifferential_generator, map_sub,
    pathGeneratorEvaluation_generator, LinearMap.zero_apply]
  rw [pathTransport_comp]
  simp [Hom.toPath, pathAction]

open scoped Classical in
/-- Every path becomes its actual transport applied at the empty path in the quotient. -/
theorem pathGenerator_quotient (A : RepSpace k Q U) (v : Q) {i : Q}
    (p : Path i v) (u : U i) :
    (LinearMap.range (pathRelationDifferential A v)).mkQ (pathGenerator (k := k) p u) =
      (LinearMap.range (pathRelationDifferential A v)).mkQ
        (pathGenerator (k := k) Path.nil (pathAction A p u)) := by
  apply path_prepend_induction (C := fun i p ↦ ∀ u : U i,
    (LinearMap.range (pathRelationDifferential A v)).mkQ (pathGenerator (k := k) p u) =
      (LinearMap.range (pathRelationDifferential A v)).mkQ
        (pathGenerator (k := k) Path.nil (pathAction A p u))) ?_ ?_ i p u
  · exact fun _ ↦ rfl
  · intro i j a p ih u
    have he :
        (LinearMap.range (pathRelationDifferential A v)).mkQ
            (pathGenerator (k := k) (a.toPath.comp p) u) =
          (LinearMap.range (pathRelationDifferential A v)).mkQ
            (pathGenerator (k := k) p (A i j a u)) := by
      exact (Submodule.Quotient.eq _).mpr ⟨DirectSum.lof k (Σ i, Σ j, (i ⟶ j) × Path j v)
        (fun x ↦ U x.1) ⟨i, j, a, p⟩ u,
        pathRelationDifferential_generator A a p u⟩
    rw [he, ih, pathTransport_comp]
    rfl

open scoped Classical in
/-- This is the exact relation submodule, not just a set of relations annihilated by evaluation. -/
theorem pathRelations_eq_ker (A : RepSpace k Q U) (v : Q) :
    LinearMap.range (pathRelationDifferential A v) =
      LinearMap.ker (pathGeneratorEvaluation A v) := by
  apply le_antisymm
  · rintro _ ⟨z, rfl⟩
    exact LinearMap.congr_fun (pathRelation_evaluation A v) z
  · have hq : (LinearMap.range (pathRelationDifferential A v)).mkQ =
        ((LinearMap.range (pathRelationDifferential A v)).mkQ.comp
          (pathGenerator (k := k) (Path.nil : Path v v))).comp (pathGeneratorEvaluation A v) := by
      apply DirectSum.linearMap_ext
      rintro ⟨i, p⟩
      ext u
      change (LinearMap.range (pathRelationDifferential A v)).mkQ
          (pathGenerator (k := k) p u) =
        (LinearMap.range (pathRelationDifferential A v)).mkQ
          (pathGenerator (k := k) Path.nil
            (pathGeneratorEvaluation A v (pathGenerator (k := k) p u)))
      rw [pathGeneratorEvaluation_generator]
      exact pathGenerator_quotient A v p u
    intro z hz
    rw [LinearMap.mem_ker] at hz
    apply (Submodule.Quotient.mk_eq_zero _).mp
    change (LinearMap.range (pathRelationDifferential A v)).mkQ z = 0
    rw [hq]
    simp [hz]

open scoped Classical in
/-- The empty path is a right inverse of evaluation. -/
theorem pathGeneratorEvaluation_surjective (A : RepSpace k Q U) (v : Q) :
    Function.Surjective (pathGeneratorEvaluation A v) := by
  intro u
  exact ⟨pathGenerator (k := k) Path.nil u, by simp [pathAction]⟩

open scoped Classical in
/-- Recover the actual source vertex space from the actual relation cokernel. -/
@[expose]
def pathRelationRecovery (A : RepSpace k Q U) (v : Q) :
    (PathGenerators U v ⧸ LinearMap.range (pathRelationDifferential A v)) ≃ₗ[k] U v :=
  (Submodule.quotEquivOfEq _ _ (pathRelations_eq_ker A v)).trans
    ((pathGeneratorEvaluation A v).quotKerEquivOfSurjective
      (pathGeneratorEvaluation_surjective A v))

open scoped Classical in
/-- Multiplication by an arrow variable is path appending on the free generators. -/
@[expose]
def pathGeneratorAppend {v w : Q} (a : v ⟶ w) :
    PathGenerators U v →ₗ[k] PathGenerators U w :=
  DirectSum.toModule k _ _ fun x ↦ pathGenerator (x.2.cons a)

open scoped Classical in
@[simp]
theorem pathGeneratorAppend_generator {v w i : Q} (a : v ⟶ w)
    (p : Path i v) (u : U i) :
    pathGeneratorAppend (k := k) a (pathGenerator (k := k) p u) =
      pathGenerator (k := k) (p.cons a) u := by
  simp [pathGeneratorAppend, pathGenerator]

open scoped Classical in
/-- Evaluation of arrow multiplication is precisely the source representation arrow. -/
theorem pathGeneratorAppend_evaluation (A : RepSpace k Q U) {v w : Q} (a : v ⟶ w) :
    (pathGeneratorEvaluation A w).comp (pathGeneratorAppend a) =
      (A v w a).comp (pathGeneratorEvaluation A v) := by
  apply DirectSum.linearMap_ext
  rintro ⟨i, p⟩
  ext u
  change pathGeneratorEvaluation A w
      (pathGeneratorAppend a (pathGenerator (k := k) p u)) =
    A v w a (pathGeneratorEvaluation A v (pathGenerator (k := k) p u))
  rw [pathGeneratorAppend_generator, pathGeneratorEvaluation_generator,
    pathGeneratorEvaluation_generator]
  rfl

end Quiver.RepSpace.Spanning
