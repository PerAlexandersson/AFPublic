/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.IntegralGraphs
import AFPublic.Shared.RingTheory.MvPolynomial.PrimeValuation
import Mathlib.Tactic

/-!
# Symmetric monodromy of the generic solution field

We prove the permutation assertion of `factors-proposition-3` on
the embeddings of the solution field, without a topological input.
-/

public section

namespace StretchedLRFiniteness.Skeleton

open MvPolynomial Quiver.RepSpace IntermediateField

variable {Q : FiniteAcyclicQuiver} {s t : Q.Vertex → ℕ}

local notation "R₀" => MvPolynomial (ChartVar s t) ℂ
local notation "L" => SolutionField s t
local notation "F" => AmbientField s t
local notation "η" => algebraMap R₀ L
local notation "P" => chartPoly s t ℂ

/-- A common valuation ring for the graph coordinates, centered at the
generic critical point of the distinguished label. -/
theorem exists_integral_place {N : Type} [Field N] [Algebra F N]
    (hp : Pair.IsReduced ⟨Q, s, t⟩)
    (ι : AIdx s t ≃ VIdx s t) (hir : Irreducible (determinantPolynomial ι)) (x : L →ₐ[F] N) :
    ∃ (A : Subring N) (K : Type) (_ : Field K) (_ : CharZero K) (r : A →+* K)
      (p : (L →ₐ[F] N) → R₀ →+* A),
      (∀ a b : A, a ∣ b ∨ b ∣ a) ∧ (∀ a, r a ≠ 0 → IsUnit a) ∧
      (∀ z : N, z ∈ A ∨ z⁻¹ ∈ A) ∧ (∀ i u, (p i u : N) = i (η u)) ∧
      ∀ u, r (p x u) = 0 ↔ criticalEquation ι ∣ u := by
  let _ : Algebra ℂ N := (x.toRingHom.comp (algebraMap ℂ L)).toAlgebra
  let φ (i : L →ₐ[F] N) := i.toRingHom.comp η
  have hc (i : L →ₐ[F] N) (z : ℂ) : φ i (C z) = algebraMap ℂ N z := by
    change i (η (C z)) = x (algebraMap ℂ L z)
    rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply ℂ R₀ L]
    let a : F := ⟨_, (AmbientField s t).algebraMap_mem z⟩
    exact (i.commutes a).trans (x.commutes a).symm
  have ha (i : L →ₐ[F] N) (a) : φ i (P a) = φ x (P a) := by
    have hm : η (P a) ∈ F :=
      IntermediateField.subset_adjoin ℂ _ ⟨a, (congrFun chartPoly_generic_image a).symm⟩
    exact (i.commutes ⟨_, hm⟩).trans (x.commutes ⟨_, hm⟩).symm
  obtain ⟨A, K, hK, r, p, ht, hu, hv, he, hd⟩ :=
    exists_prime_valuation (criticalEquation ι) (irreducible_criticalEquation ι hir)
      (φ x) (x.injective.comp (IsFractionRing.injective R₀ L))
  let _ : CharZero K := charZero_of_injective_ringHom (r.comp (p.comp C)).injective
  have hm (i : L →ₐ[F] N) (f : R₀) : φ i f ∈ A :=
    integral_of_chart hp ι hir A r hu hv p (fun z ↦ (he _).trans (hc x z))
      hd (φ i) (hc i) (fun j ↦ (ha i j).trans (he _).symm) f
  let p' (i : L →ₐ[F] N) := (φ i).codRestrict A (hm i)
  have hd' (u : R₀) : r (p' x u) = 0 ↔ criticalEquation ι ∣ u := by
    rw [show p' x u = p u from Subtype.ext (he u).symm]
    exact hd u
  exact ⟨A, K, hK, inferInstance, r, p', ht, hu, hv, fun _ _ ↦ rfl, hd'⟩

/-- Two embeddings coincide at a critical specialization, and the Galois action is full. -/
theorem exists_colliding_solution {N : Type} [Field N] [Algebra F N]
    [FiniteDimensional F N] [IsGalois F N] (hp : Pair.IsReduced ⟨Q, s, t⟩)
    (ι : AIdx s t ≃ VIdx s t) (hir : Irreducible (determinantPolynomial ι)) (x : L →ₐ[F] N) :
    (∃ (y : L →ₐ[F] N) (A : Subring N) (K : Type) (_ : Field K)
        (r : A →+* K) (p q : R₀ →+* A), y ≠ x ∧
        (∀ u, (p u : N) = x (η u)) ∧ (∀ u, (q u : N) = y (η u)) ∧
        (∀ u, r (q u) = r (p u)) ∧ (∀ u, r (p u) = 0 ↔ criticalEquation ι ∣ u)) ∧
    Function.Surjective (IsGalois.embeddingPerm F L N) := by
  obtain ⟨A, K, hK, _, r, p, ht, hu, _, he, hd⟩ := exists_integral_place hp ι hir x
  obtain ⟨⟨y, hn, hr⟩, hs⟩ := collision_and_symmetry hp ι hir A ht r hu p he x hd
  exact ⟨⟨y, A, K, hK, r, p x, p y, hn, he x, he y, hr, hd⟩, hs⟩

/-- Every permutation of the generic solutions is induced by a Galois automorphism. -/
theorem symmetric_graph_monodromy {N : Type} [Field N] [Algebra F N]
    [FiniteDimensional F N] [IsGalois F N] (hp : Pair.IsReduced ⟨Q, s, t⟩)
    (ι : AIdx s t ≃ VIdx s t) (hir : Irreducible (determinantPolynomial ι)) (x : L →ₐ[F] N) :
    Function.Surjective (IsGalois.embeddingPerm F L N) := by
  exact (exists_colliding_solution hp ι hir x).2

set_option maxHeartbeats 800000 in
-- Inferring the tower through the normal closure unfolds both intermediate fields.
/-- For each reduced LR pair the generic solution field has at least two
embeddings in its normal closure, and the Galois action is symmetric. -/
theorem reduced_symmetric_monodromy (hp : Pair.IsReduced ⟨Q, s, t⟩)
    (hLR : HasLRSubpairRealizations ⟨Q, s, t⟩) :
    let N := normalClosure F L (AlgebraicClosure F)
    Nontrivial (L →ₐ[F] N) ∧ Function.Surjective (IsGalois.embeddingPerm F L N) := by
  intro N
  let _ : FiniteDimensional F L := (solutionField_degree hp.1.1).1
  let e : L →ₐ[F] AlgebraicClosure F := IsAlgClosed.lift
  let x : L →ₐ[F] N := e.codRestrict N.toSubalgebra fun z ↦
    e.fieldRange_le_normalClosure ⟨z, rfl⟩
  obtain ⟨ι, hir⟩ := detIrreducible_of_reduced hp hLR
  obtain ⟨⟨y, _, _, _, _, _, _, hn, _⟩, hs⟩ := exists_colliding_solution hp ι hir x
  exact ⟨⟨y, x, hn⟩, hs⟩

end StretchedLRFiniteness.Skeleton
