/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.ScalarPathEvaluation
public import AFPublic.Shared.RepresentationTheory.Quiver.ExtensionDifferential
import AFPublic.Shared.Quiver.FiniteRank
import Mathlib.Tactic

/-! # The explicit scalar-arrow source-extension primitive -/

public section

noncomputable section

namespace Quiver.RepSpace.Spanning

open Reduction

variable {k Q : Type*} [Field k] [Quiver Q] [Fintype Q]
  [∀ i j : Q, Fintype (Path i j)]
variable {U V : Q → Type*} [∀ i, AddCommGroup (U i)] [∀ i, Module k (U i)]
  [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
variable {Z : Type*} [AddCommGroup Z] [Module k Z]

/-- Sum the actual path evaluations of all vertex blocks. -/
@[expose]
def vertexCoefficientEvaluation (B : RepSpace k Q V) (t : Q) :
    (∀ i, ArrowCoefficients Q (Z →ₗ[k] V i)) →ₗ[k] (Z →ₗ[k] V t) :=
  ∑ i, (coefficientPathEvaluation B i t).comp (LinearMap.proj i)

open scoped Classical in
/-- A single vertex block has exactly its own path evaluation. -/
theorem vertexCoefficientEvaluation_single (B : RepSpace k Q V) (i t : Q)
    (C : ArrowCoefficients Q (Z →ₗ[k] V i)) :
    vertexCoefficientEvaluation B t (Pi.single i C) = coefficientPathEvaluation B i t C := by
  simp only [vertexCoefficientEvaluation, LinearMap.sum_apply, LinearMap.comp_apply,
    LinearMap.proj_apply]
  rw [Finset.sum_eq_single i (fun j _ hji ↦ by rw [Pi.single_eq_of_ne hji, map_zero]) (by simp),
    Pi.single_eq_same]

variable {height : Q → ℕ} (hQ : ∀ i j : Q, (i ⟶ j) → height i < height j)

include hQ in
/-- Endpoint extraction for the complete vertex family. -/
theorem vertexCoefficientEvaluation_append (B : RepSpace k Q V) {s t : Q}
    (a : s ⟶ t) (C : ∀ i, ArrowCoefficients Q (Z →ₗ[k] V i)) :
    vertexCoefficientEvaluation B t (fun i ↦ coefficientShift (k := k) ⟨s, t, a⟩ (C i)) =
      (B s t a).comp (vertexCoefficientEvaluation B s C) := by
  ext z
  simp [vertexCoefficientEvaluation, LinearMap.sum_apply,
    coefficientPathEvaluation_append hQ]

/-- Right composition by an actual source arrow commutes with the total extraction. -/
theorem vertexCoefficientEvaluation_comp {Z' : Type*} [AddCommGroup Z'] [Module k Z']
    (B : RepSpace k Q V) (t : Q) (C : ∀ i, ArrowCoefficients Q (Z →ₗ[k] V i))
    (f : Z' →ₗ[k] Z) :
    vertexCoefficientEvaluation B t (fun i n ↦ (C i n).comp f) =
      (vertexCoefficientEvaluation B t C).comp f := by
  ext z
  simp [vertexCoefficientEvaluation, LinearMap.sum_apply, coefficientPathEvaluation_comp]

include hQ in
open scoped Classical in
/-- The two occurrences of every arrow block cancel under actual path transport. -/
theorem vertexCoefficientEvaluation_relation (B : RepSpace k Q V) (t : Q)
    (a : ScalarArrow Q) (C : ArrowCoefficients Q (Z →ₗ[k] V a.1)) :
    vertexCoefficientEvaluation B t
      (Pi.single a.1 (coefficientShift (k := k) a C) -
        Pi.single a.2.1 (fun n ↦ (B a.1 a.2.1 a.2.2).comp (C n))) = 0 := by
  rw [map_sub, vertexCoefficientEvaluation_single, vertexCoefficientEvaluation_single,
    coefficientPathEvaluation_prepend hQ]
  exact sub_self _

include hQ in
omit [Fintype Q] in
open scoped Classical in
/-- Only the empty loop contributes to the constant block at the selected vertex. -/
theorem coefficientPathEvaluation_constant (B : RepSpace k Q V) (t : Q) (f : Z →ₗ[k] V t) :
    coefficientPathEvaluation B t t (fun n ↦ if n = 0 then f else 0) = f := by
  classical
  have hle {i j : Q} (p : Path i j) : height i ≤ height j := by
    induction p with
    | nil => exact le_rfl
    | cons p a ih => exact ih.trans (hQ _ _ a).le
  have hn (p : Path t t) : p = Path.nil := by
    cases p with
    | nil => rfl
    | cons p a => exact (not_lt_of_ge (hle p) (hQ _ _ a)).elim
  let : Unique (Path t t) := ⟨⟨Path.nil⟩, hn⟩
  simp [coefficientPathEvaluation, hn, pathAction]

variable [∀ i j : Q, Fintype (i ⟶ j)]

open scoped Classical in
@[expose]
def ScalarCoefficientBoundary (A : RepSpace k Q U) (B : RepSpace k Q V)
    (ξ : ArrowMaps k Q U V)
    (S : ∀ i j, ArrowCoefficients Q (U i →ₗ[k] V j))
    (T : ∀ a b : ScalarArrow Q, ArrowCoefficients Q (U a.1 →ₗ[k] V b.1)) : Prop :=
  ∀ (s t : Q) (a : s ⟶ t),
    -(Pi.single t (fun n : ScalarArrow Q →₀ ℕ ↦ if n = 0 then ξ s t a else 0)) =
      (fun j ↦ coefficientShift (k := k) ⟨s, t, a⟩ (S s j) -
        fun n ↦ (S t j n).comp (A s t a)) +
      ∑ b : ScalarArrow Q,
        (Pi.single b.1 (coefficientShift (k := k) b (T ⟨s, t, a⟩ b)) -
          Pi.single b.2.1 (fun n ↦ (B b.1 b.2.1 b.2.2).comp (T ⟨s, t, a⟩ b n)))

include hQ in
omit [∀ i j : Q, Fintype (Path i j)] in
/-- A scalar coefficient boundary is an actual quiver coboundary, with explicit primitive `-h`.
No equivariance, projection of products, or exactness of fixed vectors enters this proof. -/
theorem scalarCoefficientBoundary_coboundary (A : RepSpace k Q U) (B : RepSpace k Q V)
    (ξ : ArrowMaps k Q U V)
    (S : ∀ i j, ArrowCoefficients Q (U i →ₗ[k] V j))
    (T : ∀ a b : ScalarArrow Q, ArrowCoefficients Q (U a.1 →ₗ[k] V b.1))
    (hboundary : ScalarCoefficientBoundary A B ξ S T) :
    ∃ h : VertexMaps k Q U V, homDifferential A B h = ξ := by
  classical
  let rank := fun i ↦ Finset.univ.sup height - height i
  have hd {i j : Q} (a : i ⟶ j) : rank j < rank i := by
    have hi := Finset.le_sup (f := height) (Finset.mem_univ i)
    have hj := Finset.le_sup (f := height) (Finset.mem_univ j)
    have hij := hQ i j a
    dsimp [rank]
    lia
  let : ∀ i j : Q, Finite (Path i j) := fun i j ↦
    Quiver.finite_path_of_rank_of_finite_stars rank hd i j
  let : ∀ i j : Q, Fintype (Path i j) := fun i j ↦ Fintype.ofFinite _
  let h : VertexMaps k Q U V := fun i ↦ vertexCoefficientEvaluation B i (S i)
  have he (s t : Q) (a : s ⟶ t) :
      -ξ s t a = (B s t a).comp (h s) - (h t).comp (A s t a) := by
    have hb := congrArg (vertexCoefficientEvaluation (Z := U s) B t) (hboundary s t a)
    rw [map_neg, vertexCoefficientEvaluation_single,
      coefficientPathEvaluation_constant hQ] at hb
    have hfirst : vertexCoefficientEvaluation B t
        (fun j ↦ coefficientShift (k := k) ⟨s, t, a⟩ (S s j) -
          fun n ↦ (S t j n).comp (A s t a)) =
        (B s t a).comp (h s) - (h t).comp (A s t a) := by
      change vertexCoefficientEvaluation B t
        ((fun j ↦ coefficientShift (k := k) ⟨s, t, a⟩ (S s j)) -
          (fun j n ↦ (S t j n).comp (A s t a))) = _
      rw [map_sub, vertexCoefficientEvaluation_append hQ, vertexCoefficientEvaluation_comp]
    rw [map_add, hfirst, map_sum] at hb
    simpa only [vertexCoefficientEvaluation_relation hQ, Finset.sum_const_zero, add_zero]
      using hb
  refine ⟨-h, ?_⟩
  funext s t a
  change (B s t a).comp (-(h s)) - (-(h t)).comp (A s t a) = ξ s t a
  rw [LinearMap.comp_neg, LinearMap.neg_comp, ← neg_neg (ξ s t a), he s t a]
  abel

end Quiver.RepSpace.Spanning
