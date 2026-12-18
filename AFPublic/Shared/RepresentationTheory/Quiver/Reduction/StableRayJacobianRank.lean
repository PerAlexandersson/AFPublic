/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic
import AFPublic.Shared.RingTheory.MvPolynomial.JacobianAlgebraicIndependent
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableRayJets
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import TauCeti.RingTheory.MvPolynomial.Jacobian.Basic
import Mathlib.Algebra.CharZero.Infinite

/-! # Selecting independent polynomial coordinates from a Jacobian rank bound -/

public section

noncomputable section

open Module

namespace Matrix

variable {k I σ : Type*} [Field k] [Finite I] [Fintype σ]

/-- A rank bound permits selection of that many independent rows. -/
theorem exists_subfamily_mulVec_surjective_of_le_rank (A : Matrix I σ k)
    (r : ℕ) (hr : r ≤ A.rank) :
    ∃ j : Fin r → I, Function.Injective j ∧ (A.submatrix j id).mulVec.Surjective := by
  classical
  let : Fintype I := Fintype.ofFinite I
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' k A.row
  have : Finite κ := Finite.of_injective a ha
  let : Fintype κ := Fintype.ofFinite κ
  have hcard := linearIndependent_iff_card_eq_finrank_span.mp hli
  change Fintype.card κ = finrank k (Submodule.span k (Set.range (A.row ∘ a))) at hcard
  rw [hspan, ← rank_eq_finrank_span_row] at hcard
  obtain ⟨e⟩ : Nonempty (Fin r ↪ κ) :=
    Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_fin, hcard] using hr)
  refine ⟨a ∘ e, ha.comp e.injective, ?_⟩
  exact (hli.comp e e.injective).mulVec_surjective

end Matrix

namespace MvPolynomial

variable {k I σ : Type*} [Field k] [CharZero k] [Finite I] [Fintype σ]

/-- Any lower Jacobian rank bound gives an independent subfamily of coordinates. -/
theorem exists_algebraicIndependent_subfamily_of_le_jacobian_rank
    (p : I → MvPolynomial σ k) (x : σ → k) (r : ℕ)
    (hr : r ≤ (TauCeti.jacobiMatrixAt p x).rank) :
    ∃ j : Fin r → I, Function.Injective j ∧ AlgebraicIndependent k (p ∘ j) := by
  obtain ⟨j, hj, hJ⟩ := Matrix.exists_subfamily_mulVec_surjective_of_le_rank
    (TauCeti.jacobiMatrixAt p x) r hr
  have hmatrix : TauCeti.jacobiMatrixAt (p ∘ j) x =
      (TauCeti.jacobiMatrixAt p x).submatrix j id := by
    ext i s
    simp only [TauCeti.jacobiMatrixAt_apply, Matrix.submatrix_apply, Function.comp_apply, id_eq]
  rw [← hmatrix] at hJ
  exact ⟨j, hj, algebraicIndependent_of_mulVec_surjective_jacobiMatrixAt_of_charZero hJ⟩

end MvPolynomial

namespace LinearMap

variable {k σ W : Type*} [Field k] [Finite σ]
variable [AddCommGroup W] [Module k W]

/-- If the kernel of an auxiliary-coordinate map projects injectively into the
gauge tangent, rank-nullity gives at least the cokernel dimension plus one. -/
theorem finrank_range_ge_of_kernel_projection
    (F : (Option σ → k) →ₗ[k] W) (T : Submodule k (σ → k))
    (hT : ∀ v ∈ F.ker, (fun i ↦ v (some i)) ∈ T)
    (hI : Function.Injective (fun v : F.ker ↦ fun i ↦ v.val (some i))) :
    finrank k ((σ → k) ⧸ T) + 1 ≤ finrank k F.range := by
  let : Fintype σ := Fintype.ofFinite σ
  let P : F.ker →ₗ[k] T := {
    toFun v := ⟨fun i ↦ v.val (some i), hT v.val v.property⟩
    map_add' v w := rfl
    map_smul' c v := rfl }
  have hP : Function.Injective P := fun v w h ↦ hI (congrArg Subtype.val h)
  have hker := LinearMap.finrank_le_finrank_of_injective hP
  have hF := F.finrank_range_add_finrank_ker
  have hq := T.finrank_quotient_add_finrank
  simp only [finrank_fintype_fun_eq_card, Fintype.card_option] at hF hq
  lia

end LinearMap
