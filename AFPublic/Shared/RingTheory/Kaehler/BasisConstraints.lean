/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.Kaehler.PointConstraints
public import AFPublic.Shared.RingTheory.Kaehler.RegularClosed
public import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.Choose

/-! # The common constraints from a basis of regular closed forms -/

public section

namespace KaehlerDifferential

private theorem split_image {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (f : V →ₗ[K] W) :
    ∃ g : W →ₗ[K] V, ∀ v, f (g (f v)) = f v := by
  obtain ⟨r, hr⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨g, hg⟩ := r.exists_extend
  refine ⟨g, fun v ↦ ?_⟩
  have he : g (f v) = r (f.rangeRestrict v) := LinearMap.congr_fun hg (f.rangeRestrict v)
  rw [he]
  exact congrArg Subtype.val (LinearMap.congr_fun hr (f.rangeRestrict v))

private theorem common_coordinates {K W I J : Type} [Field K]
    [AddCommGroup W] [Module K W] {d : ℕ} (V : I → Type)
    [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
    (f : ∀ i, V i →ₗ[K] W) (S : Submodule K W) (B : Module.Basis (Fin d) K S)
    (ω : ∀ i, J → V i) (θ : J → S) (h : ∀ i j, f i (ω i j) = (θ j).val) :
    ∃ (η : ∀ i, Fin d → V i) (c : J → Fin d → K),
      ∀ i j, f i (ω i j) = ∑ l, c j l • f i (η i l) := by
  choose g hg using fun i ↦ split_image (f i)
  refine ⟨fun i l ↦ g i (B l).val, fun j l ↦ B.repr (θ j) l, fun i j ↦ ?_⟩
  have hc : (θ j).val = ∑ l, B.repr (θ j) l • (B l).val := by
    simpa only [map_sum, map_smul, Submodule.subtype_apply] using
      congrArg S.subtype (B.sum_repr (θ j)).symm
  calc
    _ = f i (g i (f i (ω i j))) := (hg i _).symm
    _ = _ := by rw [h, hc, map_sum, map_sum]; simp only [map_smul]

/-- The basis itself need not have chosen lifts to the charts. Splitting the
generic image on each chart gives the same coefficients for the tested forms. -/
theorem basis_constraints {K F I J : Type} [Field K]
    [Field F] [Algebra K F] [Finite I] [Finite J] {d : ℕ} (A : I → Type)
    [∀ i, CommRing (A i)] [∀ i, IsDomain (A i)] [∀ i, Algebra K (A i)]
    [∀ i, Algebra (A i) F] [∀ i, IsScalarTower K (A i) F] [∀ i, IsFractionRing (A i) F]
    [∀ i, Algebra.FormallySmooth K (A i)]
    (B : Module.Basis (Fin d) K (regularClosed K F))
    (ω : ∀ i, J → KaehlerDifferential ℤ (A i)) (θ : J → regularClosed K F)
    (h : ∀ i j, map K K (A i) F (map ℤ K (A i) (A i) (ω i j)) = (θ j).val) :
    ∃ s : Set K, s.Finite ∧ ∀ (k : Type) [Field k] [Algebra k K],
      s ⊆ Set.range (algebraMap k K) →
      ∀ (n : ℕ) (u : Fin n → I) (y : ∀ r, A (u r) →ₐ[K] K),
        ∃ β : Derivation k K K →ₗ[K] (Fin d → K),
          ∀ X : Derivation k K K, β X = 0 →
            ∀ j, (∑ r, pointEvaluation k (y r) (ω (u r) j) X) = 0 := by
  let f (i : I) : KaehlerDifferential ℤ (A i) →ₗ[K] KaehlerDifferential K F :=
    ((map K K (A i) F).comp (map ℤ K (A i) (A i))).restrictScalars K
  obtain ⟨η, c, ht⟩ := common_coordinates (fun i ↦ KaehlerDifferential ℤ (A i))
    f (regularClosed K F) B ω θ h
  exact point_constraints (F := F) A ω η c ht

end KaehlerDifferential
