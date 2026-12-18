/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.SymmetricMonodromy
import AFPublic.StretchedLRFiniteness.Skeleton.CrossSpecialization
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.ChartPartners
import Mathlib.Tactic

/-!
# Generic crossed pairs

In an ordered pair, take the source from the first graph and the
target from the second. Specializing the two graphs to the same
ramified graph shows that the determinant generates all relations.
-/

public section

namespace StretchedLRFiniteness.Skeleton

open MvPolynomial Quiver.RepSpace IntermediateField

variable {Q : FiniteAcyclicQuiver} {s t : Q.Vertex → ℕ}

local notation "R₀" => MvPolynomial (ChartVar s t) ℂ
local notation "R₁" => MvPolynomial (RepVar s ⊕ RepVar t) ℂ
local notation "L" => SolutionField s t
local notation "F" => AmbientField s t
local notation "η" => algebraMap R₀ L

/-- Pair the source of the first graph with the quotient of the second. -/
@[expose] noncomputable def crossEval {B : Type} [CommRing B] (p q : R₀ →+* B) :
    R₁ →+* B :=
  eval₂Hom (p.comp C)
    (Sum.elim (fun a ↦ p (X (.inr (.inl a)))) (fun b ↦ q (X (.inr (.inr (.inl b))))))

theorem crossEval_comp {B E : Type} [CommRing B] [CommRing E] (g : B →+* E)
    (p q : R₀ →+* B) : g.comp (crossEval p q) = crossEval (g.comp p) (g.comp q) := by
  apply ringHom_ext
  · intro a
    simp only [RingHom.comp_apply, crossEval, eval₂Hom_C]
  · intro j
    simp only [RingHom.comp_apply, crossEval, eval₂Hom_X']
    cases j <;> rfl

/-- Distinct solution embeddings give distinct graphs over the same ambient point. -/
theorem embedding_graphs {N : Type} [Field N] [Algebra F N]
    (x y : L →ₐ[F] N) (hne : y ≠ x) :
    chartMap (x ∘ solutionPoint s t) = chartMap (y ∘ solutionPoint s t) ∧
      x ∘ solutionPoint s t ≠ y ∘ solutionPoint s t := by
  let _ : Algebra ℂ N := (x.toRingHom.comp ((η).comp C)).toAlgebra
  let u := x ∘ solutionPoint s t
  let v := y ∘ solutionPoint s t
  have he : chartMap u = chartMap v := by
    funext j
    have hh (f : L →ₐ[F] N) : chartMap (f ∘ solutionPoint s t) j =
        f (chartMap (solutionPoint s t) j) := by
      rw [← aeval_chartPoly (k := F), ← aeval_chartPoly (k := F), comp_aeval_apply]
      rfl
    have hm : chartMap (solutionPoint s t) j ∈ F := subset_adjoin _ _ (Set.mem_range_self j)
    exact (hh x).trans (((x.commutes ⟨_, hm⟩).trans (y.commutes ⟨_, hm⟩).symm).trans (hh y).symm)
  have hn : u ≠ v := by
    intro huv
    apply hne
    have hp : y.toRingHom.comp η = x.toRingHom.comp η := by
      apply ringHom_ext
      · intro a
        change y (η (C a)) = x (η (C a))
        rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply ℂ R₀ L]
        let z : F := ⟨_, (AmbientField s t).algebraMap_mem a⟩
        exact (y.commutes z).trans (x.commutes z).symm
      · intro j
        exact congrFun huv.symm j
    apply AlgHom.ext
    intro z
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective R₀ z
    rw [map_div₀, map_div₀]
    exact congrArg₂ (· / ·) (RingHom.congr_fun hp a) (RingHom.congr_fun hp b)
  exact ⟨he, hn⟩

/-- The diagonal determinant vanishes after crossing distinct graphs. -/
theorem crossEval_det (ι : AIdx s t ≃ VIdx s t) {N : Type} [Field N] [Algebra F N]
    (x y : L →ₐ[F] N) (hne : y ≠ x) :
    crossEval (x.toRingHom.comp η) (y.toRingHom.comp η) (determinantPolynomial ι) = 0 := by
  let _ : Algebra ℂ N := (x.toRingHom.comp ((η).comp C)).toAlgebra
  let u := x ∘ solutionPoint s t
  let v := y ∘ solutionPoint s t
  obtain ⟨he, hn⟩ := embedding_graphs x y hne
  change aeval (Sum.elim (fun a ↦ u (.inr (.inl a))) (fun b ↦ v (.inr (.inr (.inl b)))))
    (determinantPolynomial ι) = 0
  rw [eval_det_coords]
  exact cross_schofieldDet_eq_zero ι u v he hn

/-- In the situation of `ordered-proposition-1`, every ordered pair of
distinct solutions maps to the generic point of the determinant divisor. -/
theorem generic_cross (hp : Pair.IsReduced ⟨Q, s, t⟩) (ι : AIdx s t ≃ VIdx s t)
    (hir : Irreducible (determinantPolynomial ι)) {N : Type} [Field N] [Algebra F N]
    [FiniteDimensional F N] [IsGalois F N] (x y : L →ₐ[F] N) (hne : y ≠ x) (f : R₁) :
    crossEval (x.toRingHom.comp η) (y.toRingHom.comp η) f = 0 ↔
      determinantPolynomial ι ∣ f := by
  classical
  let _ : DecidableEq (L →ₐ[F] N) := Classical.typeDecidableEq _
  refine ⟨?_, fun hd ↦ ?_⟩
  · intro hf
    obtain ⟨⟨z, A, K, hK, r, p, q, hz, hx, hq, hr, hd⟩, hs⟩ :=
      exists_colliding_solution hp ι hir x
    obtain ⟨g, hg⟩ := hs (Equiv.swap y z)
    have h₁ : g.toAlgHom.comp x = x :=
      (DFunLike.congr_fun hg x).trans (Equiv.swap_apply_of_ne_of_ne hne.symm hz.symm)
    have h₂ : g.toAlgHom.comp y = z :=
      (DFunLike.congr_fun hg y).trans (Equiv.swap_apply_left y z)
    let σ := g.toAlgHom.toRingHom
    have hp' : σ.comp (x.toRingHom.comp η) = A.subtype.comp p :=
      RingHom.ext fun u ↦ (DFunLike.congr_fun h₁ (η u)).trans (hx u).symm
    have hq' : σ.comp (y.toRingHom.comp η) = A.subtype.comp q :=
      RingHom.ext fun u ↦ (DFunLike.congr_fun h₂ (η u)).trans (hq u).symm
    apply cross_specialization ι A r p q hr hd f
    apply A.subtype_injective
    change A.subtype.comp (crossEval p q) f = A.subtype 0
    rw [crossEval_comp, ← hp', ← hq', ← crossEval_comp, RingHom.comp_apply, hf, map_zero,
      map_zero]
  · have hh := map_dvd (crossEval (x.toRingHom.comp η) (y.toRingHom.comp η)) hd
    rwa [crossEval_det ι x y hne, zero_dvd_iff] at hh

end StretchedLRFiniteness.Skeleton
