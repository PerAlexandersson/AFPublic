/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.CrossRank
public import AFPublic.StretchedLRFiniteness.Skeleton.OrderedCount
public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.OrderedPermutation
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.OrderedField
import AFPublic.Shared.FieldTheory.OneRelation
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.OrderedFixed
import Mathlib.Tactic

/-!
# Generic ordered pairs in the residual cover

For `residual-the-two-grassmannians` we retain the two flag charts in
the parameters of an actual pair of distinct generic solutions.
-/

public section

namespace StretchedLRFiniteness.Skeleton

open Quiver.RepSpace

variable {Q : FiniteAcyclicQuiver} {a b c : Q.Vertex → ℕ} {N : Type} [Field N]

/-- Every parameter of the ordered chart is independent once the first
framed solution is generic and the two Euler pairings vanish. -/
theorem ordered_independent [Algebra ℂ N]
    (hp : IsPositivePair (a + b) (b + c)) (hr : IsPositivePair a c)
    (p : OrderedPt a b c N) (hx : AlgebraicIndependent ℂ (framedCoords p.firstMark)) :
    AlgebraicIndependent ℂ (orderedPtEquiv.symm p) := by
  classical
  have he := card_orderedVar (a := a) (b := b) (c := c)
  rw [hp.1, hr.1] at he
  by_contra hn
  have h := IntermediateField.independent_complement_of_adjoin
    (orderedPtEquiv.symm p) _ hx (fun i ↦ p.firstMark_mem_adjoin i) (by lia) hn
  have := h.1
  lia

local notation "S₀" => (a + b)
local notation "T₀" => (b + c)
local notation "L" => SolutionField (a + b) (b + c)
local notation "F" => AmbientField (a + b) (b + c)

private theorem fixed_permute (x : ChartVar S₀ T₀ → N) (g : N →+* N)
    (hx : ∀ i, g (x i) = x i) (π : ∀ i, Equiv.Perm (Fin (S₀ i)))
    (ρ : ∀ i, Equiv.Perm (Fin (T₀ i))) :
    let u := (chartPtEquiv x).permute π ρ
    ∀ i, g (chartPtEquiv.symm u i) = chartPtEquiv.symm u i := by
  intro u i
  rcases i with ⟨i, r, l⟩ | i
  · exact hx (.inl ⟨i, ρ i r, π i l⟩)
  · change g (framedCoords ((chartPtEquiv x).permute π ρ) i) = _
    rw [ChartPt.framedCoords_permute]
    change g (framedCoords (chartPtEquiv x) (ChartPt.framedVarPerm π ρ i)) =
      framedCoords ((chartPtEquiv x).permute π ρ) i
    rw [ChartPt.framedCoords_permute]
    simp only [framedCoords, Equiv.symm_apply_apply, Function.comp_apply]
    exact hx _

/-- After changing the vertex bases by permutations, both framed solutions
are recovered by one generic point of the ordered chart. -/
theorem exists_ordered_fixed [Algebra F N] [FiniteDimensional F N] [IsGalois F N]
    (hp : Pair.IsReduced ⟨Q, S₀, T₀⟩) (hr : InteriorRank ⟨Q, S₀, T₀⟩ a b c)
    (x y : L →ₐ[F] N) (hne : y ≠ x) :
    let _ : Algebra ℂ N := (x.toRingHom.comp (algebraMap ℂ L)).toAlgebra
    let u := chartPtEquiv (x ∘ solutionPoint S₀ T₀)
    let v := chartPtEquiv (y ∘ solutionPoint S₀ T₀)
    ∃ (π : ∀ i, Equiv.Perm (Fin (S₀ i))) (ρ : ∀ i, Equiv.Perm (Fin (T₀ i)))
      (p : OrderedPt a b c N), AlgebraicIndependent ℂ (orderedPtEquiv.symm p) ∧
        framedCoords p.firstMark = framedCoords (u.permute π ρ) ∧
        framedCoords p.secondMark = framedCoords (v.permute π ρ) ∧
        (∀ i, (p.M i).det ≠ 0) ∧
        ∀ g : N →+* N, (∀ a, g (x a) = x a) → (∀ a, g (y a) = y a) →
          (∀ i, g (chartPtEquiv.symm p.src i) = chartPtEquiv.symm p.src i) ∧
          (∀ i, g (chartPtEquiv.symm p.tgt i) = chartPtEquiv.symm p.tgt i) := by
  intro _ u v
  obtain ⟨π, ρ, S, T, M, hM, hD⟩ :=
    exists_permute_ordered_factorization u v (graph_difference_rank hp hr x y hne)
  have he : chartMap (chartPtEquiv.symm u) = chartMap (chartPtEquiv.symm v) := by
    simpa only [u, v, Equiv.symm_apply_apply] using (embedding_graphs x y hne).1
  let p := OrderedPt.recover (u.permute π ρ) (v.permute π ρ) S T M
  obtain ⟨hf, hg⟩ := OrderedPt.recover_framed _ _ S T M hM hD
    (ChartPt.chartMap_permute_eq π ρ he)
  refine ⟨π, ρ, p, ordered_independent hp.1.1 hr.residual p ?_, hf, hg, hM,
    fun g hx hy ↦ recover_fixed _ _ S T M hM hD g
      (fixed_permute _ g (fun i ↦ hx _) π ρ) (fixed_permute _ g (fun i ↦ hy _) π ρ)⟩
  rw [show framedCoords p.firstMark = _ from hf, ChartPt.framedCoords_permute]
  let xC : L →ₐ[ℂ] N := ⟨x.toRingHom, fun _ ↦ rfl⟩
  have hi : AlgebraicIndependent ℂ (xC ∘ solutionPoint S₀ T₀) :=
    (solutionPoint_generates (s := S₀) (t := T₀)).1.map' xC.injective
  apply AlgebraicIndependent.comp _ _ (ChartPt.framedVarPerm π ρ).injective
  simp only [u, framedCoords, Equiv.symm_apply_apply]
  exact hi.comp Sum.inr Sum.inr_injective

/-- After changing the vertex bases by permutations, both framed solutions
are recovered by one generic point of the ordered chart. -/
theorem exists_ordered_generic [Algebra F N] [FiniteDimensional F N] [IsGalois F N]
    (hp : Pair.IsReduced ⟨Q, S₀, T₀⟩) (hr : InteriorRank ⟨Q, S₀, T₀⟩ a b c)
    (x y : L →ₐ[F] N) (hne : y ≠ x) :
    let _ : Algebra ℂ N := (x.toRingHom.comp (algebraMap ℂ L)).toAlgebra
    let u := chartPtEquiv (x ∘ solutionPoint S₀ T₀)
    let v := chartPtEquiv (y ∘ solutionPoint S₀ T₀)
    ∃ (π : ∀ i, Equiv.Perm (Fin (S₀ i))) (ρ : ∀ i, Equiv.Perm (Fin (T₀ i)))
      (p : OrderedPt a b c N), AlgebraicIndependent ℂ (orderedPtEquiv.symm p) ∧
        framedCoords p.firstMark = framedCoords (u.permute π ρ) ∧
        framedCoords p.secondMark = framedCoords (v.permute π ρ) ∧
        ∀ i, (p.M i).det ≠ 0 := by
  intro _ u v
  obtain ⟨π, ρ, p, hi, hf, hg, hm, _⟩ := exists_ordered_fixed hp hr x y hne
  exact ⟨π, ρ, p, hi, hf, hg, hm⟩

end StretchedLRFiniteness.Skeleton
