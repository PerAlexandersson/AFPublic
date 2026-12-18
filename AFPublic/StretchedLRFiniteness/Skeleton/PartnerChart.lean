/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.PartnerTangent
import all AFPublic.StretchedLRFiniteness.Skeleton.GeometricPartners
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.Tactic

/-! # The rational parameters of the marked solution over the diagonal field -/

public section

namespace StretchedLRFiniteness.Skeleton

open Quiver.RepSpace IntermediateField

variable {Q : FiniteAcyclicQuiver} {s t : Q.Vertex → ℕ}
variable {N : Type} [Field N] [Algebra (AmbientField s t) N]

local notation "L" => SolutionField s t
local notation "F₀" => AmbientField s t

/-- After adjoining the diagonal entries, the remaining chart coordinates
are independent and generate the marked solution over the relative constants. -/
theorem partner_chart [FiniteDimensional F₀ N] (x : L →ₐ[F₀] N) :
    ∃ (J : Type) (_ : Finite J) (z : J → N),
      AlgebraicIndependent (partnerGround x) z ∧ Set.range z ⊆ Set.range x ∧
      Set.range x ⊆ (adjoin (partnerGround x) (Set.range z) : Set N) ∧
      FiniteDimensional (adjoin (partnerGround x) (Set.range z)) N := by
  classical
  let _ : Algebra ℂ N := (x.toRingHom.comp (algebraMap ℂ L)).toAlgebra
  let xC : L →ₐ[ℂ] N := ⟨x.toRingHom, fun _ ↦ rfl⟩
  let f := solutionPoint s t
  let u := Set.range (fun j : RepVar s ⊕ RepVar t ↦
    (Sum.inr (diagonalEntry j) : ChartVar s t))
  let v := xC ∘ f
  let z := fun i : ↥(uᶜ : Set (ChartVar s t)) ↦ v i.val
  let E := adjoin ℂ (v '' u)
  have he : (diagonalGround s t).map x.toRingHom = E.toSubfield := by
    change ((adjoin ℂ (Set.range (fun j : RepVar s ⊕ RepVar t ↦
      f (Sum.inr (diagonalEntry j))))).map xC).toSubfield = _
    rw [adjoin_map]
    simp only [E, v, u, ← Set.range_comp, Function.comp_def]
  obtain ⟨hgen, hall⟩ := solutionPoint_generates (s := s) (t := t)
  have hv : AlgebraicIndependent ℂ v := hgen.map' xC.injective
  have hz : AlgebraicIndependent E z :=
    algebraicIndependent_adjoin_iff.mpr (hv.adjoin_of_disjoint disjoint_compl_right)
  have hind : AlgebraicIndependent (partnerGround x) z := by
    unfold partnerGround
    rw [he]
    exact hz.algebraicClosure
  let B := partnerGround x
  let A := adjoin B (Set.range z)
  have hbase (a : N) (ha : a ∈ E) : a ∈ A := by
    have hm : a ∈ (diagonalGround s t).map x.toRingHom := he.symm ▸ ha
    exact A.algebraMap_mem ⟨a, B.algebraMap_mem ⟨a, hm⟩⟩
  have hc : Set.range x ⊆ (A : Set N) := by
    rintro _ ⟨a, rfl⟩
    have ha : a ∈ adjoin ℂ (Set.range f) := hall.symm ▸ IntermediateField.mem_top
    refine adjoin_induction ℂ (motive := fun b _ ↦ x b ∈ A) ?_ ?_ ?_ ?_ ?_ ha
    · rintro _ ⟨i, rfl⟩
      by_cases hi : i ∈ u
      · exact hbase _ (subset_adjoin ℂ _ ⟨i, hi, rfl⟩)
      · exact subset_adjoin B _ ⟨⟨i, hi⟩, rfl⟩
    · exact fun b ↦ hbase _ (E.algebraMap_mem b)
    · intro a b _ _ ha hb
      rw [map_add]
      exact A.add_mem ha hb
    · intro a _ ha
      rw [map_inv₀]
      exact A.inv_mem ha
    · intro a b _ _ ha hb
      rw [map_mul]
      exact A.mul_mem ha hb
  have hm (a : F₀) : algebraMap F₀ N a ∈ A := hc ⟨a.val, x.commutes a⟩
  let _ : Algebra F₀ A := ((algebraMap F₀ N).codRestrict A.toSubring hm).toAlgebra
  let _ : IsScalarTower F₀ A N := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hfin : FiniteDimensional A N := Module.Finite.of_restrictScalars_finite F₀ A N
  refine ⟨_, inferInstance, z, hind, ?_, hc, hfin⟩
  rintro _ ⟨j, rfl⟩
  exact ⟨f j.val, rfl⟩

end StretchedLRFiniteness.Skeleton
