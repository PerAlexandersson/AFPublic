/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.PartnerTangent
import AFPublic.Shared.FieldTheory.EmbeddingPerm
import Mathlib.FieldTheory.Galois.Basic

/-! # The fixed field of the geometric partner permutations -/

public section

namespace StretchedLRFiniteness.Skeleton

open IntermediateField

private theorem normalClosure_eq_top_in_normalClosure
    {F L E : Type} [Field F] [Field L] [Field E] [Algebra F L] [Algebra F E] :
    normalClosure F L (normalClosure F L E) = ⊤ := by
  let N := normalClosure F L E
  let S := normalClosure F L N
  have hN : N ≤ S.map N.val := by
    apply normalClosure_le_iff.mpr
    intro f
    let y : L →ₐ[F] N :=
      f.codRestrict N.toSubalgebra fun a ↦ f.fieldRange_le_normalClosure ⟨a, rfl⟩
    have hy : N.val.comp y = f := by
      ext a
      rfl
    rw [← hy, ← AlgHom.map_fieldRange]
    exact IntermediateField.map_mono N.val y.fieldRange_le_normalClosure
  apply top_unique
  intro z _
  have hmap : (z : E) ∈ S.map N.val := hN z.property
  rw [IntermediateField.mem_map] at hmap
  obtain ⟨y, hy, he⟩ := hmap
  exact (N.val.injective (show N.val y = N.val z from he)) ▸ hy

private theorem normalClosure_algEquiv_ext
    {F L E : Type} [Field F] [Field L] [Field E] [Algebra F L] [Algebra F E]
    (g h : Gal(normalClosure F L E/F))
    (he : ∀ i : L →ₐ[F] normalClosure F L E, g.toAlgHom.comp i = h.toAlgHom.comp i) :
    g = h := by
  let N := normalClosure F L E
  let S : IntermediateField F N :=
    { toSubalgebra := AlgHom.equalizer g.toAlgHom h.toAlgHom
      inv_mem' := by
        intro z hz
        change g z = h z at hz
        change g z⁻¹ = h z⁻¹
        rw [map_inv₀, map_inv₀, hz] }
  have hS : normalClosure F L N ≤ S := by
    apply normalClosure_le_iff.mpr
    rintro i _ ⟨a, rfl⟩
    exact DFunLike.congr_fun (he i) a
  apply AlgEquiv.ext
  intro z
  change z ∈ S
  apply hS
  rw [normalClosure_eq_top_in_normalClosure]
  trivial

private theorem mem_range_of_fixed_embedding
    {F L N : Type} [Field F] [Field L] [Field N] [Algebra F L] [Algebra F N]
    [FiniteDimensional F N] [IsGalois F N] (x : L →ₐ[F] N) (z : N)
    (hz : ∀ g : Gal(N/F), g.toAlgHom.comp x = x → g z = z) : z ∈ Set.range x := by
  change z ∈ x.fieldRange
  rw [← IsGalois.fixedField_fixingSubgroup x.fieldRange, IntermediateField.mem_fixedField_iff]
  intro g hg
  apply hz g
  apply AlgHom.ext
  intro a
  exact (IntermediateField.mem_fixingSubgroup_iff x.fieldRange g).mp hg _ ⟨a, rfl⟩

set_option synthInstance.maxHeartbeats 80000 in
-- The ambient algebra instance on the concrete normal closure requires extra search.
set_option maxHeartbeats 800000 in
-- Inferring the algebra structures unfolds the intermediate-field definitions.
/-- An element fixed by every geometric automorphism that fixes the marked
solution belongs to the image of the marked solution field. -/
theorem mem_range_of_partner_fixed (p : Pair) (hp : p.IsReduced)
    (hLR : HasLRSubpairRealizations p) (x : SolutionLabels p) (z : SolutionNormalClosure p)
    (h : ∀ g : SolutionNormalClosure p ≃ₐ[partnerGround x] SolutionNormalClosure p,
      (∀ a, g (x a) = x a) → g z = z) : z ∈ Set.range x := by
  let F := AmbientField p.source p.target
  let L := SolutionField p.source p.target
  let N := SolutionNormalClosure p
  let _ : Algebra F N := inferInstanceAs (Algebra F (normalClosure F L (AlgebraicClosure F)))
  let _ : FiniteDimensional F L := (solutionField_degree hp.1.1).1
  let _ : CharZero F := charZero_of_injective_algebraMap (algebraMap ℂ F).injective
  let _ : FiniteDimensional F N :=
    inferInstanceAs (FiniteDimensional F (normalClosure F L (AlgebraicClosure F)))
  let _ : IsGalois F N :=
    inferInstanceAs (IsGalois F (normalClosure F L (AlgebraicClosure F)))
  apply mem_range_of_fixed_embedding (F := F) (L := L) (N := N) x z
  intro g hx
  let τ := IsGalois.embeddingPerm F L N g
  have hτ : τ x = x := hx
  let σ : Equiv.Perm (Partner p x) := τ.subtypePerm fun y ↦
    ⟨fun h hy ↦ h (by rw [hy, hτ]), fun h he ↦ h (τ.injective (he.trans hτ.symm))⟩
  obtain ⟨g', hc, hx', hy'⟩ := geometric_partner_permutations hp hLR x σ
  have he : g' = g := by
    apply normalClosure_algEquiv_ext (F := F) (L := L) (E := AlgebraicClosure F)
    intro i
    by_cases hi : i = x
    · subst i
      exact hx'.trans hx.symm
    · exact hy' ⟨i, hi⟩
  let g'' : N ≃ₐ[partnerGround x] N :=
    { g'.toRingEquiv with
      commutes' := fun a ↦ hc a (mem_algebraicClosure_iff.mp a.property) }
  have hh := h g'' (fun a ↦ DFunLike.congr_fun hx' a)
  change g' z = z at hh
  exact he ▸ hh

end StretchedLRFiniteness.Skeleton
