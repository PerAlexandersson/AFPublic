/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.CorankLinear
public import AFPublic.Shared.RepresentationTheory.Quiver.StationaryCoordinates
public import AFPublic.Shared.RepresentationTheory.Quiver.ResidualEuler
import AFPublic.Shared.RepresentationTheory.Quiver.StationaryObstruction
import AFPublic.Shared.RepresentationTheory.Quiver.PinnedVertex
import AFPublic.Shared.RepresentationTheory.Quiver.VertexVelocity
import AFPublic.Shared.LinearAlgebra.Matrix.StationaryKernel
import AFPublic.Shared.RingTheory.Polynomial.FirstVariation
import Mathlib.Tactic

/-!
# Excluding singular Hom lines by stationary relations

A stationary morphism on a line is determined up to scale where one
cofactor stays nonzero. We fix its scale by one vertex coordinate.
Every tangent variation respecting the equations of the line then
preserves the vertex ranks to first order. This contradicts the
residual count in `local-lemma-4`.
-/

public section

namespace StretchedLRFiniteness.Skeleton

open MvPolynomial Quiver Quiver.RepSpace Module

variable {Q k : Type} [Quiver.{0} Q] [Field k] [CharZero k] {a b : Q → ℕ}
  {A : CoordRep k Q a} {B : CoordRep k Q b}

private theorem fst_pairFirst (A : CoordRep k Q a) (B : CoordRep k Q b)
    (Y : CoordRep k Q b) (q : MvPolynomial (RepVar a ⊕ RepVar b) ℚ) :
    (pairFirst A B (0, Y) q).fst = aeval (coords A B) q := by
  change (Polynomial.aeval (R := k) (TrivSqZeroExt.inr (1 : k) : TrivSqZeroExt k k)
    (pairLine A B (0, Y) q)).fst = _
  rw [Polynomial.aeval_inr_one_eq, TrivSqZeroExt.fst_mk,
    Polynomial.coeff_zero_eq_eval_zero, eval_pairLine]
  simp

variable [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] (τ : AIdx a b ≃ VIdx a b)

local notation "Vertices" => VertexMaps k Q (fun i ↦ Fin (a i) → k) (fun i ↦ Fin (b i) → k)

open Classical in
private theorem stationary_target_rank (f : homSpace A B)
    (p : markedPairs f.val) (Y : CoordRep k Q b)
    (hline : RingHom.ker (pairLine A B p.val).toRingHom ≤
      RingHom.ker (pairFirst A B (0, Y)).toRingHom)
    (i j : AIdx a b) (hd : ((diffMatrix A B).submatrix id τ).adjugate j i ≠ 0)
    (hj : vertexCoords a b k f.val (τ j) = 1)
    (x : Vertices) (hx : markedDifferential f.val (0, Y) + homDifferential A B x = 0) :
    vertexObstruction f.val x = 0 := by
  let c := vertexCoords a b k x (τ j)
  let g := x - c • f.val
  have hg : vertexCoords a b k g (τ j) = 0 := by
    simp [g, hj, c]
  have hfg : markedDifferential f.val (0, Y) + homDifferential A B g = 0 := by
    have hf : homDifferential A B f.val = 0 := f.property
    rw [show g = x - c • f.val from rfl, map_sub, map_smul, hf, smul_zero, sub_zero]
    exact hx
  let M := rationalDiffMatrix τ
  have hu : (pairFirst A B (0, Y) (M.adjugate j i)).fst ≠ 0 := by
    rw [fst_pairFirst]
    have he := (aeval (R := ℚ) (coords A B)).toRingHom.map_adjugate M
    have hm : (aeval (R := ℚ) (coords A B)).mapMatrix M =
        (diffMatrix A B).submatrix id τ := aeval_rationalDiffMatrix τ A B
    have he' := he.trans (congrArg Matrix.adjugate hm)
    exact fun h ↦ hd ((congrArg (fun N ↦ N j i) he').symm.trans h)
  obtain ⟨δ, hδ⟩ := Matrix.exists_derivation_of_stationary_kernel M i j _ _ hline hu
    (vertexCoords a b k f.val ∘ τ) (vertexCoords a b k g ∘ τ) hj hg
    (stationary_mulVec τ f p) (first_mulVec τ f (0, Y) g hfg)
  have hz : vertexObstruction f.val g = 0 := by
    apply vertexObstruction_eq_zero_of_coordinate_derivation δ
    intro r
    obtain ⟨s, rfl⟩ := τ.surjective r
    exact hδ s
  have hf := velocity_rank f.val (velocity_scaling (A := A) (B := B) f.val)
  simpa only [g, map_sub, map_smul, hf, smul_zero, sub_zero] using hz

open Classical in
/-- If all target tangents satisfy the equations of each stationary line
outside the pair velocities, a singular Hom line is impossible. -/
theorem not_hom_line_of_stationary_relations
    (ha : AlgebraicIndependent ℚ (arrowCoords a a k A))
    (hc : pairCodim A B ≤ 2) (h : SubquotientNonneg A B)
    (hl : ∀ Y, (targetDetLine τ A B Y).coeff 1 = 0)
    (hline : ∀ p : CoordRep k Q a × CoordRep k Q b, p ∉ pairVelocity A B →
      pairLine A B p (rationalDiffMatrix τ).det = 0 →
      ∀ Y, RingHom.ker (pairLine A B p).toRingHom ≤
        RingHom.ker (pairFirst A B (0, Y)).toRingHom) :
    finrank k (homSpace A B) ≠ 1 := by
  intro hd
  let : Infinite k := Infinite.of_injective _ (algebraMap ℚ k).injective
  obtain ⟨i, j, f, hu, hj⟩ := exists_pinned_hom (A := A) (B := B) τ hd
  have hf : f ≠ 0 := by
    intro he
    rw [he, Submodule.coe_zero, map_zero, Pi.zero_apply] at hj
    exact zero_ne_one hj
  have he : pairEuler k (fun i ↦ Fin (a i) → k) (fun i ↦ Fin (b i) → k) = 0 := by
    simp only [pairEuler, Module.finrank_fin_fun]
    rw [← card_VIdx_sub_card_AIdx, Fintype.card_congr τ]
    exact sub_self _
  have hz (Y : CoordRep k Q b) :
      markedDifferential f.val (0, Y) ∈ LinearMap.range (homDifferential A B) := by
    by_contra hn
    exact targetDetLine_linear_of_corank_one τ hd f Y hn (hl Y)
  obtain ⟨⟨p, hp⟩, Y, x, hx, hn⟩ := exists_obstructed_target_lift h he hc hd
    (source_exists_pairVelocity ha) f hf hz
  have hd0 : pairLine A B p.val (rationalDiffMatrix τ).det = 0 := by
    let ψ := (pairLine A B p.val).toRingHom
    change ψ _ = 0
    rw [RingHom.map_det]
    by_contra hne
    have hz' := Matrix.eq_zero_of_mulVec_eq_zero hne (stationary_mulVec τ f p)
    have hzero := congrFun hz' j
    change Polynomial.C (vertexCoords a b k f.val (τ j)) = 0 at hzero
    rw [hj, map_one] at hzero
    exact one_ne_zero hzero
  exact hn (stationary_target_rank τ f p Y (hline p.val hp hd0 Y) i j hu hj x hx)

end StretchedLRFiniteness.Skeleton
