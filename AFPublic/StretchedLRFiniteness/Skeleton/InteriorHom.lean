/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.GenericHomExt
public import AFPublic.StretchedLRFiniteness.Skeleton.Defs
import Mathlib.Analysis.Complex.Polynomial.Basic
import AFPublic.StretchedLRFiniteness.Skeleton.NumericalThree
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.Connectivity
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.ExceptionalSchurStability
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.GenericSplitGrowth
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.OppositeStability
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableDecomposition
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.Closed
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.GeneralSub

/-!
# Hom vanishing for the residual dimensions of a common image

The source is generically Schur and the kernel dimension occurs in a proper subrepresentation.
Duality gives the corresponding vanishing for maps from the residual target dimension.
-/

namespace StretchedLRFiniteness.Skeleton

open Quiver Quiver.RepSpace

private theorem exists_zero_hom_to_residual_source {p : Pair} (hp : p.IsReduced)
    {a b : p.quiver.Vertex → ℕ} (hs : p.source = a + b) (hb : b ≠ 0)
    (hab : genericExt a b ℂ = 0) :
    ∃ (A : CoordRep ℂ p.quiver.Vertex p.source) (B : CoordRep ℂ p.quiver.Vertex a),
      Module.finrank ℂ (homSpace A B) = 0 := by
  have ha : a ≠ p.source := by
    intro he
    apply hb
    funext i
    have hi := congrFun (he.trans hs) i
    change a i = a i + b i at hi
    change b i = 0
    lia
  have hsub : GeneralSub ℂ a p.source := (generalSub_cast rfl hs.symm).mp
    (generalSub_add_iff.mpr ((generalSubrep_iff_genericExt_eq_zero a b ℂ).mpr hab))
  obtain ⟨x, hx⟩ := hp.1.2.1.exists_point
  let A : CoordRep ℂ p.quiver.Vertex p.source := (arrowCoords p.source p.source ℂ).symm x
  have hnonzero : p.source ≠ 0 := hp.2.2.2.1.1
  have hEnd : Module.finrank ℂ (homSpace A A) = 1 :=
    Reduction.finrank_homSpace_stable_self
      (Reduction.isDimensionStable_of_subrep_inequalities _ _ hnonzero hx.1 hx.2)
  obtain ⟨K, hK⟩ := hsub.forall_hasSubrepOfDim A
  have hproper : (fun i => Module.finrank ℂ (K.carrier i)) ≠ p.source :=
    fun h => ha ((funext hK).symm.trans h)
  let : Subsingleton (homSpace A K.restrict) :=
    Reduction.hom_to_proper_subrep_subsingleton_of_schur A hnonzero hEnd K hproper
  let e (i : p.quiver.Vertex) : K.carrier i ≃ₗ[ℂ] (Fin (a i) → ℂ) :=
    LinearEquiv.ofFinrankEq _ _ (by
      simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using hK i)
  let B := transport e K.restrict
  let E := homSpaceTransport (fun i => LinearEquiv.refl ℂ (Fin (p.source i) → ℂ))
    e A K.restrict
  change homSpace A K.restrict ≃ₗ[ℂ] homSpace A B at E
  exact ⟨A, B, E.finrank_eq.symm.trans Module.finrank_zero_of_subsingleton⟩

/-- Removing the nonzero common image from the two dimensions leaves vanishing generic Hom
from the original source to its residual kernel dimension and from the residual cokernel
dimension to the original target. -/
public theorem interior_hom_vanishing {p : Pair} (hp : p.IsReduced)
    {a b c : p.quiver.Vertex → ℕ} (hs : p.source = a + b) (ht : p.target = b + c)
    (hb : b ≠ 0) (hab : genericExt a b ℂ = 0) (hbc : genericExt b c ℂ = 0) :
    genericHom p.source a ℂ = 0 ∧ genericHom c p.target ℂ = 0 := by
  constructor
  · obtain ⟨A, B, hAB⟩ := exists_zero_hom_to_residual_source hp hs hb hab
    exact Nat.eq_zero_of_le_zero ((genericHom_le A B).trans_eq hAB)
  · let op (d : p.quiver.Vertex → ℕ) := fun i : p.quiver.Vertexᵒᵖ => d i.unop
    have ht' : (reciprocalPair p).source = op c + op b :=
      (congrArg op ht).trans (add_comm (op b) (op c))
    have hb' : op b ≠ 0 := by
      intro h
      apply hb
      funext i
      exact congrFun h (Opposite.op i)
    obtain ⟨T', C', hTC⟩ := exists_zero_hom_to_residual_source (reciprocalPair_reduced p hp)
      ht' hb' (Reduction.genericExt_opposite_eq_zero hbc)
    change CoordRep ℂ p.quiver.Vertexᵒᵖ (op p.target) at T'
    change CoordRep ℂ p.quiver.Vertexᵒᵖ (op c) at C'
    let C : CoordRep ℂ p.quiver.Vertex c := Reduction.unopCoordRep C'
    let T : CoordRep ℂ p.quiver.Vertex p.target := Reduction.unopCoordRep T'
    have hT : Reduction.opCoordRep T = T' := Reduction.opCoordRep_unopCoordRep T'
    have hC : Reduction.opCoordRep C = C' := Reduction.opCoordRep_unopCoordRep C'
    have he := (Reduction.opHomEquiv C T).finrank_eq
    rw [hT, hC] at he
    exact Nat.eq_zero_of_le_zero ((genericHom_le C T).trans_eq (he.trans hTC))

end StretchedLRFiniteness.Skeleton
