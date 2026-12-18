/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.FintypeOpposite
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.EulerProfileCovers
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.OppositeStability
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.Reciprocity
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.RepeatedFactor
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableNegativeOpposite
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.Ideal.Maps

/-!
# Euler profile covers under arrow reversal

For the projection steps of `models-proposition-1`, transposition gives an isomorphism of
polynomial rings and identifies all complete semi-invariant spaces of the respective weights.
-/

public section

namespace Quiver.RepSpace.Reduction

variable {k Q : Type} [Field k] [Infinite k] [Fintype Q] [Quiver.{0} Q]
  [∀ i j : Q, Fintype (i ⟶ j)]

private theorem profileCover_opposite {P : (ℕ → ℕ) → Prop} {m : ℕ} {b : Q → ℕ}
    {θ : Q → ℤ} (h : ProfileCover k P m b θ) :
    ProfileCover k P m (fun i : Qᵒᵖ ↦ b i.unop) (fun i ↦ -θ i.unop) := by
  let e := MvPolynomial.renameEquiv k (oppositeRepVarEquiv b)
  have hw (n : ℕ) : n • (fun i : Qᵒᵖ ↦ -θ i.unop) = fun i ↦ -(n • θ) i.unop := by
    funext i
    simp only [Pi.smul_apply, smul_neg]
  intro F hF hd I hI n hn f hf hfn
  have hd' (j : ℕ) (hj : 0 < j) : Module.finrank k (semiInvariants k b (j • θ)) = F j := by
    rw [(semiInvariantsOppositeEquiv (k := k) b (j • θ)).finrank_eq, ← hw j]
    exact hd j hj
  rw [hw n] at hf
  have hf' : e.symm f ∈ semiInvariants k b (n • θ) :=
    rename_symm_mem_semiInvariants_opposite hf
  have hfn' : e.symm f ∉ I.comap e.toRingHom := by
    change e (e.symm f) ∉ I
    rwa [e.apply_symm_apply]
  obtain ⟨g, hg, hgn⟩ :=
    h F hF hd' (I.comap e.toRingHom) (Ideal.IsPrime.comap _) n hn _ hf' hfn'
  refine ⟨e g, ?_, hgn⟩
  rw [hw m]
  exact rename_mem_semiInvariants_opposite hg

/-- Arrow reversal preserves every covering level and exchanges the two Euler orientations. -/
theorem EulerProfileCovers.opposite {P : (ℕ → ℕ) → Prop} {m : ℕ}
    (h : EulerProfileCovers k Q P m) : EulerProfileCovers k Qᵒᵖ P m := by
  intro A B hAB
  let a : Q → ℕ := fun i ↦ B (Opposite.op i)
  let b : Q → ℕ := fun i ↦ A (Opposite.op i)
  have hab := (eulerForm_opposite_nat a b).symm.trans hAB
  obtain ⟨ha, hb⟩ := h a b hab
  have hr : eulerWeightRight B = fun i : Qᵒᵖ ↦ -coordLeftEulerWeight a i.unop := by
    funext i
    exact eulerWeightRight_op a i.unop
  have hl : coordLeftEulerWeight A = fun i : Qᵒᵖ ↦ -eulerWeightRight b i.unop := by
    funext i
    exact coordLeftEulerWeight_op b i.unop
  rw [hr, hl]
  exact ⟨profileCover_opposite hb, profileCover_opposite ha⟩

end Quiver.RepSpace.Reduction
