/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.Defs
public import AFPublic.Shared.AlgebraicGeometry.AffineVariety.AffineZariski
public import AFPublic.Shared.RepresentationTheory.Quiver.FixedDivisor.Reduction
import AFPublic.Shared.AlgebraicGeometry.AffineVariety.Hypersurface
import AFPublic.Shared.RepresentationTheory.Quiver.FixedDivisor.ChartClosure
import AFPublic.Shared.RepresentationTheory.Quiver.LocalCount
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.ExtVanishing
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.HomCount
import Lean.Elab.Tactic.NormCast
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Positivity after removing the rank of a divisor

The residual pair inherits generic Ext vanishing by restriction to a general subdimension
and passage to a general quotient. The marked chart of a rank hypersurface bounds its Euler
pairing above by zero through the scaling line in the marked fibre.
-/

public section

namespace StretchedLRFiniteness.Skeleton

open AlgebraicGeometry MvPolynomial Quiver.RepSpace

/-- A nonzero rank whose locus closes to a hypersurface leaves a positive residual pair
when its source kernel and target image are general subdimensions. -/
theorem residual_positive_of_rank_closure {Q : FiniteAcyclicQuiver} {s t b : Q.Vertex → ℕ}
    (hp : IsPositivePair s t) (hs : b ≤ s) (ht : b ≤ t) (hb : b ≠ 0)
    (h₁ : genericExt (s - b) b ℂ = 0) (h₂ : genericExt b (t - b) ℂ = 0)
    {f : MvPolynomial (RepVar s ⊕ RepVar t) ℂ} (hf : Irreducible f)
    (hcl : @closure _ (affineZariskiTopology ℂ _) (rankLocus (k := ℂ) s t b) =
      {x | eval x f = 0}) : IsPositivePair (s - b) (t - b) := by
  let e := s - b
  let c := t - b
  have hsumS : e + b = s := funext fun i ↦ Nat.sub_add_cancel (hs i)
  have hsumT : b + c = t := add_sub_dim_eq ht
  have hsource : GeneralSub ℂ e s := (generalSub_cast rfl hsumS).mp
    (generalSub_add_iff.mpr ((generalSubrep_iff_genericExt_eq_zero e b ℂ).mpr h₁))
  have htarget : GeneralSub ℂ b t := (generalSub_iff_genericExt_eq_zero ht).mpr h₂
  have hExt : genericExt s t ℂ = 0 := by
    have he := genericHom_sub_genericExt s t ℂ
    rw [hp.2, hp.1] at he
    lia
  have hquot : genericExt s c ℂ = 0 :=
    Nat.eq_zero_of_le_zero ((genericExt_quotient_le_of_generalSub (α := s) htarget).trans_eq hExt)
  have he := (eulerForm_eq_genericHom_of_generalSub_of_genericExt_eq_zero hsource hquot).2
  -- The scaling line in the marked fibre uses up the codimension of the hypersurface.
  have hbound := ringKrullDim_quotient_image_markedMap_add_one_le
    (e := e) (c := c) (k := ℂ) hb
  have hI : vanishingIdeal ℂ
      (markedMap '' {x : MarkedVar e b c → ℂ | eval x (markedDet e b c ℂ) ≠ 0}) =
      vanishingIdeal ℂ (@closure _ (affineZariskiTopology ℂ _)
        (rankLocus (k := ℂ) (e + b) (b + c) b)) := by
    rw [rankChartClosure (k := ℂ) (Q := Q.Vertex) e b c,
      closure_affineZariski_eq_zariskiClosure, vanishingIdeal_zariskiClosure]
  rw [hI, hsumS, hsumT, hcl, vanishingIdeal_zeroLocus_span_singleton hf,
    ringKrullDim_quotient_span_singleton_add_one hf.ne_zero hf.not_isUnit,
    Nat.card_eq_fintype_card] at hbound
  have hnat : Fintype.card (RepVar s ⊕ RepVar t) ≤ Fintype.card (MarkedVar e b c) := by
    exact_mod_cast hbound
  have hint : (Fintype.card (RepVar s ⊕ RepVar t) : ℤ) ≤
      Fintype.card (MarkedVar e b c) := by exact_mod_cast hnat
  have hcard := card_markedVar (e := e) (γ := b) (c := c)
  rw [hsumS, hsumT, hp.1] at hcard
  rw [Fintype.card_sum, Nat.cast_add] at hint
  change IsPositivePair e c
  exact ⟨by lia, by lia⟩

end StretchedLRFiniteness.Skeleton
