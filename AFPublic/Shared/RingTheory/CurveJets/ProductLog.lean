/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.CurveJets.ClearedSection
public import AFPublic.Shared.RingTheory.CurveJets.MapLog
import AFPublic.Shared.RingTheory.CurveJets.ChangeOfScale
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

/-! # One correction over the product field for all choices of generator -/

public section

namespace ParameterCurve.MarkedFrames

open Derivation.LineFrame

variable {K F E R D I : Type} [Field K] [Field F] [Field E] [Field R] [Field D]
  [Algebra K F] [Algebra K E] [Algebra F E] [IsScalarTower K F E]
  [Algebra K R] [Algebra K D] [Algebra R D] {n : ℕ}
  {w : I → F} {Z : Derivation ℤ F F} (M : MarkedFrames K w Z E)
  {p : M.U →ₐ[K] DualNumber K} {j : BaseJet F p}
  {V : Subalgebra K D} {q : V →ₐ[K] DualNumber K}

/-- Multiplying the ratios in all the factors makes their logarithmic
derivatives add. We use negative velocities as local representatives. -/
theorem product_log
    (hj : ∀ (z : chart (⊤ : Subalgebra K F) M.U.toSubring) (y : M.P),
      (z : E) = (y : E) → j.J z = M.stalkJet y)
    (J : BaseJet R q) (e : Fin n → F →ₐ[K] R) (f : Fin n → E →ₐ[K] D)
    (he : ∀ r a, f r (algebraMap F E a) = algebraMap R D (e r a))
    (hf : ∀ r, ∀ u : M.U, ∃ v : V, f r (u : E) = (v : D) ∧ q v = p u)
    (l l' : Fin n → I) (hl : ∀ r, w (l r) ≠ 0) (hl' : ∀ r, w (l' r) ≠ 0)
    (hg : ∀ r, ∃ L, M.Good (l r) L) :
    HasLog J.J ((∏ r, f r (M.u (l' r))) / ∏ r, f r (M.u (l r)))
      ((∑ r, e r (-(Z (w (l r)) / w (l r)))) - ∑ r, e r (-(Z (w (l' r)) / w (l' r)))) := by
  rw [← Finset.prod_div_distrib, ← Finset.sum_sub_distrib]
  apply HasLog.prod
  intro r
  obtain ⟨L, hL⟩ := hg r
  have h := j.map_log J (e r) (f r) (he r) (hf r)
    (M.generator_log hj (l' r) (l r) (hl' r) (hl r) hL)
  rw [map_div₀, map_sub] at h
  rwa [map_neg, map_neg, neg_sub_neg]

/-- If the successful sections are proportional over the product field,
the local formulas give one scalar correction. We may choose zero when
there is no successful section. -/
theorem common_correction
    (hj : ∀ (z : chart (⊤ : Subalgebra K F) M.U.toSubring) (y : M.P),
      (z : E) = (y : E) → j.J z = M.stalkJet y)
    (J : BaseJet R q) (e : Fin n → F →ₐ[K] R) (f : Fin n → E →ₐ[K] D)
    (he : ∀ r a, f r (algebraMap F E a) = algebraMap R D (e r a))
    (hf : ∀ r, ∀ u : M.U, ∃ v : V, f r (u : E) = (v : D) ∧ q v = p u)
    (S : Set D) (hs : ∀ s ∈ S, ∀ s' ∈ S, ∃ a : R, a ≠ 0 ∧ s' = algebraMap R D a * s) :
    ∃ t : R, ∀ l : Fin n → I, (∀ r, w (l r) ≠ 0) → (∀ r, ∃ L, M.Good (l r) L) →
      ∀ s ∈ S, ∀ v : R, HasLog J.J (s / ∏ r, f r (M.u (l r))) v →
        t = (∑ r, e r (-(Z (w (l r)) / w (l r)))) - v := by
  let u (l : Fin n → I) := ∏ r, f r (M.u (l r))
  let h (l : Fin n → I) := ∑ r, e r (-(Z (w (l r)) / w (l r)))
  have hn (l : Fin n → I) (hl : ∀ r, w (l r) ≠ 0) : u l ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun r _ ↦ (map_ne_zero (f r)).mpr (M.lift_ne_zero _ (hl r))
  by_cases ha : ∃ l : Fin n → I, (∀ r, w (l r) ≠ 0) ∧ (∀ r, ∃ L, M.Good (l r) L) ∧
      ∃ s ∈ S, ∃ v, HasLog J.J (s / u l) v
  · obtain ⟨l, hl, hg, s, hS, v, hv⟩ := ha
    exact ⟨h l - v, fun l' hl' _ s' hS' v' hv' ↦ J.correction_eq (hn l hl) (hn l' hl') hv hv'
      (M.product_log hj J e f he hf l l' hl hl' hg) (hs s hS s' hS')⟩
  exact ⟨0, fun l hl hg s hS v hv ↦ (ha ⟨l, hl, hg, s, hS, v, hv⟩).elim⟩

end ParameterCurve.MarkedFrames

namespace ParameterCurve.MovingFrames

open Derivation.LineFrame

variable {K F E R D I : Type} [Field K] [Field F] [Field E] [Field R] [Field D]
  [Algebra K F] [Algebra K E] [Algebra F E] [IsScalarTower K F E]
  [Algebra K R] [Algebra K D] [Algebra R D] {n : ℕ}
  {w : I → F} {Z : Derivation ℤ F F} (M : MovingFrames K w Z E)
  {p : M.U →ₐ[K] DualNumber K} {j : BaseJet F p}
  {V : Subalgebra K D} {q : V →ₐ[K] DualNumber K}

theorem product_log
    (hj : ∀ (z : chart (⊤ : Subalgebra K F) M.U.toSubring) (y : M.P),
      (z : E) = (y : E) → j.J z = M.stalkJet y)
    (J : BaseJet R q) (e : Fin n → F →ₐ[K] R) (f : Fin n → E →ₐ[K] D)
    (he : ∀ r a, f r (algebraMap F E a) = algebraMap R D (e r a))
    (hf : ∀ r, ∀ u : M.U, ∃ v : V, f r (u : E) = (v : D) ∧ q v = p u)
    (l l' : Fin n → I) (hl : ∀ r, w (l r) ≠ 0) (hl' : ∀ r, w (l' r) ≠ 0)
    (hg : ∀ r, ∃ L, M.Good (l r) L) :
    HasLog J.J ((∏ r, f r (M.u (l' r))) / ∏ r, f r (M.u (l r)))
      ((∑ r, e r (-(Z (w (l r)) / w (l r)))) - ∑ r, e r (-(Z (w (l' r)) / w (l' r)))) :=
  M.marked.product_log hj J e f he hf l l' hl hl' hg

theorem common_correction
    (hj : ∀ (z : chart (⊤ : Subalgebra K F) M.U.toSubring) (y : M.P),
      (z : E) = (y : E) → j.J z = M.stalkJet y)
    (J : BaseJet R q) (e : Fin n → F →ₐ[K] R) (f : Fin n → E →ₐ[K] D)
    (he : ∀ r a, f r (algebraMap F E a) = algebraMap R D (e r a))
    (hf : ∀ r, ∀ u : M.U, ∃ v : V, f r (u : E) = (v : D) ∧ q v = p u)
    (S : Set D) (hs : ∀ s ∈ S, ∀ s' ∈ S, ∃ a : R, a ≠ 0 ∧ s' = algebraMap R D a * s) :
    ∃ t : R, ∀ l : Fin n → I, (∀ r, w (l r) ≠ 0) → (∀ r, ∃ L, M.Good (l r) L) →
      ∀ s ∈ S, ∀ v : R, HasLog J.J (s / ∏ r, f r (M.u (l r))) v →
        t = (∑ r, e r (-(Z (w (l r)) / w (l r)))) - v :=
  M.marked.common_correction hj J e f he hf S hs

end ParameterCurve.MovingFrames
