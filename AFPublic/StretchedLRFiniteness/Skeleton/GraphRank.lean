/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.InjectiveSmooth
public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.ConnectingRank
import AFPublic.StretchedLRFiniteness.Skeleton.SplitDiagonal
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-!
# Rank of the source velocities in the graph chart

A nonzero first derivative gives a maximal connecting minor. At the generic
extension the graph directions therefore have independent classes in self Ext.
-/

public section

namespace StretchedLRFiniteness.Skeleton

open Quiver Quiver.RepSpace MvPolynomial

variable {Q : FiniteAcyclicQuiver} {a c : Q.Vertex → ℕ} {L : Type} [Field L]

local notation "R" => ChartDiagonalField ℂ a c
local notation "P" => MvPolynomial (AIdx c a) R
local notation "Ω" => FractionRing P
local notation "ρ" => algebraMap P Ω
local notation "A" => diagonalSubrep a c
local notation "B" => diagonalQuotient a c

variable [Algebra (ChartDiagonalField ℂ a c) L]

theorem graph_extension_independent (φ : Ω →+* L)
    (hφ : ∀ r : R, algebraMap R L r = φ (ρ (C r))) :
    AlgebraicIndependent R (fun i : AIdx c a => φ (ρ (X i))) := by
  let z := fun i : AIdx c a => φ (ρ (X i))
  have he : (aeval z).toRingHom = φ.comp ρ := by
    apply MvPolynomial.ringHom_ext
    · intro r
      exact (aeval_C z r).trans (hφ r)
    · intro i
      exact aeval_X z i
  apply algebraicIndependent_iff_injective_aeval.mpr
  change Function.Injective (aeval z).toRingHom
  rw [he]
  exact φ.injective.comp (IsFractionRing.injective P Ω)

/-- The graph velocities span all but one self-extension direction. -/
theorem graph_connecting_independent
    (hp : Pair.IsReduced ⟨Q, a, a + c⟩) (hi : ¬ InteriorMixedComponent ⟨Q, a, a + c⟩)
    (hExt : genericExt a c ℂ = 0)
    (z : AIdx c a → L) (hz : AlgebraicIndependent R z) :
    let ξ := (arrowCoords c a L).symm z
    ∃ (n : ℕ) (bH : Module.Basis (Fin n) R (homSpace A B)),
      Module.finrank L (extSpace (extendRep L A) (extendRep L A)) = n + 1 ∧
        LinearIndependent L (fun i => targetConnectingLinear (extendRep L A) (extendRep L B)
          ξ (extendHom (k := R) L (bH i))) := by
  let τ := positivePairIndexing hp.1.1
  obtain ⟨n, h, e, bZ, heq, _, he⟩ :=
    exists_target_connecting_presentation_standard hp hExt τ
  let M := targetConnectingMatrix A B h e bZ
  obtain ⟨w, hw⟩ := exists_nonzero_target_derivative hp hi τ
  have hm : ∃ i, Matrix.signedMaximalMinor M i ≠ 0 := by
    by_contra! hz'
    have hle : Submodule.span R (Set.range (Matrix.signedMaximalMinor M)) ≤ ⊥ := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact hz' i
    rw [he] at hle
    exact hw (hle (Submodule.subset_span (Set.mem_range_self w)))
  have hlin := linearIndependent_targetConnecting_of_minor L A B e h bZ z hz hm
  rw [heq, sum_extendArrow_basis] at hlin
  exact ⟨n, h, finrank_extend_selfExt_eq L A e, hlin⟩

end StretchedLRFiniteness.Skeleton
