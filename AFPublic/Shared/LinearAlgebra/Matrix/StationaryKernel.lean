/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.MvPolynomial.LineDerivation
public import Mathlib.LinearAlgebra.Matrix.Adjugate
import AFPublic.Shared.LinearAlgebra.Matrix.PinnedColumn
import AFPublic.Shared.RingTheory.MvPolynomial.StationaryRatios

/-!
# Stationary kernels along a polynomial line

In `local-lemma-4`, a normalized kernel vector stays constant along
a line. Any first-order variation satisfying the equations of that
line differentiates the kernel vector by a field derivation. We use
the same invertible minor to normalize both vectors.
-/

public section

namespace Matrix

open MvPolynomial

/-- A stationary normalized vector has only derivation velocities
under variations respecting the line relations. -/
theorem exists_derivation_of_stationary_kernel {I R k : Type} [Fintype I] [DecidableEq I]
    [CommRing R] [Algebra ℚ R] [Field k] [CharZero k]
    (M : Matrix I I R) (i j : I) (φ : R →ₐ[ℚ] Polynomial k)
    (ψ : R →ₐ[ℚ] TrivSqZeroExt k k)
    (h : RingHom.ker φ.toRingHom ≤ RingHom.ker ψ.toRingHom)
    (hd : (ψ (M.adjugate j i)).fst ≠ 0)
    (f g : I → k) (hf : f j = 1) (hg : g j = 0)
    (hφ : (M.map φ) *ᵥ (Polynomial.C ∘ f) = 0)
    (hψ : (M.map ψ) *ᵥ (fun r ↦ (⟨f r, g r⟩ : TrivSqZeroExt k k)) = 0) :
    ∃ δ : Derivation ℤ k k, ∀ r, δ (f r) = g r := by
  let G (r : I) := (M.updateRow i (Pi.single j 1)).adjugate r i
  let y : I → TrivSqZeroExt k k := fun r ↦ ⟨f r, g r⟩
  have hy : y j = 1 := by
    apply TrivSqZeroExt.ext
    · exact hf
    · exact hg
  have hu : IsUnit (ψ (M.adjugate j i)) :=
    TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr (isUnit_iff_ne_zero.mpr hd)
  apply exists_derivation_of_sqZero
  exact ker_aeval_ratios_le φ ψ h G (M.adjugate j i) f y
    (map_pinned_column M i j φ.toRingHom (Polynomial.C ∘ f) hφ (by simp [hf]))
    (map_pinned_column M i j ψ.toRingHom y hψ hy) hu

end Matrix
