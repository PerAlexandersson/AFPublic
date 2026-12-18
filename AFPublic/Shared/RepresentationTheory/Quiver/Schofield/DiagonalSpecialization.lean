/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.InteriorDeterminant
public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.TargetExtensionLine

/-!
# Specializing a generic extension identity

The graph-zero substitution is defined over the polynomial ring in the diagonal
coordinates. An identity over its fraction field therefore specializes to any
pair of diagonal representations and any extension block.
-/

public section

noncomputable section

namespace Quiver.RepSpace

open MvPolynomial

variable {k Q : Type} [Field k] [Quiver.{0} Q] {a c : Q → ℕ}

/-- A polynomial that vanishes on the generic triangular family with its
subrepresentation as source also vanishes on every such pair over `k`. -/
theorem eval_extensionTarget_eq_zero_of_diagonal
    (p : MvPolynomial (RepVar a ⊕ RepVar (a + c)) k)
    (h : eval₂Hom (C.comp (algebraMap k (ChartDiagonalField k a c)))
      (Sum.elim (fun i => C (diagonalSource k a c i))
        (fun j => chartExtensionRestriction k a c (X j))) p = 0)
    (x : RepVar a → k) (y : RepVar c → k) (z : AIdx c a → k) :
    eval (Sum.elim x (arrowCoords _ _ k (extensionTarget x y z))) p = 0 := by
  let R := MvPolynomial (ChartDiagonalVar a c) k
  let F := ChartDiagonalField k a c
  let f : R →+* F := algebraMap R F
  let g : MvPolynomial (AIdx c a) R →+* MvPolynomial (AIdx c a) F := MvPolynomial.map f
  let u : ChartVar a c → MvPolynomial (AIdx c a) R :=
    Sum.elim (fun _ => 0) (Sum.elim (fun i => C (X (.inl i)))
      (Sum.elim (fun i => C (X (.inr i))) X))
  let φ : MvPolynomial (ChartVar a c) k →+* MvPolynomial (AIdx c a) R :=
    eval₂Hom (C.comp C) u
  have hφ : g.comp φ =
      (eval₂Hom C (Sum.elim (fun _ => 0) X)).comp (chartGenericMap (a := a) (b := c) k) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [g, f, R, F, φ, chartGenericMap, chartCoefficientEquiv]
    · rintro (i | (i | (i | i))) <;>
        simp [g, f, R, F, φ, u, chartGenericMap, chartCoefficientEquiv, chartVariableEquiv]
  let ψ : MvPolynomial (RepVar a ⊕ RepVar (a + c)) k →+* MvPolynomial (AIdx c a) R :=
    eval₂Hom (C.comp C) (Sum.elim (fun i => C (X (.inl i))) (fun j => φ (chartPoly a c k j)))
  have hψ : g.comp ψ = eval₂Hom (C.comp (algebraMap k F))
      (Sum.elim (fun i => C (diagonalSource k a c i))
        (fun j => chartExtensionRestriction k a c (X j))) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [ψ, g, f]
      rfl
    · rintro (i | j)
      · simp [ψ, g, f, R, F, diagonalSource]
      · simpa [ψ, chartExtensionRestriction] using DFunLike.congr_fun hφ (chartPoly a c k j)
  have hp : ψ p = 0 := by
    apply MvPolynomial.map_injective f (IsFractionRing.injective R F)
    change (g.comp ψ) p = g 0
    rwa [hψ, map_zero]
  let e : MvPolynomial (AIdx c a) R →+* k := eval₂Hom (eval (Sum.elim x y)) z
  let v : ChartVar a c → k := Sum.elim 0 (Sum.elim x (Sum.elim y z))
  have heφ : e.comp φ = eval v := by
    apply MvPolynomial.ringHom_ext
    · simp [R, e, φ]
    · rintro (i | (i | (i | i))) <;> simp [R, e, φ, u, v]
  have heψ : e.comp ψ = eval (Sum.elim x (arrowCoords _ _ k (extensionTarget x y z))) := by
    apply MvPolynomial.ringHom_ext
    · simp [R, e, ψ]
    · rintro (i | j)
      · simp [R, e, ψ]
      · simpa [ψ, eval_chartPoly, extensionTarget, v] using
          DFunLike.congr_fun heφ (chartPoly a c k j)
  simpa only [RingHom.comp_apply, hp, map_zero] using (DFunLike.congr_fun heψ p).symm

end Quiver.RepSpace
