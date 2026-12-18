/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.LogRecovery
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.Reciprocity
public import AFPublic.Shared.FieldTheory.GeometricExtension
public import AFPublic.Shared.RingTheory.Kaehler.HypersurfaceTransfer
import all AFPublic.StretchedLRFiniteness.Skeleton.LogRecovery
import AFPublic.Shared.RingTheory.Derivation.ConstantModel
import AFPublic.Shared.FieldTheory.FiniteConstants
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-!
# From forms on the fixed divisor to forms on the flag chart

For `local-theorem-1` we separate the rank computation on a fixed
complex hypersurface from the construction of the marked incidence.
Only the latter involves the flag field or the second representation.
-/

public section

namespace StretchedLRFiniteness.Skeleton

open MvPolynomial Quiver Quiver.RepSpace Quiver.RepSpace.Reduction Derivation

variable {N k I : Type} [Field N] [Field k] [CharZero k] [Algebra k N]

open Classical in
/-- The incidence condition. After matching the independent source coordinates,
we must produce a point of the determinant with only one relation over the new
constants. We may adjoin finitely many free parameters to the geometric field. -/
def SweepsDivisor (p : Pair) (k : Type) [Field k] [Algebra k N] (z : I → N)
    (x : RepVar p.source → k) : Prop :=
  let L := IntermediateField.adjoin k (Set.range z)
  ∀ (τ : AIdx p.source p.target ≃ VIdx p.source p.target)
    (U : CoordRep ℂ p.quiver.Vertex p.source),
    Irreducible (rightSchofieldMatrix τ U).det →
    ∀ [Algebra k ℂ] [IsAlgClosure k ℂ],
    algebraMap k ℂ ∘ x = arrowCoords p.source p.source ℂ U →
    ∀ (M : Type) [Field M] [Algebra k M] [Algebra ℂ M] [Algebra L M]
      [IsScalarTower k ℂ M] [IsScalarTower k L M],
      IntermediateField.adjoin L (Set.range (algebraMap ℂ M)) = ⊤ →
      ∃ (K : Type) (_ : Field K) (_ : Algebra ℂ K) (_ : Algebra M K)
        (_ : IsScalarTower ℂ M K) (J : Type) (_ : Finite J) (t : J → K),
        AlgebraicIndependent M t ∧ IntermediateField.adjoin M (Set.range t) = ⊤ ∧
        ∃ (y : RepVar p.target → K) (i : RepVar p.target),
          aeval y (rightSchofieldMatrix τ U).det = 0 ∧
          AlgebraicIndependent ℂ (fun j : {j // j ≠ i} ↦ y j)

open Classical in
/-- The remaining geometric inequality on the divisor alone. The field generated
by the coordinates over the common constants is a fixed model of the divisor. -/
def DivisorLogBound (p : Pair) : Prop :=
  ∀ (τ : AIdx p.source p.target ≃ VIdx p.source p.target)
    (U : CoordRep ℂ p.quiver.Vertex p.source),
    AlgebraicIndependent ℚ (arrowCoords p.source p.source ℂ U) →
    IsStable (eulerWeightRight p.target) U →
    let A := rightSchofieldMatrix τ U
    Irreducible A.det →
    ∀ (F : Type) [Field F] [Algebra ℂ F] (φ : MvPolynomial (RepVar p.target) ℂ →+* F)
      (hC : ∀ c : ℂ, φ (C c) = algebraMap ℂ F c),
      (∀ r, φ r = 0 ↔ A.det ∣ r) → (∀ x : F, ∃ a b, φ b ≠ 0 ∧ φ b * x = φ a) →
      let B := (A.map φ).adjugate
      ∀ (j : AIdx p.source p.target) (c : ColumnPlace p.source φ A.det → F),
        (fun i ↦ B i j) ≠ 0 → ColumnPlace.Primitive (fun i ↦ B i j) c →
        ∀ (E : Type) [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
          (δ : E →ₗ[ℂ] Derivation ℤ F F),
          (∀ v, (∀ i, δ v (φ (X i)) = 0) ∧ ∃ d : Derivation ℤ ℂ ℂ,
            ∀ x, δ v (algebraMap ℂ F x) = algebraMap ℂ F (d x)) →
          ∀ (D : IntermediateField ℚ ℂ), IsAlgClosed D →
            (∀ x : ℂ, x ∈ D ↔ ∀ v, δ v (algebraMap ℂ F x) = 0) →
            let S := Set.range fun i ↦ φ (X i)
            let R := IntermediateField.adjoin D S
            R.FG → R.LinearDisjoint ℂ → (∀ v, ∀ x ∈ R, δ v x = 0) →
            IntermediateField.adjoin ℂ S = ⊤ →
            let κ := (logClass ℂ ColumnPlace.R (ColumnPlace.constants hC) c).comp δ
            ∃ (n : ℕ) (ω : Fin n → KaehlerDifferential ℂ F),
              Module.finrank ℂ (LinearMap.range κ) ≤ n ∧ LinearIndependent ℂ ω ∧
              ∀ i, KaehlerDifferential.ValuativelyRegular (ω i) ∧
                KaehlerDifferential.TensorClosed (ω i)

/-- The scalar rank bound on the fixed complex divisor transfers to the original
chart without assuming the ground field of the chart is algebraically closed. -/
theorem DivisorLogBound.transfer [Finite I] {p : Pair} {z : I → N}
    (h : DivisorLogBound p) (hN : algebraicClosure k N = ⊥)
    (hk : Cardinal.mk k = Cardinal.mk ℂ)
    {x : RepVar p.source → k} (hx : AlgebraicIndependent ℚ x)
    (hd : SweepsDivisor p k z x) : LogRankBound p k z := by
  classical
  intro τ U hu hs A hp F _ _ φ hC hker hφ B j c hj hc E _ _ _ δ hδ κ
  obtain ⟨D, hD, he, hfg, hld, hz, ht⟩ := exists_constant_model δ φ hC hφ hδ
  obtain ⟨n, ω, hn, hi, hr⟩ :=
    h τ U hu hs hp F φ hC hker hφ j c hj hc E δ hδ D hD he hfg hld hz ht
  let L := IntermediateField.adjoin k (Set.range z)
  have hL : algebraicClosure k L = ⊥ := IntermediateField.constants_eq_bot hN L
  let _ : Algebra.EssFiniteType k L := IntermediateField.essFiniteType_iff.mpr
    (IntermediateField.fg_adjoin_of_finite (Set.finite_range z))
  obtain ⟨_, _, heq, M, _, _, _, _, _, _, hgal, hft, hg⟩ :=
    IsAlgClosed.exists_geometric_extension
      (Cardinal.mk_complex.symm ▸ Cardinal.aleph0_lt_continuum) hk hx hu L
  obtain ⟨K, _, _, _, _, J, _, t, ht, hgen, y, i, hy, hyi⟩ :=
    hd τ U hp (funext heq) M hg
  obtain ⟨η, hη, hreg⟩ := KaehlerDifferential.independent_regular_of_hypersurface
    hL hg ht hgen hp φ hC hker hφ y hy i hyi hi hr
  exact ⟨n, η, hn.trans (Nat.le_add_left _ _), hη, hreg⟩

/-- We need the divisor estimate only at the two orientations of a terminal pair. -/
def TerminalDivisorBounds : Prop :=
  ∀ (Q : FiniteAcyclicQuiver) (a b c : Q.Vertex → ℕ),
    let p : Pair := ⟨Q, a + b, b + c⟩
    TerminalPresentation p → p.IsReduced → 4 ≤ p.coeff → HasLRSubpairRealizations p →
    InteriorRank p a b c → DivisorLogBound p ∧ DivisorLogBound (reciprocalPair p)

/-- The marked chart must sweep out the determinant in both orientations. -/
def IncidenceDominance : Prop :=
  ∀ (Q : FiniteAcyclicQuiver) (a b c : Q.Vertex → ℕ),
    let p : Pair := ⟨Q, a + b, b + c⟩
    p.IsReduced → InteriorRank p a b c →
    ∀ (N k : Type) [Field N] [Algebra ℂ N] [Field k] [CharZero k] [Algebra k N]
      [Algebra ℂ k] [IsScalarTower ℂ k N]
      [Algebra.EssFiniteType k N] [Fact (algebraicClosure k N = ⊥)]
      (z : ChartVar a b → N) (w : ChartVar b c → N),
      FlagDirections (relative k N) z w →
      ∀ (x : RepVar p.source → k) (y : RepVar p.target → k),
      AlgebraicIndependent ℂ (Sum.elim x y) →
      algebraMap k N ∘ x = chartMap z → algebraMap k N ∘ y = chartMap w →
      Algebra.IsAlgebraic (IntermediateField.adjoin ℂ (Set.range (Sum.elim x y))) k →
      SweepsDivisor p k z x ∧
        SweepsDivisor (reciprocalPair p) k w (y ∘ (oppositeRepVarEquiv p.target).symm)

/-- Combine the rank calculation on the complex determinant with the marked chart. -/
theorem LogRecovery.of_divisor (h : TerminalDivisorBounds) (hd : IncidenceDominance) :
    LogRecovery := by
  intro Q a b c p hterm hp hk hLR hr N k _ _ _ _ _ _ _ _ hN z w hz x y hi hx hy ha
  obtain ⟨hs, ht⟩ := h Q a b c hterm hp hk hLR hr
  obtain ⟨h₁, h₂⟩ := hd Q a b c hp hr N k z w hz x y hi hx hy ha
  have he := IntermediateField.cardinal_eq_of_algebraic_adjoin (Sum.elim x y) ha
  have hi' := hi.restrictScalars (algebraMap ℚ ℂ).injective
  have hx' : AlgebraicIndependent ℚ x := hi'.comp Sum.inl Sum.inl_injective
  have hy' : AlgebraicIndependent ℚ y := hi'.comp Sum.inr Sum.inr_injective
  let e := (oppositeRepVarEquiv p.target).symm
  exact ⟨hs.transfer hN.out he hx' h₁, ht.transfer hN.out he (hy'.comp e e.injective) h₂⟩

end StretchedLRFiniteness.Skeleton
