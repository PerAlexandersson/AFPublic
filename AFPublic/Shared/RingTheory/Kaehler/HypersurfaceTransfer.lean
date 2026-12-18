/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.Kaehler.ConstantDescent
public import AFPublic.Shared.RingTheory.Kaehler.RationalDescent
import AFPublic.Shared.RingTheory.MvPolynomial.PrincipalEmbedding
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Tactic

/-! # Passing a form count from a hypersurface to a chart over a smaller field -/

public section

namespace KaehlerDifferential

open MvPolynomial IntermediateField

/-- A rational family over the geometric chart that sweeps out an irreducible
hypersurface transfers a lower bound on the number of regular closed forms.
We test dominance by algebraic independence after dropping one coordinate. -/
theorem independent_regular_of_hypersurface {k C L M K F σ I : Type}
    [Field k] [CharZero k] [Field C] [Field L] [Field M] [Field K] [Field F]
    [Algebra k L] [Algebra k C] [Algebra k M] [Algebra L M] [Algebra C M]
    [IsScalarTower k L M] [IsScalarTower k C M] [IsGalois k C] [IsGalois L M]
    [Algebra C K] [Algebra M K] [IsScalarTower C M K] [Algebra C F]
    [Algebra.EssFiniteType C M] [Finite I]
    (h : algebraicClosure k L = ⊥)
    (hg : adjoin L (Set.range (algebraMap C M)) = ⊤)
    {t : I → K} (ht : AlgebraicIndependent M t) (hgen : adjoin M (Set.range t) = ⊤)
    {p : MvPolynomial σ C} (hp : Irreducible p)
    (φ : MvPolynomial σ C →+* F) (hC : ∀ c, φ (MvPolynomial.C c) = algebraMap C F c)
    (hker : ∀ r, φ r = 0 ↔ p ∣ r) (hφ : ∀ x : F, ∃ a b, φ b ≠ 0 ∧ φ b * x = φ a)
    (x : σ → K) (hx : aeval x p = 0) (i : σ)
    (hi : AlgebraicIndependent C (fun j : {j : σ // j ≠ i} ↦ x j))
    {n : ℕ} {ω : Fin n → KaehlerDifferential C F} (hw : LinearIndependent C ω)
    (hr : ∀ j, ValuativelyRegular (ω j) ∧ TensorClosed (ω j)) :
    ∃ η : Fin n → KaehlerDifferential k L, LinearIndependent k η ∧
      ∀ j, ValuativelyRegular (η j) ∧ TensorClosed (η j) := by
  obtain ⟨e, _⟩ := exists_hypersurface_embedding hp φ hC hker hφ x hx i hi
  let _ : Algebra F K := e.toRingHom.toAlgebra
  let _ : IsScalarTower C F K := IsScalarTower.of_algebraMap_eq fun c ↦ (e.commutes c).symm
  let _ : Algebra.EssFiniteType M K := fg_top_iff.mp
    (hgen ▸ fg_adjoin_of_finite (Set.finite_range t))
  let _ : Algebra.EssFiniteType C K := Algebra.EssFiniteType.comp C M K
  let _ : Algebra.EssFiniteType F K := Algebra.EssFiniteType.of_comp C F K
  let _ : CharZero M := charZero_of_injective_algebraMap (algebraMap k M).injective
  let _ : CharZero C := charZero_of_injective_algebraMap (algebraMap k C).injective
  let _ : CharZero F := charZero_of_injective_algebraMap (algebraMap C F).injective
  obtain ⟨ξ, hξ, hreg⟩ := independent_regular_of_dominance ht hgen hw hr
  exact independent_regular_of_constants h hg hξ hreg

end KaehlerDifferential
