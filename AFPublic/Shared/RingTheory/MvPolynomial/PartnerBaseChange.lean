/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.MvPolynomial.FactorEvaluation

/-!
# Swapping blocks after a generic polynomial substitution

An identity over the fraction field of one block descends to polynomial
coefficients. The other block can then be evaluated over any coefficient
ring receiving a compatible map from the original field.
-/

namespace MvPolynomial

/-- A polynomial substitution into the generic right block can be followed
by specialization of the left block after swapping the blocks. -/
public theorem map_swap_of_genericRight {k F σ τ υ S : Type} [Field k] [Field F]
    [Algebra k F] [CommRing S] [Algebra k S] (i : F →+* S)
    (hi : ∀ a : k, i (algebraMap k F a) = algebraMap k S a)
    (u : σ → S) (v : τ → MvPolynomial υ F) (D : MvPolynomial (σ ⊕ τ) k)
    (T : MvPolynomial (σ ⊕ υ) F)
    (h : genericRight T =
      aeval (Sum.elim X
        (C ∘ (algebraMap (MvPolynomial υ F) (FractionRing (MvPolynomial υ F)) ∘ v))
        : σ ⊕ τ → MvPolynomial σ (FractionRing (MvPolynomial υ F))) D) :
    map (eval₂Hom i u) (sumAlgEquiv F υ σ (rename Sum.swap T)) =
      aeval (Sum.elim (C ∘ u) (map i ∘ v)) D := by
  let R := MvPolynomial υ F
  let L := FractionRing R
  let ρ := algebraMap R L
  let a : σ ⊕ τ → MvPolynomial σ R := Sum.elim X (C ∘ v)
  let mρ : MvPolynomial σ R →ₐ[k] MvPolynomial σ L :=
    mapAlgHom (IsScalarTower.toAlgHom k R L)
  have ha : (fun j ↦ mρ (a j)) = Sum.elim X (C ∘ (ρ ∘ v)) := by
    funext j
    cases j <;> simp [a, mρ, ρ]
  have hdesc : sumAlgEquiv F σ υ T = aeval a D := by
    apply map_injective ρ (IsFractionRing.injective R L)
    change genericRight T = mρ (aeval a D)
    rw [comp_aeval_apply a mρ D, ha]
    exact h
  let φ : MvPolynomial σ R →+* MvPolynomial υ S := eval₂Hom (map i) (C ∘ u)
  let Φ : MvPolynomial σ R →ₐ[k] MvPolynomial υ S :=
    { toRingHom := φ
      commutes' := fun c ↦ by
        change φ (C (C (algebraMap k F c))) = C (algebraMap k S c)
        simp [φ, R, hi] }
  have hswap : (map (eval₂Hom i u)).comp
      ((sumAlgEquiv F υ σ).toRingHom.comp (rename Sum.swap).toRingHom) =
        φ.comp (sumAlgEquiv F σ υ).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [φ, R]
    · intro j
      cases j <;> simp [φ, R]
  have hsub : (fun j ↦ Φ (a j)) = Sum.elim (C ∘ u) (map i ∘ v) := by
    funext j
    cases j <;> simp [Φ, φ, a]
  have he := RingHom.congr_fun hswap T
  change map (eval₂Hom i u) (sumAlgEquiv F υ σ (rename Sum.swap T)) =
    φ (sumAlgEquiv F σ υ T) at he
  rw [he, hdesc]
  change Φ (aeval a D) = _
  rw [comp_aeval_apply a Φ D, hsub]

end MvPolynomial
