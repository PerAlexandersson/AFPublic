/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.DerivativeObstruction
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.DiagonalSpecialization
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.InjectiveGauge
import AFPublic.Shared.RingTheory.MvPolynomial.LeftLinePartial
import AFPublic.Shared.RepresentationTheory.Quiver.SchofieldDeterminant.Characters
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import AFPublic.StretchedLRFiniteness.Skeleton.NumericalThreeIrreducible
import AFPublic.StretchedLRFiniteness.Skeleton.FactorGroupDecomposition
import AFPublic.StretchedLRFiniteness.Skeleton.FactorSplitRank
import AFPublic.StretchedLRFiniteness.Skeleton.GlobalSpanningAdapters
import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.SincereSpanningProof
import AFPublic.Shared.AlgebraicGeometry.AffineVariety.Hypersurface
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-! # Nonvanishing of the first coefficients in the injective case -/

public section

namespace StretchedLRFiniteness.Skeleton

open Quiver Quiver.RepSpace MvPolynomial

variable {Q : FiniteAcyclicQuiver} {a c : Q.Vertex → ℕ}

/-- In the absence of an interior component, the general morphism on
a mixed component is injective when the source dimension is smaller.
We can impose nonvanishing of a source partial at the same time. -/
theorem exists_injective_smooth_point (p : Pair) (hp : p.IsReduced)
    (hi : ¬ InteriorMixedComponent p) (hle : p.source ≤ p.target)
    (τ : AIdx p.source p.target ≃ VIdx p.source p.target) :
    ∃ (A : CoordRep ℂ p.quiver.Vertex p.source) (B : CoordRep ℂ p.quiver.Vertex p.target)
      (φ : homSpace A B) (s : RepVar p.source), vertexRank φ = p.source ∧
        eval (coords A B) (pderiv (Sum.inl s) (determinantPolynomial τ)) ≠ 0 := by
  have hDW := globalFactorDeterminantalSpanningInput_of_algebraicallyClosedSincere_input
    Spanning.algebraicallyClosedSincereSpanningInput
  obtain ⟨D⟩ := exists_factorEulerDecomposition
    (factorDeterminantalSpanningInput_of_globalSpanning hDW) p hp
  let F := D.primes
  have hpos : 0 < F.count := by
    by_contra! h
    let _ : IsEmpty (Fin F.count) := ⟨fun i => by have := i.isLt; lia⟩
    apply hp.2.2.2.1.1
    funext v
    exact (D.source_sum v).symm.trans (Finset.sum_of_isEmpty _)
  let i : Fin F.count := ⟨0, hpos⟩
  let f := F.factor i
  have hf : Irreducible f := F.irreducible i
  have hm : JointMixed f :=
    ⟨(F.generic_irreducible i).not_isUnit, (F.flip_generic_irreducible i).not_isUnit⟩
  have hd : f ∣ determinantPolynomial D.indexing :=
    (Finset.dvd_prod_of_mem F.factor (Finset.mem_univ i)).trans F.factorization.symm.dvd
  obtain ⟨b, hs, ht, hb, hab, hbc, hcl, hgen⟩ :=
    mixed_component_rank D.indexing hp.1.1 hf hm hd
  have he : b = p.source := by
    by_contra hn
    have h₁ : p.source - b ≠ 0 := fun h =>
      hn (le_antisymm hs (fun v => Nat.sub_eq_zero_iff_le.mp (congrFun h v)))
    have h₂ : p.target - b ≠ 0 := fun h =>
      hn (le_antisymm hs (hle.trans (fun v => Nat.sub_eq_zero_iff_le.mp (congrFun h v))))
    exact hi ⟨D.indexing, f, b, hf, hm, hd, hs, ht, h₁, hb, h₂, hab, hbc, hcl⟩
  have hdτ : f ∣ determinantPolynomial τ := by
    apply dvd_of_forall_eval_eq_zero hf
    intro x hx
    let R := (pairCoordsEquiv p.source p.target ℂ).symm x
    have hu (σ : AIdx p.source p.target ≃ VIdx p.source p.target) :
        eval x (determinantPolynomial σ) = schofieldDet σ R.1 R.2 := by
      rw [schofieldDet_eq_aeval, determinantPolynomial, eval_map]
      unfold R
      rw [coords_pairCoordsEquiv_symm]
      rfl
    by_contra hn
    rw [hu] at hn
    have hn' := (schofieldDet_ne_zero_iff D.indexing R.1 R.2).mpr
      ((schofieldDet_ne_zero_iff τ R.1 R.2).mp hn)
    apply hn'
    obtain ⟨g, hg⟩ := hd
    rw [← hu, hg, map_mul, hx, zero_mul]
  have hsimple := mixedPrimeSimple_of_determinant_ne_zero τ
    (determinantPolynomial_ne_zero_of_positive τ hp.1.1) hf hm hdτ
  obtain ⟨s, hs⟩ := exists_source_pderiv_not_dvd hf hm.1
  obtain ⟨H, hH⟩ := hdτ
  have hn : ¬ f ∣ H := fun h => hsimple (hH.symm ▸ mul_dvd_mul_left f h)
  have hg : GenericallyOnZeros f fun x =>
      eval x (pderiv (Sum.inl s) (determinantPolynomial τ)) ≠ 0 := by
    refine ⟨pderiv (Sum.inl s) f * H, fun h => (hf.prime.dvd_or_dvd h).elim hs hn, ?_⟩
    intro x hx h
    simpa only [hH, pderiv_mul, map_add, map_mul, hx, zero_mul, add_zero] using h
  obtain ⟨x, _, ⟨_, φ, hφ⟩, hx⟩ := (hgen.and hf.prime hg).exists hf
  refine ⟨_, _, φ, s, hφ.trans he, ?_⟩
  rwa [coords_pairCoordsEquiv_symm]

/-- A nonzero source partial on the injective rank locus stays nonzero
on the generic extension chart. No dominance assumption is needed. -/
theorem exists_nonzero_target_derivative (hp : Pair.IsReduced ⟨Q, a, a + c⟩)
    (hi : ¬ InteriorMixedComponent ⟨Q, a, a + c⟩)
    (τ : AIdx a (a + c) ≃ VIdx a (a + c)) :
    ∃ w, (evalLeftLine (diagonalSource ℂ a c) w
      (chartExtensionRestriction ℂ a c) (determinantPolynomial τ)).coeff 1 ≠ 0 := by
  classical
  obtain ⟨A, B, φ, s, hφ, hs⟩ := exists_injective_smooth_point ⟨Q, a, a + c⟩ hp hi
    (show a ≤ a + c from le_self_add) τ
  obtain ⟨g, y, z, hg⟩ := exists_gauge_extensionTarget (a := a) (c := c) A B φ hφ
  let x := arrowCoords a a ℂ A
  let W := extensionTarget x y z
  have hw : g⁻¹ • W = B := by rw [show W = g • B from hg.symm, inv_smul_smul]
  let r := χ_right a g⁻¹
  have he (u : RepVar a → ℂ) :
      eval (Sum.elim u (arrowCoords _ _ ℂ B)) (determinantPolynomial τ) =
        r * eval (Sum.elim u (arrowCoords _ _ ℂ W)) (determinantPolynomial τ) := by
    let U : CoordRep ℂ Q.Vertex a := (arrowCoords a a ℂ).symm u
    have hu (V : CoordRep ℂ Q.Vertex (a + c)) :
        eval (Sum.elim u (arrowCoords _ _ ℂ V)) (determinantPolynomial τ) =
          schofieldDet τ U V := by
      rw [schofieldDet_eq_aeval, coords, show arrowCoords a a ℂ U = u from
        LinearEquiv.apply_symm_apply _ _, determinantPolynomial, eval_map]
      rfl
    rw [hu, hu, ← hw]
    exact schofieldDet_smul_right τ g⁻¹ U W
  refine ⟨Pi.single s 1, ?_⟩
  intro hz
  rw [coeff_one_evalLeftLine_single] at hz
  have hzero := eval_extensionTarget_eq_zero_of_diagonal _ hz x y z
  apply hs
  exact (eval_pderiv_inl_of_eval_mul _ _ _ _ he x s).trans
    ((congrArg (r * ·) hzero).trans (mul_zero r))

/-- Away from the interior case every common derivative divisor is
bounded above by the degree of a nonzero maximal minor. -/
theorem DerivativeDivisor.totalDegree_lt_sourceDegree
    (hp : Pair.IsReduced ⟨Q, a, a + c⟩) (hi : ¬ InteriorMixedComponent ⟨Q, a, a + c⟩)
    (hExt : genericExt a c ℂ = 0) {τ : AIdx a (a + c) ≃ VIdx a (a + c)}
    {f : MvPolynomial (AIdx c a) (ChartDiagonalField ℂ a c)}
    (hf : DerivativeDivisor a c τ f) : f.totalDegree < Pair.sourceDegree ⟨Q, a, a + c⟩ := by
  let F := ChartDiagonalField ℂ a c
  obtain ⟨n, h, e, bZ, hd, he⟩ := exists_target_connecting_presentation hp hExt τ
  let A := diagonalSubrep a c
  let B := diagonalQuotient a c
  let M := targetConnectingMatrix A B h e bZ
  let P := MvPolynomial (AIdx c a) F
  let D := fun w => (evalLeftLine (diagonalSource ℂ a c) w
    (chartExtensionRestriction ℂ a c) (determinantPolynomial τ)).coeff 1
  obtain ⟨w, hw⟩ := exists_nonzero_target_derivative hp hi τ
  have hw' : D w ∈ Submodule.span F (Set.range (Matrix.signedMaximalMinor M)) := by
    rw [he]
    exact Submodule.subset_span (Set.mem_range_self w)
  obtain ⟨i, hn⟩ : ∃ i, Matrix.signedMaximalMinor M i ≠ 0 := by
    by_contra! hz
    have hle : Submodule.span F (Set.range (Matrix.signedMaximalMinor M)) ≤ ⊥ := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact hz i
    exact hw (hle hw')
  have hdiv : Submodule.span F (Set.range D) ≤ (Ideal.span {f} : Ideal P).restrictScalars F := by
    apply Submodule.span_le.mpr
    rintro _ ⟨v, rfl⟩
    exact Ideal.mem_span_singleton.mpr (hf.divides v)
  rw [← he] at hdiv
  have hf' : f ∣ Matrix.signedMaximalMinor M i :=
    Ideal.mem_span_singleton.mp (hdiv (Submodule.subset_span (Set.mem_range_self i)))
  have ht := (Matrix.isHomogeneous_signedMaximalMinor M (fun _ => 1)
    (targetConnectingMatrix_isHomogeneous A B h e bZ) i).totalDegree hn
  rw [hd]
  apply Nat.lt_succ_of_le
  exact (totalDegree_le_of_dvd_of_isDomain hf' hn).trans_eq (by simpa using ht)

/-- The two estimates needed in one orientation. In the injective
case only nonconstant divisors of a nonzero derivative system occur,
and their degrees are strictly below the source degree. -/
@[expose] def OrientedDegreeBound (p : Pair) (E : ℕ) : Prop :=
  (InteriorMixedComponent p → min p.sourceDegree p.targetDegree ≤ E) ∧
  (¬ InteriorMixedComponent p →
    ∀ c : p.quiver.Vertex → ℕ, p.target = p.source + c → genericExt p.source c ℂ = 0 →
      ∃ τ : AIdx p.source (p.source + c) ≃ VIdx p.source (p.source + c),
        (∃ w, (evalLeftLine (diagonalSource ℂ p.source c) w
          (chartExtensionRestriction ℂ p.source c) (determinantPolynomial τ)).coeff 1 ≠ 0) →
        ∀ f, DerivativeDivisor p.source c τ f → 0 < f.totalDegree →
          f.totalDegree < p.sourceDegree → min f.totalDegree p.targetDegree ≤ E)

/-- The nonvanishing and upper degree estimates discharge the additional
conditions in the injective branch. -/
theorem OrientedDegreeBound.min_degree_le {p : Pair} {E : ℕ}
    (hu : OrientedDegreeBound p E) (hp : p.IsReduced)
    (ho : InteriorMixedComponent p ∨ DerivativeObstruction p) :
    min p.sourceDegree p.targetDegree ≤ E + (p.coeff - 1) := by
  by_cases hi : InteriorMixedComponent p
  · exact (hu.1 hi).trans (Nat.le_add_right _ _)
  apply (ho.resolve_left hi).min_degree_le hp
  intro c he hExt
  obtain ⟨τ, hτ⟩ := hu.2 hi c he hExt
  rcases p with ⟨Q, a, b⟩
  change Q.Vertex → ℕ at c
  change b = a + c at he
  subst b
  refine ⟨τ, ?_⟩
  intro f hf
  by_cases h : 0 < f.totalDegree
  · exact hτ (exists_nonzero_target_derivative hp hi τ) f hf h
      (hf.totalDegree_lt_sourceDegree hp hi hExt)
  lia

end StretchedLRFiniteness.Skeleton
