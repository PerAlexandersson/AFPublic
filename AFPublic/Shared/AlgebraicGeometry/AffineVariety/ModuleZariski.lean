/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import AFPublic.Shared.AlgebraicGeometry.AffineVariety.AffineZariski
public import TauCeti.RingTheory.MvPolynomial.Dominant
public import Mathlib.Topology.Homeomorph.Lemmas

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Dual.Lemmas
import AFPublic.Shared.RingTheory.MvPolynomial.Generically
import AFPublic.Shared.AlgebraicGeometry.AffineVariety.BorelOrbit
import Mathlib.RingTheory.FiniteStability
import Mathlib.RingTheory.Localization.Away.AdjoinRoot
import Mathlib.RingTheory.Spectrum.Prime.Chevalley
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.RingTheory.FiniteType.FaithfullyFlatPoints
import TauCeti.RingTheory.Spectrum.Prime.Topology
import TauCeti.Topology.Constructible.Basic
import AFPublic.Shared.RingTheory.MvPolynomial.JacobianAlgebraicIndependent
public import Mathlib.RingTheory.AlgebraicIndependent.Defs

/-!
# Vector-space Zariski topology and Chevalley dominance on principal opens

Adapted from PaperLib `PaperLib/AlgebraicGeometry/Variety/ModuleZariski.lean`, commit
`73c76b4` (google-deepmind/formal-papers, Apache-2.0); changes: imports rewritten,
positive/negative witnesses removed, explicit homeomorphism/function-extensionality
imports restored after trimming, and the characteristic-zero Jacobian criterion
re-exported from the AF replacement for the first half of Tau Ceti's `Dominant`.
The declarations in this module remain characteristic-free; only that re-exported
criterion requires characteristic zero. This supplies the affine dominance layer
for companion §prelim and DW Theorem 2.7.

Built directly on `AlgebraicGeometry.affineZariskiTopology` and `TauCeti`'s dominant polynomial map
machinery (`TauCeti.RingTheory.MvPolynomial.Dominant`), this module develops:

1. **Chevalley dominance on principal open sets** over algebraically closed fields: the image of a
   nonempty principal open set `{x | h(x) ≠ 0}` under a polynomial map with algebraically
   independent components contains a nonempty principal open set `{y | g(y) ≠ 0}`.
2. **Basis-independent Zariski topology on finite-dimensional vector spaces**:
   `Module.zariskiTopology K V` (as a non-instance `TopologicalSpace V`), invariance under every
   linear equivalence `V ≃ₗ[K] (σ → K)` for finite `σ`, Zariski continuity of linear maps,
   openness and nonemptiness of principal opens and finite hyperplane complements, irreducibility,
   density, and linear-map rigidity over infinite fields.
3. **Zariski openness of three-subspace direct-sum transversality**: for subspaces `W₀, W₁, W₂` of
   a finite-dimensional vector space `V`, both the locus of invertible endomorphisms `f` with
   `iSupIndep ![W₀, W₁, W₂.map f]` and polynomial-matrix parameter loci where `W₀, W₁, A(x)(W₂)` are
   independent are controlled by maximal minors.

## Main declarations

* `AlgebraicIndependent.exists_ne_zero_setOf_eval_ne_zero_subset_image_basicOpen`: Chevalley
  dominance on principal open sets over an algebraically closed field.
* `LinearMap.continuous_affineZariski`: every `K`-linear map `(σ → K) →ₗ[K] (τ → K)` with finite
  source index `σ` is continuous for `AlgebraicGeometry.affineZariskiTopology`.
* `Module.zariskiTopology`: the basis-independent Zariski topology on a finite-dimensional
  `K`-vector space `V` (non-instance), accompanied by `Module.zariskiTopology_def`,
  `Module.isHomeomorph_zariski_of_linearEquiv`, `Module.zariskiHomeomorph`,
  `Module.zariskiTopology_eq_induced`, and `LinearMap.continuous_zariski`.
* `Module.isOpen_zariski_principal`, `Module.nonempty_principal_of_ne_zero`,
  `Module.isOpen_zariski_ker_compl`, and `Module.isOpen_zariski_biInter_ker_compl`: openness and
  nonemptiness of principal opens and finite hyperplane complements.
* `Module.irreducibleSpace_zariski`, `Module.nonempty_inter_of_isOpen_zariski`,
  `Module.dense_of_isOpen_zariski`, and `LinearMap.eq_zero_of_eqOn_zero_isOpen_zariski`:
  irreducibility, nonempty intersection of opens, density, and vanishing rigidity over infinite
  fields.
* `Module.isOpen_zariski_isUnit_and_iSupIndep_three` and `Module.exists_poly_iSupIndep_three`:
  Zariski openness and polynomial-minor certification of three-subspace direct-sum transversality.
-/

@[expose] public section

open Set

/-! ### Chevalley dominance on principal open sets -/

namespace AlgebraicIndependent

open MvPolynomial

variable {K σ ι : Type*} [Field K] [IsAlgClosed K]

/-- **Chevalley dominance on principal open sets.** Over an algebraically closed field `K`, if the
components of `p : ι → K[X_j : j ∈ σ]` are algebraically independent and `h : K[X_j : j ∈ σ]` is a
nonzero polynomial, then there is a nonzero polynomial `g` in the variables `ι` such that every
point `y` with `g(y) ≠ 0` is the image `p(x)` of a point `x` with `h(x) ≠ 0`. -/
theorem exists_ne_zero_setOf_eval_ne_zero_subset_image_basicOpen [Finite σ] [Finite ι]
    {p : ι → MvPolynomial σ K} (hp : AlgebraicIndependent K p)
    {h : MvPolynomial σ K} (hh : h ≠ 0) :
    ∃ g : MvPolynomial ι K, g ≠ 0 ∧
      {y : ι → K | eval y g ≠ 0} ⊆
        (fun x i ↦ eval x (p i)) '' {x : σ → K | eval x h ≠ 0} := by
  let loc : MvPolynomial σ K →ₐ[K] Localization.Away h :=
    IsScalarTower.toAlgHom K (MvPolynomial σ K) (Localization.Away h)
  set f : MvPolynomial ι K →ₐ[K] Localization.Away h := loc.comp (aeval p)
  have : Algebra.FinitePresentation (MvPolynomial σ K) (Localization.Away h) :=
    IsLocalization.Away.finitePresentation h
  have : Algebra.FiniteType K (Localization.Away h) :=
    Algebra.FiniteType.trans (R := K) (S := MvPolynomial σ K) (A := Localization.Away h)
      inferInstance inferInstance
  have hft : f.FiniteType :=
    RingHom.FiniteType.of_comp_finiteType (f := algebraMap K _) (g := f.toRingHom)
      (f.comp_algebraMap.symm ▸ RingHom.finiteType_algebraMap.mpr inferInstance)
  have hinj_loc : Function.Injective loc :=
    IsLocalization.injective (Localization.Away h)
      (Submonoid.powers_le.2 (mem_nonZeroDivisors_of_ne_zero hh))
  have hinj : Function.Injective f.toRingHom := hinj_loc.comp hp
  have hU := (PrimeSpectrum.isConstructible_range_comap
    (RingHom.FinitePresentation.of_finiteType.mp hft)).dense_interior
      (RingHom.denseRange_comap_of_injective f.toRingHom hinj)
  obtain ⟨P₀, hP₀⟩ := hU.nonempty
  obtain ⟨_, ⟨g, rfl⟩, hP₀g, hg⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hP₀ isOpen_interior
  refine ⟨g, fun hg0 ↦ hP₀g (by simp [hg0]), fun y hy ↦ ?_⟩
  have hyg : (⟨RingHom.ker (aeval y : _ →ₐ[K] K).toRingHom, RingHom.ker_isPrime _⟩ :
      PrimeSpectrum (MvPolynomial ι K)) ∈ PrimeSpectrum.basicOpen g := by
    simpa using hy
  obtain ⟨P, hP⟩ := interior_subset (hg hyg)
  obtain ⟨q, hq⟩ := AlgHom.exists_comp_eq_of_comap_eq_ker f hft (aeval y) P hP
  let x : σ → K := fun j ↦ q (loc (X j))
  have hqloc : q.comp loc = aeval x := by
    ext j
    simp [x]
  refine ⟨x, ?_, funext fun i ↦ ?_⟩
  · have hx_eval : eval x h = q (loc h) := by
      rw [← aeval_eq_eval, ← hqloc, AlgHom.comp_apply]
    rw [Set.mem_ofPred_eq, hx_eval]
    exact ((IsLocalization.Away.algebraMap_isUnit h : IsUnit (loc h)).map q).ne_zero
  · have hqi := DFunLike.congr_fun hq (X i)
    rw [AlgHom.comp_apply, aeval_X, AlgHom.comp_apply] at hqi
    change q ((loc.comp (aeval p)) (X i)) = y i at hqi
    rw [AlgHom.comp_apply, aeval_X, ← AlgHom.comp_apply q loc, hqloc, aeval_eq_eval] at hqi
    exact hqi

end AlgebraicIndependent

/-! ### Basis-independent Zariski topology on finite-dimensional vector spaces -/

namespace LinearMap

open AlgebraicGeometry

/-- Every `K`-linear map `L : (σ → K) →ₗ[K] (τ → K)` with finite source index `σ` is continuous
with respect to the classical affine Zariski topologies on `σ → K` and `τ → K`. -/
theorem continuous_affineZariski {K σ τ : Type*} [Field K] [Finite σ]
    (L : (σ → K) →ₗ[K] (τ → K)) :
    @Continuous (σ → K) (τ → K) (affineZariskiTopology K σ) (affineZariskiTopology K τ) L := by
  let _ : TopologicalSpace (σ → K) := affineZariskiTopology K σ
  let _ : TopologicalSpace (τ → K) := affineZariskiTopology K τ
  rw [continuous_iff_image_closure_subset_closure_image]
  intro S
  rw [closure_affineZariski_eq_zariskiClosure, closure_affineZariski_eq_zariskiClosure]
  exact MvPolynomial.image_zariskiClosure_subset_zariskiClosure_image_linearMap L S

end LinearMap

namespace Module

open AlgebraicGeometry

section TopologyDef

variable (K V : Type*) [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- The basis-independent Zariski topology on a finite-dimensional `K`-vector space `V`, induced
from `AlgebraicGeometry.affineZariskiTopology` along a finite basis of `V`. This is intentionally
not registered as a global `instance` so it never collides with norm or product topologies. -/
@[instance_reducible]
noncomputable def zariskiTopology : TopologicalSpace V :=
  TopologicalSpace.induced (Module.finBasis K V).equivFun
    (affineZariskiTopology K (Fin (Module.finrank K V)))

/-- Unfolding lemma for `Module.zariskiTopology`. -/
theorem zariskiTopology_def :
    zariskiTopology K V =
      TopologicalSpace.induced (Module.finBasis K V).equivFun
        (affineZariskiTopology K (Fin (Module.finrank K V))) :=
  rfl

end TopologyDef

section BasisIndependence

variable {K V W σ : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- Every `K`-linear equivalence `e : V ≃ₗ[K] (σ → K)` with `[Finite σ]` is a homeomorphism from
`(V, Module.zariskiTopology K V)` to `(σ → K, AlgebraicGeometry.affineZariskiTopology K σ)`. -/
theorem isHomeomorph_zariski_of_linearEquiv [Finite σ] (e : V ≃ₗ[K] (σ → K)) :
    @IsHomeomorph V (σ → K) (zariskiTopology K V) (affineZariskiTopology K σ) e := by
  let _ : TopologicalSpace V := zariskiTopology K V
  let _ : TopologicalSpace (σ → K) := affineZariskiTopology K σ
  let _ : TopologicalSpace (Fin (Module.finrank K V) → K) :=
    affineZariskiTopology K (Fin (Module.finrank K V))
  let b := Module.finBasis K V
  have hb_cont : Continuous b.equivFun := continuous_induced_dom
  have hcomp_fwd :
      (e : V → σ → K) = (e.toLinearMap ∘ₗ b.equivFun.symm.toLinearMap) ∘ b.equivFun := by
    ext v s
    simp
  have he_cont : Continuous e := by
    rw [hcomp_fwd]
    exact (LinearMap.continuous_affineZariski
      (e.toLinearMap ∘ₗ b.equivFun.symm.toLinearMap)).comp hb_cont
  have he_symm_cont : Continuous e.symm := by
    rw [continuous_induced_rng]
    have hcomp_bwd : (b.equivFun ∘ (e.symm : (σ → K) → V)) =
        (b.equivFun.toLinearMap ∘ₗ e.symm.toLinearMap) := by
      ext x i
      rfl
    rw [hcomp_bwd]
    exact LinearMap.continuous_affineZariski (b.equivFun.toLinearMap ∘ₗ e.symm.toLinearMap)
  exact e.toEquiv.isHomeomorph_iff.2 ⟨he_cont, he_symm_cont⟩

/-- Bundled homeomorphism between `(V, Module.zariskiTopology K V)` and
`(σ → K, AlgebraicGeometry.affineZariskiTopology K σ)` induced by any `K`-linear equivalence
`e : V ≃ₗ[K] (σ → K)` with `[Finite σ]`. -/
noncomputable def zariskiHomeomorph [Finite σ] (e : V ≃ₗ[K] (σ → K)) :
    @Homeomorph V (σ → K) (zariskiTopology K V) (affineZariskiTopology K σ) :=
  let _ : TopologicalSpace V := zariskiTopology K V
  let _ : TopologicalSpace (σ → K) := affineZariskiTopology K σ
  { toEquiv := e.toEquiv
    continuous_toFun := (isHomeomorph_zariski_of_linearEquiv e).continuous
    continuous_invFun :=
      (e.toEquiv.isHomeomorph_iff.1 (isHomeomorph_zariski_of_linearEquiv e)).2 }

@[simp]
theorem zariskiHomeomorph_apply [Finite σ] (e : V ≃ₗ[K] (σ → K)) (v : V) :
    @DFunLike.coe _ V (fun _ ↦ σ → K) _ (zariskiHomeomorph e) v = e v :=
  rfl

@[simp]
theorem zariskiHomeomorph_symm_apply [Finite σ] (e : V ≃ₗ[K] (σ → K))
    (x : σ → K) :
    (@Homeomorph.symm V (σ → K) (zariskiTopology K V) (affineZariskiTopology K σ)
      (zariskiHomeomorph e)) x = e.symm x :=
  rfl

/-- The Zariski topology on `V` coincides with the topology induced by `e` from
`affineZariskiTopology K σ`, for every `K`-linear equivalence `e : V ≃ₗ[K] (σ → K)` with
`[Finite σ]`. -/
theorem zariskiTopology_eq_induced [Finite σ] (e : V ≃ₗ[K] (σ → K)) :
    zariskiTopology K V = TopologicalSpace.induced e (affineZariskiTopology K σ) := by
  let _ : TopologicalSpace V := zariskiTopology K V
  let _ : TopologicalSpace (σ → K) := affineZariskiTopology K σ
  exact (isHomeomorph_zariski_of_linearEquiv e).isInducing.eq_induced

end BasisIndependence

section PrincipalAndHyperplane

variable {K V σ : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Over an infinite field `K`, every nonzero polynomial `p : MvPolynomial σ K` defines a nonempty
principal open set `{v | eval (b.equivFun v) p ≠ 0}` with respect to any finite basis `b`. -/
theorem nonempty_principal_of_ne_zero [Infinite K] [Finite σ] (b : Module.Basis σ K V)
    {p : MvPolynomial σ K} (hp : p ≠ 0) :
    {v : V | MvPolynomial.eval (b.equivFun v) p ≠ 0}.Nonempty := by
  obtain ⟨x, hx⟩ := MvPolynomial.Generically.exists_point ⟨p, hp, fun _ hx ↦ hx⟩
  refine ⟨b.equivFun.symm x, ?_⟩
  rwa [Set.mem_ofPred_eq, b.equivFun.apply_symm_apply]

variable [FiniteDimensional K V]

/-- For any finite basis `b : Module.Basis σ K V` and polynomial `p : MvPolynomial σ K`, the
principal nonvanishing locus `{v | eval (b.equivFun v) p ≠ 0}` is open in
`Module.zariskiTopology K V`. -/
theorem isOpen_zariski_principal [Finite σ] (b : Module.Basis σ K V) (p : MvPolynomial σ K) :
    @IsOpen V (zariskiTopology K V) {v : V | MvPolynomial.eval (b.equivFun v) p ≠ 0} := by
  let _ : TopologicalSpace V := zariskiTopology K V
  let _ : TopologicalSpace (σ → K) := affineZariskiTopology K σ
  have hopen : IsOpen {x : σ → K | MvPolynomial.eval x p ≠ 0} := by
    rw [isOpen_affineZariski_iff]
    refine ⟨Ideal.span {p}, ?_⟩
    ext x
    simp [MvPolynomial.zeroLocus_span, MvPolynomial.aeval_eq_eval]
  exact hopen.preimage (isHomeomorph_zariski_of_linearEquiv b.equivFun).continuous

/-- For any linear functional `φ : Module.Dual K V`, the hyperplane complement `{v | φ v ≠ 0}` is
open in `Module.zariskiTopology K V`. -/
theorem isOpen_zariski_ker_compl (φ : Module.Dual K V) :
    @IsOpen V (zariskiTopology K V) {v : V | φ v ≠ 0} := by
  let b := Module.finBasis K V
  let p : MvPolynomial (Fin (Module.finrank K V)) K :=
    ∑ i, MvPolynomial.C (φ (b i)) * MvPolynomial.X i
  have heq : {v : V | φ v ≠ 0} = {v : V | MvPolynomial.eval (b.equivFun v) p ≠ 0} := by
    ext v
    have hval : MvPolynomial.eval (b.equivFun v) p = φ v := by
      conv_rhs => rw [← b.sum_equivFun v]
      rw [map_sum]
      simp only [map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, map_smul,
        smul_eq_mul, mul_comm]
    simp only [Set.mem_ofPred_eq, hval]
  rw [heq]
  exact isOpen_zariski_principal b p

/-- The intersection of finitely many hyperplane complements `{v | ∀ φ ∈ s, φ v ≠ 0}` is open in
`Module.zariskiTopology K V`. -/
theorem isOpen_zariski_biInter_ker_compl (s : Finset (Module.Dual K V)) :
    @IsOpen V (zariskiTopology K V) {v : V | ∀ φ ∈ s, φ v ≠ 0} := by
  let _ : TopologicalSpace V := zariskiTopology K V
  have heq : {v : V | ∀ φ ∈ s, φ v ≠ 0} = ⋂ φ ∈ s, {v : V | φ v ≠ 0} := by
    ext v
    simp
  rw [heq]
  exact isOpen_biInter_finset fun φ _ ↦ isOpen_zariski_ker_compl φ

end PrincipalAndHyperplane

section Irreducibility

variable {K V : Type*} [Field K] [Infinite K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- Over an infinite field `K`, `(V, Module.zariskiTopology K V)` is an irreducible topological
space. -/
theorem irreducibleSpace_zariski : @IrreducibleSpace V (zariskiTopology K V) := by
  let _ : TopologicalSpace V := zariskiTopology K V
  let _ : TopologicalSpace (Fin (Module.finrank K V) → K) :=
    affineZariskiTopology K (Fin (Module.finrank K V))
  exact (zariskiHomeomorph (Module.finBasis K V).equivFun).irreducibleSpace_iff.2
    ((irreducibleSpace_def _).2 isIrreducible_affineZariski_univ)

/-- Over an infinite field `K`, any two nonempty Zariski-open subsets of `V` intersect. -/
theorem nonempty_inter_of_isOpen_zariski {U₁ U₂ : Set V}
    (hU₁ : @IsOpen V (zariskiTopology K V) U₁) (hU₂ : @IsOpen V (zariskiTopology K V) U₂)
    (hne₁ : U₁.Nonempty) (hne₂ : U₂.Nonempty) : (U₁ ∩ U₂).Nonempty := by
  let _ : TopologicalSpace V := zariskiTopology K V
  have : IrreducibleSpace V := irreducibleSpace_zariski
  exact nonempty_preirreducible_inter hU₁ hU₂ hne₁ hne₂

/-- Over an infinite field `K`, every nonempty Zariski-open subset of `V` is Zariski dense. -/
theorem dense_of_isOpen_zariski {U : Set V}
    (hU : @IsOpen V (zariskiTopology K V) U) (hne : U.Nonempty) :
    @Dense V (zariskiTopology K V) U := by
  let _ : TopologicalSpace V := zariskiTopology K V
  have : IrreducibleSpace V := irreducibleSpace_zariski
  exact hU.dense hne

end Irreducibility

end Module

namespace LinearMap

open AlgebraicGeometry

/-- Every `K`-linear map `L : V →ₗ[K] W` between finite-dimensional `K`-vector spaces is continuous
for `Module.zariskiTopology`. -/
theorem continuous_zariski {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (L : V →ₗ[K] W) :
    @Continuous V W (Module.zariskiTopology K V) (Module.zariskiTopology K W) L := by
  let _ : TopologicalSpace V := Module.zariskiTopology K V
  let _ : TopologicalSpace W := Module.zariskiTopology K W
  let _ : TopologicalSpace (Fin (Module.finrank K V) → K) :=
    affineZariskiTopology K (Fin (Module.finrank K V))
  let _ : TopologicalSpace (Fin (Module.finrank K W) → K) :=
    affineZariskiTopology K (Fin (Module.finrank K W))
  let eV := (Module.finBasis K V).equivFun
  let eW := (Module.finBasis K W).equivFun
  rw [Module.zariskiTopology_def K W, continuous_induced_rng]
  have hcomp : (eW ∘ L) = (eW.toLinearMap ∘ₗ L ∘ₗ eV.symm.toLinearMap) ∘ eV := by
    ext v i
    simp
  rw [hcomp]
  exact (LinearMap.continuous_affineZariski
    (eW.toLinearMap ∘ₗ L ∘ₗ eV.symm.toLinearMap)).comp
      (Module.isHomeomorph_zariski_of_linearEquiv eV).continuous

/-- **Linear-map rigidity on Zariski-open sets.** Over an infinite field `K`, if a linear map
`f : V →ₗ[K] W` (with `V` finite-dimensional and `W` arbitrary) vanishes on a nonempty
Zariski-open subset of `V`, then `f = 0`. -/
theorem eq_zero_of_eqOn_zero_isOpen_zariski {K V W : Type*} [Field K] [Infinite K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] [AddCommGroup W] [Module K W]
    {f : V →ₗ[K] W} {U : Set V}
    (hU : @IsOpen V (Module.zariskiTopology K V) U) (hne : U.Nonempty)
    (hf : ∀ v ∈ U, f v = 0) : f = 0 := by
  ext v
  by_contra hv
  obtain ⟨ψ, hψ⟩ := Module.Projective.exists_dual_ne_zero K hv
  let φ : Module.Dual K V := ψ.comp f
  obtain ⟨u, huU, huφ⟩ := Module.nonempty_inter_of_isOpen_zariski hU
    (Module.isOpen_zariski_ker_compl φ) hne ⟨v, hψ⟩
  exact huφ (by simp [φ, hf u huU])

end LinearMap

/-! ### Zariski openness of three-subspace direct-sum transversality -/

namespace Module

section Transversality

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- Helper equivalence identifying three-subspace independence `iSupIndep ![W₀, W₁, W₂.map f]`
(together with `Disjoint (LinearMap.ker f) W₂`) with linear independence of the concatenated family
of basis vectors of `W₀`, `W₁`, and `f '' (basis W₂)`. -/
private lemma iSupIndep_three_and_disjoint_ker_iff_linearIndependent_concat
    (W₀ W₁ W₂ : Submodule K V) (f : Module.End K V) :
    (iSupIndep ![W₀, W₁, W₂.map f] ∧ Disjoint (LinearMap.ker f) W₂) ↔
      LinearIndependent K
        (Sum.elim (fun i : Fin (Module.finrank K W₀) ↦ ((Module.finBasis K W₀) i : V))
          (Sum.elim (fun i : Fin (Module.finrank K W₁) ↦ ((Module.finBasis K W₁) i : V))
            (fun i : Fin (Module.finrank K W₂) ↦ f ((Module.finBasis K W₂) i : V)))) := by
  let b₀ := Module.finBasis K W₀
  let b₁ := Module.finBasis K W₁
  let b₂ := Module.finBasis K W₂
  set v : Fin (Module.finrank K W₀) ⊕ (Fin (Module.finrank K W₁) ⊕ Fin (Module.finrank K W₂)) → V :=
    Sum.elim (fun i ↦ (b₀ i : V)) (Sum.elim (fun i ↦ (b₁ i : V)) (fun i ↦ f (b₂ i : V)))
  have hbli (W : Submodule K V) :
      LinearIndependent K (fun i ↦ ((Module.finBasis K W i : W) : V)) :=
    (Module.finBasis K W).linearIndependent.map' W.subtype W.ker_subtype
  have hexp (W : Submodule K V) (g : V →ₗ[K] V) (w : W) :
      g w = ∑ i, (Module.finBasis K W).equivFun w i • g ((Module.finBasis K W i : W) : V) := by
    have h := congrArg (g.comp W.subtype) ((Module.finBasis K W).sum_equivFun w)
    simpa only [map_sum, map_smul, LinearMap.comp_apply, Submodule.coe_subtype] using h.symm
  refine ⟨?_, fun hli ↦ ?_⟩
  · rintro ⟨hind, hdisj⟩
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at hc
    set x₀ : V := ∑ i, c (Sum.inl i) • (b₀ i : V)
    set x₁ : V := ∑ i, c (Sum.inr (Sum.inl i)) • (b₁ i : V)
    set x₂ : V := ∑ i, c (Sum.inr (Sum.inr i)) • (b₂ i : V)
    have hx₀ : x₀ ∈ W₀ := Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (b₀ i).2
    have hx₁ : x₁ ∈ W₁ := Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (b₁ i).2
    have hx₂ : x₂ ∈ W₂ := Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (b₂ i).2
    have hfx₂ : f x₂ ∈ W₂.map f := Submodule.mem_map_of_mem hx₂
    have hsum : x₀ + x₁ + f x₂ = 0 := by
      simpa [v, x₀, x₁, x₂, map_sum, map_smul, add_assoc] using hc
    have hzero := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero ![W₀, W₁, W₂.map f]).1 hind
      Finset.univ ![x₀, x₁, f x₂]
      (fun i _ ↦ by fin_cases i <;> simpa using ‹_›)
      (by simpa [Fin.sum_univ_three, add_assoc] using hsum)
    have hx₀0 : x₀ = 0 := hzero 0 (Finset.mem_univ _)
    have hx₁0 : x₁ = 0 := hzero 1 (Finset.mem_univ _)
    have hfx₂0 : f x₂ = 0 := hzero 2 (Finset.mem_univ _)
    have hx₂0 : x₂ = 0 := by
      have hmem : x₂ ∈ LinearMap.ker f ⊓ W₂ := ⟨LinearMap.mem_ker.2 hfx₂0, hx₂⟩
      rwa [hdisj.eq_bot, Submodule.mem_bot] at hmem
    rintro (i | i | i)
    · exact Fintype.linearIndependent_iff.1 (hbli W₀) _ hx₀0 i
    · exact Fintype.linearIndependent_iff.1 (hbli W₁) _ hx₁0 i
    · exact Fintype.linearIndependent_iff.1 (hbli W₂) _ hx₂0 i
  · have hcomb := Fintype.linearIndependent_iff.1 hli
    have hdisj : Disjoint (LinearMap.ker f) W₂ := by
      rw [Submodule.disjoint_def]
      intro w hwker hw₂
      let c₂ := b₂.equivFun ⟨w, hw₂⟩
      have hw_eq : w = ∑ i, c₂ i • (b₂ i : V) := by simpa [c₂] using hexp W₂ .id ⟨w, hw₂⟩
      have hzero_sum : ∑ k,
          (Sum.elim (fun _ ↦ (0 : K)) (Sum.elim (fun _ ↦ (0 : K)) c₂) k) • v k = 0 := by
        rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
        simp only [Sum.elim_inl, Sum.elim_inr, zero_smul, Finset.sum_const_zero, zero_add, v]
        rw [← hexp W₂ f ⟨w, hw₂⟩, LinearMap.mem_ker.1 hwker]
      have hc₂0 : ∀ i, c₂ i = 0 := fun i ↦ hcomb _ hzero_sum (Sum.inr (Sum.inr i))
      rw [hw_eq]
      simp [hc₂0]
    refine ⟨?_, hdisj⟩
    rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
    intro s u hu hsum
    let w : Fin 3 → V := fun i ↦ if i ∈ s then u i else 0
    have hw_mem (i : Fin 3) : w i ∈ (![W₀, W₁, W₂.map f] : Fin 3 → Submodule K V) i := by
      by_cases hi : i ∈ s
      · simpa [w, hi] using hu i hi
      · simp [w, hi]
    have hw_sum : w 0 + w 1 + w 2 = 0 := by
      have hsum_w : ∑ i : Fin 3, w i = ∑ i ∈ s, u i := by
        rw [← Finset.sum_filter]
        have hfilt : Finset.filter (fun i : Fin 3 ↦ i ∈ s) Finset.univ = s := by
          simp_all
        rw [hfilt]
      simpa [Fin.sum_univ_three, add_assoc] using hsum_w.trans hsum
    obtain ⟨w₂, hw₂, hfw₂⟩ := Submodule.mem_map.1 (hw_mem 2)
    let c₀ := b₀.equivFun ⟨w 0, hw_mem 0⟩
    let c₁ := b₁.equivFun ⟨w 1, hw_mem 1⟩
    let c₂ := b₂.equivFun ⟨w₂, hw₂⟩
    have hw0_eq : w 0 = ∑ i, c₀ i • (b₀ i : V) := by
      simpa [c₀] using hexp W₀ .id ⟨w 0, hw_mem 0⟩
    have hw1_eq : w 1 = ∑ i, c₁ i • (b₁ i : V) := by
      simpa [c₁] using hexp W₁ .id ⟨w 1, hw_mem 1⟩
    have hw2_eq : w 2 = ∑ i, c₂ i • f (b₂ i : V) := hfw₂ ▸ hexp W₂ f ⟨w₂, hw₂⟩
    have hzero_sum : ∑ k, (Sum.elim c₀ (Sum.elim c₁ c₂) k) • v k = 0 := by
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr, v, ← hw0_eq, ← hw1_eq, ← hw2_eq]
      simpa [add_assoc] using hw_sum
    have hc₀0 : ∀ j, c₀ j = 0 := fun j ↦ hcomb _ hzero_sum (Sum.inl j)
    have hc₁0 : ∀ j, c₁ j = 0 := fun j ↦ hcomb _ hzero_sum (Sum.inr (Sum.inl j))
    have hc₂0 : ∀ j, c₂ j = 0 := fun j ↦ hcomb _ hzero_sum (Sum.inr (Sum.inr j))
    have hw0_zero : w 0 = 0 := by rw [hw0_eq]; simp [hc₀0]
    have hw1_zero : w 1 = 0 := by rw [hw1_eq]; simp [hc₁0]
    have hw2_zero : w 2 = 0 := by rw [hw2_eq]; simp [hc₂0]
    intro i hi
    have hwi : w i = u i := by simp [w, hi]
    rw [← hwi]
    fin_cases i
    · exact hw0_zero
    · exact hw1_zero
    · exact hw2_zero

/-- **Zariski openness of three-subspace direct-sum transversality on `GL(V)`.** For a
finite-dimensional `K`-vector space `V` and subspaces `W₀, W₁, W₂ ≤ V`, the set of invertible
endomorphisms `f : Module.End K V` (`IsUnit f`, equivalently `f.det ≠ 0`) such that
`iSupIndep ![W₀, W₁, W₂.map f]` is open in `Module.zariskiTopology K (Module.End K V)`. -/
theorem isOpen_zariski_isUnit_and_iSupIndep_three (W₀ W₁ W₂ : Submodule K V) :
    @IsOpen (Module.End K V) (zariskiTopology K (Module.End K V))
      {f : Module.End K V | IsUnit f ∧ iSupIndep ![W₀, W₁, W₂.map f]} := by
  classical
  let _ : TopologicalSpace (Module.End K V) := zariskiTopology K (Module.End K V)
  let bV := Module.finBasis K V
  let n := Module.finrank K V
  let eMat : Matrix (Fin n) (Fin n) K ≃ₗ[K] (Fin n × Fin n → K) :=
    { toFun := fun A p ↦ A p.1 p.2
      invFun := fun g i j ↦ g (i, j)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let eEnd : Module.End K V ≃ₗ[K] (Fin n × Fin n → K) :=
    (LinearMap.toMatrix bV bV).trans eMat
  let bEnd : Module.Basis (Fin n × Fin n) K (Module.End K V) := Module.Basis.ofEquivFun eEnd
  have hbEnd_apply (f : Module.End K V) (i j : Fin n) :
      bEnd.equivFun f (i, j) = LinearMap.toMatrix bV bV f i j := rfl
  -- Polynomial determinant for `IsUnit f`.
  let pDet : MvPolynomial (Fin n × Fin n) K :=
    (Matrix.of fun i j : Fin n ↦ MvPolynomial.X (i, j)).det
  have hpDet (f : Module.End K V) :
      MvPolynomial.eval (bEnd.equivFun f) pDet = f.det := by
    rw [← LinearMap.det_toMatrix bV f, RingHom.map_det]
    congr 1
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
      MvPolynomial.eval_X, hbEnd_apply]
  have hDetOpen : IsOpen {f : Module.End K V | IsUnit f} := by
    have heq : {f : Module.End K V | IsUnit f} =
        {f : Module.End K V | MvPolynomial.eval (bEnd.equivFun f) pDet ≠ 0} := by
      ext f
      rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, hpDet, LinearMap.isUnit_iff_isUnit_det,
        isUnit_iff_ne_zero]
    rw [heq]
    exact isOpen_zariski_principal bEnd pDet
  -- Concatenated basis row matrix in coordinates `bV` as a polynomial matrix in `f`.
  let b₀ := Module.finBasis K W₀
  let b₁ := Module.finBasis K W₁
  let b₂ := Module.finBasis K W₂
  let κ := Fin (Module.finrank K W₀) ⊕ (Fin (Module.finrank K W₁) ⊕ Fin (Module.finrank K W₂))
  let Mpoly : Matrix κ (Fin n) (MvPolynomial (Fin n × Fin n) K) :=
    Matrix.of fun k j ↦
      match k with
      | Sum.inl i => MvPolynomial.C (bV.equivFun (b₀ i : V) j)
      | Sum.inr (Sum.inl i) => MvPolynomial.C (bV.equivFun (b₁ i : V) j)
      | Sum.inr (Sum.inr i) =>
          ∑ l : Fin n, MvPolynomial.X (j, l) * MvPolynomial.C (bV.equivFun (b₂ i : V) l)
  let M (f : Module.End K V) : Matrix κ (Fin n) K :=
    Mpoly.map (MvPolynomial.eval (bEnd.equivFun f))
  have hM_row (f : Module.End K V) (k : κ) :
      (M f).row k =
        bV.equivFun (Sum.elim (fun i ↦ (b₀ i : V))
          (Sum.elim (fun i ↦ (b₁ i : V)) (fun i ↦ f (b₂ i : V))) k) := by
    ext j
    rcases k with i | i | i
    · simp [M, Mpoly]
    · simp [M, Mpoly]
    · simp only [M, Mpoly, Matrix.row_apply, Matrix.map_apply, Matrix.of_apply,
        map_sum, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C, Sum.elim_inr, hbEnd_apply]
      have hmul := LinearMap.toMatrix_mulVec_repr bV bV f (b₂ i : V)
      have hcoord := congrFun hmul j
      simpa [Matrix.mulVec, dotProduct, bV.equivFun_apply] using hcoord
  have hM_li (f : Module.End K V) :
      LinearIndependent K (M f).row ↔
        (iSupIndep ![W₀, W₁, W₂.map f] ∧ Disjoint (LinearMap.ker f) W₂) := by
    rw [iSupIndep_three_and_disjoint_ker_iff_linearIndependent_concat]
    have hrow : (M f).row =
        bV.equivFun ∘ (Sum.elim (fun i ↦ (b₀ i : V))
          (Sum.elim (fun i ↦ (b₁ i : V)) (fun i ↦ f (b₂ i : V)))) :=
      funext (hM_row f)
    rw [hrow]
    exact bV.equivFun.toLinearMap.linearIndependent_iff bV.equivFun.ker
  have hMinorOpen : IsOpen {f : Module.End K V |
      iSupIndep ![W₀, W₁, W₂.map f] ∧ Disjoint (LinearMap.ker f) W₂} := by
    have heq : {f : Module.End K V |
        iSupIndep ![W₀, W₁, W₂.map f] ∧ Disjoint (LinearMap.ker f) W₂} =
        ⋃ e : κ ↪ Fin n,
          {f : Module.End K V | MvPolynomial.eval (bEnd.equivFun f)
            ((Mpoly.submatrix id e).det) ≠ 0} := by
      ext f
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, ← hM_li f,
        Matrix.linearIndependent_row_iff_exists_det_submatrix_ne_zero]
      refine exists_congr fun e ↦ ?_
      rw [RingHom.map_det]
      rfl
    rw [heq]
    exact isOpen_iUnion fun e ↦ isOpen_zariski_principal bEnd (Mpoly.submatrix id e).det
  have hEq : {f : Module.End K V | IsUnit f ∧ iSupIndep ![W₀, W₁, W₂.map f]} =
      {f : Module.End K V | IsUnit f} ∩
        {f : Module.End K V |
          iSupIndep ![W₀, W₁, W₂.map f] ∧ Disjoint (LinearMap.ker f) W₂} := by
    ext f
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
    refine ⟨fun ⟨hu, hind⟩ ↦ ⟨hu, hind, ?_⟩, fun ⟨hu, hind, _⟩ ↦ ⟨hu, hind⟩⟩
    have hker : LinearMap.ker f = ⊥ := by
      rw [LinearMap.ker_eq_bot]
      have hdet : IsUnit f.det := (LinearMap.isUnit_iff_isUnit_det f).1 hu
      exact fun x y hxy ↦ (LinearMap.equivOfIsUnitDet hdet).injective (by simpa using hxy)
    rw [hker]
    exact disjoint_bot_left
  rw [hEq]
  exact hDetOpen.inter hMinorOpen

/-- **Polynomial-minor witness for three-subspace direct-sum transversality.** Let `V` be a
finite-dimensional `K`-vector space with basis `b : Module.Basis ι K V`, let `W₀, W₁, W₂ ≤ V` be
subspaces, and let `M : Matrix ι ι (MvPolynomial σ K)` be a polynomial matrix family. If at some
parameter `x₀ : σ → K` the specialized endomorphism `A(x₀)` satisfies both
`iSupIndep ![W₀, W₁, W₂.map (A x₀)]` and `Disjoint (LinearMap.ker (A x₀)) W₂`, then there exists a
nonzero polynomial `h : MvPolynomial σ K` with `eval x₀ h ≠ 0` such that every `x : σ → K` with
`eval x h ≠ 0` satisfies `iSupIndep ![W₀, W₁, W₂.map (A x)]` and
`Disjoint (LinearMap.ker (A x)) W₂`. -/
theorem exists_poly_iSupIndep_three {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K V) (W₀ W₁ W₂ : Submodule K V)
    (M : Matrix ι ι (MvPolynomial σ K)) {x₀ : σ → K}
    (hind : iSupIndep ![W₀, W₁, W₂.map (Matrix.toLin b b (M.map (MvPolynomial.eval x₀)))])
    (hdisj : Disjoint (LinearMap.ker (Matrix.toLin b b (M.map (MvPolynomial.eval x₀)))) W₂) :
    ∃ h : MvPolynomial σ K, MvPolynomial.eval x₀ h ≠ 0 ∧
      ∀ x : σ → K, MvPolynomial.eval x h ≠ 0 →
        iSupIndep ![W₀, W₁, W₂.map (Matrix.toLin b b (M.map (MvPolynomial.eval x)))] ∧
          Disjoint (LinearMap.ker (Matrix.toLin b b (M.map (MvPolynomial.eval x)))) W₂ := by
  classical
  let b₀ := Module.finBasis K W₀
  let b₁ := Module.finBasis K W₁
  let b₂ := Module.finBasis K W₂
  let κ := Fin (Module.finrank K W₀) ⊕ (Fin (Module.finrank K W₁) ⊕ Fin (Module.finrank K W₂))
  let Bpoly : Matrix κ ι (MvPolynomial σ K) :=
    Matrix.of fun k j ↦
      match k with
      | Sum.inl i => MvPolynomial.C (b.equivFun (b₀ i : V) j)
      | Sum.inr (Sum.inl i) => MvPolynomial.C (b.equivFun (b₁ i : V) j)
      | Sum.inr (Sum.inr i) => ∑ l : ι, M j l * MvPolynomial.C (b.equivFun (b₂ i : V) l)
  let B (x : σ → K) : Matrix κ ι K := Bpoly.map (MvPolynomial.eval x)
  have hB_row (x : σ → K) (k : κ) :
      (B x).row k =
        b.equivFun (Sum.elim (fun i ↦ (b₀ i : V))
          (Sum.elim (fun i ↦ (b₁ i : V))
            (fun i ↦ Matrix.toLin b b (M.map (MvPolynomial.eval x)) (b₂ i : V))) k) := by
    ext j
    rcases k with i | i | i
    · simp [B, Bpoly]
    · simp [B, Bpoly]
    · simp only [B, Bpoly, Matrix.row_apply, Matrix.map_apply, Matrix.of_apply,
        map_sum, map_mul, MvPolynomial.eval_C, Sum.elim_inr]
      have hmul := LinearMap.toMatrix_mulVec_repr b b
        (Matrix.toLin b b (M.map (MvPolynomial.eval x))) (b₂ i : V)
      rw [LinearMap.toMatrix_toLin] at hmul
      have hcoord := congrFun hmul j
      simpa [Matrix.mulVec, dotProduct, b.equivFun_apply] using hcoord
  have hB_li (x : σ → K) :
      LinearIndependent K (B x).row ↔
        (iSupIndep ![W₀, W₁, W₂.map (Matrix.toLin b b (M.map (MvPolynomial.eval x)))] ∧
          Disjoint (LinearMap.ker (Matrix.toLin b b (M.map (MvPolynomial.eval x)))) W₂) := by
    rw [iSupIndep_three_and_disjoint_ker_iff_linearIndependent_concat]
    have hrow : (B x).row =
        b.equivFun ∘ (Sum.elim (fun i ↦ (b₀ i : V))
          (Sum.elim (fun i ↦ (b₁ i : V))
            (fun i ↦ Matrix.toLin b b (M.map (MvPolynomial.eval x)) (b₂ i : V)))) :=
      funext (hB_row x)
    rw [hrow]
    exact b.equivFun.toLinearMap.linearIndependent_iff b.equivFun.ker
  have hli₀ : LinearIndependent K (B x₀).row := (hB_li x₀).2 ⟨hind, hdisj⟩
  obtain ⟨e, he⟩ := Matrix.linearIndependent_row_iff_exists_det_submatrix_ne_zero.1 hli₀
  refine ⟨(Bpoly.submatrix id e).det, ?_, fun x hx ↦ (hB_li x).1 ?_⟩
  · rw [RingHom.map_det]
    exact he
  · exact Matrix.linearIndependent_row_iff_exists_det_submatrix_ne_zero.2
      ⟨e, by rwa [RingHom.map_det] at hx⟩

end Transversality

end Module
