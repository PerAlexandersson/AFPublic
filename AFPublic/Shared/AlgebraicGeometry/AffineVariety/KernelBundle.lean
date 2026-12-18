/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.Topology.NoetherianSpace.Decomposition
import Mathlib.Algebra.BigOperators.Field
import AFPublic.Shared.AlgebraicGeometry.AffineVariety.BorelOrbit
public import AFPublic.Shared.AlgebraicGeometry.AffineVariety.AffineZariski
import AFPublic.Shared.LinearAlgebra.Matrix.RankMinors

/-!
# Constant-Rank Kernel Bundles and Poset Upper Semicontinuity

Adapted from PaperLib `PaperLib/AlgebraicGeometry/Variety/KernelBundle.lean`, commit
`73c76b4` (google-deepmind/formal-papers, Apache-2.0); changes: imports rewritten,
sharpness witnesses removed, rank-minor helpers replaced by AF/P1 lemmas, `omega` replaced
by `lia`. This supplies the generic-value and incidence layer for companion §prelim,
DW Theorems 2.7 and 2.19.

This module develops four interconnected tools for families of linear maps over classical affine
varieties (`AlgebraicGeometry.affineZariskiTopology`):

1. **Poset upper semicontinuity and generic minima on irreducible spaces**: for `f : X → P`
   into a preorder (or partial order) `P`, `IsUpperSemicontinuousPoset f` requires every upper
   superlevel `f ⁻¹' Set.Ici p` to be closed. On an irreducible subset `U ⊆ X` whose image `f '' U`
   is finite, `f` attains a unique minimum value `genericMinValue f U` on a nonempty relatively open
   subset of `U`, and this generic minimum is antitone with respect to closure inclusion
   (`U ⊆ closure V → genericMinValue f V ≤ genericMinValue f U`).
2. **Matrix rank lower semicontinuity and kernel nullity upper semicontinuity**: for a matrix
   `P : τ₁ → τ₂ → MvPolynomial σ K` of polynomials over a field `K`, the bounded-rank locus
   `{x | (evalMatrix P x).rank ≤ r}` is Zariski closed (cut out by all `(r + 1) × (r + 1)` minors),
   the strict lower-bound locus `{x | r < (evalMatrix P x).rank}` is Zariski open, and the kernel
   dimension `x ↦ Module.finrank K (LinearMap.ker (evalMatrix P x).mulVecLin)` is poset upper
   semicontinuous in `affineZariskiTopology K σ`.
3. **Affine-space product irreducibility**: over an infinite field `K`, if `B ⊆ σ → K` is Zariski
   irreducible, then its cylinder `{p : σ ⊕ τ → K | p ∘ Sum.inl ∈ B}` is Zariski irreducible in
   `affineZariskiTopology K (σ ⊕ τ)`.
4. **Constant-rank kernel bundles and irreducibility (Le Potier, Prop. 1.7.2)**: if
   `evalMatrix P x` has constant rank `r` on a base `B ⊆ σ → K`, then around every `x₀ ∈ B` the
   incidence locus `kernelBundleSet P B = {p | p ∘ Sum.inl ∈ B ∧ evalMatrix P (p ∘ Sum.inl) *ᵥ
   (p ∘ Sum.inr) = 0}` admits a regular rational local trivialization on a basic open `{Δ ≠ 0}` via
   Cramer's rule on an invertible `r × r` minor. Consequently, over an infinite field `K`, whenever
   `B` is Zariski irreducible and `evalMatrix P` has constant rank on `B`, `kernelBundleSet P B` is
   Zariski irreducible.

## Main declarations

* Poset upper semicontinuity: `AlgebraicGeometry.IsUpperSemicontinuousPoset`,
  `isUpperSemicontinuousPoset_def`, `isUpperSemicontinuousPoset_iff`,
  `IsUpperSemicontinuousPoset.comp_continuous`, `IsUpperSemicontinuousPoset.prodMk`,
  `IsUpperSemicontinuousPoset.restrict`, `exists_unique_min_of_isUpperSemicontinuousPoset`,
  `isOpen_inter_eq_min_of_isUpperSemicontinuousPoset`, `genericMinValue`, `genericMinValue_spec`,
  `genericMinValue_mem_image`, `genericMinValue_le`, `exists_mem_eq_genericMinValue`,
  `genericMinValue_eq_of_mem_of_le`, `genericMinValue_anti_of_subset_closure`,
  `genericMinValue_eq_of_closure_eq`.
* Matrix rank and nullity semicontinuity: `AlgebraicGeometry.evalMatrix`, `evalMatrix_def`,
  `evalMatrix_apply`, `isClosed_affineZariski_rank_le`, `isOpen_affineZariski_lt_rank`,
  `isUpperSemicontinuousPoset_finrank_ker`.
* Affine-space cylinder irreducibility:
  `AlgebraicGeometry.isIrreducible_affineZariski_sum_preimage`.
* Constant-rank kernel bundles: `AlgebraicGeometry.kernelBundleSet`, `kernelBundleSet_def`,
  `mem_kernelBundleSet_iff`, `exists_local_trivialization_kernelBundleSet`,
  `isIrreducible_affineZariski_kernelBundleSet`.
-/

@[expose] public section

open Set

namespace AlgebraicGeometry

/-! ### Poset upper semicontinuity and generic minimum on irreducible spaces -/

section PosetUpperSemicontinuity

/-- A function `f : X → P` from a topological space into a preorder is *poset upper semicontinuous*
if every upper superlevel set `{x | p ≤ f x} = f ⁻¹' Set.Ici p` is closed in `X`. -/
def IsUpperSemicontinuousPoset {X P : Type*} [TopologicalSpace X] [Preorder P] (f : X → P) : Prop :=
  ∀ p : P, IsClosed (f ⁻¹' Set.Ici p)

theorem isUpperSemicontinuousPoset_def {X P : Type*} [TopologicalSpace X] [Preorder P]
    (f : X → P) :
    IsUpperSemicontinuousPoset f = ∀ p : P, IsClosed (f ⁻¹' Set.Ici p) := rfl

@[simp, grind =]
theorem isUpperSemicontinuousPoset_iff {X P : Type*} [TopologicalSpace X] [Preorder P]
    {f : X → P} :
    IsUpperSemicontinuousPoset f ↔ ∀ p : P, IsClosed (f ⁻¹' Set.Ici p) := Iff.rfl

/-- Precomposing a poset upper semicontinuous map with a continuous map remains poset upper
semicontinuous. -/
theorem IsUpperSemicontinuousPoset.comp_continuous {X Y P : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [Preorder P] {f : Y → P} {g : X → Y}
    (hf : IsUpperSemicontinuousPoset f) (hg : Continuous g) :
    IsUpperSemicontinuousPoset (f ∘ g) := fun p ↦
  (hf p).preimage hg

/-- The product pairing `x ↦ (f x, g x)` of two poset upper semicontinuous functions into preorders
`P` and `Q` is poset upper semicontinuous into `P × Q`. -/
theorem IsUpperSemicontinuousPoset.prodMk {X P Q : Type*}
    [TopologicalSpace X] [Preorder P] [Preorder Q] {f : X → P} {g : X → Q}
    (hf : IsUpperSemicontinuousPoset f) (hg : IsUpperSemicontinuousPoset g) :
    IsUpperSemicontinuousPoset (fun x ↦ (f x, g x)) := by
  intro ⟨p, q⟩
  have hpre : (fun x ↦ (f x, g x)) ⁻¹' Set.Ici (p, q) = (f ⁻¹' Set.Ici p) ∩ (g ⁻¹' Set.Ici q) := by
    ext x
    simp [Prod.le_def]
  rw [hpre]
  exact (hf p).inter (hg q)

/-- Restricting a poset upper semicontinuous function to any subset `S : Set X` (with the subspace
topology) preserves poset upper semicontinuity. -/
theorem IsUpperSemicontinuousPoset.restrict {X P : Type*} [TopologicalSpace X] [Preorder P]
    {f : X → P} (hf : IsUpperSemicontinuousPoset f) (S : Set X) :
    IsUpperSemicontinuousPoset (fun x : S ↦ f x.1) :=
  hf.comp_continuous continuous_subtype_val

/-- On an irreducible subset `U ⊆ X`, any poset upper semicontinuous function `f : X → P` into a
partial order with finite image `f '' U` attains a unique minimum value `p₀ ∈ f '' U` satisfying
`∀ x ∈ U, p₀ ≤ f x`. -/
theorem exists_unique_min_of_isUpperSemicontinuousPoset {X P : Type*}
    [TopologicalSpace X] [PartialOrder P] {U : Set X} (hU : IsIrreducible U)
    {f : X → P} (hf : IsUpperSemicontinuousPoset f) (hfin : (f '' U).Finite) :
    ∃! p₀ : P, p₀ ∈ f '' U ∧ ∀ x ∈ U, p₀ ≤ f x := by
  let _ : Finite (f '' U) := hfin.to_subtype
  have hcov : U ⊆ ⋃ p : f '' U, f ⁻¹' Set.Ici p.1 := fun x hx ↦
    Set.mem_iUnion.2 ⟨⟨f x, x, hx, rfl⟩, le_rfl⟩
  obtain ⟨p₀, hsub⟩ := hU.exists_subset_of_subset_iUnion (fun p : f '' U ↦ hf p.1) hcov
  refine ⟨p₀.1, ⟨p₀.2, fun x hx ↦ hsub hx⟩, ?_⟩
  rintro p₁ ⟨⟨x₁, hx₁, rfl⟩, hp₁_le⟩
  obtain ⟨x₀, hx₀, heq⟩ := p₀.2
  exact le_antisymm (heq ▸ hp₁_le x₀ hx₀) (hsub hx₁)

/-- On any subset `U ⊆ X`, if a poset upper semicontinuous function `f : X → P` into a partial order
has finite image `f '' U` and attains a minimum `p₀ ∈ f '' U` satisfying `∀ x ∈ U, p₀ ≤ f x`, then
the minimum locus `{x ∈ U | f x = p₀}` is nonempty and relatively open in `U`. -/
theorem isOpen_inter_eq_min_of_isUpperSemicontinuousPoset {X P : Type*}
    [TopologicalSpace X] [PartialOrder P] {U : Set X}
    {f : X → P} (hf : IsUpperSemicontinuousPoset f) (hfin : (f '' U).Finite)
    {p₀ : P} (hp₀_mem : p₀ ∈ f '' U) (hp₀_le : ∀ x ∈ U, p₀ ≤ f x) :
    (∃ W : Set X, IsOpen W ∧ {x ∈ U | f x = p₀} = U ∩ W) ∧
      {x ∈ U | f x = p₀}.Nonempty := by
  have hSfin : (f '' U \ {p₀}).Finite := hfin.sdiff
  let Z : Set X := ⋃ p ∈ f '' U \ {p₀}, f ⁻¹' Set.Ici p
  have hZ_closed : IsClosed Z := hSfin.isClosed_biUnion fun p _ ↦ hf p
  refine ⟨⟨Zᶜ, hZ_closed.isOpen_compl, ?_⟩, ?_⟩
  · ext x
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff, Z, Set.mem_iUnion,
      Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_preimage, Set.mem_Ici, not_exists]
    refine ⟨fun ⟨hxU, hfx⟩ ↦ ⟨hxU, fun p ⟨⟨y, hyU, hfy⟩, hpne⟩ hple ↦ ?_⟩,
      fun ⟨hxU, hnot⟩ ↦ ⟨hxU, ?_⟩⟩
    · grind
    · by_contra hne
      exact hnot (f x) ⟨Set.mem_image_of_mem f hxU, hne⟩ le_rfl
  · obtain ⟨x₀, hx₀, rfl⟩ := hp₀_mem
    exact ⟨x₀, hx₀, rfl⟩

/-- The unique generic minimum value attained by a poset upper semicontinuous function `f : X → P`
with finite image on an irreducible subset `U ⊆ X`. -/
noncomputable def genericMinValue {X P : Type*} [TopologicalSpace X] [PartialOrder P]
    (f : X → P) (U : Set X) (hU : IsIrreducible U)
    (hf : IsUpperSemicontinuousPoset f) (hfin : (f '' U).Finite) : P :=
  Classical.choose (exists_unique_min_of_isUpperSemicontinuousPoset hU hf hfin).exists

/-- Specification of `genericMinValue`: it lies in `f '' U` and is a lower bound for `f` on `U`. -/
theorem genericMinValue_spec {X P : Type*} [TopologicalSpace X] [PartialOrder P]
    {f : X → P} {U : Set X} (hU : IsIrreducible U)
    (hf : IsUpperSemicontinuousPoset f) (hfin : (f '' U).Finite) :
    genericMinValue f U hU hf hfin ∈ f '' U ∧
      ∀ x ∈ U, genericMinValue f U hU hf hfin ≤ f x :=
  Classical.choose_spec (exists_unique_min_of_isUpperSemicontinuousPoset hU hf hfin).exists

/-- `genericMinValue f U hU hf hfin` is attained on `U`. -/
theorem genericMinValue_mem_image {X P : Type*} [TopologicalSpace X] [PartialOrder P]
    {f : X → P} {U : Set X} (hU : IsIrreducible U)
    (hf : IsUpperSemicontinuousPoset f) (hfin : (f '' U).Finite) :
    genericMinValue f U hU hf hfin ∈ f '' U :=
  (genericMinValue_spec hU hf hfin).1

/-- `genericMinValue f U hU hf hfin` is bounded above by `f x` for every `x ∈ U`. -/
theorem genericMinValue_le {X P : Type*} [TopologicalSpace X] [PartialOrder P]
    {f : X → P} {U : Set X} (hU : IsIrreducible U)
    (hf : IsUpperSemicontinuousPoset f) (hfin : (f '' U).Finite) {x : X} (hx : x ∈ U) :
    genericMinValue f U hU hf hfin ≤ f x :=
  (genericMinValue_spec hU hf hfin).2 x hx

/-- There exists a point `x ∈ U` where `f x = genericMinValue f U hU hf hfin`. -/
theorem exists_mem_eq_genericMinValue {X P : Type*} [TopologicalSpace X] [PartialOrder P]
    {f : X → P} {U : Set X} (hU : IsIrreducible U)
    (hf : IsUpperSemicontinuousPoset f) (hfin : (f '' U).Finite) :
    ∃ x ∈ U, f x = genericMinValue f U hU hf hfin :=
  genericMinValue_mem_image hU hf hfin

/-- Uniqueness characterization of `genericMinValue`: any `p ∈ f '' U` that lower-bounds `f` on `U`
equals `genericMinValue f U hU hf hfin`. -/
theorem genericMinValue_eq_of_mem_of_le {X P : Type*} [TopologicalSpace X] [PartialOrder P]
    {f : X → P} {U : Set X} (hU : IsIrreducible U)
    (hf : IsUpperSemicontinuousPoset f) (hfin : (f '' U).Finite)
    {p : P} (hp_mem : p ∈ f '' U) (hp_le : ∀ x ∈ U, p ≤ f x) :
    genericMinValue f U hU hf hfin = p :=
  (exists_unique_min_of_isUpperSemicontinuousPoset hU hf hfin).unique
    (genericMinValue_spec hU hf hfin) ⟨hp_mem, hp_le⟩

/-- Antitonicity of `genericMinValue` with respect to closure inclusion: if `U ⊆ closure V`, then
`genericMinValue f V ≤ genericMinValue f U`. -/
theorem genericMinValue_anti_of_subset_closure {X P : Type*} [TopologicalSpace X] [PartialOrder P]
    {f : X → P} {U V : Set X} (hU : IsIrreducible U) (hV : IsIrreducible V)
    (hf : IsUpperSemicontinuousPoset f) (hfinU : (f '' U).Finite) (hfinV : (f '' V).Finite)
    (hsub : U ⊆ closure V) :
    genericMinValue f V hV hf hfinV ≤ genericMinValue f U hU hf hfinU := by
  set pV := genericMinValue f V hV hf hfinV
  have hV_sub : V ⊆ f ⁻¹' Set.Ici pV := fun y hy ↦ genericMinValue_le hV hf hfinV hy
  have hcl_sub : closure V ⊆ f ⁻¹' Set.Ici pV := closure_minimal hV_sub (hf pV)
  obtain ⟨x, hxU, hfx⟩ := exists_mem_eq_genericMinValue hU hf hfinU
  have hx_mem : x ∈ f ⁻¹' Set.Ici pV := hcl_sub (hsub hxU)
  simpa [hfx] using hx_mem

/-- Two irreducible subsets with the same closure have the same generic minimum value under any
poset upper semicontinuous function with finite images. -/
theorem genericMinValue_eq_of_closure_eq {X P : Type*} [TopologicalSpace X] [PartialOrder P]
    {f : X → P} {U V : Set X} (hU : IsIrreducible U) (hV : IsIrreducible V)
    (hf : IsUpperSemicontinuousPoset f) (hfinU : (f '' U).Finite) (hfinV : (f '' V).Finite)
    (hcl : closure U = closure V) :
    genericMinValue f U hU hf hfinU = genericMinValue f V hV hf hfinV :=
  le_antisymm
    (genericMinValue_anti_of_subset_closure hV hU hf hfinV hfinU (hcl ▸ subset_closure))
    (genericMinValue_anti_of_subset_closure hU hV hf hfinU hfinV (hcl.symm ▸ subset_closure))

end PosetUpperSemicontinuity

/-! ### Matrix rank lower semicontinuity and kernel nullity upper semicontinuity -/

section MatrixRankSemicontinuity

/-- Evaluation of a matrix `P : τ₁ → τ₂ → MvPolynomial σ K` of multivariate polynomials at a point
`x : σ → K`, yielding a matrix `Matrix τ₁ τ₂ K`. -/
def evalMatrix {K σ τ₁ τ₂ : Type*} [CommSemiring K]
    (P : τ₁ → τ₂ → MvPolynomial σ K) (x : σ → K) : Matrix τ₁ τ₂ K :=
  Matrix.of fun i j ↦ MvPolynomial.eval x (P i j)

theorem evalMatrix_def {K σ τ₁ τ₂ : Type*} [CommSemiring K]
    (P : τ₁ → τ₂ → MvPolynomial σ K) (x : σ → K) :
    evalMatrix P x = Matrix.of fun i j ↦ MvPolynomial.eval x (P i j) := rfl

@[simp, grind =]
theorem evalMatrix_apply {K σ τ₁ τ₂ : Type*} [CommSemiring K]
    (P : τ₁ → τ₂ → MvPolynomial σ K) (x : σ → K) (i : τ₁) (j : τ₂) :
    evalMatrix P x i j = MvPolynomial.eval x (P i j) := rfl

/-- Over a field `K`, a matrix `M : Matrix τ₁ τ₂ K` has rank at least `k` if and only if some
`k × k` submatrix `M.submatrix f g` has nonzero determinant. -/
private lemma exists_submatrix_det_ne_zero_of_le_rank {K τ₁ τ₂ : Type*} [Field K]
    [Finite τ₁] [Fintype τ₂] (M : Matrix τ₁ τ₂ K) {k : ℕ} (hk : k ≤ M.rank) :
    ∃ (f : Fin k → τ₁) (g : Fin k → τ₂), (M.submatrix f g).det ≠ 0 := by
  obtain ⟨f, g, hdet⟩ := Matrix.le_rank_iff_exists_det_submatrix_ne_zero.1 hk
  exact ⟨f, g, hdet⟩

/-- Over a field `K`, a matrix `M : Matrix τ₁ τ₂ K` has rank at most `r` if and only if every
`(r + 1) × (r + 1)` submatrix of `M` has determinant zero. -/
private lemma rank_le_iff_forall_submatrix_det_eq_zero {K τ₁ τ₂ : Type*} [Field K]
    [Finite τ₁] [Fintype τ₂] (M : Matrix τ₁ τ₂ K) (r : ℕ) :
    M.rank ≤ r ↔ ∀ (f : Fin (r + 1) → τ₁) (g : Fin (r + 1) → τ₂), (M.submatrix f g).det = 0 := by
  refine ⟨fun h f g ↦ ?_, fun h ↦ ?_⟩
  · by_contra hdet
    have heq := Matrix.rank_of_det_ne_zero hdet
    have hle := Matrix.rank_submatrix_le M f g
    simp only [Fintype.card_fin] at heq
    lia
  · exact Matrix.rank_le_iff_forall_det_submatrix_eq_zero.2 (fun f g ↦ h f g)

/-- For any polynomial matrix `P : τ₁ → τ₂ → MvPolynomial σ K` over a field `K` and any `r : ℕ`,
the bounded-rank locus `{x | (evalMatrix P x).rank ≤ r}` is closed in `affineZariskiTopology K σ`
(being the common zero locus of all `(r + 1) × (r + 1)` minors of `P`). -/
theorem isClosed_affineZariski_rank_le {K σ τ₁ τ₂ : Type*} [Field K]
    [Finite τ₁] [Fintype τ₂] (P : τ₁ → τ₂ → MvPolynomial σ K) (r : ℕ) :
    @IsClosed (σ → K) (affineZariskiTopology K σ) {x : σ → K | (evalMatrix P x).rank ≤ r} := by
  let Mpoly : Matrix τ₁ τ₂ (MvPolynomial σ K) := Matrix.of P
  let minors : Set (MvPolynomial σ K) :=
    {q | ∃ (f : Fin (r + 1) → τ₁) (g : Fin (r + 1) → τ₂), q = (Mpoly.submatrix f g).det}
  refine isClosed_affineZariski_iff.2 ⟨Ideal.span minors, ?_⟩
  ext x
  rw [MvPolynomial.zeroLocus_span, Set.mem_ofPred_eq, Set.mem_ofPred_eq,
    rank_le_iff_forall_submatrix_det_eq_zero]
  have heval_det (f : Fin (r + 1) → τ₁) (g : Fin (r + 1) → τ₂) :
      MvPolynomial.aeval x (Mpoly.submatrix f g).det = ((evalMatrix P x).submatrix f g).det := by
    change (MvPolynomial.eval x) (Mpoly.submatrix f g).det = _
    rw [RingHom.map_det]
    rfl
  constructor
  · grind
  · grind

/-- For any polynomial matrix `P : τ₁ → τ₂ → MvPolynomial σ K` over a field `K` and any `r : ℕ`,
the strict lower-bound locus `{x | r < (evalMatrix P x).rank}` is open in
`affineZariskiTopology K σ`. -/
theorem isOpen_affineZariski_lt_rank {K σ τ₁ τ₂ : Type*} [Field K]
    [Finite τ₁] [Fintype τ₂] (P : τ₁ → τ₂ → MvPolynomial σ K) (r : ℕ) :
    @IsOpen (σ → K) (affineZariskiTopology K σ) {x : σ → K | r < (evalMatrix P x).rank} := by
  let _ : TopologicalSpace (σ → K) := affineZariskiTopology K σ
  have hcompl : {x : σ → K | r < (evalMatrix P x).rank} =
      {x : σ → K | (evalMatrix P x).rank ≤ r}ᶜ := by
    ext x
    simp [not_le]
  rw [hcompl]
  exact (isClosed_affineZariski_rank_le P r).isOpen_compl

/-- For any polynomial matrix `P : τ₁ → τ₂ → MvPolynomial σ K` over a field `K`, the kernel
dimension `x ↦ Module.finrank K (LinearMap.ker (evalMatrix P x).mulVecLin)` is poset upper
semicontinuous with respect to `affineZariskiTopology K σ`. -/
theorem isUpperSemicontinuousPoset_finrank_ker {K σ τ₁ τ₂ : Type*} [Field K]
    [Finite τ₁] [Fintype τ₂] (P : τ₁ → τ₂ → MvPolynomial σ K) :
    @IsUpperSemicontinuousPoset (σ → K) ℕ (affineZariskiTopology K σ) _
      (fun x ↦ Module.finrank K (LinearMap.ker (evalMatrix P x).mulVecLin)) := by
  let _ : TopologicalSpace (σ → K) := affineZariskiTopology K σ
  intro k
  by_cases hk : k ≤ Fintype.card τ₂
  · have hpre : (fun x ↦ Module.finrank K (LinearMap.ker (evalMatrix P x).mulVecLin)) ⁻¹'
        Set.Ici k = {x : σ → K | (evalMatrix P x).rank ≤ Fintype.card τ₂ - k} := by
      ext x
      have hrk := LinearMap.finrank_range_add_finrank_ker (evalMatrix P x).mulVecLin
      rw [Module.finrank_fintype_fun_eq_card] at hrk
      change k ≤ Module.finrank K (LinearMap.ker (evalMatrix P x).mulVecLin) ↔
        Module.finrank K (LinearMap.range (evalMatrix P x).mulVecLin) ≤ Fintype.card τ₂ - k
      lia
    rw [hpre]
    exact isClosed_affineZariski_rank_le P (Fintype.card τ₂ - k)
  · have hempty : (fun x ↦ Module.finrank K (LinearMap.ker (evalMatrix P x).mulVecLin)) ⁻¹'
        Set.Ici k = ∅ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_empty_iff_false, iff_false]
      have hle : Module.finrank K (LinearMap.ker (evalMatrix P x).mulVecLin) ≤ Fintype.card τ₂ := by
        simpa [Module.finrank_fintype_fun_eq_card] using
          Submodule.finrank_le (LinearMap.ker (evalMatrix P x).mulVecLin)
      lia
    rw [hempty]
    exact isClosed_empty

end MatrixRankSemicontinuity

/-! ### Affine-space product irreducibility -/

section AffineCylinderIrreducibility

/-- Evaluation identity linking `MvPolynomial.sumAlgEquiv K τ σ` to evaluation at `p`. -/
private lemma eval_sumAlgEquiv_map {K σ τ : Type*} [Field K]
    (p : σ ⊕ τ → K) (f : MvPolynomial (σ ⊕ τ) K) :
    MvPolynomial.aeval p f =
      MvPolynomial.eval (p ∘ Sum.inr)
        (MvPolynomial.map (MvPolynomial.eval (p ∘ Sum.inl))
          (MvPolynomial.sumAlgEquiv K τ σ (MvPolynomial.rename (Equiv.sumComm σ τ) f))) := by
  let φ : MvPolynomial (σ ⊕ τ) K →+* K :=
    (MvPolynomial.eval (p ∘ Sum.inr)).comp
      ((MvPolynomial.map (MvPolynomial.eval (p ∘ Sum.inl))).comp
        ((MvPolynomial.sumAlgEquiv K τ σ).toRingHom.comp
          (MvPolynomial.rename (Equiv.sumComm σ τ)).toRingHom))
  have hcomp : (MvPolynomial.aeval p).toRingHom = φ := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [φ, MvPolynomial.sumAlgEquiv_C_inl]
    · rintro (s | t)
      · simp [φ, MvPolynomial.sumAlgEquiv_X_inr]
      · simp [φ, MvPolynomial.sumAlgEquiv_X_inl]
  exact RingHom.congr_fun hcomp f

/-- Over an infinite field `K`, if `B ⊆ σ → K` is Zariski irreducible, then the affine cylinder
`{p : σ ⊕ τ → K | p ∘ Sum.inl ∈ B}` is Zariski irreducible in `affineZariskiTopology K (σ ⊕ τ)`. -/
theorem isIrreducible_affineZariski_sum_preimage {K σ τ : Type*} [Field K] [Infinite K]
    {B : Set (σ → K)} (hB : @IsIrreducible (σ → K) (affineZariskiTopology K σ) B) :
    @IsIrreducible (σ ⊕ τ → K) (affineZariskiTopology K (σ ⊕ τ))
      {p : σ ⊕ τ → K | p ∘ Sum.inl ∈ B} := by
  let S : Set (σ ⊕ τ → K) := {p : σ ⊕ τ → K | p ∘ Sum.inl ∈ B}
  let e : MvPolynomial (σ ⊕ τ) K ≃ₐ[K] MvPolynomial τ (MvPolynomial σ K) :=
    (MvPolynomial.renameEquiv K (Equiv.sumComm σ τ)).trans (MvPolynomial.sumAlgEquiv K τ σ)
  let IB : Ideal (MvPolynomial σ K) := MvPolynomial.vanishingIdeal K B
  have hIB_prime : IB.IsPrime := isIrreducible_affineZariski_iff_isPrime_vanishingIdeal.1 hB
  let ψ : MvPolynomial (σ ⊕ τ) K →+* MvPolynomial τ (MvPolynomial σ K ⧸ IB) :=
    (MvPolynomial.map (Ideal.Quotient.mk IB)).comp e.toRingHom
  have hker : MvPolynomial.vanishingIdeal K S = RingHom.ker ψ := by
    ext f
    rw [MvPolynomial.mem_vanishingIdeal_iff, RingHom.mem_ker]
    refine ⟨fun hf ↦ ?_, ?_⟩
    · ext m
      change Ideal.Quotient.mk IB ((e f).coeff m) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      intro x hxB
      have hvan_tau : MvPolynomial.map (MvPolynomial.eval x) (e f) ∈
          MvPolynomial.vanishingIdeal K (Set.univ : Set (τ → K)) := by
        intro y _
        have hmem : Sum.elim x y ∈ S := by
          change Sum.elim x y ∘ Sum.inl ∈ B
          simpa using hxB
        have h0 := hf (Sum.elim x y) hmem
        have hev := eval_sumAlgEquiv_map (Sum.elim x y) f
        have hinl : (Sum.elim x y) ∘ Sum.inl = x := by ext s; rfl
        have hinr : (Sum.elim x y) ∘ Sum.inr = y := by ext t; rfl
        rw [hinl, hinr] at hev
        change MvPolynomial.eval y (MvPolynomial.map (MvPolynomial.eval x) (e f)) = 0
        have hef : e f = MvPolynomial.sumAlgEquiv K τ σ
            (MvPolynomial.rename (Equiv.sumComm σ τ) f) := rfl
        rw [hef, ← hev]
        exact h0
      rw [MvPolynomial.vanishingIdeal_univ, Ideal.mem_bot] at hvan_tau
      have hcoeff := congrArg (fun g : MvPolynomial τ K ↦ g.coeff m) hvan_tau
      simpa [MvPolynomial.coeff_map, MvPolynomial.aeval_def] using hcoeff
    · intro hψ p hpS
      rw [eval_sumAlgEquiv_map p f]
      have hmap0 : MvPolynomial.map (MvPolynomial.eval (p ∘ Sum.inl)) (e f) = 0 := by
        ext m
        rw [MvPolynomial.coeff_map]
        have hm0 : Ideal.Quotient.mk IB ((e f).coeff m) = 0 := by
          have := congrArg (fun g : MvPolynomial τ (MvPolynomial σ K ⧸ IB) ↦ g.coeff m) hψ
          simpa [ψ, MvPolynomial.coeff_map] using this
        have hmemIB : (e f).coeff m ∈ IB := Ideal.Quotient.eq_zero_iff_mem.1 hm0
        simpa [MvPolynomial.aeval_def] using hmemIB (p ∘ Sum.inl) hpS
      change MvPolynomial.eval (p ∘ Sum.inr)
        (MvPolynomial.map (MvPolynomial.eval (p ∘ Sum.inl)) (e f)) = 0
      rw [hmap0, map_zero]
  rw [isIrreducible_affineZariski_iff_isPrime_vanishingIdeal, hker]
  have : IsDomain (MvPolynomial σ K ⧸ IB) := Ideal.Quotient.isDomain IB
  exact RingHom.ker_isPrime ψ

end AffineCylinderIrreducibility

/-! ### Constant-rank kernel bundles and irreducibility -/

section KernelBundle

/-- The incidence locus (total space) of the kernel family of a polynomial matrix
`P : τ₁ → τ₂ → MvPolynomial σ K` over a base set `B ⊆ σ → K`: pairs `(x, v) ∈ (σ ⊕ τ₂) → K`
with `x ∈ B` and `(evalMatrix P x) *ᵥ v = 0`. -/
def kernelBundleSet {K σ τ₁ τ₂ : Type*} [CommSemiring K] [Fintype τ₂]
    (P : τ₁ → τ₂ → MvPolynomial σ K) (B : Set (σ → K)) : Set (σ ⊕ τ₂ → K) :=
  {p | p ∘ Sum.inl ∈ B ∧ (evalMatrix P (p ∘ Sum.inl)).mulVec (p ∘ Sum.inr) = 0}

theorem kernelBundleSet_def {K σ τ₁ τ₂ : Type*} [CommSemiring K] [Fintype τ₂]
    (P : τ₁ → τ₂ → MvPolynomial σ K) (B : Set (σ → K)) :
    kernelBundleSet P B =
      {p | p ∘ Sum.inl ∈ B ∧ (evalMatrix P (p ∘ Sum.inl)).mulVec (p ∘ Sum.inr) = 0} := rfl

@[simp, grind =]
theorem mem_kernelBundleSet_iff {K σ τ₁ τ₂ : Type*} [CommSemiring K] [Fintype τ₂]
    {P : τ₁ → τ₂ → MvPolynomial σ K} {B : Set (σ → K)} {p : σ ⊕ τ₂ → K} :
    p ∈ kernelBundleSet P B ↔
      p ∘ Sum.inl ∈ B ∧ (evalMatrix P (p ∘ Sum.inl)).mulVec (p ∘ Sum.inr) = 0 := Iff.rfl

/-- If an `r × r` submatrix `M.submatrix f g` of a rank-`r` matrix `M` over a field has nonzero
determinant, then `M *ᵥ v = 0` iff the `r` pivot rows indexed by `f` annihilate `v`. -/
private lemma mulVec_eq_zero_iff_submatrix_rows {K τ₁ τ₂ : Type*} [Field K]
    [Finite τ₁] [Fintype τ₂] {M : Matrix τ₁ τ₂ K} {r : ℕ} (hrank : M.rank = r)
    {f : Fin r → τ₁} {g : Fin r → τ₂} (hdet : (M.submatrix f g).det ≠ 0) (v : τ₂ → K) :
    M.mulVec v = 0 ↔ ∀ i : Fin r, ∑ j : τ₂, M (f i) j * v j = 0 := by
  classical
  refine ⟨?_, fun hrows ↦ ?_⟩
  · intro hv i; simpa [Matrix.mulVec, dotProduct] using congrFun hv (f i)
  · have hf_ind : LinearIndependent K (fun i : Fin r ↦ M.row (f i)) := by
      rw [Fintype.linearIndependent_iff]; intro c hc
      have hcol : Matrix.vecMul c (M.submatrix f g) = 0 := by
        ext b
        simpa [Matrix.vecMul, dotProduct, Finset.sum_apply, Matrix.row, Matrix.submatrix_apply]
          using congrFun hc (g b)
      by_contra hne; push Not at hne; obtain ⟨a, ha⟩ := hne
      exact hdet (Matrix.exists_vecMul_eq_zero_iff.1 ⟨c, fun h0 ↦ ha (congrFun h0 a), hcol⟩)
    let S_f : Submodule K (τ₂ → K) := Submodule.span K (Set.range fun i : Fin r ↦ M.row (f i))
    let S_all : Submodule K (τ₂ → K) := Submodule.span K (Set.range M.row)
    have hle : S_f ≤ S_all := Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨f i, rfl⟩)
    have hfin_eq : Module.finrank K S_f = Module.finrank K S_all := by
      rw [finrank_span_eq_card hf_ind, Fintype.card_fin, ← Matrix.rank_eq_finrank_span_row, hrank]
    have hSf_eq : S_f = S_all := Submodule.eq_of_le_of_finrank_eq hle hfin_eq
    ext i₀
    have hi₀_mem : M.row i₀ ∈ S_f := hSf_eq ▸ Submodule.subset_span ⟨i₀, rfl⟩
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hi₀_mem
    obtain ⟨c, hc⟩ := hi₀_mem
    change ∑ j : τ₂, M i₀ j * v j = 0
    have hrow_eq (j : τ₂) : M i₀ j = ∑ i ∈ c.support, c i * M (f i) j := by
      simpa [Finsupp.sum, Finset.sum_apply, Matrix.row] using congrFun hc.symm j
    calc ∑ j : τ₂, M i₀ j * v j
        = ∑ j : τ₂, (∑ i ∈ c.support, c i * M (f i) j) * v j :=
          Finset.sum_congr rfl fun j _ ↦ by rw [hrow_eq j]
      _ = ∑ i ∈ c.support, c i * (∑ j : τ₂, M (f i) j * v j) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]; exact Finset.sum_comm
      _ = 0 := Finset.sum_eq_zero fun i _ ↦ by rw [hrows i, mul_zero]

/-- Cramer-rule row identity: multiplying `A` by its adjugate recovers `A.det` on the diagonal. -/
private lemma sum_mul_adjugate_mul_eq_det {K α : Type*} [Field K] [Fintype α] {r : ℕ}
    (A : Matrix (Fin r) (Fin r) K) (B : Fin r → α → K) (w : α → K) (i₀ : Fin r) :
    ∑ a : Fin r, A i₀ a *
      (-(∑ k : α, (∑ i : Fin r, A.adjugate a i * B i k) * w k)) =
      -(∑ k : α, B i₀ k * w k) * A.det := by
  have hA_mul_adj : A * A.adjugate = A.det • (1 : Matrix (Fin r) (Fin r) K) :=
    Matrix.mul_adjugate A
  have hswap :
      ∑ a : Fin r, A i₀ a * (-(∑ k : α, (∑ i : Fin r, A.adjugate a i * B i k) * w k)) =
      -(∑ k : α, (∑ i : Fin r, (∑ a : Fin r, A i₀ a * A.adjugate a i) * B i k) * w k) := by
    simp_rw [mul_neg, Finset.sum_neg_distrib]; congr 1
    simp_rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Finset.sum_comm]
  rw [hswap, neg_mul, neg_inj, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hinner : ∑ i : Fin r, (∑ a : Fin r, A i₀ a * A.adjugate a i) * B i k = A.det * B i₀ k := by
    have hdot (i : Fin r) : ∑ a : Fin r, A i₀ a * A.adjugate a i =
        if i₀ = i then A.det else 0 := by
      simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hA_mul_adj i₀) i
    simp_rw [hdot, ite_mul, zero_mul]
    rw [Finset.sum_eq_single i₀]
    · simp
    · intro i _ hi; simp [Ne.symm hi]
    · intro hi; exact (hi (Finset.mem_univ i₀)).elim
  rw [hinner]; ring

/-- Cramer-rule left-inverse identity: multiplying `A.adjugate` into `A * v_piv = -B * v_free`
recovers `v_piv a * A.det`. -/
private lemma adjugate_recover_pivot {K α : Type*} [Field K] [Fintype α] {r : ℕ}
    (A : Matrix (Fin r) (Fin r) K) (B : Fin r → α → K) (vp : Fin r → K) (vf : α → K)
    (hrow : ∀ i : Fin r, ∑ b : Fin r, A i b * vp b = -(∑ k : α, B i k * vf k))
    (a : Fin r) :
    -(∑ k : α, (∑ i : Fin r, A.adjugate a i * B i k) * vf k) = vp a * A.det := by
  have hadj_mul : A.adjugate * A = A.det • (1 : Matrix (Fin r) (Fin r) K) := Matrix.adjugate_mul A
  have hswap :
      -(∑ k : α, (∑ i : Fin r, A.adjugate a i * B i k) * vf k) =
      ∑ i : Fin r, A.adjugate a i * (∑ b : Fin r, A i b * vp b) := by
    simp_rw [hrow, mul_neg, Finset.sum_neg_distrib]; congr 1
    simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]; exact Finset.sum_comm
  rw [hswap]
  calc ∑ i : Fin r, A.adjugate a i * (∑ b : Fin r, A i b * vp b)
      = ∑ b : Fin r, (∑ i : Fin r, A.adjugate a i * A i b) * vp b := by
        simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]; exact Finset.sum_comm
    _ = ∑ b : Fin r, (if a = b then A.det else 0) * vp b := by
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        simpa [Matrix.mul_apply, Matrix.one_apply] using
          congrArg (· * vp b) (congrFun (congrFun hadj_mul a) b)
    _ = vp a * A.det := by
        simp_rw [ite_mul, zero_mul]
        rw [Finset.sum_eq_single a]
        · simp [mul_comm]
        · intro b _ hb; simp [Ne.symm hb]
        · intro ha; exact (ha (Finset.mem_univ a)).elim

/-- Abstract Cramer-rule bijection helper: any map `trivMap` satisfying the free-coordinate and
pivot-coordinate Cramer formulas on `{Δ ≠ 0}` is a bijection onto the open kernel-bundle chart. -/
private lemma kernelBundleSet_bijOn_of_cramer {K σ τ₁ τ₂ : Type*} [Field K]
    [Finite τ₁] [Fintype τ₂] [DecidableEq τ₂]
    (P : τ₁ → τ₂ → MvPolynomial σ K) (B : Set (σ → K)) (r : ℕ)
    (hrank : ∀ x ∈ B, (evalMatrix P x).rank = r)
    (f : Fin r → τ₁) (g : Fin r → τ₂) (hg_inj : Function.Injective g) (Δ : MvPolynomial σ K)
    (heval_Δ : ∀ x, MvPolynomial.eval x Δ = ((evalMatrix P x).submatrix f g).det)
    (freeCols : Finset τ₂) (hfree_eq : freeCols = Finset.univ \ Finset.univ.image g)
    (trivMap : (σ ⊕ {j // j ∈ freeCols} → K) → (σ ⊕ τ₂ → K))
    (htriv_inl : ∀ q, trivMap q ∘ Sum.inl = q ∘ Sum.inl)
    (htriv_free : ∀ q, MvPolynomial.eval (q ∘ Sum.inl) Δ ≠ 0 →
      ∀ k : {j // j ∈ freeCols}, trivMap q (Sum.inr k.1) = q (Sum.inr k))
    (htriv_pivot : ∀ q (a : Fin r), trivMap q (Sum.inr (g a)) =
      -(∑ k : {j // j ∈ freeCols},
        (∑ i : Fin r, (((evalMatrix P (q ∘ Sum.inl)).submatrix f g).adjugate a i) *
          evalMatrix P (q ∘ Sum.inl) (f i) k.1) * q (Sum.inr k)) /
        MvPolynomial.eval (q ∘ Sum.inl) Δ) :
    let invMap : (σ ⊕ τ₂ → K) → (σ ⊕ {j // j ∈ freeCols} → K) := fun p ↦
      Sum.elim (p ∘ Sum.inl) (fun k ↦ p (Sum.inr k.1))
    Set.BijOn trivMap
      {q : σ ⊕ {j // j ∈ freeCols} → K |
        q ∘ Sum.inl ∈ B ∧ MvPolynomial.eval (q ∘ Sum.inl) Δ ≠ 0}
      {p ∈ kernelBundleSet P B | MvPolynomial.eval (p ∘ Sum.inl) Δ ≠ 0} ∧
    (∀ q, q ∘ Sum.inl ∈ B → MvPolynomial.eval (q ∘ Sum.inl) Δ ≠ 0 →
      invMap (trivMap q) = q) ∧
    (∀ p ∈ kernelBundleSet P B, MvPolynomial.eval (p ∘ Sum.inl) Δ ≠ 0 →
      trivMap (invMap p) = p) := by
  dsimp only
  let pivotCols : Finset τ₂ := Finset.univ.image g
  let invMap : (σ ⊕ τ₂ → K) → (σ ⊕ {j // j ∈ freeCols} → K) := fun p ↦
    Sum.elim (p ∘ Sum.inl) (fun k ↦ p (Sum.inr k.1))
  have hpart : (Finset.univ : Finset τ₂) = pivotCols ∪ freeCols := by
    ext j; simp [hfree_eq, pivotCols]
  have hdisj : Disjoint pivotCols freeCols := by
    rw [hfree_eq]; exact Finset.disjoint_sdiff
  have hleft_inv : ∀ q, q ∘ Sum.inl ∈ B → MvPolynomial.eval (q ∘ Sum.inl) Δ ≠ 0 →
      invMap (trivMap q) = q := fun q _ hΔ ↦ by
    ext (s | k)
    · exact congrFun (htriv_inl q) s
    · simpa [invMap] using htriv_free q hΔ k
  have hmaps : ∀ q, q ∘ Sum.inl ∈ B → MvPolynomial.eval (q ∘ Sum.inl) Δ ≠ 0 →
      trivMap q ∈ {p ∈ kernelBundleSet P B | MvPolynomial.eval (p ∘ Sum.inl) Δ ≠ 0} := by
    intro q hqB hΔ
    let x := q ∘ Sum.inl; let M : Matrix τ₁ τ₂ K := evalMatrix P x
    let A : Matrix (Fin r) (Fin r) K := M.submatrix f g
    have hΔ_eq : MvPolynomial.eval x Δ = A.det := heval_Δ x
    have hA_det : A.det ≠ 0 := hΔ_eq ▸ hΔ
    refine ⟨⟨by rwa [htriv_inl], ?_⟩, by rwa [htriv_inl]⟩
    rw [htriv_inl]
    change M.mulVec (trivMap q ∘ Sum.inr) = 0
    rw [mulVec_eq_zero_iff_submatrix_rows (hrank x hqB) hA_det]
    intro i₀
    change ∑ j : τ₂, M (f i₀) j * trivMap q (Sum.inr j) = 0
    rw [hpart, Finset.sum_union hdisj, Finset.sum_image (fun a _ b _ hab ↦ hg_inj hab)]
    have hfree_sum : ∑ j ∈ freeCols, M (f i₀) j * trivMap q (Sum.inr j) =
        ∑ k : {j // j ∈ freeCols}, M (f i₀) k.1 * q (Sum.inr k) := by
      rw [← Finset.sum_coe_sort freeCols]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [htriv_free q hΔ k]
    rw [hfree_sum]
    have hterm (a : Fin r) : M (f i₀) (g a) * trivMap q (Sum.inr (g a)) =
        (A i₀ a * -(∑ k : {j // j ∈ freeCols},
          (∑ i : Fin r, A.adjugate a i * M (f i) k.1) * q (Sum.inr k))) / A.det := by
      rw [htriv_pivot q a, hΔ_eq, mul_div_assoc]; rfl
    rw [Finset.sum_congr rfl fun a _ ↦ hterm a, ← Finset.sum_div,
      sum_mul_adjugate_mul_eq_det A (fun i k ↦ M (f i) k.1) (fun k ↦ q (Sum.inr k)) i₀,
      mul_div_cancel_right₀ _ hA_det, neg_add_cancel]
  have hright_inv : ∀ p ∈ kernelBundleSet P B, MvPolynomial.eval (p ∘ Sum.inl) Δ ≠ 0 →
      trivMap (invMap p) = p := by
    intro p hp hΔ
    let x := p ∘ Sum.inl; let M : Matrix τ₁ τ₂ K := evalMatrix P x
    let A : Matrix (Fin r) (Fin r) K := M.submatrix f g
    have hΔ_eq : MvPolynomial.eval x Δ = A.det := heval_Δ x
    have hA_det : A.det ≠ 0 := hΔ_eq ▸ hΔ
    ext (s | j)
    · exact congrFun (htriv_inl (invMap p)) s
    · by_cases hj : j ∈ pivotCols
      · obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 hj
        rw [htriv_pivot (invMap p) a]
        have hinl_inv : invMap p ∘ Sum.inl = x := rfl
        have hinr_inv (k : {j // j ∈ freeCols}) : invMap p (Sum.inr k) = p (Sum.inr k.1) := rfl
        simp_rw [hinl_inv, hinr_inv]
        rw [hΔ_eq, div_eq_iff hA_det]
        have hrow_split (i : Fin r) :
            ∑ b : Fin r, A i b * p (Sum.inr (g b)) =
              -(∑ k : {j // j ∈ freeCols}, M (f i) k.1 * p (Sum.inr k.1)) := by
          have h0 : ∑ l : τ₂, M (f i) l * p (Sum.inr l) = 0 := by
            simpa [M, x, evalMatrix_apply, Matrix.mulVec, dotProduct] using congrFun hp.2 (f i)
          rw [hpart, Finset.sum_union hdisj,
            Finset.sum_image (fun b₁ _ b₂ _ hb ↦ hg_inj hb), ← Finset.sum_coe_sort freeCols] at h0
          exact eq_neg_of_add_eq_zero_left h0
        have hrec := adjugate_recover_pivot A (fun i (k : {j // j ∈ freeCols}) ↦ M (f i) k.1)
          (fun b ↦ p (Sum.inr (g b))) (fun k ↦ p (Sum.inr k.1)) hrow_split a
        exact hrec
      · have hj_free : j ∈ freeCols := by
          rw [hfree_eq]; exact Finset.mem_sdiff.2 ⟨Finset.mem_univ j, hj⟩
        simpa [invMap] using htriv_free (invMap p) hΔ ⟨j, hj_free⟩
  refine ⟨⟨fun q hq ↦ hmaps q hq.1 hq.2, fun q₁ hq₁ q₂ hq₂ heq ↦ ?_, fun p ⟨hpK, hpΔ⟩ ↦
    ⟨invMap p, ⟨hpK.1, hpΔ⟩, hright_inv p hpK hpΔ⟩⟩, hleft_inv, hright_inv⟩
  rw [← hleft_inv q₁ hq₁.1 hq₁.2, heq, hleft_inv q₂ hq₂.1 hq₂.2]

/-- **Local trivialization of a constant-rank kernel bundle**: if `evalMatrix P x` has constant
rank `r` for all `x ∈ B`, then around any `x₀ ∈ B` there exist a polynomial `Δ` nonvanishing at
`x₀`, a set `freeCols` of `Fintype.card τ₂ - r` free columns, and numerator polynomials `num` such
that the regular rational map `trivMap` with denominator `Δ` maps
`{q | q ∘ inl ∈ B ∧ eval (q ∘ inl) Δ ≠ 0}` bijectively onto
`{p ∈ kernelBundleSet P B | eval (p ∘ inl) Δ ≠ 0}`, with inverse restricting to the base and
free coordinates. -/
theorem exists_local_trivialization_kernelBundleSet {K σ τ₁ τ₂ : Type*} [Field K]
    [Finite τ₁] [Fintype τ₂]
    (P : τ₁ → τ₂ → MvPolynomial σ K) (B : Set (σ → K)) (r : ℕ)
    (hrank : ∀ x ∈ B, (evalMatrix P x).rank = r) {x₀ : σ → K} (hx₀ : x₀ ∈ B) :
    ∃ (Δ : MvPolynomial σ K) (freeCols : Finset τ₂)
      (num : τ₂ → {j // j ∈ freeCols} → MvPolynomial σ K),
      MvPolynomial.eval x₀ Δ ≠ 0 ∧
      freeCols.card = Fintype.card τ₂ - r ∧
      let trivMap : (σ ⊕ {j // j ∈ freeCols} → K) → (σ ⊕ τ₂ → K) := fun q ↦
        Sum.elim (q ∘ Sum.inl) fun j ↦
          (∑ k : {j // j ∈ freeCols},
            MvPolynomial.eval (q ∘ Sum.inl) (num j k) * q (Sum.inr k)) /
            MvPolynomial.eval (q ∘ Sum.inl) Δ
      let invMap : (σ ⊕ τ₂ → K) → (σ ⊕ {j // j ∈ freeCols} → K) := fun p ↦
        Sum.elim (p ∘ Sum.inl) (fun k ↦ p (Sum.inr k.1))
      Set.BijOn trivMap
        {q : σ ⊕ {j // j ∈ freeCols} → K |
          q ∘ Sum.inl ∈ B ∧ MvPolynomial.eval (q ∘ Sum.inl) Δ ≠ 0}
        {p ∈ kernelBundleSet P B | MvPolynomial.eval (p ∘ Sum.inl) Δ ≠ 0} ∧
      (∀ q, q ∘ Sum.inl ∈ B → MvPolynomial.eval (q ∘ Sum.inl) Δ ≠ 0 →
        invMap (trivMap q) = q) ∧
      (∀ p ∈ kernelBundleSet P B, MvPolynomial.eval (p ∘ Sum.inl) Δ ≠ 0 →
        trivMap (invMap p) = p) := by
  classical
  obtain ⟨f, g, hdet_x₀⟩ :=
    exists_submatrix_det_ne_zero_of_le_rank (evalMatrix P x₀) (hrank x₀ hx₀).ge
  have hg_inj : Function.Injective g := fun a b hab ↦ by
    by_contra hne
    exact hdet_x₀ (Matrix.det_zero_of_column_eq hne fun i ↦ by simp [Matrix.submatrix_apply, hab])
  let pivotCols : Finset τ₂ := Finset.univ.image g
  let freeCols : Finset τ₂ := Finset.univ \ pivotCols
  have hpivot_card : pivotCols.card = r := by
    rw [Finset.card_image_of_injective _ hg_inj, Finset.card_fin]
  have hfree_card : freeCols.card = Fintype.card τ₂ - r := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hpivot_card]
  let Apoly : Matrix (Fin r) (Fin r) (MvPolynomial σ K) := (Matrix.of P).submatrix f g
  let Δ : MvPolynomial σ K := Apoly.det
  let AdjPoly : Matrix (Fin r) (Fin r) (MvPolynomial σ K) := Apoly.adjugate
  let num : τ₂ → {j // j ∈ freeCols} → MvPolynomial σ K := fun j k ↦
    if hj : j ∈ pivotCols then
      -∑ i : Fin r, AdjPoly (Finset.mem_image.1 hj).choose i * P (f i) k.1
    else
      if j = k.1 then Δ else 0
  have heval_Apoly (x : σ → K) :
      (MvPolynomial.eval x).mapMatrix Apoly = (evalMatrix P x).submatrix f g := by ext i j; rfl
  have heval_Δ (x : σ → K) : MvPolynomial.eval x Δ = ((evalMatrix P x).submatrix f g).det := by
    change (MvPolynomial.eval x) Apoly.det = _; rw [RingHom.map_det, heval_Apoly]
  have heval_Adj (x : σ → K) :
      (MvPolynomial.eval x).mapMatrix AdjPoly = ((evalMatrix P x).submatrix f g).adjugate := by
    rw [← heval_Apoly x, ← RingHom.map_adjugate]
  have hpivot_eq (a : Fin r) :
      (Finset.mem_image.1 (Finset.mem_image_of_mem g (Finset.mem_univ a))).choose = a :=
    hg_inj (Finset.mem_image.1 (Finset.mem_image_of_mem g (Finset.mem_univ a))).choose_spec.2
  refine ⟨Δ, freeCols, num, by rwa [heval_Δ], hfree_card, ?_⟩
  refine kernelBundleSet_bijOn_of_cramer P B r hrank f g hg_inj Δ heval_Δ freeCols rfl _
    (fun _ ↦ rfl) (fun q hΔ k ↦ ?_) (fun q a ↦ ?_)
  · have hnot : k.1 ∉ pivotCols := (Finset.mem_sdiff.1 k.2).2
    simp only [Sum.elim_inr]
    rw [Finset.sum_eq_single k]
    · simp [num, hnot, mul_div_cancel_left₀ _ hΔ]
    · intro l _ hlk; simp [num, hnot, show k.1 ≠ l.1 from fun h ↦ hlk (Subtype.ext h.symm)]
    · intro hk; exact (hk (Finset.mem_univ k)).elim
  · have hj : g a ∈ pivotCols := Finset.mem_image_of_mem g (Finset.mem_univ a)
    simp only [Sum.elim_inr, num, dite_eq_left hj, hpivot_eq a, map_neg, map_sum, map_mul,
      neg_mul, Finset.sum_neg_distrib]
    congr 2; refine Finset.sum_congr rfl fun k _ ↦ ?_; congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hadj : MvPolynomial.eval (q ∘ Sum.inl) (AdjPoly a i) =
        ((evalMatrix P (q ∘ Sum.inl)).submatrix f g).adjugate a i := by
      simpa using congrFun (congrFun (heval_Adj (q ∘ Sum.inl)) a) i
    rw [hadj]; rfl

/-- Topological helper: if a nonempty union `S = ⋃ i, U i` is covered by irreducible subsets `U i`
that are relatively open in `S` and pairwise intersect, then `S` is irreducible. -/
private lemma isIrreducible_of_open_cover_pairwise_inter {X ι : Type*} [TopologicalSpace X]
    [Nonempty ι] {S : Set X} {U W : ι → Set X}
    (hW_open : ∀ i, IsOpen (W i)) (hUW : ∀ i, U i = S ∩ W i)
    (hcov : S = ⋃ i, U i) (hirr : ∀ i, IsIrreducible (U i))
    (hinter : ∀ i j, (U i ∩ U j).Nonempty) :
    IsIrreducible S := by
  refine ⟨?_, fun O₁ O₂ hO₁ hO₂ hSO₁ hSO₂ ↦ ?_⟩
  · obtain ⟨i₀⟩ := ‹Nonempty ι›
    obtain ⟨x, hx⟩ := (hirr i₀).nonempty
    exact ⟨x, hcov ▸ Set.mem_iUnion.2 ⟨i₀, hx⟩⟩
  · obtain ⟨x₁, hx₁S, hx₁O₁⟩ := hSO₁
    obtain ⟨x₂, hx₂S, hx₂O₂⟩ := hSO₂
    rw [hcov] at hx₁S hx₂S
    obtain ⟨i, hx₁i⟩ := Set.mem_iUnion.1 hx₁S
    obtain ⟨j, hx₂j⟩ := Set.mem_iUnion.1 hx₂S
    -- Inside `U i`, the nonempty open sets `O₁` and `W j` intersect.
    obtain ⟨y, hyi, hyj⟩ := hinter i j
    have hyWj : y ∈ W j := (hUW j ▸ hyj).2
    obtain ⟨z, hzi, hzO₁, hzWj⟩ := (hirr i).isPreirreducible O₁ (W j) hO₁ (hW_open j)
      ⟨x₁, hx₁i, hx₁O₁⟩ ⟨y, hyi, hyWj⟩
    -- Now `z ∈ U j ∩ O₁`, so inside `U j`, the nonempty open sets `O₁` and `O₂` intersect.
    have hzS : z ∈ S := (hUW i ▸ hzi).1
    have hzj : z ∈ U j := (hUW j).symm ▸ ⟨hzS, hzWj⟩
    obtain ⟨w, hwj, hwO₁, hwO₂⟩ := (hirr j).isPreirreducible O₁ O₂ hO₁ hO₂
      ⟨z, hzj, hzO₁⟩ ⟨x₂, hx₂j, hx₂O₂⟩
    exact ⟨w, (hUW j ▸ hwj).1, hwO₁, hwO₂⟩

lemma isOpen_affineZariski_eval_ne_zero {K σ : Type*} [Field K] (q : MvPolynomial σ K) :
    @IsOpen (σ → K) (affineZariskiTopology K σ) {x : σ → K | MvPolynomial.eval x q ≠ 0} := by
  refine isOpen_affineZariski_iff.2 ⟨Ideal.span {q}, ?_⟩
  ext x
  simp [MvPolynomial.zeroLocus_span, MvPolynomial.aeval_def]

private lemma continuous_affineZariski_comp_inl {K σ τ : Type*} [Field K] :
    @Continuous (σ ⊕ τ → K) (σ → K)
      (affineZariskiTopology K (σ ⊕ τ)) (affineZariskiTopology K σ) (· ∘ Sum.inl) := by
  convert continuous_affineZariski_poly (K := K) (fun s : σ ↦ MvPolynomial.X (Sum.inl s)) using 1
  ext p s; simp

/-- **Irreducibility of constant-rank kernel bundles**: over an infinite field `K`, if
`B ⊆ σ → K` is Zariski irreducible and `evalMatrix P x` has constant rank `r` for all `x ∈ B`, then
the kernel bundle total space `kernelBundleSet P B` is Zariski irreducible in
`affineZariskiTopology K (σ ⊕ τ₂)`. -/
theorem isIrreducible_affineZariski_kernelBundleSet {K σ τ₁ τ₂ : Type*} [Field K] [Infinite K]
    [Finite τ₁] [Fintype τ₂]
    (P : τ₁ → τ₂ → MvPolynomial σ K) (B : Set (σ → K)) (r : ℕ)
    (hB : @IsIrreducible (σ → K) (affineZariskiTopology K σ) B)
    (hrank : ∀ x ∈ B, (evalMatrix P x).rank = r) :
    @IsIrreducible (σ ⊕ τ₂ → K) (affineZariskiTopology K (σ ⊕ τ₂)) (kernelBundleSet P B) := by
  classical
  let _ : TopologicalSpace (σ → K) := affineZariskiTopology K σ
  let _ : TopologicalSpace (σ ⊕ τ₂ → K) := affineZariskiTopology K (σ ⊕ τ₂)
  have htriv (x₀ : B) := exists_local_trivialization_kernelBundleSet P B r hrank x₀.2
  choose Δ freeCols num hΔ_x₀ _ hbij _ _ using htriv
  let W : B → Set (σ ⊕ τ₂ → K) := fun x₀ ↦ {p | MvPolynomial.eval (p ∘ Sum.inl) (Δ x₀) ≠ 0}
  let U : B → Set (σ ⊕ τ₂ → K) := fun x₀ ↦ kernelBundleSet P B ∩ W x₀
  have hW_open (x₀ : B) : IsOpen (W x₀) :=
    (isOpen_affineZariski_eval_ne_zero (Δ x₀)).preimage continuous_affineZariski_comp_inl
  have hcov : kernelBundleSet P B = ⋃ x₀ : B, U x₀ := by
    ext p
    simp only [Set.mem_iUnion, U, Set.mem_inter_iff]
    refine ⟨fun hp ↦ ⟨⟨p ∘ Sum.inl, hp.1⟩, hp, hΔ_x₀ ⟨p ∘ Sum.inl, hp.1⟩⟩, fun ⟨_, hp, _⟩ ↦ hp⟩
  have hU_irr (x₀ : B) : IsIrreducible (U x₀) := by
    let F := {j // j ∈ freeCols x₀}
    let cyl : Set (σ ⊕ F → K) := {q | q ∘ Sum.inl ∈ B}
    let Vopen : Set (σ ⊕ F → K) := {q | MvPolynomial.eval (q ∘ Sum.inl) (Δ x₀) ≠ 0}
    have hcyl_irr : @IsIrreducible (σ ⊕ F → K) (affineZariskiTopology K (σ ⊕ F)) cyl :=
      isIrreducible_affineZariski_sum_preimage hB
    have hVopen_open : @IsOpen (σ ⊕ F → K) (affineZariskiTopology K (σ ⊕ F)) Vopen :=
      let _ : TopologicalSpace (σ ⊕ F → K) := affineZariskiTopology K (σ ⊕ F)
      (isOpen_affineZariski_eval_ne_zero (Δ x₀)).preimage continuous_affineZariski_comp_inl
    have hdom_ne : (cyl ∩ Vopen).Nonempty := by
      refine ⟨Sum.elim x₀.1 (fun _ ↦ 0), ?_, ?_⟩
      · change Sum.elim x₀.1 (fun _ ↦ 0) ∘ Sum.inl ∈ B; exact x₀.2
      · change MvPolynomial.eval (Sum.elim x₀.1 (fun _ ↦ 0) ∘ Sum.inl) (Δ x₀) ≠ 0
        exact hΔ_x₀ x₀
    have hdom_irr : @IsIrreducible (σ ⊕ F → K) (affineZariskiTopology K (σ ⊕ F)) (cyl ∩ Vopen) :=
      isIrreducible_affineZariski_inter_open hcyl_irr hVopen_open hdom_ne
    let liftInl : MvPolynomial σ K →ₐ[K] MvPolynomial (σ ⊕ F) K :=
      MvPolynomial.rename Sum.inl
    let numPoly : σ ⊕ τ₂ → MvPolynomial (σ ⊕ F) K :=
      Sum.elim (fun s ↦ MvPolynomial.X (Sum.inl s)) fun j ↦
        ∑ k : F, liftInl (num x₀ j k) * MvPolynomial.X (Sum.inr k)
    let denPoly : σ ⊕ τ₂ → MvPolynomial (σ ⊕ F) K :=
      Sum.elim (fun _ ↦ 1) (fun _ ↦ liftInl (Δ x₀))
    have hden_ne : ∀ q ∈ cyl ∩ Vopen, ∀ idx : σ ⊕ τ₂,
        MvPolynomial.aeval q (denPoly idx) ≠ 0 := by
      rintro q ⟨_, hqΔ⟩ (s | j)
      · simp [denPoly]
      · change MvPolynomial.eval (q ∘ Sum.inl) (Δ x₀) ≠ 0 at hqΔ
        simpa [denPoly, liftInl, MvPolynomial.aeval_def, MvPolynomial.eval_rename] using hqΔ
    have hrat_irr := isIrreducible_affineZariski_image_rat numPoly denPoly hdom_irr hden_ne
    have himg_eq : (fun q idx ↦ MvPolynomial.aeval q (numPoly idx) /
        MvPolynomial.aeval q (denPoly idx)) '' (cyl ∩ Vopen) = U x₀ := by
      have hfn_eq : (fun q idx ↦ MvPolynomial.aeval q (numPoly idx) /
          MvPolynomial.aeval q (denPoly idx)) =
          (fun q ↦ Sum.elim (q ∘ Sum.inl) fun j ↦
            (∑ k : F, MvPolynomial.eval (q ∘ Sum.inl) (num x₀ j k) * q (Sum.inr k)) /
              MvPolynomial.eval (q ∘ Sum.inl) (Δ x₀)) := by
        ext q (s | j)
        · simp [numPoly, denPoly]
        · simp [numPoly, denPoly, liftInl, MvPolynomial.aeval_def, MvPolynomial.eval_rename]
      rw [hfn_eq]
      exact (hbij x₀).image_eq
    rwa [← himg_eq]
  have hinter (x₁ x₂ : B) : (U x₁ ∩ U x₂).Nonempty := by
    obtain ⟨x, hxB, hx₁, hx₂⟩ := hB.isPreirreducible _ _
      (isOpen_affineZariski_eval_ne_zero (Δ x₁)) (isOpen_affineZariski_eval_ne_zero (Δ x₂))
      ⟨x₁.1, x₁.2, hΔ_x₀ x₁⟩ ⟨x₂.1, x₂.2, hΔ_x₀ x₂⟩
    refine ⟨Sum.elim x (fun _ ↦ 0), ⟨⟨?_, ?_⟩, ?_⟩, ⟨⟨?_, ?_⟩, ?_⟩⟩
    · change Sum.elim x (fun _ ↦ 0) ∘ Sum.inl ∈ B; exact hxB
    · exact Matrix.mulVec_zero _
    · exact hx₁
    · change Sum.elim x (fun _ ↦ 0) ∘ Sum.inl ∈ B; exact hxB
    · exact Matrix.mulVec_zero _
    · exact hx₂
  have : Nonempty B := hB.nonempty.to_subtype
  exact isIrreducible_of_open_cover_pairwise_inter hW_open (fun _ ↦ rfl) hcov hU_irr hinter

end KernelBundle

end AlgebraicGeometry
