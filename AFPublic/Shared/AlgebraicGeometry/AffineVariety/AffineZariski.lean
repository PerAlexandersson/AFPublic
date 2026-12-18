/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Topology.Irreducible
public import Mathlib.Topology.Perfect
public import TauCeti.RingTheory.MvPolynomial.ZariskiClosure

import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.Algebra.Module.PerfectSpace
import TauCeti.Topology.NoetherianSpace.Decomposition

/-!
# Classical Affine Zariski Topology, Density, and Irreducible Components

Adapted from PaperLib `PaperLib/AlgebraicGeometry/Variety/AffineZariski.lean`, commit
`73c76b4` (google-deepmind/formal-papers, Apache-2.0); changes: imports rewritten,
sharpness witnesses and their real/finite-field imports removed; explicit subtype
preimage in the irreducible-components proof for Lean 4.35 elaboration.
This affine-space foundation supports companion §prelim and DW Theorem 2.7.

Built directly on `TauCeti`'s `MvPolynomial.zariskiClosure` and Mathlib's `MvPolynomial.zeroLocus`
and `MvPolynomial.vanishingIdeal`, this module endows `σ → K` (for an arbitrary ground field `K`
and arbitrary coordinate index type `σ`) with the classical affine Zariski topology
`AlgebraicGeometry.affineZariskiTopology K σ` as a non-instance `TopologicalSpace (σ → K)` so it
never collides with Euclidean or order topologies on `σ → ℝ`.

## Main declarations

* `MvPolynomial.zeroLocus_sup`, `MvPolynomial.zeroLocus_iSup`, `MvPolynomial.zeroLocus_sSup`,
  `MvPolynomial.zeroLocus_inf`, `MvPolynomial.zeroLocus_mul`, `MvPolynomial.vanishingIdeal_union`,
  `MvPolynomial.vanishingIdeal_iUnion`, `MvPolynomial.zariskiClosure_union`,
  `MvPolynomial.vanishingIdeal_univ`: lattice and product identities for polynomial zero loci and
  vanishing ideals over a field.
* `AlgebraicGeometry.affineZariskiTopology`: the classical affine Zariski topology on `σ → K`
  whose closed sets are `MvPolynomial.zeroLocus K I`, accompanied by `isClosed_affineZariski_iff`,
  `isClosed_affineZariski_iff_zariskiClosure`, `isClosed_affineZariski_zeroLocus`,
  `isOpen_affineZariski_iff`, `closure_affineZariski_eq_zariskiClosure`,
  `dense_affineZariski_iff_zariskiClosure_eq_univ`,
  `dense_affineZariski_of_vanishingIdeal_eq_bot`,
  `dense_affineZariski_iff_vanishingIdeal_eq_bot`, and `t1Space_affineZariski`.
* `MvPolynomial.vanishingIdeal_eq_bot_of_nonempty_interior`,
  `MvPolynomial.zariskiClosure_eq_univ_of_nonempty_interior`,
  `MvPolynomial.eval_eq_zero_of_eq_zero_on_nonempty_interior`,
  `MvPolynomial.eval_eq_of_eq_on_nonempty_interior`,
  `MvPolynomial.dense_affineZariski_of_nonempty_interior`: Zariski density of sets with nonempty
  interior in topological fields without isolated points (in particular `σ → ℝ`).
* `MvPolynomial.zariskiClosure_posOrthant_eq_univ`,
  `MvPolynomial.zariskiClosure_nonnegOrthant_eq_univ`,
  `MvPolynomial.dense_affineZariski_posOrthant`: Zariski density of the open positive and closed
  nonnegative orthants in ordered fields.
* `AlgebraicGeometry.isIrreducible_affineZariski_iff_isPrime_vanishingIdeal`,
  `AlgebraicGeometry.isIrreducible_affineZariski_of_zeroLocus_isPrime`,
  `AlgebraicGeometry.isClosed_affineZariski_submodule`,
  `AlgebraicGeometry.isIrreducible_affineZariski_submodule`: equivalence between Zariski
  irreducibility and primality of the vanishing ideal, and closedness/irreducibility of vector
  subspaces over infinite fields.
* `AlgebraicGeometry.affineZariskiIrreducibleComponents`,
  `AlgebraicGeometry.mem_affineZariskiIrreducibleComponents_iff`,
  `AlgebraicGeometry.affineZariskiIrreducibleComponents_eq_image_irreducibleComponents`,
  `AlgebraicGeometry.affineZariskiIrreducibleComponents_eq_range_of_cover`,
  `AlgebraicGeometry.irreducibleComponents_affineZariski_eq_range_of_cover`,
  `AlgebraicGeometry.affineZariskiIrreducibleComponents_of_isIrreducible`: maximal
  Zariski-irreducible subsets and exact component identification for finite incomparable covers.
-/

@[expose] public section

open Set

namespace MvPolynomial

/-! ### Lattice and product identities for polynomial zero loci -/

section ZeroLocusLattice

variable {k K σ : Type*} [Field k] [Field K] [Algebra k K]

/-- The zero locus of the supremum of two ideals is the intersection of their zero loci. -/
theorem zeroLocus_sup (I J : Ideal (MvPolynomial σ k)) :
    zeroLocus K (I ⊔ J) = zeroLocus K I ∩ zeroLocus K J :=
  zeroLocus_vanishingIdeal_galoisConnection.l_sup

/-- The zero locus of an indexed supremum of ideals is the intersection of their zero loci. -/
theorem zeroLocus_iSup {ι : Sort*} (I : ι → Ideal (MvPolynomial σ k)) :
    zeroLocus K (⨆ i, I i) = ⋂ i, zeroLocus K (I i) :=
  zeroLocus_vanishingIdeal_galoisConnection.l_iSup

/-- The zero locus of a set-indexed supremum of ideals is the intersection of their zero loci. -/
theorem zeroLocus_sSup (S : Set (Ideal (MvPolynomial σ k))) :
    zeroLocus K (sSup S) = ⋂ I ∈ S, zeroLocus K I :=
  zeroLocus_vanishingIdeal_galoisConnection.l_sSup

/-- The zero locus of the product of two ideals is the union of their zero loci. -/
theorem zeroLocus_mul (I J : Ideal (MvPolynomial σ k)) :
    zeroLocus K (I * J) = zeroLocus K I ∪ zeroLocus K J := by
  refine subset_antisymm ?_ ?_
  · intro x hx
    by_contra h
    rw [mem_union, not_or] at h
    simp only [mem_zeroLocus_iff, not_forall, exists_prop] at h
    obtain ⟨⟨p, hpI, hpx⟩, ⟨q, hqJ, hqx⟩⟩ := h
    have hpq : aeval x (p * q) = 0 := hx (p * q) (Ideal.mul_mem_mul hpI hqJ)
    rw [map_mul, mul_eq_zero] at hpq
    exact hpq.elim hpx hqx
  · rintro x (hx | hx)
    · exact zeroLocus_anti_mono Ideal.mul_le_left hx
    · exact zeroLocus_anti_mono Ideal.mul_le_right hx

/-- The zero locus of the intersection of two ideals is the union of their zero loci. -/
theorem zeroLocus_inf (I J : Ideal (MvPolynomial σ k)) :
    zeroLocus K (I ⊓ J) = zeroLocus K I ∪ zeroLocus K J :=
  subset_antisymm ((zeroLocus_anti_mono Ideal.mul_le_inf).trans_eq (zeroLocus_mul I J))
    (union_subset (zeroLocus_anti_mono inf_le_left) (zeroLocus_anti_mono inf_le_right))

/-- Over a field, the vanishing ideal of the union of two sets is the intersection of their
vanishing ideals. -/
theorem vanishingIdeal_union (S T : Set (σ → K)) :
    vanishingIdeal k (S ∪ T) = vanishingIdeal k S ⊓ vanishingIdeal k T :=
  zeroLocus_vanishingIdeal_galoisConnection.u_inf

/-- Over a field, the vanishing ideal of an indexed union of sets is the infimum of their vanishing
ideals. -/
theorem vanishingIdeal_iUnion {ι : Sort*} (S : ι → Set (σ → K)) :
    vanishingIdeal k (⋃ i, S i) = ⨅ i, vanishingIdeal k (S i) :=
  zeroLocus_vanishingIdeal_galoisConnection.u_iInf

/-- Zariski closure distributes over finite unions. -/
theorem zariskiClosure_union (S T : Set (σ → K)) :
    zariskiClosure k (S ∪ T) = zariskiClosure k S ∪ zariskiClosure k T := by
  simp only [zariskiClosure_apply, vanishingIdeal_union, zeroLocus_inf]

/-- Over an infinite field `K`, only the zero polynomial over `k` vanishes on the whole affine
space `σ → K`. -/
@[simp]
theorem vanishingIdeal_univ [Infinite K] :
    vanishingIdeal k (Set.univ : Set (σ → K)) = ⊥ := by
  simpa using vanishingIdeal_pi_eq_bot (k := k) (K := K) (s := fun _ : σ ↦ Set.univ)
    fun _ ↦ Set.infinite_univ

end ZeroLocusLattice

end MvPolynomial

/-! ### The classical affine Zariski topology on `σ → K` -/

namespace AlgebraicGeometry

open MvPolynomial

section Topology

variable (K σ : Type*) [Field K]

/-- The classical affine Zariski topology on `σ → K`, defined by declaring the zero loci
`MvPolynomial.zeroLocus K I` of ideals `I : Ideal (MvPolynomial σ K)` to be the closed sets.
This is intentionally not registered as a global `instance` to avoid colliding with Euclidean or
order topologies on `σ → ℝ`. -/
@[instance_reducible]
def affineZariskiTopology : TopologicalSpace (σ → K) :=
  TopologicalSpace.ofClosed
    {S : Set (σ → K) | ∃ I : Ideal (MvPolynomial σ K), MvPolynomial.zeroLocus K I = S}
    ⟨⊤, MvPolynomial.zeroLocus_top⟩
    (fun A hA ↦ by
      classical
      choose I hI using fun S : A ↦ hA S.2
      refine ⟨⨆ S : A, I S, ?_⟩
      rw [MvPolynomial.zeroLocus_iSup, Set.sInter_eq_iInter]
      exact iInter_congr hI)
    (fun _ ⟨I, hI⟩ _ ⟨J, hJ⟩ ↦ ⟨I * J, by rw [MvPolynomial.zeroLocus_mul, hI, hJ]⟩)

end Topology

section TopologyAPI

variable {K σ : Type*} [Field K]

/-- A subset of `σ → K` is closed for the affine Zariski topology if and only if it is the zero
locus of an ideal of `MvPolynomial σ K`. -/
@[simp]
theorem isClosed_affineZariski_iff {S : Set (σ → K)} :
    @IsClosed (σ → K) (affineZariskiTopology K σ) S ↔
      ∃ I : Ideal (MvPolynomial σ K), MvPolynomial.zeroLocus K I = S := by
  let _ : TopologicalSpace (σ → K) := affineZariskiTopology K σ
  rw [← isOpen_compl_iff]
  change Sᶜᶜ ∈
    {T : Set (σ → K) | ∃ I : Ideal (MvPolynomial σ K), MvPolynomial.zeroLocus K I = T} ↔ _
  rw [compl_compl]
  rfl

/-- A subset of `σ → K` is Zariski closed if and only if it equals its own Zariski closure. -/
theorem isClosed_affineZariski_iff_zariskiClosure {S : Set (σ → K)} :
    @IsClosed (σ → K) (affineZariskiTopology K σ) S ↔ MvPolynomial.zariskiClosure K S = S := by
  rw [isClosed_affineZariski_iff, ← MvPolynomial.zariskiClosure_isClosed_iff,
    (MvPolynomial.zariskiClosure K).isClosed_iff]
  rfl

/-- Every polynomial zero locus `MvPolynomial.zeroLocus K I` is closed in the affine Zariski
topology. -/
theorem isClosed_affineZariski_zeroLocus (I : Ideal (MvPolynomial σ K)) :
    @IsClosed (σ → K) (affineZariskiTopology K σ) (MvPolynomial.zeroLocus K I) :=
  isClosed_affineZariski_iff.2 ⟨I, rfl⟩

/-- A subset of `σ → K` is open for the affine Zariski topology if and only if its complement is
the zero locus of an ideal of `MvPolynomial σ K`. -/
@[simp]
theorem isOpen_affineZariski_iff {U : Set (σ → K)} :
    @IsOpen (σ → K) (affineZariskiTopology K σ) U ↔
      ∃ I : Ideal (MvPolynomial σ K), MvPolynomial.zeroLocus K I = Uᶜ := by
  let _ : TopologicalSpace (σ → K) := affineZariskiTopology K σ
  rw [← isClosed_compl_iff, isClosed_affineZariski_iff]

/-- The topological closure in `affineZariskiTopology K σ` agrees with
`MvPolynomial.zariskiClosure K`. -/
@[simp]
theorem closure_affineZariski_eq_zariskiClosure (S : Set (σ → K)) :
    @closure (σ → K) (affineZariskiTopology K σ) S = MvPolynomial.zariskiClosure K S := by
  let _ : TopologicalSpace (σ → K) := affineZariskiTopology K σ
  refine subset_antisymm ?_ ?_
  · refine closure_minimal ((MvPolynomial.zariskiClosure K).le_closure S) ?_
    rw [MvPolynomial.zariskiClosure_apply]
    exact isClosed_affineZariski_zeroLocus _
  · obtain ⟨I, hI⟩ := isClosed_affineZariski_iff.1 (isClosed_closure (s := S))
    rw [← hI, MvPolynomial.zariskiClosure_le_zeroLocus_iff, hI]
    exact subset_closure

/-- A subset of `σ → K` is Zariski dense if and only if its Zariski closure is `Set.univ`. -/
theorem dense_affineZariski_iff_zariskiClosure_eq_univ {S : Set (σ → K)} :
    @Dense (σ → K) (affineZariskiTopology K σ) S ↔
      MvPolynomial.zariskiClosure K S = Set.univ := by
  let _ : TopologicalSpace (σ → K) := affineZariskiTopology K σ
  rw [dense_iff_closure_eq, closure_affineZariski_eq_zariskiClosure]

/-- Any set whose vanishing ideal is `⊥` is dense for the affine Zariski topology. -/
theorem dense_affineZariski_of_vanishingIdeal_eq_bot {S : Set (σ → K)}
    (hS : MvPolynomial.vanishingIdeal K S = ⊥) :
    @Dense (σ → K) (affineZariskiTopology K σ) S := by
  rw [dense_affineZariski_iff_zariskiClosure_eq_univ, MvPolynomial.zariskiClosure_apply, hS,
    MvPolynomial.zeroLocus_bot, Set.top_eq_univ]

/-- Over an infinite field `K`, a subset of `σ → K` is Zariski dense if and only if its vanishing
ideal is `⊥`. -/
@[simp]
theorem dense_affineZariski_iff_vanishingIdeal_eq_bot [Infinite K] {S : Set (σ → K)} :
    @Dense (σ → K) (affineZariskiTopology K σ) S ↔ MvPolynomial.vanishingIdeal K S = ⊥ := by
  rw [dense_affineZariski_iff_zariskiClosure_eq_univ]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← MvPolynomial.vanishingIdeal_zariskiClosure (k := K) S, h,
      MvPolynomial.vanishingIdeal_univ]
  · rw [MvPolynomial.zariskiClosure_apply, h, MvPolynomial.zeroLocus_bot, Set.top_eq_univ]

/-- Every singleton `{x}` is closed in `affineZariskiTopology K σ`, so the classical affine
Zariski topology is `T₁`. -/
theorem t1Space_affineZariski : @T1Space (σ → K) (affineZariskiTopology K σ) := by
  refine @T1Space.mk (σ → K) (affineZariskiTopology K σ) fun x ↦ ?_
  refine isClosed_affineZariski_iff.2 ⟨MvPolynomial.vanishingIdeal K {x}, ?_⟩
  ext y
  refine ⟨fun hy ↦ funext fun s ↦ ?_, fun hy p hp ↦ hy ▸ hp x rfl⟩
  have hmem : MvPolynomial.X s - MvPolynomial.C (x s) ∈
      MvPolynomial.vanishingIdeal K ({x} : Set (σ → K)) := by
    simp_all
  have heval := hy _ hmem
  simpa [sub_eq_zero] using heval

end TopologyAPI

end AlgebraicGeometry

/-! ### Zariski density of nonempty open Euclidean sets and positive orthants -/

namespace MvPolynomial

section NonemptyInterior

variable {k K σ : Type*} [Field k] [Field K] [Algebra k K]
  [TopologicalSpace K] [T1Space K] [PerfectSpace K]

omit [Field K] in
/-- In a `T₁` topological field with no isolated points (such as `ℝ` or `ℂ`), every nonempty open
subset is infinite. -/
private lemma infinite_of_isOpen_nonempty {U : Set K} (hU : IsOpen U) (hne : U.Nonempty) :
    U.Infinite := by
  obtain ⟨x, hx⟩ := hne
  exact Set.Infinite.of_accPt <| by
    simpa [Set.inter_univ] using ((PerfectSpace.univ_perfect (α := K)).acc x
      (Set.mem_univ x)).nhds_inter (hU.mem_nhds hx)

/-- If a set `S ⊆ σ → K` over a `T₁` perfect topological field `K` (such as `ℝ`) has nonempty
interior in the product topology, then only the zero polynomial over `k` vanishes on `S`. No
finiteness assumption on `σ` is needed. -/
theorem vanishingIdeal_eq_bot_of_nonempty_interior {S : Set (σ → K)} (hS : (interior S).Nonempty) :
    vanishingIdeal k S = ⊥ := by
  classical
  obtain ⟨f, hf⟩ := hS
  obtain ⟨I, u, hu, hIu⟩ := isOpen_pi_iff.1 isOpen_interior f hf
  let s : σ → Set K := fun a ↦ if a ∈ I then u a else Set.univ
  have hs_inf (a : σ) : (s a).Infinite := by
    by_cases ha : a ∈ I
    · simpa [s, ha] using infinite_of_isOpen_nonempty (hu a ha).1 ⟨f a, (hu a ha).2⟩
    · have : Infinite K := Set.infinite_univ_iff.1
        (infinite_of_isOpen_nonempty isOpen_univ ⟨f a, Set.mem_univ _⟩)
      simpa [s, ha] using Set.infinite_univ
  have hpi : Set.univ.pi s ⊆ S := by
    refine Subset.trans ?_ (hIu.trans interior_subset)
    intro x hx a ha
    have hxa : x a ∈ s a := hx a (Set.mem_univ a)
    simpa [s, ha, Finset.mem_coe.1 ha] using hxa
  exact eq_bot_iff.2 <| (vanishingIdeal_anti_mono hpi).trans (vanishingIdeal_pi_eq_bot hs_inf).le

/-- A set `S ⊆ σ → K` with nonempty interior in a `T₁` perfect topological field is Zariski
dense (`zariskiClosure k S = Set.univ`). -/
theorem zariskiClosure_eq_univ_of_nonempty_interior {S : Set (σ → K)}
    (hS : (interior S).Nonempty) :
    zariskiClosure k S = Set.univ := by
  rw [zariskiClosure_apply, vanishingIdeal_eq_bot_of_nonempty_interior hS, zeroLocus_bot,
    Set.top_eq_univ]

/-- Any polynomial over `K` that vanishes on a subset of `σ → K` with nonempty interior is the
zero polynomial. -/
theorem eval_eq_zero_of_eq_zero_on_nonempty_interior {S : Set (σ → K)}
    (hS : (interior S).Nonempty) {p : MvPolynomial σ K} (hp : ∀ x ∈ S, eval x p = 0) :
    p = 0 := by
  have hmem : p ∈ vanishingIdeal K S := fun x hx ↦ by simpa [aeval_def] using hp x hx
  rwa [vanishingIdeal_eq_bot_of_nonempty_interior hS, Ideal.mem_bot] at hmem

/-- Two polynomials over `K` that agree on a subset of `σ → K` with nonempty interior are equal. -/
theorem eval_eq_of_eq_on_nonempty_interior {S : Set (σ → K)}
    (hS : (interior S).Nonempty) {p q : MvPolynomial σ K}
    (hpq : ∀ x ∈ S, eval x p = eval x q) : p = q := by
  rw [← sub_eq_zero]
  refine eval_eq_zero_of_eq_zero_on_nonempty_interior hS fun x hx ↦ ?_
  rw [map_sub, hpq x hx, sub_self]

/-- Any subset of `σ → K` with nonempty Euclidean/product interior is dense in the classical
affine Zariski topology. -/
theorem dense_affineZariski_of_nonempty_interior {S : Set (σ → K)}
    (hS : (interior S).Nonempty) :
    @Dense (σ → K) (AlgebraicGeometry.affineZariskiTopology K σ) S :=
  AlgebraicGeometry.dense_affineZariski_of_vanishingIdeal_eq_bot
    (vanishingIdeal_eq_bot_of_nonempty_interior hS)

end NonemptyInterior

section OrderedOrthants

variable {k K σ : Type*} [Field k] [Field K] [Algebra k K] [LinearOrder K] [IsStrictOrderedRing K]

/-- In an ordered field `K`, the open positive orthant `{x : σ → K | ∀ i, 0 < x i}` has trivial
vanishing ideal. -/
theorem vanishingIdeal_posOrthant_eq_bot :
    vanishingIdeal k {x : σ → K | ∀ i, 0 < x i} = ⊥ := by
  have hbox : ({x : σ → K | ∀ i, 0 < x i} : Set (σ → K)) = Set.univ.pi fun _ ↦ Set.Ioi (0 : K) := by
    grind
  rw [hbox]
  exact vanishingIdeal_pi_eq_bot fun _ ↦ Set.Ioi_infinite 0

/-- In an ordered field `K`, the open positive orthant `{x : σ → K | ∀ i, 0 < x i}` is Zariski
dense (`zariskiClosure k = Set.univ`). -/
theorem zariskiClosure_posOrthant_eq_univ :
    zariskiClosure k {x : σ → K | ∀ i, 0 < x i} = Set.univ := by
  rw [zariskiClosure_apply, vanishingIdeal_posOrthant_eq_bot, zeroLocus_bot, Set.top_eq_univ]

/-- In an ordered field `K`, the closed nonnegative orthant `{x : σ → K | ∀ i, 0 ≤ x i}` is
Zariski dense (`zariskiClosure k = Set.univ`). -/
theorem zariskiClosure_nonnegOrthant_eq_univ :
    zariskiClosure k {x : σ → K | ∀ i, 0 ≤ x i} = Set.univ := by
  refine eq_univ_iff_forall.2 fun x ↦ ?_
  have hx : x ∈ zariskiClosure k {y : σ → K | ∀ i, 0 < y i} := by
    rw [zariskiClosure_posOrthant_eq_univ]
    trivial
  have hsub : {y : σ → K | ∀ i, 0 < y i} ⊆ {y : σ → K | ∀ i, 0 ≤ y i} :=
    fun y hy i ↦ (hy i).le
  exact (zariskiClosure k).monotone hsub hx

/-- In an ordered field `K`, the open positive orthant `{x : σ → K | ∀ i, 0 < x i}` is dense in
the classical affine Zariski topology. -/
theorem dense_affineZariski_posOrthant :
    @Dense (σ → K) (AlgebraicGeometry.affineZariskiTopology K σ) {x : σ → K | ∀ i, 0 < x i} :=
  AlgebraicGeometry.dense_affineZariski_of_vanishingIdeal_eq_bot vanishingIdeal_posOrthant_eq_bot

end OrderedOrthants

end MvPolynomial

/-! ### Irreducibility, prime ideals, subspaces, and irreducible components -/

namespace AlgebraicGeometry

open MvPolynomial

section Irreducible

variable {K σ : Type*} [Field K]

/-- A subset `S ⊆ σ → K` is irreducible in the classical affine Zariski topology if and only if
its vanishing ideal `MvPolynomial.vanishingIdeal K S` is prime. This holds over an arbitrary field
`K` and arbitrary index type `σ`. -/
theorem isIrreducible_affineZariski_iff_isPrime_vanishingIdeal {S : Set (σ → K)} :
    @IsIrreducible (σ → K) (affineZariskiTopology K σ) S ↔
      (MvPolynomial.vanishingIdeal K S).IsPrime := by
  let _ : TopologicalSpace (σ → K) := affineZariskiTopology K σ
  rw [IsIrreducible, isPreirreducible_iff_isClosed_union_isClosed, Ideal.isPrime_iff]
  refine and_congr ?_ ?_
  · refine ⟨fun ⟨x, hx⟩ htop ↦ ?_, fun hne ↦ ?_⟩
    · have h1 : (1 : MvPolynomial σ K) ∈ MvPolynomial.vanishingIdeal K S := htop ▸ Submodule.mem_top
      simpa using h1 x hx
    · by_contra hS
      rw [Set.not_nonempty_iff_eq_empty] at hS
      exact hne (hS ▸ MvPolynomial.vanishingIdeal_empty)
  · constructor
    · intro h p q hpq
      by_contra hnot
      rw [not_or] at hnot
      have hpS : ¬ S ⊆ MvPolynomial.zeroLocus K (Ideal.span {p}) :=
        fun hsub ↦ hnot.1 (le_zeroLocus_iff_le_vanishingIdeal.1 hsub (Ideal.subset_span rfl))
      have hqS : ¬ S ⊆ MvPolynomial.zeroLocus K (Ideal.span {q}) :=
        fun hsub ↦ hnot.2 (le_zeroLocus_iff_le_vanishingIdeal.1 hsub (Ideal.subset_span rfl))
      have hsub : S ⊆ MvPolynomial.zeroLocus K (Ideal.span {p}) ∪
          MvPolynomial.zeroLocus K (Ideal.span {q}) := by
        intro x hx
        have hmul : aeval x (p * q) = 0 := hpq x hx
        rw [map_mul, mul_eq_zero] at hmul
        rcases hmul with hpx | hqx
        · exact Or.inl (fun r hr ↦ by
            obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.1 hr
            rw [map_mul, hpx, zero_mul])
        · exact Or.inr (fun r hr ↦ by
            obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.1 hr
            rw [map_mul, hqx, zero_mul])
      exact (h _ _ (isClosed_affineZariski_zeroLocus _) (isClosed_affineZariski_zeroLocus _)
        hsub).elim hpS hqS
    · intro h Z₁ Z₂ hZ₁ hZ₂ hsub
      obtain ⟨I, rfl⟩ := isClosed_affineZariski_iff.1 hZ₁
      obtain ⟨J, rfl⟩ := isClosed_affineZariski_iff.1 hZ₂
      by_contra hnot
      rw [not_or, le_zeroLocus_iff_le_vanishingIdeal, le_zeroLocus_iff_le_vanishingIdeal] at hnot
      rw [IsConcreteLE.not_le_iff_exists, IsConcreteLE.not_le_iff_exists] at hnot
      obtain ⟨⟨p, hpI, hpS⟩, ⟨q, hqJ, hqS⟩⟩ := hnot
      have hpq : p * q ∈ MvPolynomial.vanishingIdeal K S := fun x hx ↦ by
        rcases hsub hx with hxI | hxJ
        · rw [map_mul, hxI p hpI, zero_mul]
        · rw [map_mul, hxJ q hqJ, mul_zero]
      exact (h hpq).elim hpS hqS

/-- If `P` is a prime ideal of `MvPolynomial σ K` satisfying `vanishingIdeal K (zeroLocus K P) = P`,
then `zeroLocus K P` is irreducible in the affine Zariski topology. -/
theorem isIrreducible_affineZariski_of_zeroLocus_isPrime {P : Ideal (MvPolynomial σ K)}
    (hP : P.IsPrime) (hvan : MvPolynomial.vanishingIdeal K (MvPolynomial.zeroLocus K P) = P) :
    @IsIrreducible (σ → K) (affineZariskiTopology K σ) (MvPolynomial.zeroLocus K P) := by
  rw [isIrreducible_affineZariski_iff_isPrime_vanishingIdeal, hvan]
  exact hP

/-- Over finitely many coordinates, every `K`-linear subspace `W : Submodule K (σ → K)` is
closed in the affine Zariski topology. -/
theorem isClosed_affineZariski_submodule [Finite σ] (W : Submodule K (σ → K)) :
    @IsClosed (σ → K) (affineZariskiTopology K σ) (W : Set (σ → K)) := by
  classical
  let b := Module.Basis.ofVectorSpace K ((σ → K) ⧸ W)
  let κ := Module.Basis.ofVectorSpaceIndex K ((σ → K) ⧸ W)
  let u : (σ → K) →ₗ[K] (κ → K) := b.equivFun.toLinearMap ∘ₗ W.mkQ
  have hker : (LinearMap.ker u : Set (σ → K)) = W := by
    ext x
    simp [u]
  rw [isClosed_affineZariski_iff_zariskiClosure, ← hker]
  exact (MvPolynomial.zariskiClosure_isClosed_ker u).closure_eq

/-- Over an infinite field `K`, every `K`-linear subspace `W : Submodule K (σ → K)` is
irreducible in the affine Zariski topology (for arbitrary `σ`). -/
theorem isIrreducible_affineZariski_submodule [Infinite K] (W : Submodule K (σ → K)) :
    @IsIrreducible (σ → K) (affineZariskiTopology K σ) (W : Set (σ → K)) := by
  rw [isIrreducible_affineZariski_iff_isPrime_vanishingIdeal, Ideal.isPrime_iff]
  refine ⟨fun htop ↦ ?_, fun {p q} hpq ↦ ?_⟩
  · have h1 : (1 : MvPolynomial σ K) ∈ MvPolynomial.vanishingIdeal K (W : Set (σ → K)) :=
      htop ▸ Submodule.mem_top
    simpa using h1 0 W.zero_mem
  · by_contra hnot
    rw [not_or] at hnot
    simp only [mem_vanishingIdeal_iff, SetLike.mem_coe, not_forall] at hnot
    obtain ⟨⟨u, hu, hpu⟩, ⟨v, hv, hqv⟩⟩ := hnot
    -- Restrict `p` and `q` to the affine line `t ↦ (1 - t) • u + t • v ⊆ W`.
    let line : σ → Polynomial K := fun s ↦
      Polynomial.C (u s) + Polynomial.C (v s - u s) * Polynomial.X
    let P : Polynomial K := aeval line p
    let Q : Polynomial K := aeval line q
    have hline_eval (r : MvPolynomial σ K) (t : K) :
        (aeval line r).eval t = aeval ((1 - t) • u + t • v) r := by
      have hcomp := congrArg (· r)
        (MvPolynomial.comp_aeval (R := K) line ((Polynomial.aeval t).restrictScalars K))
      simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply,
        Polynomial.coe_aeval_eq_eval] at hcomp
      rw [hcomp]
      congr 2
      funext s
      simp only [line, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hP0 : P ≠ 0 := fun h0 ↦ by
      have := hline_eval p 0
      simp only [P, h0, Polynomial.eval_zero, sub_zero, one_smul, zero_smul, add_zero] at this
      exact hpu this.symm
    have hQ0 : Q ≠ 0 := fun h0 ↦ by
      have := hline_eval q 1
      simp only [Q, h0, Polynomial.eval_zero, sub_self, zero_smul, one_smul, zero_add] at this
      exact hqv this.symm
    obtain ⟨t, ht⟩ : ∃ t : K, (P * Q).eval t ≠ 0 := by
      by_contra hall
      push Not at hall
      exact mul_ne_zero hP0 hQ0 (Polynomial.eq_zero_of_infinite_isRoot (P * Q) <|
        Set.infinite_univ.mono fun t _ ↦ hall t)
    have hmemW : (1 - t) • u + t • v ∈ W := W.add_mem (W.smul_mem _ hu) (W.smul_mem _ hv)
    have hzero : (P * Q).eval t = 0 := by
      rw [Polynomial.eval_mul, hline_eval p t, hline_eval q t, ← map_mul]
      exact hpq _ hmemW
    exact ht hzero

end Irreducible

/-! ### Affine irreducible components -/

section Components

variable {K σ : Type*} [Field K]

/-- The set of affine Zariski irreducible components of a subset `S ⊆ σ → K`: the maximal
Zariski-irreducible subsets contained in `S`. -/
def affineZariskiIrreducibleComponents (S : Set (σ → K)) : Set (Set (σ → K)) :=
  {T : Set (σ → K) |
    Maximal (fun U : Set (σ → K) ↦
      U ⊆ S ∧ @IsIrreducible (σ → K) (affineZariskiTopology K σ) U) T}

/-- Characterization of membership in `affineZariskiIrreducibleComponents S`. -/
@[simp]
theorem mem_affineZariskiIrreducibleComponents_iff {S T : Set (σ → K)} :
    T ∈ affineZariskiIrreducibleComponents S ↔
      (T ⊆ S ∧ @IsIrreducible (σ → K) (affineZariskiTopology K σ) T) ∧
        ∀ U : Set (σ → K),
          U ⊆ S → @IsIrreducible (σ → K) (affineZariskiTopology K σ) U → T ⊆ U → U ⊆ T := by
  simp [affineZariskiIrreducibleComponents, Maximal]

private lemma isIrreducible_subtype_iff {S : Set (σ → K)} {A : Set S} :
    @IsIrreducible S (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K σ)) A ↔
      @IsIrreducible (σ → K) (affineZariskiTopology K σ) (Subtype.val '' A) := by
  let _ : TopologicalSpace (σ → K) := affineZariskiTopology K σ
  refine ⟨fun hA ↦ ?_, fun hA ↦ ?_⟩
  · exact hA.image Subtype.val continuous_subtype_val.continuousOn
  · refine ⟨?_, ?_⟩
    · obtain ⟨_, x, hx, rfl⟩ := hA.nonempty
      exact ⟨x, hx⟩
    · intro u v hu hv hAu hAv
      obtain ⟨u', hu', rfl⟩ := Topology.IsInducing.subtypeVal.isOpen_iff.1 hu
      obtain ⟨v', hv', rfl⟩ := Topology.IsInducing.subtypeVal.isOpen_iff.1 hv
      obtain ⟨x, hxA, hxu⟩ := hAu
      obtain ⟨y, hyA, hyv⟩ := hAv
      obtain ⟨z, ⟨⟨w, hwA, rfl⟩, hzu, hzv⟩⟩ := hA.isPreirreducible u' v' hu' hv'
        ⟨x.1, ⟨x, hxA, rfl⟩, hxu⟩ ⟨y.1, ⟨y, hyA, rfl⟩, hyv⟩
      exact ⟨w, hwA, hzu, hzv⟩

/-- The affine Zariski irreducible components of `S ⊆ σ → K` coincide with the images in `σ → K`
of Mathlib's `irreducibleComponents S` for the Zariski subspace topology. -/
theorem affineZariskiIrreducibleComponents_eq_image_irreducibleComponents (S : Set (σ → K)) :
    affineZariskiIrreducibleComponents S =
      (Subtype.val '' ·) ''
        @irreducibleComponents S
          (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K σ)) := by
  let _ : TopologicalSpace (σ → K) := affineZariskiTopology K σ
  ext T
  refine ⟨fun hT ↦ ?_, fun ⟨A, hA, hAT⟩ ↦ ?_⟩
  · have hTsub : T ⊆ Set.range ((↑) : S → σ → K) := by simpa [Subtype.range_val] using hT.1.1
    refine ⟨Subtype.val ⁻¹' T, ?_, Set.image_preimage_eq_of_subset hTsub⟩
    refine ⟨isIrreducible_subtype_iff.2 (by
      rw [Set.image_preimage_eq_of_subset hTsub]
      exact hT.1.2), fun B hB hTB ↦ ?_⟩
    have hsub := hT.2 ⟨Subtype.coe_image_subset S B, isIrreducible_subtype_iff.1 hB⟩
      (by
        rw [← Set.image_preimage_eq_of_subset hTsub]
        exact Set.image_mono hTB)
    intro x hx
    exact (Set.image_subset_image_iff Subtype.val_injective).1
      (by
        rw [Set.image_preimage_eq_of_subset hTsub]
        exact hsub) hx
  · rw [← hAT]
    refine ⟨⟨Subtype.coe_image_subset S A, isIrreducible_subtype_iff.1 hA.1⟩, fun U hU hAU ↦ ?_⟩
    have hUsub : U ⊆ Set.range ((↑) : S → σ → K) := by simpa [Subtype.range_val] using hU.1
    have hpre : IsIrreducible (Subtype.val ⁻¹' U : Set S) :=
      isIrreducible_subtype_iff.2 (by
        rw [Set.image_preimage_eq_of_subset hUsub]
        exact hU.2)
    have hsub := hA.2 hpre (fun x hx ↦ hAU ⟨x, hx, rfl⟩)
    rw [← Set.image_preimage_eq_of_subset hUsub]
    exact Set.image_mono hsub

/-- Given a finite pairwise-incomparable cover `S = ⋃ i, V i` by Zariski-closed,
Zariski-irreducible subsets `V i`, the affine Zariski irreducible components of `S` are exactly
`Set.range V`. -/
theorem affineZariskiIrreducibleComponents_eq_range_of_cover {ι : Type*} [Finite ι]
    {S : Set (σ → K)} (V : ι → Set (σ → K))
    (hclosed : ∀ i, @IsClosed (σ → K) (affineZariskiTopology K σ) (V i))
    (hirr : ∀ i, @IsIrreducible (σ → K) (affineZariskiTopology K σ) (V i))
    (hcov : S = ⋃ i, V i) (hanti : ∀ i j, V i ⊆ V j → i = j) :
    affineZariskiIrreducibleComponents S = Set.range V := by
  let _ : TopologicalSpace (σ → K) := affineZariskiTopology K σ
  have hdec := TauCeti.eq_setOf_maximal_isIrreducible_of_isAntichain (X := σ → K)
    (S := Set.range V) (Set.finite_range V)
    (by rintro _ ⟨i, rfl⟩; exact hclosed i)
    (by rintro _ ⟨i, rfl⟩; exact hirr i)
    (by
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne hsub
      exact hne (congrArg V (hanti i j hsub)))
  rw [hdec, Set.sUnion_range, ← hcov]
  ext T
  simp [affineZariskiIrreducibleComponents, and_comm]

/-- Subspace-topology counterpart of `affineZariskiIrreducibleComponents_eq_range_of_cover`:
the `irreducibleComponents` of `S` in the subspace Zariski topology are
`{((↑) : S → σ → K) ⁻¹' V i | i}`. -/
theorem irreducibleComponents_affineZariski_eq_range_of_cover {ι : Type*} [Finite ι]
    {S : Set (σ → K)} (V : ι → Set (σ → K))
    (hclosed : ∀ i, @IsClosed (σ → K) (affineZariskiTopology K σ) (V i))
    (hirr : ∀ i, @IsIrreducible (σ → K) (affineZariskiTopology K σ) (V i))
    (hcov : S = ⋃ i, V i) (hanti : ∀ i j, V i ⊆ V j → i = j) :
    @irreducibleComponents S (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K σ)) =
      Set.range (fun i ↦ ((↑) : S → σ → K) ⁻¹' V i) := by
  have himg := affineZariskiIrreducibleComponents_eq_image_irreducibleComponents S
  rw [affineZariskiIrreducibleComponents_eq_range_of_cover V hclosed hirr hcov hanti] at himg
  ext A
  refine ⟨fun hA ↦ ?_, ?_⟩
  · have hmem : Subtype.val '' A ∈ Set.range V := himg ▸ ⟨A, hA, rfl⟩
    obtain ⟨i, hi⟩ := hmem
    refine ⟨i, ?_⟩
    dsimp only
    rw [hi, Set.preimage_image_eq A Subtype.val_injective]
  · rintro ⟨i, rfl⟩
    have hmem : V i ∈ (Subtype.val '' ·) ''
        @irreducibleComponents S (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K σ)) :=
      himg.symm ▸ Set.mem_range_self i
    obtain ⟨B, hB, hBV⟩ := hmem
    have hB_eq : ((↑) : S → σ → K) ⁻¹' V i = B := by
      grind
    simpa [hB_eq] using hB

/-- Every Zariski-irreducible set `S ⊆ σ → K` has `{S}` as its unique affine Zariski irreducible
component. -/
theorem affineZariskiIrreducibleComponents_of_isIrreducible {S : Set (σ → K)}
    (hS : @IsIrreducible (σ → K) (affineZariskiTopology K σ) S) :
    affineZariskiIrreducibleComponents S = {S} := by
  ext T
  simp only [mem_affineZariskiIrreducibleComponents_iff, Set.mem_singleton_iff]
  refine ⟨fun hT ↦ hT.1.1.antisymm (hT.2 S Subset.rfl hS hT.1.1), fun hT ↦ ?_⟩
  subst hT
  exact ⟨⟨Subset.rfl, hS⟩, fun _ hU _ _ ↦ hU⟩

end Components

end AlgebraicGeometry
