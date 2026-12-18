/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.MvPolynomial.Generically
public import AFPublic.Shared.AlgebraicGeometry.AffineVariety.KernelBundle
public import AFPublic.Shared.AlgebraicGeometry.AffineVariety.BorelOrbit

/-!
# Generic properties and the classical affine Zariski topology

## Main declarations

* `AlgebraicGeometry.exists_principalOpen_subset_of_isOpen`: a principal open through a point.
* `MvPolynomial.generically_iff_exists_isOpen_nonempty` and
  `MvPolynomial.generically_iff_exists_isOpen_dense`: the topological genericity bridges.
* `MvPolynomial.generically_eq_genericMinValue`: generic minima are attained generically.
* `MvPolynomial.Generically.eq_of_eq`: uniqueness of a generic value.

Sources: companion §prelim (general representations), DW §2 before Theorem 2.7;
`genericMinValue` is the PaperLib construction ported in `KernelBundle.lean`.
-/

public section

open Set

namespace AlgebraicGeometry

variable {K σ : Type*} [Field K]

/-- Every point of a Zariski-open set lies in a principal open contained in that set. -/
theorem exists_principalOpen_subset_of_isOpen {U : Set (σ → K)}
    (hU : @IsOpen (σ → K) (affineZariskiTopology K σ) U) {x : σ → K} (hx : x ∈ U) :
    ∃ f : MvPolynomial σ K, MvPolynomial.eval x f ≠ 0 ∧
      {y | MvPolynomial.eval y f ≠ 0} ⊆ U := by
  obtain ⟨I, hI⟩ := isOpen_affineZariski_iff.1 hU
  have hxI : x ∉ MvPolynomial.zeroLocus K I := by rwa [hI, Set.notMem_compl_iff]
  obtain ⟨f, hf, hfx⟩ : ∃ f ∈ I, MvPolynomial.eval x f ≠ 0 := by
    simpa [MvPolynomial.mem_zeroLocus_iff] using hxI
  refine ⟨f, hfx, fun y hy ↦ ?_⟩
  by_contra hyU
  have hyI : y ∈ MvPolynomial.zeroLocus K I := by rwa [hI]
  exact hy (hyI f hf)

/-- Every nonempty open in affine space over an infinite field is dense. -/
theorem dense_affineZariski_of_isOpen_nonempty [Infinite K] {U : Set (σ → K)}
    (hU : @IsOpen (σ → K) (affineZariskiTopology K σ) U) (hne : U.Nonempty) :
    @Dense (σ → K) (affineZariskiTopology K σ) U := by
  let _ : TopologicalSpace (σ → K) := affineZariskiTopology K σ
  let _ : PreirreducibleSpace (σ → K) := ⟨isIrreducible_affineZariski_univ.isPreirreducible⟩
  exact hU.dense hne

end AlgebraicGeometry

namespace MvPolynomial

open AlgebraicGeometry

variable {K σ : Type*} [Field K] [Infinite K] {P : (σ → K) → Prop}

/-- Algebraic genericity means holding on a nonempty Zariski-open subset. -/
theorem generically_iff_exists_isOpen_nonempty :
    Generically K P ↔ ∃ U : Set (σ → K),
      @IsOpen (σ → K) (affineZariskiTopology K σ) U ∧ U.Nonempty ∧ ∀ x ∈ U, P x := by
  refine ⟨fun ⟨f, hf, hP⟩ ↦ ?_, fun ⟨U, hU, ⟨x, hx⟩, hP⟩ ↦ ?_⟩
  · have hne : ∃ x : σ → K, eval x f ≠ 0 :=
      Generically.exists_point ⟨f, hf, fun _ hx ↦ hx⟩
    exact ⟨_, isOpen_affineZariski_eval_ne_zero f, hne, hP⟩
  · obtain ⟨f, hfx, hfU⟩ := exists_principalOpen_subset_of_isOpen hU hx
    refine ⟨f, fun hf ↦ hfx (by rw [hf, map_zero]), fun y hy ↦ hP y (hfU hy)⟩

/-- Over an infinite field the open witnessing genericity may equivalently be required dense. -/
theorem generically_iff_exists_isOpen_dense :
    Generically K P ↔ ∃ U : Set (σ → K),
      @IsOpen (σ → K) (affineZariskiTopology K σ) U ∧
      @Dense (σ → K) (affineZariskiTopology K σ) U ∧ ∀ x ∈ U, P x := by
  rw [generically_iff_exists_isOpen_nonempty]
  refine ⟨fun ⟨U, hU, hne, hP⟩ ↦ ?_, fun ⟨U, hU, hden, hP⟩ ↦ ?_⟩
  · exact ⟨U, hU, dense_affineZariski_of_isOpen_nonempty hU hne, hP⟩
  · let _ : TopologicalSpace (σ → K) := affineZariskiTopology K σ
    exact ⟨U, hU, hden.nonempty, hP⟩

/-- A finite-image upper semicontinuous function on affine space takes its minimum generically. -/
theorem generically_eq_genericMinValue {P : Type*} [PartialOrder P] (f : (σ → K) → P)
    (hf : @IsUpperSemicontinuousPoset (σ → K) P (affineZariskiTopology K σ) _ f)
    (hfin : (f '' Set.univ).Finite) :
    Generically K fun x ↦ f x =
      @genericMinValue (σ → K) P (affineZariskiTopology K σ) _ f Set.univ
        isIrreducible_affineZariski_univ hf hfin := by
  let _ : TopologicalSpace (σ → K) := affineZariskiTopology K σ
  obtain ⟨⟨W, hW, heq⟩, hne⟩ :=
    isOpen_inter_eq_min_of_isUpperSemicontinuousPoset hf hfin
      (genericMinValue_mem_image isIrreducible_affineZariski_univ hf hfin)
      (fun x hx ↦ genericMinValue_le isIrreducible_affineZariski_univ hf hfin hx)
  have heq' : {x | f x = genericMinValue f Set.univ
      isIrreducible_affineZariski_univ hf hfin} = W := by simpa using heq
  refine generically_iff_exists_isOpen_nonempty.2 ⟨W, hW, ?_, fun x hx ↦ ?_⟩
  · simpa only [Set.sep_univ, heq'] using hne
  · simpa only [Set.mem_ofPred_eq] using (Set.ext_iff.mp heq' x).mpr hx

/-- Two generic values of the same function agree over an infinite field. -/
theorem Generically.eq_of_eq {T : Type*} {f : (σ → K) → T} {a b : T}
    (ha : Generically K fun x ↦ f x = a) (hb : Generically K fun x ↦ f x = b) : a = b := by
  obtain ⟨x, hxa, hxb⟩ := (ha.and hb).exists_point
  exact hxa.symm.trans hxb

end MvPolynomial
