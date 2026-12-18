/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
import AFPublic.Shared.RepresentationTheory.Quiver.SemiInvariant.CoreLemma1
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.RingTheory.MvPolynomial.Localization
import Mathlib.GroupTheory.MonoidLocalization.UniqueFactorization
import Mathlib.Tactic

/-! # Mixed polynomial factors and specialization -/

@[expose] public section

noncomputable section

namespace MvPolynomial

variable {k σ τ : Type*} [Field k]

/-- Fix the right variables, retaining the left variables as polynomial variables. -/
def specializeRight (y : τ → k) : MvPolynomial (σ ⊕ τ) k →+* MvPolynomial σ k :=
  eval₂Hom C (Sum.elim X (fun j ↦ C (y j)))

/-- Put the right variables in a rational function coefficient field. -/
def genericRight :
    MvPolynomial (σ ⊕ τ) k →+* MvPolynomial σ (FractionRing (MvPolynomial τ k)) :=
  (map (algebraMap (MvPolynomial τ k) (FractionRing (MvPolynomial τ k)))).comp
    (sumAlgEquiv k σ τ : MvPolynomial (σ ⊕ τ) k →+* _)

/-- The rational-function substitution is an injective map of polynomial rings. -/
theorem genericRight_injective : Function.Injective (genericRight (k := k) (σ := σ)
    (τ := τ)) :=
  (map_injective _ (IsFractionRing.injective _ _)).comp (sumAlgEquiv k σ τ).injective

@[simp] theorem genericRight_rename_inr (p : MvPolynomial τ k) :
    genericRight (rename Sum.inr p : MvPolynomial (σ ⊕ τ) k) =
      C (algebraMap (MvPolynomial τ k) (FractionRing (MvPolynomial τ k)) p) := by
  have he := AlgHom.congr_fun (sumAlgEquiv_comp_rename_inr (R := k) (S₁ := σ)
    (S₂ := τ)) p
  change sumAlgEquiv k σ τ (rename Sum.inr p) = C p at he
  simp [genericRight, he]

/-- A factor that becomes a generic unit has no left-variable dependence. -/
theorem exists_rename_inr_of_isUnit_genericRight {p : MvPolynomial (σ ⊕ τ) k}
    (hu : IsUnit (genericRight p)) :
    ∃ r : MvPolynomial τ k, p = rename Sum.inr r := by
  let q := sumAlgEquiv k σ τ p
  have he : map (algebraMap (MvPolynomial τ k) (FractionRing (MvPolynomial τ k))) q =
      C (algebraMap (MvPolynomial τ k) _ (q.coeff 0)) := by
    simpa [genericRight, q, coeff_map] using
      totalDegree_eq_zero_iff_eq_C.mp (isUnit_iff_totalDegree_of_isReduced.mp hu).2
  have hq : q = C (q.coeff 0) := by
    apply map_injective _ (IsFractionRing.injective (MvPolynomial τ k)
      (FractionRing (MvPolynomial τ k)))
    simpa only [map_C] using he
  refine ⟨q.coeff 0, genericRight_injective ?_⟩
  change map (algebraMap (MvPolynomial τ k) _) q = _
  rw [genericRight_rename_inr]
  exact (congrArg (map (algebraMap (MvPolynomial τ k)
    (FractionRing (MvPolynomial τ k)))) hq).trans (map_C _ _)

/-- A prime stays prime under localization unless it becomes a unit. -/
theorem irreducible_genericRight {p : MvPolynomial (σ ⊕ τ) k}
    (hp : Irreducible p) (hu : ¬ IsUnit (genericRight p)) :
    Irreducible (genericRight p) := by
  let R := MvPolynomial τ k
  let F := FractionRing R
  let := algebraMvPolynomial (σ := σ) (R := R) (S := F)
  let f := IsLocalization.toLocalizationMap ((nonZeroDivisors R).map (C (σ := σ)))
    (MvPolynomial σ F)
  have he (q : MvPolynomial σ R) :
      f q = map (algebraMap R F) q := by
    simp only [f, IsLocalization.toLocalizationMap_apply, algebraMap_def]
  have hp' : Prime (sumAlgEquiv k σ τ p) :=
    ((MulEquiv.irreducible_iff (sumAlgEquiv k σ τ).toMulEquiv).mpr hp).prime
  have hn : f (sumAlgEquiv k σ τ p) ≠ 0 := by
    rw [he]
    exact fun hz ↦ hp.ne_zero (genericRight_injective (hz.trans (map_zero _).symm))
  exact (f.map_prime hp' hn (by simpa [he, genericRight] using hu)).irreducible

/-- Swapping blocks turns a pure right polynomial into a pure left polynomial. -/
@[simp] theorem rename_swap_rename_inr (r : MvPolynomial τ k) :
    rename Sum.swap (rename Sum.inr r : MvPolynomial (σ ⊕ τ) k) = rename Sum.inl r := by
  simp only [rename_rename, Function.comp_def, Sum.swap_inr]

@[simp] theorem genericRight_rename_inl (r : MvPolynomial σ k) :
    genericRight (rename Sum.inl r : MvPolynomial (σ ⊕ τ) k) =
      map (algebraMap k (FractionRing (MvPolynomial τ k))) r := by
  induction r using MvPolynomial.induction_on with
  | C c =>
    rw [rename_C, map_C]
    change map (algebraMap (MvPolynomial τ k) (FractionRing (MvPolynomial τ k)))
      (sumAlgEquiv k σ τ (C c)) = _
    rw [sumAlgEquiv_C_inl, map_C]
    exact congrArg C (IsScalarTower.algebraMap_apply k (MvPolynomial τ k)
      (FractionRing (MvPolynomial τ k)) c).symm
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, hp, rename_X, map_X]
    congr 1
    simp [genericRight]

/-- Bilateral generic squarefreeness detects repeated factors even when one generic
specialization turns such a factor into a unit. -/
theorem squarefree_of_squarefree_genericRight_and_flip {p : MvPolynomial (σ ⊕ τ) k}
    (hp0 : p ≠ 0) (hs : Squarefree (genericRight p))
    (ht : Squarefree (genericRight (rename Sum.swap p))) : Squarefree p := by
  refine (squarefree_iff_no_irreducibles hp0).mpr fun f hf hff ↦ ?_
  have hfu : IsUnit (genericRight f) :=
    hs _ (by simpa only [map_mul] using map_dvd genericRight hff)
  obtain ⟨r, hr⟩ := exists_rename_inr_of_isUnit_genericRight hfu
  have hfsu : IsUnit (genericRight (rename Sum.swap f)) :=
    ht _ (by simpa only [map_mul] using
      map_dvd genericRight (map_dvd (rename Sum.swap) hff))
  rw [hr, rename_swap_rename_inr, genericRight_rename_inl] at hfsu
  have hr0 : r ≠ 0 := fun hz ↦ hf.ne_zero (by rw [hr, hz, map_zero])
  have he : r = C (r.coeff 0) := by
    apply map_injective _ (algebraMap k (FractionRing (MvPolynomial σ k))).injective
    simpa only [map_C, coeff_map] using totalDegree_eq_zero_iff_eq_C.mp
      (isUnit_iff_totalDegree_of_isReduced.mp hfsu).2
  have hc : r.coeff 0 ≠ 0 := fun hz ↦ hr0 (by rw [he, hz, map_zero])
  exact hf.not_isUnit (by rw [hr, he, rename_C]; exact hc.isUnit.map C)

/-- Generic specialization is the explicit substitution into independent functions. -/
theorem genericRight_eq_eval₂ : genericRight (k := k) (σ := σ) (τ := τ) =
    eval₂Hom (algebraMap k (MvPolynomial σ (FractionRing (MvPolynomial τ k))))
      (Sum.elim X (fun j ↦ C (algebraMap (MvPolynomial τ k)
        (FractionRing (MvPolynomial τ k)) (X j)))) := by
  ext a : 1
  · ext c : 1
    change map (algebraMap (MvPolynomial τ k) (FractionRing (MvPolynomial τ k)))
      (sumAlgEquiv k σ τ (C c)) = _
    rw [sumAlgEquiv_C_inl, map_C, RingHom.comp_apply, eval₂Hom_C, algebraMap_apply]
    exact congrArg C (IsScalarTower.algebraMap_apply k (MvPolynomial τ k)
      (FractionRing (MvPolynomial τ k)) c).symm
  · cases a <;> simp [genericRight]

@[simp] theorem specializeRight_rename_inl (r : MvPolynomial σ k) (y : τ → k) :
    specializeRight y (rename Sum.inl r : MvPolynomial (σ ⊕ τ) k) = r := by
  induction r using MvPolynomial.induction_on with
  | C c => simp [specializeRight]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, hp]
    congr 1
    simp [specializeRight]

/-- Having no common divisor among the left specializations excludes pure right
irreducible factors, precisely in the form required by localization. -/
theorem not_isUnit_genericRight_of_gcdOne_flip {P f : MvPolynomial (σ ⊕ τ) k}
    (hf : Irreducible f) (hfP : f ∣ P)
    (hgcd : ∀ r : MvPolynomial τ k, Irreducible r →
      ∃ x : σ → k, ¬ r ∣ specializeRight x (rename Sum.swap P)) :
    ¬ IsUnit (genericRight f) := by
  intro hu
  obtain ⟨r, hr⟩ := exists_rename_inr_of_isUnit_genericRight hu
  have hr0 : r ≠ 0 := fun hz ↦ hf.ne_zero (by rw [hr, hz, map_zero])
  have hru : ¬ IsUnit r := fun h ↦ hf.not_isUnit (hr ▸ h.map (rename Sum.inr))
  obtain ⟨q, hq, hqr⟩ := WfDvdMonoid.exists_irreducible_factor hru hr0
  obtain ⟨x, hx⟩ := hgcd q hq
  apply hx
  apply hqr.trans
  have hd := map_dvd (specializeRight x) (map_dvd (rename Sum.swap) hfP)
  simpa only [hr, rename_swap_rename_inr, specializeRight_rename_inl] using hd

/-- Squarefree constant-field fibers give squarefreeness at the rational function
point. Nonzero generic specialization is automatic from injectivity. -/
theorem squarefree_genericRight_of_specializations [IsAlgClosed k] [Finite τ]
    {P : MvPolynomial (σ ⊕ τ) k} (hP : P ≠ 0)
    (hs : ∀ y : τ → k, specializeRight y P ≠ 0 →
      Squarefree (specializeRight y P)) : Squarefree (genericRight P) := by
  rw [genericRight_eq_eval₂]
  apply squarefree_eval₂_of_squarefree_specializations P hs
  rw [← genericRight_eq_eval₂]
  exact fun h ↦ hP (genericRight_injective (h.trans (map_zero _).symm))

/-- A finite distinct factorization, with irreducibility on both generic sides.
The latter fields exclude pure factors and are the hypotheses needed to extract
both semi-invariant characters. -/
structure MixedPrimeFactorization (P : MvPolynomial (σ ⊕ τ) k) where
  count : ℕ
  factor : Fin count → MvPolynomial (σ ⊕ τ) k
  irreducible : ∀ i, Irreducible (factor i)
  distinct : ∀ i j, Associated (factor i) (factor j) → i = j
  factorization : Associated P (∏ i, factor i)
  generic_irreducible : ∀ i, Irreducible (genericRight (factor i))
  flip_generic_irreducible : ∀ i, Irreducible (genericRight (rename Sum.swap (factor i)))

/-- Bilateral squarefreeness and the two gcd-one evaluation families give a
multiplicity-one factorization whose primes remain irreducible in either
rational function coefficient field. -/
theorem exists_mixedPrimeFactorization [IsAlgClosed k] [Finite σ] [Finite τ]
    {P : MvPolynomial (σ ⊕ τ) k} (hP : P ≠ 0)
    (hs : ∀ y : τ → k, specializeRight y P ≠ 0 →
      Squarefree (specializeRight y P))
    (ht : ∀ x : σ → k, specializeRight x (rename Sum.swap P) ≠ 0 →
      Squarefree (specializeRight x (rename Sum.swap P)))
    (hgs : ∀ r : MvPolynomial σ k, Irreducible r →
      ∃ y : τ → k, ¬ r ∣ specializeRight y P)
    (hgt : ∀ r : MvPolynomial τ k, Irreducible r →
      ∃ x : σ → k, ¬ r ∣ specializeRight x (rename Sum.swap P)) :
    Nonempty (MixedPrimeFactorization P) := by
  classical
  let : NormalizedGCDMonoid (MvPolynomial (σ ⊕ τ) k) := Classical.choice inferInstance
  have hflip : rename Sum.swap P ≠ 0 :=
    fun h ↦ hP ((rename_injective _ (Equiv.sumComm σ τ).injective)
      (h.trans (map_zero _).symm))
  have hsq : Squarefree P := squarefree_of_squarefree_genericRight_and_flip hP
    (squarefree_genericRight_of_specializations hP hs)
    (squarefree_genericRight_of_specializations hflip ht)
  let s := (UniqueFactorizationMonoid.normalizedFactors P).toFinset
  let e := (Fintype.equivFin s).symm
  let f (i : Fin (Fintype.card s)) : MvPolynomial (σ ⊕ τ) k := (e i).val
  have hmem (i) : f i ∈ UniqueFactorizationMonoid.normalizedFactors P :=
    Multiset.mem_toFinset.mp (e i).property
  have hirr (i) : Irreducible (f i) :=
    UniqueFactorizationMonoid.irreducible_of_normalized_factor _ (hmem i)
  have hdvd (i) : f i ∣ P :=
    UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors (hmem i)
  have heq : ∏ i, f i = (UniqueFactorizationMonoid.normalizedFactors P).prod := by
    change (∏ i, (e i).val) = _
    rw [e.prod_comp]
    change (∏ i : s, id i.val) = _
    rw [Finset.prod_coe_sort]
    change (∏ i ∈ (UniqueFactorizationMonoid.normalizedFactors P).toFinset, id i) = _
    rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val,
      ((UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hP).mp hsq).dedup,
      Multiset.map_id]
  refine ⟨{
    count := Fintype.card s
    factor := f
    irreducible := hirr
    distinct := ?_
    factorization := ?_
    generic_irreducible := ?_
    flip_generic_irreducible := ?_ }⟩
  · exact fun i j hij ↦ e.injective (Subtype.ext
      (UniqueFactorizationMonoid.mem_normalizedFactors_eq_of_associated (hmem i) (hmem j) hij))
  · rw [heq]
    exact (UniqueFactorizationMonoid.prod_normalizedFactors hP).symm
  · intro i
    exact irreducible_genericRight (hirr i)
      (not_isUnit_genericRight_of_gcdOne_flip (hirr i) (hdvd i) hgt)
  · intro i
    have hi : Irreducible (rename Sum.swap (f i)) :=
      (MulEquiv.irreducible_iff
        (renameEquiv k (Equiv.sumComm σ τ)).toMulEquiv).mpr (hirr i)
    apply irreducible_genericRight hi
    apply not_isUnit_genericRight_of_gcdOne_flip hi (map_dvd (rename Sum.swap) (hdvd i))
    intro r hr
    obtain ⟨y, hy⟩ := hgs r hr
    refine ⟨y, ?_⟩
    have he : rename Sum.swap (rename Sum.swap P) = P := by
      rw [rename_rename, show (Sum.swap ∘ Sum.swap : σ ⊕ τ → σ ⊕ τ) = id from funext Sum.swap_swap,
        rename_id, AlgHom.id_apply]
    simpa only [he] using hy

end MvPolynomial
