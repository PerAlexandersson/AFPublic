/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Data.Finsupp.Weight
public import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.RingTheory.Finiteness.Finsupp
import Mathlib.Tactic
import AFPublic.Shared.RingTheory.TraceModuleFiltered
public import AFPublic.Shared.RingTheory.TraceModule

/-! # Order filtration and homogeneous symbols of formal derivatives -/

@[expose] public section

noncomputable section

namespace DifferentialModule

variable {K ι J : Type*} [Field K]

/-- Formal derivatives of total order at most `d`. -/
def orderAtMost (d : ℕ) : Submodule K (Free K ι J) :=
  Finsupp.supported K K {a | a.2.degree ≤ d}

@[simp] theorem mem_orderAtMost (d : ℕ) (f : Free K ι J) :
    f ∈ orderAtMost d ↔ ∀ a ∈ f.support, a.2.degree ≤ d := Iff.rfl

/-- The order filtration is increasing. -/
theorem orderAtMost_mono : Monotone (orderAtMost (K := K) (ι := ι) (J := J)) :=
  fun a b hab f hf ↦
    (mem_orderAtMost b f).mpr fun k hk ↦ ((mem_orderAtMost a f).mp hf k hk).trans hab

/-- Each finite support has bounded total order. -/
theorem exists_mem_orderAtMost (f : Free K ι J) : ∃ d : ℕ, f ∈ orderAtMost d := by
  classical
  exact ⟨f.support.sup (fun a ↦ a.2.degree), (mem_orderAtMost _ f).mpr fun a ha ↦
    Finset.le_sup (f := fun a : J × (ι →₀ ℕ) ↦ a.2.degree) ha⟩

/-- Finite variables and generators give finite-dimensional order pieces. -/
theorem orderAtMost_finiteDimensional [Finite ι] [Finite J] (d : ℕ) :
    FiniteDimensional K (orderAtMost (K := K) (ι := ι) (J := J) d) := by
  have hs : {a : J × (ι →₀ ℕ) | a.2.degree ≤ d}.Finite :=
    ((Set.finite_univ (α := J)).prod (Finsupp.finite_of_degree_le d)).subset
      (fun a ha ↦ ⟨Set.mem_univ _, ha⟩)
  let : Finite {a : J × (ι →₀ ℕ) // a.2.degree ≤ d} := hs
  let e : orderAtMost (K := K) (ι := ι) (J := J) d ≃ₗ[K]
      {a : J × (ι →₀ ℕ) // a.2.degree ≤ d} →₀ K :=
    Finsupp.supportedEquivFinsupp (M := K) (R := K) {a : J × (ι →₀ ℕ) | a.2.degree ≤ d}
  exact FiniteDimensional.of_injective e.toLinearMap e.injective

/-- Connections raise total order by at most one. -/
theorem connection_mem_orderAtMost (δ : ι → Derivation ℤ K K) (i : ι) (d : ℕ)
    (f : Free K ι J) (hf : f ∈ orderAtMost d) : connection δ i f ∈ orderAtMost (d + 1) := by
  rw [← f.sum_single, map_finsuppSum]
  apply Submodule.finsuppSum_mem
  intro a ha
  have hdeg := (mem_orderAtMost d f).mp hf a (Finsupp.mem_support_iff.mpr ha)
  rw [connection_single]
  apply Submodule.add_mem
  · exact Finsupp.single_mem_supported K _ (show a.2.degree ≤ d + 1 by lia)
  · apply Finsupp.single_mem_supported
    change (a.2 + Finsupp.single i 1).degree ≤ d + 1
    simp only [map_add, Finsupp.degree_single]
    lia

/-- Prolongation order is bounded by the initial order plus the number of derivatives. -/
theorem prolong_mem_orderAtMost (δ : ι → Derivation ℤ K K) (w : List ι) (d : ℕ)
    (f : Free K ι J) (hf : f ∈ orderAtMost d) :
    prolong δ w f ∈ orderAtMost (d + w.length) := by
  induction w with
  | nil => simpa only [prolong, AddMonoidHom.id_apply, List.length_nil, Nat.add_zero] using hf
  | cons i w ih =>
    exact connection_mem_orderAtMost δ i (d + w.length) _ ih

/-- Homogeneous order component, as an additive map. -/
def principalPart (d : ℕ) : Free K ι J →+ Free K ι J :=
  Finsupp.filterAddHom (fun a ↦ a.2.degree = d)

@[simp] theorem principalPart_single (d : ℕ) (a : J × (ι →₀ ℕ)) (c : K) :
    principalPart d (Finsupp.single a c) =
      if a.2.degree = d then Finsupp.single a c else 0 := by
  classical
  change (Finsupp.single a c).filter (fun a ↦ a.2.degree = d) = _
  split_ifs with ha
  exacts [Finsupp.filter_single_of_pos (fun a : J × (ι →₀ ℕ) ↦ a.2.degree = d) ha,
    Finsupp.filter_single_of_neg (fun a : J × (ι →₀ ℕ) ↦ a.2.degree = d) ha]

/-- Homogeneous projection is linear over the coefficient field. -/
theorem principalPart_smul (d : ℕ) (c : K) (f : Free K ι J) :
    principalPart d (c • f) = c • principalPart d f :=
  Finsupp.filter_smul

/-- The degree component above an order bound vanishes. -/
theorem principalPart_eq_zero_of_mem_orderAtMost {d e : ℕ} (hde : d < e)
    (f : Free K ι J) (hf : f ∈ orderAtMost d) : principalPart e f = 0 := by
  classical
  ext a
  change (if a.2.degree = e then f a else 0) = 0
  split_ifs with ha
  · by_contra hne
    have hb := (mem_orderAtMost d f).mp hf a (Finsupp.mem_support_iff.mpr hne)
    lia
  · rfl

/-- Coefficientwise differentiation, without incrementing the formal exponent. -/
def coefficientDerivation (D : Derivation ℤ K K) : Free K ι J →+ Free K ι J :=
  Finsupp.mapRange.addMonoidHom D.toLinearMap.toAddMonoidHom

/-- The full homogeneous-component identity. Differentiating a coefficient preserves its
order, whereas incrementing a formal exponent raises its order by one. -/
theorem principalPart_connection (δ : ι → Derivation ℤ K K) (i : ι) (d : ℕ) :
    (principalPart (d + 1) : Free K ι J →+ _).comp (connection δ i) =
      (coefficientDerivation (δ i)).comp (principalPart (d + 1)) +
        (shift i).comp (principalPart d) := by
  classical
  apply Finsupp.addHom_ext
  intro a c
  by_cases ha : a.2.degree = d
  · have hb : a.2.degree ≠ d + 1 := by lia
    simp [AddMonoidHom.comp_apply, connection_single, ha,
      coefficientDerivation, shift]
  · by_cases hb : a.2.degree = d + 1 <;>
      simp [AddMonoidHom.comp_apply, connection_single, ha, hb, coefficientDerivation, shift]

/-- The coefficient derivative disappears in the top symbol of a bounded-order element. -/
theorem principalPart_connection_of_mem_orderAtMost
    (δ : ι → Derivation ℤ K K) (i : ι) (d : ℕ) (f : Free K ι J)
    (hf : f ∈ orderAtMost d) :
    principalPart (d + 1) (connection δ i f) = shift i (principalPart d f) := by
  have h := DFunLike.congr_fun (principalPart_connection δ i d) f
  simpa only [AddMonoidHom.comp_apply, AddMonoidHom.add_apply,
    principalPart_eq_zero_of_mem_orderAtMost (Nat.lt_succ_self d) f hf, map_zero,
    zero_add] using h

/-- The exponent shift is injective, including its action on coefficients. -/
theorem shift_injective (i : ι) : Function.Injective (shift i : Free K ι J → Free K ι J) := by
  apply Finsupp.mapDomain_injective (f :=
    fun a : J × (ι →₀ ℕ) ↦ (a.1, a.2 + Finsupp.single i 1))
  rintro ⟨j, a⟩ ⟨k, b⟩ hab
  obtain ⟨hjk, hab⟩ := Prod.mk.inj hab
  exact Prod.ext hjk (add_right_cancel hab)

/-- For an element of order at most `d+1`, vanishing of its top component lowers its order. -/
theorem mem_orderAtMost_of_principalPart_eq_zero (d : ℕ) (f : Free K ι J)
    (hf : f ∈ orderAtMost (d + 1)) (hzero : principalPart (d + 1) f = 0) :
    f ∈ orderAtMost d := by
  apply (mem_orderAtMost d f).mpr
  intro a ha
  have hbound := (mem_orderAtMost (d + 1) f).mp hf a ha
  have hne := Finsupp.mem_support_iff.mp ha
  by_contra hlt
  have heq : a.2.degree = d + 1 := by lia
  have hz := congrArg (fun g : Free K ι J ↦ g a) hzero
  change (if a.2.degree = d + 1 then f a else 0) = 0 at hz
  simp only [heq, ite_true] at hz
  exact hne hz

/-- The induced filtration on a quotient by a relation space. -/
def quotientOrder (N : Submodule K (Free K ι J)) (d : ℕ) : Submodule K (Free K ι J ⧸ N) :=
  (orderAtMost d).map N.mkQ

/-- Quotient order pieces are finite-dimensional. -/
theorem quotientOrder_finiteDimensional [Finite ι] [Finite J]
    (N : Submodule K (Free K ι J)) (d : ℕ) : FiniteDimensional K (quotientOrder N d) := by
  let : FiniteDimensional K (orderAtMost (K := K) (ι := ι) (J := J) d) :=
    orderAtMost_finiteDimensional d
  exact inferInstanceAs (FiniteDimensional K ((orderAtMost d).map N.mkQ))

/-- The quotient filtration is increasing. -/
theorem quotientOrder_mono (N : Submodule K (Free K ι J)) : Monotone (quotientOrder N) :=
  fun _ _ h ↦ Submodule.map_mono (orderAtMost_mono h)

/-- The quotient filtration remains exhaustive. -/
theorem iSup_quotientOrder_eq_top (N : Submodule K (Free K ι J)) : iSup (quotientOrder N) = ⊤ := by
  refine top_unique fun x _ ↦ ?_
  obtain ⟨f, rfl⟩ := N.mkQ_surjective x
  obtain ⟨d, hd⟩ := exists_mem_orderAtMost f
  exact Submodule.mem_iSup_of_mem d (Submodule.mem_map.mpr ⟨f, hd, rfl⟩)

/-- Concrete specialization of the final stationary-filtration step. The symbol-support
argument still has to produce `d` and the stationarity hypothesis. -/
theorem finiteDimensional_quotient_of_stationary_order [Finite ι] [Finite J]
    (N : Submodule K (Free K ι J)) (d : ℕ)
    (hstationary : ∀ j, d ≤ j → quotientOrder N (j + 1) = quotientOrder N j) :
    FiniteDimensional K (Free K ι J ⧸ N) := by
  let : FiniteDimensional K (quotientOrder N d) := quotientOrder_finiteDimensional N d
  exact finiteDimensional_of_stationary_filtration (quotientOrder N)
    (quotientOrder_mono N) (iSup_quotientOrder_eq_top N) d hstationary

end DifferentialModule
