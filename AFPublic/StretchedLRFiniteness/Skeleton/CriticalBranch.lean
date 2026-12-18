/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.CriticalUniqueness
public import AFPublic.StretchedLRFiniteness.Skeleton.MarkedRamification
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.ChartBalanced
import AFPublic.Shared.RingTheory.MvPolynomial.PrimeGenericPoint
import AFPublic.Shared.RingTheory.MvPolynomial.DivisorImage
import AFPublic.Shared.RingTheory.MvPolynomial.DivisorInverse
import AFPublic.Shared.RingTheory.MvPolynomial.UniqueFiber
import AFPublic.Shared.RingTheory.MvPolynomial.GenericDeterminant
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic

/-!
# The branch divisor on a graph chart

For `factors-proposition-3` we use the generic point of the critical
divisor upstairs. Uniqueness in the geometric fiber will recover the
coordinates of the graph from the ambient representation.
-/

public section

namespace StretchedLRFiniteness.Skeleton

open MvPolynomial Quiver.RepSpace

variable {Q : FiniteAcyclicQuiver} {s t : Q.Vertex → ℕ}
  {K : Type} [Field K] [Algebra ℂ K]

variable (ι : AIdx s t ≃ VIdx s t)

/-- The equation of critical points, in all the graph chart variables. -/
@[expose] noncomputable def criticalEquation : MvPolynomial (ChartVar s t) ℂ :=
  rename Sum.inr (rename diagonalEntry (determinantPolynomial ι))

theorem criticalEquation_eq : criticalEquation ι = chartDiagonalMinor ℂ ι.toEmbedding := by
  rw [criticalEquation, rename_rename, chartDiagonalMinor_eq_rename]
  unfold determinantPolynomial
  congr 2
  funext j
  cases j <;> rfl

theorem irreducible_criticalEquation (hir : Irreducible (determinantPolynomial ι)) :
    Irreducible (criticalEquation ι) :=
  irreducible_rename_of_injective _ Sum.inr_injective
    (irreducible_rename_of_injective _ diagonalEntry.injective hir)

theorem aeval_criticalEquation (x : ChartVar s t → K) :
    aeval x (criticalEquation ι) =
      aeval (markPair (chartPtEquiv x)) (determinantPolynomial ι) := by
  rw [criticalEquation, aeval_rename, aeval_rename, markPair_eq, framedCoords,
    Equiv.symm_apply_apply]

theorem criticalMark_of_kernel (x : ChartVar s t → K)
    (hx : ∀ g, aeval x g = 0 ↔ criticalEquation ι ∣ g) :
    GenericCriticalMark ι (chartPtEquiv x) := by
  let r : ChartVar s t → MvPolynomial (FramedVar s t) ℂ := Sum.elim (fun _ ↦ 0) X
  have hr (f : MvPolynomial (FramedVar s t) ℂ) : aeval r (rename Sum.inr f) = f := by
    rw [aeval_rename, show r ∘ Sum.inr = X from rfl, aeval_X_left_apply]
  intro g
  rw [framedCoords, Equiv.symm_apply_apply, ← aeval_rename, hx, criticalEquation]
  refine ⟨fun h ↦ ?_, fun h ↦ map_dvd (rename Sum.inr) h⟩
  have hd := map_dvd (aeval r) h
  rwa [hr, hr] at hd

private theorem generic_zero_set {σ : Type} {D : MvPolynomial σ ℂ} (hd : Irreducible D) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra ℂ L) (_ : IsAlgClosed L) (x : σ → L),
      ∀ g, aeval x g = 0 ↔ D ∣ g := by
  let I : Ideal (MvPolynomial σ ℂ) := Ideal.span {D}
  let _ : I.IsPrime := (Ideal.span_singleton_prime hd.ne_zero).mpr hd.prime
  let F := PrimeFunctionField I
  let L := AlgebraicClosure F
  let i := algebraMap F L
  let φ := i.comp (primeGenericPointHom I)
  let _ := (φ.comp C).toAlgebra
  refine ⟨L, inferInstance, inferInstance, inferInstance, fun j ↦ φ (X j), fun g ↦ ?_⟩
  have he : (aeval (R := ℂ) (fun j ↦ φ (X j))).toRingHom = φ := by
    apply ringHom_ext
    · intro t
      simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, aeval_C]
      rfl
    · simp
  change (aeval (R := ℂ) (fun j ↦ φ (X j))).toRingHom g = 0 ↔ _
  rw [he, show φ g = i (primeGenericPointHom I g) from rfl, map_eq_zero_iff i i.injective,
    primeGenericPoint_eq_zero_iff, Ideal.mem_span_singleton]

/-- The critical equation has a singleton geometric fiber over the
ambient image of any of its generic points. -/
theorem critical_fiber_unique (hp : Pair.IsReduced ⟨Q, s, t⟩)
    (hir : Irreducible (determinantPolynomial ι)) (x : ChartVar s t → K)
    (hx : ∀ g, aeval x g = 0 ↔ criticalEquation ι ∣ g)
    (z : ChartVar s t → K) (hz : aeval z (criticalEquation ι) = 0)
    (he : ∀ j, aeval z (chartPoly s t ℂ j) = aeval x (chartPoly s t ℂ j)) : z = x := by
  rw [aeval_criticalEquation] at hz
  apply chartPtEquiv.injective
  symm
  apply unique_critical_graph hp ι hir _ _ (criticalMark_of_kernel ι x hx) _ hz
  simp only [Equiv.symm_apply_apply]
  funext j
  simpa only [aeval_chartPoly] using (he j).symm

/-- The critical graph coordinates are rational in the ambient arrow
entries at the generic point of the critical divisor. -/
theorem critical_mem_adjoin [IsAlgClosed K] (hp : Pair.IsReduced ⟨Q, s, t⟩)
    (hir : Irreducible (determinantPolynomial ι)) (x : ChartVar s t → K)
    (hx : ∀ g, aeval x g = 0 ↔ criticalEquation ι ∣ g) (i : ChartVar s t) :
    x i ∈ IntermediateField.adjoin ℂ (Set.range fun j ↦ aeval x (chartPoly s t ℂ j)) := by
  let _ : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  exact mem_adjoin_of_unique_fiber x (chartPoly s t ℂ) (criticalEquation ι)
    ((hx _).mpr dvd_rfl) (critical_fiber_unique ι hp hir x hx) i

local notation "P" => chartPoly s t ℂ
local notation "D" => criticalEquation ι

/-- The critical image is a hypersurface, and the graph can be recovered
there by rational functions with denominators nonzero at its generic point. -/
theorem critical_divisor_image (hp : Pair.IsReduced ⟨Q, s, t⟩)
    (hir : Irreducible (determinantPolynomial ι)) :
    (∃ g : MvPolynomial (RepVar (s + t)) ℂ, Irreducible g ∧
      ∀ q, D ∣ aeval P q ↔ g ∣ q) ∧
    ∀ i : ChartVar s t, ∃ u v : MvPolynomial (RepVar (s + t)) ℂ,
      ¬ D ∣ aeval P v ∧ D ∣ X i * aeval P v - aeval P u := by
  classical
  have hd := irreducible_criticalEquation ι hir
  obtain ⟨K, hK, hA, hC, x, hx⟩ := generic_zero_set hd
  have hi := critical_mem_adjoin ι hp hir x hx
  let e := (Fintype.equivOfCardEq (card_chartVar_eq ι)).symm
  exact ⟨exists_divisor_image_equation P e x hd hx hi, exists_divisor_image_fraction P x hx hi⟩

/-- The irreducible critical divisor maps birationally onto a branch
divisor whose pullback has order exactly two along it. -/
theorem critical_divisor_double (hp : Pair.IsReduced ⟨Q, s, t⟩)
    (hir : Irreducible (determinantPolynomial ι)) :
    ∃ g : MvPolynomial (RepVar (s + t)) ℂ, Irreducible g ∧
      (∀ q, D ∣ aeval P q ↔ g ∣ q) ∧ D ^ 2 ∣ aeval P g ∧ ¬ D ^ 3 ∣ aeval P g := by
  classical
  obtain ⟨⟨g, hg, hc⟩, hinv⟩ := critical_divisor_image ι hp hir
  have hd := irreducible_criticalEquation ι hir
  let e := (Fintype.equivOfCardEq (card_chartVar_eq ι)).symm
  have hj : D ∣ polynomialJacobianMinor P e := by
    rw [criticalEquation_eq]
    exact (chartJacobian_associated ι e).symm.dvd
  exact ⟨g, hg, hc, sq_dvd_aeval_of_dvd_jacobian_and_inverse P e hd hj g
    ((hc g).mpr dvd_rfl) hinv, not_cube_dvd_of_squarefree_jacobian e hg hd
      (fun q ↦ (hc q).mp) (irreducible_chartJacobian ι e hir).squarefree⟩

open scoped Classical in
/-- Simple branching on the affine graph chart for every reduced LR pair.
The last clause gives a rational inverse modulo the critical equation. -/
theorem reduced_graph_simple_branch {p : Pair} (hp : p.IsReduced)
    (hLR : HasLRSubpairRealizations p) :
    let F := chartPoly p.source p.target ℂ
    ∃ (d : MvPolynomial (ChartVar p.source p.target) ℂ)
      (g : MvPolynomial (RepVar (p.source + p.target)) ℂ),
      Irreducible d ∧ Irreducible g ∧
      (∀ e : RepVar (p.source + p.target) ≃ ChartVar p.source p.target,
        Associated (polynomialJacobianMinor F e) d) ∧
      (∀ q, d ∣ aeval F q ↔ g ∣ q) ∧ d ^ 2 ∣ aeval F g ∧ ¬ d ^ 3 ∣ aeval F g ∧
      ∀ i : ChartVar p.source p.target, ∃ u v : MvPolynomial (RepVar (p.source + p.target)) ℂ,
        ¬ d ∣ aeval F v ∧ d ∣ X i * aeval F v - aeval F u := by
  intro F
  obtain ⟨τ, hir⟩ := detIrreducible_of_reduced hp hLR
  obtain ⟨g, hg, hc, h₂, h₃⟩ := critical_divisor_double τ hp hir
  refine ⟨criticalEquation τ, g, irreducible_criticalEquation τ hir, hg, ?_, hc, h₂, h₃,
    (critical_divisor_image τ hp hir).2⟩
  intro e
  rw [criticalEquation_eq]
  exact chartJacobian_associated τ e

end StretchedLRFiniteness.Skeleton
