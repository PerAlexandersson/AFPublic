/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.TraceModuleDirect
import AFPublic.Shared.RingTheory.TraceRelationLimit
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Tactic

/-!
# Uniform dimension by compactness (Lemma 9.2, `lem:symbol`)

We take the limit of the actual relation spaces. The two alternatives on each
support imply finite dimension over the limit field. A finite list spanning this
quotient also spans almost all the original quotients, since the generators and
the first derivatives of the list give a finite test.
-/

noncomputable section

open Filter

namespace DifferentialModule.OrderFiltration

universe u

namespace FieldLimit

variable {K : ℕ → Type u} [∀ t, Field (K t)] {U : Ultrafilter ℕ}
  {L : Type u} [Field L] (P : FieldLimit K U L) {m n : ℕ}
variable (N : ∀ t, Submodule (K t) (Expressions (K t) m n))
variable {D : ∀ t, Fin m → Derivation ℤ (K t) (K t)}
  {δ : Fin m → Derivation ℤ L L}
  (hd : ∀ i x, δ i (P.q x) = P.q (fun t ↦ D t i (x t)))

include hd

private theorem bound (hN : ∀ t, IsStable (D t) (N t))
    [FiniteDimensional L (Expressions L m n ⧸ P.relations N)] :
    ∃ r : ℕ, ∀ᶠ t in (U : Filter ℕ), Module.finrank (K t) (Expressions (K t) m n ⧸ N t) ≤ r := by
  let M := P.relations N
  let r := Module.finrank L (Expressions L m n ⧸ M)
  let b := Module.finBasis L (Expressions L m n ⧸ M)
  choose v hv using fun i : Fin r ↦ (M.mkQ_surjective.comp P.spec_onto) (b i)
  let w (t : ℕ) (j : Fin r) := spec (ev K t) (v j)
  let B (t : ℕ) := N t ⊔ Submodule.span (K t) (Set.range (w t))
  have top : M ⊔ Submodule.span L (Set.range fun j ↦ spec P.q (v j)) = ⊤ := by
    rw [← Submodule.map_mkQ_eq_top, Submodule.map_span, ← Set.range_comp]
    convert b.span_eq using 3
    exact funext hv
  have he (f : Table K m n) : ∀ᶠ t in (U : Filter ℕ), spec (ev K t) f ∈ B t :=
    (P.mem_span N v f).mp (by rw [top]; trivial)
  have hg : ∀ᶠ t in (U : Filter ℕ), ∀ j, generator j ∈ B t := by
    refine eventually_all.mpr fun j ↦ ?_
    simpa only [spec_single, map_one, generator] using he (Finsupp.single (j, 0) 1)
  have hs : ∀ᶠ t in (U : Filter ℕ), ∀ i j, connection (D t) i (w t j) ∈ B t := by
    refine eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦ ?_
    obtain ⟨g, _, h⟩ := P.derivative hd i (v j)
    exact (he g).mono fun t ht ↦ by rwa [h] at ht
  refine ⟨r, ?_⟩
  filter_upwards [hg, hs] with t ht ht'
  have ht'' := (Submodule.map_mkQ_eq_top _ _).mpr (span_top (D t) (N t) (hN t) (w t) ht ht')
  rw [Submodule.map_span, ← Set.range_comp] at ht''
  have h := finrank_range_le_card (R := K t) ((N t).mkQ ∘ w t)
  rw [Set.finrank, ht'', finrank_top, Fintype.card_fin] at h
  exact h

end FieldLimit

/-- At fixed numbers of frame directions and labels, the alternatives alone give
a uniform bound. We allow fields and stable relation spaces to vary. -/
public theorem exists_rank_bound (m n : ℕ) :
    ∃ r : ℕ, ∀ (K : Type u) [Field K] [CharZero K] (δ : Fin m → Derivation ℤ K K)
      (N : Submodule K (Expressions K m n)), LinearIndependent K δ →
      (∀ i j c, δ i (δ j c) = δ j (δ i c)) → IsStable δ N → Alternatives δ N →
      Module.finrank K (Expressions K m n ⧸ N) ≤ r := by
  by_contra! h
  choose K k z D N hi hc hs ha hr using h
  let U := Ultrafilter.of (atTop : Filter ℕ)
  obtain ⟨L, l, ⟨P⟩⟩ := FieldLimit.exists_field K U
  have := P.charZero
  choose δ hd using fun i ↦ P.exists_derivation (fun t ↦ D t i)
  have : FiniteDimensional L (Expressions L m n ⧸ P.relations N) :=
    finite_of_alternatives δ _ (P.independent hd hi) (P.commute hd hc)
      (P.stable N hd hs) (P.alternatives N hd ha) Finset.univ (by simp)
  obtain ⟨r, hle⟩ := P.bound N hd hs
  obtain ⟨t, ht, hrt⟩ := (hle.and ((eventually_ge_atTop r).filter_mono
    (Ultrafilter.of_le atTop))).exists
  exact (hr t).not_ge (ht.trans hrt)

end DifferentialModule.OrderFiltration

public section

namespace DifferentialModule

universe u v

/-- A rank bound valid for the trace geometry in Lemma 9.2. -/
@[expose] def IsTraceBound (v r : ℕ) : Prop :=
  ∀ {K : Type u} {V : Type v} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {m n u a : ℕ}, m ≤ v → n ≤ v →
    ∀ (δ : Fin m → Derivation ℤ K K) (b : Fin n → (Fin m → K) →ₗ[K] V),
    LinearIndependent K δ → (∀ i j c, δ i (δ j c) = δ j (δ i c)) →
    TraceKernelGeometry δ b u a → Module.finrank K (Trace δ b a) ≤ r

/-- Take the maximum over the finitely many possible frame and label sizes. -/
theorem exists_trace_bound (v : ℕ) : ∃ r, IsTraceBound.{u,v} v r := by
  choose B hB using OrderFiltration.exists_rank_bound.{u}
  let s := Finset.range (v + 1)
  refine ⟨s.sup fun m ↦ s.sup (B m), ?_⟩
  intro K V _ _ _ _ _ m n u a hm hn δ b hind hδ hg
  have h := differentialClosure_stable δ (traceRelations b a)
  refine (hB m n K δ _ hind hδ h (OrderFiltration.alternatives_of_trace δ _ b hind hδ hg
    (subset_differentialClosure δ _))).trans ?_
  exact (Finset.le_sup (f := B m) (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))).trans
    (Finset.le_sup (f := fun m ↦ s.sup (B m)) (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)))

end DifferentialModule
