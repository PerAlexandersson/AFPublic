/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.TraceFieldLimit
public import AFPublic.Shared.RingTheory.TraceModuleDirect
import Mathlib.Tactic

/-!
# Limits of spaces of differential relations (`lem:symbol`)

A finite expression over the product ring specializes both to each component
and to the limit. Its support is uniformly finite. This gives transfer for
membership in the relation space, including after adjoining any fixed finite list.
-/

public section

noncomputable section

open Filter

namespace DifferentialModule.OrderFiltration

universe u

namespace FieldLimit

variable {K : ℕ → Type u} [∀ t, Field (K t)] {U : Ultrafilter ℕ}
  {L : Type u} [Field L] (P : FieldLimit K U L) {m n : ℕ}

/-- A common finite support with one coefficient sequence per monomial. -/
abbrev Table (K : ℕ → Type u) [∀ t, Field (K t)] (m n : ℕ) :=
  (Fin n × (Fin m →₀ ℕ)) →₀ (∀ t, K t)

abbrev ev (K : ℕ → Type u) [∀ t, Field (K t)] (t : ℕ) := Pi.evalRingHom K t

variable (q : (∀ t, K t) →+* L)

/-- Apply a homomorphism coefficient by coefficient. -/
@[expose] def spec : Table K m n →+ Expressions L m n :=
  Finsupp.mapRange.addMonoidHom q.toAddMonoidHom

@[simp] theorem spec_single (a : Fin n × (Fin m →₀ ℕ)) (c) :
    spec q (Finsupp.single a c) = Finsupp.single a (q c) := by
  simp [spec]

@[simp] theorem spec_smul (c : ∀ t, K t) (f : Table K m n) :
    spec q (c • f) = q c • spec q f := by
  ext a
  simp [spec]

theorem spec_onto : Function.Surjective (spec (m := m) (n := n) P.q) :=
  Finsupp.mapRange_surjective _ (map_zero P.q) P.onto

theorem spec_zero (f : Table K m n) :
    spec P.q f = 0 ↔ ∀ᶠ t in (U : Filter ℕ), spec (ev K t) f = 0 := by
  have test {F : Type u} [Field F] (r : (∀ t, K t) →+* F) :
      spec r f = 0 ↔ ∀ a ∈ f.support, r (f a) = 0 := by
    constructor
    · intro h a _
      exact DFunLike.congr_fun h a
    · intro h
      ext a
      change r (f a) = 0
      by_cases ha : a ∈ f.support
      · exact h a ha
      rw [Finsupp.notMem_support_iff.mp ha, map_zero]
  simp only [test, P.zero]
  exact (eventually_all_finite f.support.finite_toSet).symm

variable (N : ∀ t, Submodule (K t) (Expressions (K t) m n))

/-- A relation in the limit holds in almost all components. -/
@[expose] def relations : Submodule L (Expressions L m n) where
  carrier := {x | ∃ f, spec P.q f = x ∧ ∀ᶠ t in (U : Filter ℕ), spec (ev K t) f ∈ N t}
  zero_mem' := ⟨0, map_zero _, Eventually.of_forall fun _ ↦ by simp⟩
  add_mem' := by
    rintro _ _ ⟨f, rfl, hf⟩ ⟨g, rfl, hg⟩
    exact ⟨f + g, map_add _ _ _, (hf.and hg).mono fun t h ↦ by
      rw [map_add]; exact (N t).add_mem h.1 h.2⟩
  smul_mem' := by
    rintro c _ ⟨f, rfl, hf⟩
    obtain ⟨c, rfl⟩ := P.onto c
    exact ⟨c • f, spec_smul _ _ _, hf.mono fun t h ↦ by
      rw [spec_smul]; exact (N t).smul_mem _ h⟩

theorem mem (f : Table K m n) :
    spec P.q f ∈ P.relations N ↔ ∀ᶠ t in (U : Filter ℕ), spec (ev K t) f ∈ N t := by
  refine ⟨?_, fun h ↦ ⟨f, rfl, h⟩⟩
  rintro ⟨g, hg, h⟩
  have he := (P.spec_zero (g - f)).mp (by rw [map_sub, hg, sub_self])
  filter_upwards [he, h] with t ht ht'
  rw [map_sub, sub_eq_zero] at ht
  rwa [← ht]

variable {ι : Type}

theorem mem_sum [Fintype ι] (M : Submodule L (Expressions L m n)) (v : ι → Expressions L m n) (x) :
    x ∈ M ⊔ Submodule.span L (Set.range v) ↔ ∃ c : ι → L, x - ∑ i, c i • v i ∈ M := by
  rw [Submodule.mem_sup]
  simp only [Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨y, hy, _, ⟨c, rfl⟩, rfl⟩
    exact ⟨c, by simpa⟩
  · rintro ⟨c, h⟩
    exact ⟨_, h, _, ⟨c, rfl⟩, sub_add_cancel _ _⟩

/-- Adjoining finitely many expressions to the relations commutes with the limit. -/
theorem mem_span [Finite ι] (v : ι → Table K m n) (f : Table K m n) :
    spec P.q f ∈ P.relations N ⊔ Submodule.span L (Set.range fun i ↦ spec P.q (v i)) ↔
      ∀ᶠ t in (U : Filter ℕ), spec (ev K t) f ∈
        N t ⊔ Submodule.span (K t) (Set.range fun i ↦ spec (ev K t) (v i)) := by
  let := Fintype.ofFinite ι
  simp only [mem_sum]
  have e (c : ι → ∀ t, K t) := P.mem N (f - ∑ i, c i • v i)
  simp only [map_sub, map_sum, spec_smul] at e
  constructor
  · rintro ⟨a, ha⟩
    choose c hc using fun i ↦ P.onto (a i)
    simp_rw [← hc] at ha
    exact ((e c).mp ha).mono fun t ht ↦ ⟨fun i ↦ c i t, ht⟩
  · intro h
    let B (t : ℕ) (a : ι → K t) :=
      spec (ev K t) f - ∑ i, a i • spec (ev K t) (v i) ∈ N t
    have aux (t : ℕ) : ∃ a, (∃ b, B t b) → B t a := by
      by_cases hb : ∃ b, B t b
      · exact ⟨_, fun _ ↦ hb.choose_spec⟩
      exact ⟨0, fun h ↦ (hb h).elim⟩
    choose c hc using aux
    exact ⟨_, (e (fun i t ↦ c t i)).mpr (h.mono hc)⟩

variable {D : ∀ t, Fin m → Derivation ℤ (K t) (K t)}
  {δ : Fin m → Derivation ℤ L L}
  (hd : ∀ i x, δ i (P.q x) = P.q (fun t ↦ D t i (x t)))

include hd

/-- Differentiate the same finite expression over the limit and over each field. -/
theorem derivative (i : Fin m) (f : Table K m n) :
    ∃ g, spec P.q g = connection δ i (spec P.q f) ∧
      ∀ t, spec (ev K t) g = connection (D t) i (spec (ev K t) f) := by
  induction f using Finsupp.induction_linear with
  | zero => exact ⟨0, by simp⟩
  | add f g hf hg =>
    obtain ⟨f', h, hf'⟩ := hf
    obtain ⟨g', k, hg'⟩ := hg
    exact ⟨f' + g', by simp only [map_add, h, k, hf', hg', and_self, implies_true]⟩
  | single a c =>
    refine ⟨Finsupp.single a (fun t ↦ D t i (c t)) +
      Finsupp.single (a.1, a.2 + Finsupp.single i 1) c, ?_, fun t ↦ ?_⟩
    · simp only [map_add, spec_single, connection_single, hd]
    · simp only [map_add, spec_single, connection_single]
      rfl

theorem stable (hN : ∀ t, IsStable (D t) (N t)) : IsStable δ (P.relations N) := by
  rintro i _ ⟨f, rfl, hf⟩
  obtain ⟨g, hg, he⟩ := P.derivative hd i f
  rw [← hg, P.mem]
  exact hf.mono fun t ht ↦ by rw [he]; exact hN t i _ ht

omit hd in
theorem eliminates (S : Finset (Fin n))
    (h : ∀ᶠ t in (U : Filter ℕ), Eliminates (N t) S) :
    Eliminates (P.relations N) S := by
  intro j i
  let f (l : Fin n) (k : Fin m) : Table K m n := Finsupp.single (l, Finsupp.single k 1) 1
  have e := P.mem_span N (fun p : {l // l ∉ S} × Fin m ↦ f p.1.val p.2) (f j i)
  simp only [f, spec_single, map_one] at e
  exact e.mpr (h.mono fun _ ht ↦ ht j i)

omit hd in
theorem kernel (j : Fin n) (x : ∀ t, Fin m → K t) :
    kernelRelation j (P.vec x) ∈ P.relations N ↔
      ∀ᶠ t in (U : Filter ℕ), kernelRelation j (x t) ∈ N t := by
  have e := P.mem N (∑ i, (fun t ↦ x t i) •
    (Finsupp.single (j, Finsupp.single i 1) 1 : Table K m n))
  simp only [map_sum, spec_smul, spec_single, map_one] at e
  exact e

/-- Lift an arbitrary bracket-closed subspace as a kernel. Testing a pair of
sequences of vectors suffices to transfer closure under brackets. -/
theorem generates (S : Finset (Fin n))
    (h : ∀ᶠ t in (U : Filter ℕ), Generates (D t) (N t) S) :
    Generates δ (P.relations N) S := by
  intro W hw hb i
  obtain ⟨V, hV⟩ := P.subspaces W
  have hk : ∀ᶠ t in (U : Filter ℕ), ∀ j ∈ S, ∀ x, kernelRelation j x ∈ N t → x ∈ V t := by
    refine (eventually_all_finite S.finite_toSet).mpr fun j hj ↦ all fun x ↦ imp fun hx ↦ ?_
    exact (hV x).mp (hw j hj _ ((P.kernel N j x).mpr hx))
  have hc : ∀ᶠ t in (U : Filter ℕ),
      ∀ x ∈ V t, ∀ y ∈ V t, vectorBracket (D t) x y ∈ V t := by
    refine all fun x ↦ imp fun hx ↦ all fun y ↦ imp fun hy ↦ ?_
    have he := hb _ ((hV x).mpr hx) _ ((hV y).mpr hy)
    rw [P.bracket hd] at he
    exact (hV _).mp he
  rw [← P.vec_single i, hV]
  filter_upwards [h, hk, hc] with t ht ht' ht''
  exact ht _ ht' ht'' i

theorem alternatives (h : ∀ t, Alternatives (D t) (N t)) :
    Alternatives δ (P.relations N) := by
  intro S
  exact (Ultrafilter.eventually_or.mp (Eventually.of_forall (f := (U : Filter ℕ))
    (fun t ↦ h t S))).imp (P.eliminates N S) (P.generates N hd S)

end FieldLimit

end DifferentialModule.OrderFiltration
