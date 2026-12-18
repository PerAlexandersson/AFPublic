/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.TraceModuleFrame
public import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic

/-!
# Limits of commuting frames for Lemma 9.2 (`lem:symbol`)

We use the quotient of a product of possibly different fields by the ideal of
sequences vanishing on a large set. All transfers below use just the quotient
map, its surjectivity and its kernel.
-/

public section

noncomputable section

open Filter

namespace DifferentialModule.OrderFiltration

universe u

/-- Scalar data used for taking limits in a fixed number of coordinates. -/
structure FieldLimit (K : ℕ → Type u) [∀ t, Field (K t)] (U : Ultrafilter ℕ)
    (L : Type u) [Field L] where
  q : (∀ t, K t) →+* L
  onto : Function.Surjective q
  zero : ∀ x, q x = 0 ↔ ∀ᶠ t in (U : Filter ℕ), x t = 0

namespace FieldLimit

variable {K : ℕ → Type u} [∀ t, Field (K t)] {U : Ultrafilter ℕ}
  {L : Type u} [Field L] (P : FieldLimit K U L) {m n : ℕ}

theorem exists_field (K : ℕ → Type u) [∀ t, Field (K t)] (U : Ultrafilter ℕ) :
    ∃ (L : Type u) (_ : Field L), Nonempty (FieldLimit K U L) := by
  let I : Ideal (∀ t, K t) :=
    { carrier := {x | ∀ᶠ t in (U : Filter ℕ), x t = 0}
      zero_mem' := Eventually.of_forall fun _ ↦ rfl
      add_mem' := fun hx hy ↦ (hx.and hy).mono fun _ h ↦ by
        rw [Pi.add_apply, h.1, h.2, zero_add]
      smul_mem' := fun c _ hx ↦ hx.mono fun _ h ↦ by
        rw [smul_eq_mul, Pi.mul_apply, h, mul_zero] }
  have : I.IsMaximal := by
    refine Ideal.isMaximal_iff.mpr ⟨fun h ↦ ?_, fun J x h hne hx ↦ ?_⟩
    · obtain ⟨t, ht⟩ := (show ∀ᶠ t in (U : Filter ℕ), (1 : K t) = 0 from h).exists
      exact one_ne_zero ht
    · have h' : ∀ᶠ t in (U : Filter ℕ), x t ≠ 0 :=
        Ultrafilter.frequently_iff_eventually.mp (not_eventually.mp hne)
      have hd : 1 - x⁻¹ * x ∈ J := h (h'.mono fun t ht ↦ by
        simp [Pi.sub_apply, ht])
      simpa using J.add_mem hd (J.mul_mem_left x⁻¹ hx)
  let := Ideal.Quotient.field I
  exact ⟨_, inferInstance, ⟨⟨Ideal.Quotient.mk I, Ideal.Quotient.mk_surjective,
    fun _ ↦ Ideal.Quotient.eq_zero_iff_mem⟩⟩⟩

theorem eq (x y : ∀ t, K t) :
    P.q x = P.q y ↔ ∀ᶠ t in (U : Filter ℕ), x t = y t := by
  rw [← sub_eq_zero, ← map_sub, P.zero]
  simp only [Pi.sub_apply, sub_eq_zero]

include P in
theorem charZero [∀ t, CharZero (K t)] : CharZero L := by
  constructor
  intro i j h
  obtain ⟨t, ht⟩ := ((P.eq i j).mp (by simpa using h)).exists
  simpa using ht

/-- A failed universal assertion would have a sequence of counterexamples. -/
theorem all {A : ℕ → Type*} [∀ t, Nonempty (A t)] {p : ∀ t, A t → Prop}
    (h : ∀ x : ∀ t, A t, ∀ᶠ t in (U : Filter ℕ), p t (x t)) :
    ∀ᶠ t in (U : Filter ℕ), ∀ y, p t y := by
  classical
  have aux (t : ℕ) : ∃ x, p t x → ∀ y, p t y := by
    by_cases ht : ∀ y, p t y
    · exact ⟨Classical.arbitrary _, fun _ ↦ ht⟩
    push Not at ht
    obtain ⟨y, hy⟩ := ht
    exact ⟨y, fun h ↦ (hy h).elim⟩
  choose x hx using aux
  exact (h x).mono hx

theorem imp {p r : ℕ → Prop}
    (h : (∀ᶠ t in (U : Filter ℕ), p t) → ∀ᶠ t in (U : Filter ℕ), r t) :
    ∀ᶠ t in (U : Filter ℕ), p t → r t := by
  by_cases hp : ∀ᶠ t in (U : Filter ℕ), p t
  · exact (h hp).mono fun _ hr _ ↦ hr
  exact (Ultrafilter.frequently_iff_eventually.mp (not_eventually.mp hp)).mono
    fun _ hn h' ↦ (hn h').elim

variable (D : ∀ t, Derivation ℤ (K t) (K t))

/-- Each derivation descends, as equality on a large set implies equality of derivatives. -/
theorem exists_derivation : ∃ d : Derivation ℤ L L,
    ∀ x, d (P.q x) = P.q (fun t ↦ D t (x t)) := by
  let f (z : L) := P.q (fun t ↦ D t (P.onto.hasRightInverse.choose z t))
  have hf (x) : f (P.q x) = P.q (fun t ↦ D t (x t)) := by
    apply (P.eq _ _).mpr
    exact ((P.eq _ x).mp (P.onto.hasRightInverse.choose_spec _)).mono
      fun t ht ↦ congrArg (D t) ht
  let g : L →+ L :=
    { toFun := f
      map_zero' := by rw [← map_zero P.q, hf, P.eq]; simp
      map_add' := by
        intro x y
        obtain ⟨x, rfl⟩ := P.onto x
        obtain ⟨y, rfl⟩ := P.onto y
        rw [← map_add, hf, hf, hf, ← map_add]
        simp [Pi.add_def] }
  refine ⟨Derivation.mk' g.toIntLinearMap ?_, hf⟩
  intro x y
  obtain ⟨x, rfl⟩ := P.onto x
  obtain ⟨y, rfl⟩ := P.onto y
  change f (P.q x * P.q y) = P.q x * f (P.q y) + P.q y * f (P.q x)
  rw [← map_mul, hf, hf, hf, ← map_mul, ← map_mul, ← map_add]
  simp [Derivation.leibniz, Pi.mul_def, Pi.add_def]

/-- Coordinatewise image of a sequence of direction vectors. -/
@[expose] def vec (x : ∀ t, Fin m → K t) : Fin m → L :=
  fun i ↦ P.q (fun t ↦ x t i)

theorem vec_onto : Function.Surjective (P.vec (m := m)) := by
  intro x
  choose v hv using fun i ↦ P.onto (x i)
  exact ⟨fun t i ↦ v i t, funext hv⟩

theorem vec_zero (x : ∀ t, Fin m → K t) :
    P.vec x = 0 ↔ ∀ᶠ t in (U : Filter ℕ), x t = 0 := by
  simp only [funext_iff, vec, Pi.zero_apply, P.zero, eventually_all]

theorem vec_single (i : Fin m) :
    P.vec (fun t ↦ Pi.single i (1 : K t)) = Pi.single i 1 := by
  ext j
  by_cases h : j = i
  · subst j
    simp only [vec, Pi.single_eq_same]
    exact map_one P.q
  simp only [vec, Pi.single_eq_of_ne h]
  exact map_zero P.q

/-- A subspace of a fixed coordinate space is the kernel of a square matrix.
Lift its columns to obtain subspaces over the original fields. -/
theorem subspaces (W : Submodule L (Fin m → L)) :
    ∃ V : ∀ t, Submodule (K t) (Fin m → K t), ∀ x,
      P.vec x ∈ W ↔ ∀ᶠ t in (U : Filter ℕ), x t ∈ V t := by
  obtain ⟨T, hT⟩ := W.exists_isCompl
  let f := T.projection W hT.symm
  choose b hb using fun i : Fin m ↦ P.vec_onto (f (Pi.single i 1))
  let g (t : ℕ) := Fintype.linearCombination (K t) (fun i ↦ b i t)
  refine ⟨fun t ↦ LinearMap.ker (g t), fun x ↦ ?_⟩
  have he : f (P.vec x) = P.vec (fun t ↦ g t (x t)) := by
    have e : P.vec x = ∑ i, P.vec x i • (Pi.single i 1 : Fin m → L) := by
      ext k
      simp [Finset.sum_apply, Pi.single_apply]
    rw [e, map_sum]
    simp_rw [map_smul, ← hb]
    ext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vec, g,
      Fintype.linearCombination_apply, ← map_mul, ← map_sum]
    apply congrArg P.q
    ext t
    simp only [Pi.mul_apply, Finset.sum_apply]
  rw [← Submodule.projection_apply_eq_zero_iff hT.symm, he, P.vec_zero]
  rfl

variable {D : ∀ t, Fin m → Derivation ℤ (K t) (K t)}
  {δ : Fin m → Derivation ℤ L L}
  (hd : ∀ i x, δ i (P.q x) = P.q (fun t ↦ D t i (x t)))

include hd

theorem act (x : ∀ t, Fin m → K t) (c : ∀ t, K t) :
    vectorField δ (P.vec x) (P.q c) = P.q (fun t ↦ vectorField (D t) (x t) (c t)) := by
  simp only [vectorField_apply, vec, hd, ← map_mul, ← map_sum]
  apply congrArg P.q
  ext t
  simp only [Pi.mul_apply, Finset.sum_apply]

theorem bracket (x y : ∀ t, Fin m → K t) :
    vectorBracket δ (P.vec x) (P.vec y) =
      P.vec (fun t ↦ vectorBracket (D t) (x t) (y t)) := by
  ext i
  change vectorField δ (P.vec x) (P.q (fun t ↦ y t i)) -
    vectorField δ (P.vec y) (P.q (fun t ↦ x t i)) = _
  rw [P.act hd, P.act hd, ← map_sub]
  rfl

theorem independent (hi : ∀ t, LinearIndependent (K t) (D t)) :
    LinearIndependent L δ := by
  refine Fintype.linearIndependent_iff.mpr fun v hv ↦ ?_
  obtain ⟨x, rfl⟩ := P.vec_onto v
  have hz : vectorField δ (P.vec x) = 0 := hv
  have h : ∀ᶠ t in (U : Filter ℕ), ∀ c, vectorField (D t) (x t) c = 0 := by
    refine all fun c ↦ (P.zero _).mp ?_
    rw [← P.act hd, hz]
    rfl
  have hx : P.vec x = 0 := (P.vec_zero x).mpr (h.mono fun t ht ↦
    funext (Fintype.linearIndependent_iff.mp (hi t) _ (DFunLike.ext _ _ ht)))
  exact fun i ↦ congrFun hx i

theorem commute (hc : ∀ t i j c, D t i (D t j c) = D t j (D t i c)) :
    ∀ i j c, δ i (δ j c) = δ j (δ i c) := by
  intro i j c
  obtain ⟨x, rfl⟩ := P.onto c
  rw [hd, hd, hd, hd]
  exact congrArg P.q (funext fun t ↦ hc t i j _)

end FieldLimit

end DifferentialModule.OrderFiltration
