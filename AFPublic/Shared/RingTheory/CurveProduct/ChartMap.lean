/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.Derivation.FrameExpansion
import AFPublic.Shared.RingTheory.Derivation.ChartExpansion
import Mathlib.Tactic.Choose

/-! # Evaluation on an embedded factor of the product -/

public section

namespace Derivation.LineFrame

variable {K F E R D : Type} [Field K] [Field F] [Field E] [Field R] [Field D]
  [Algebra K F] [Algebra K R] [Algebra K E] [Algebra K D] [Algebra F E] [Algebra R D]
  {A : Subalgebra K F} {B : Subalgebra K R} {W : Subalgebra K E}

/-- A factor embedding sends the base chart into the product chart. -/
theorem chart_map_mem (e : F →ₐ[K] R) (f η : E →ₐ[K] D)
    (he : ∀ a, f (algebraMap F E a) = algebraMap R D (e a))
    (hf : ∀ x ∈ W, f x = η x) (hb : ∀ a ∈ A, e a ∈ B)
    {z : E} (hz : z ∈ chart A W.toSubring) : f z ∈ chart B (W.map η).toSubring := by
  let C := chart B (W.map η).toSubring
  have h : chart A W.toSubring ≤ C.comap f.toRingHom := by
    refine Subring.closure_le.mpr ?_
    rintro x (⟨a, ha, rfl⟩ | hx)
    · change f (algebraMap F E a) ∈ C
      rw [he]
      exact Subring.subset_closure (Or.inl ⟨_, hb a ha, rfl⟩)
    · change f x ∈ C
      rw [hf _ hx]
      exact Subring.subset_closure (Or.inr ⟨x, hx, rfl⟩)
  exact h hz

/-- Specializing a transported pairing is the same as transporting its
specialization on that factor. -/
theorem evaluation_map (e : F →ₐ[K] R) (f η : E →ₐ[K] D)
    (he : ∀ a, f (algebraMap F E a) = algebraMap R D (e a))
    (hf : ∀ x ∈ W, f x = η x)
    {y : A →ₐ[K] K} {ρ : B →ₐ[K] K}
    (hy : ∀ a : A, ∃ b : B, (b : R) = e a ∧ ρ b = y a)
    {g : chart A W.toSubring →+* E} {h : chart B (W.map η).toSubring →+* D}
    (hg : EvaluatesAt y g) (hh : EvaluatesAt ρ h)
    (z : chart A W.toSubring) (z' : chart B (W.map η).toSubring)
    (hz : (z' : D) = f z) : h z' = η (g z) := by
  obtain ⟨I, _, a, u, hu⟩ := chart_expansion A W.toSubring z.property
  choose b hb hb' using fun i ↦ hy (a i)
  let v (i : I) : (W.map η).toSubring := ⟨_, u i, (u i).property, rfl⟩
  have hv : (z' : D) = ∑ i, algebraMap R D (b i : R) * (v i : D) := by
    rw [hz, hu, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [map_mul, he, hf _ (u i).property, hb]
      rfl
  rw [hh I b v z' hv, hg I a u z hu, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [map_mul, η.commutes, hb']
    rfl

end Derivation.LineFrame
