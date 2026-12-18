/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.Quiver.PathCounts
public import Mathlib.Algebra.MvPolynomial.Basic
import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.PathFirstInduction
import Mathlib.Tactic

/-! # Scalar arrow coefficients at the endpoints of actual paths -/

public section

noncomputable section

namespace Quiver.RepSpace.Spanning

variable {k Q : Type*} [CommRing k] [Quiver Q]

/-- One scalar variable for each actual arrow, including parallel arrows. -/
abbrev ScalarArrow (Q : Type*) [Quiver Q] := Σ i : Q, Σ j : Q, (i ⟶ j)

/-- The arrow-monomial exponent of an actual path. -/
@[expose]
def scalarArrowCounts {i j : Q} (p : Path i j) : ScalarArrow Q →₀ ℕ :=
  p.labelCounts (fun {i j} a ↦ ⟨i, j, a⟩)

@[simp]
theorem scalarArrowCounts_nil (i : Q) :
    scalarArrowCounts (Path.nil : Path i i) = 0 := rfl

@[simp]
theorem scalarArrowCounts_cons {i j t : Q} (p : Path i j) (a : j ⟶ t) :
    scalarArrowCounts (p.cons a) = scalarArrowCounts p + Finsupp.single ⟨j, t, a⟩ 1 :=
  rfl

theorem scalarArrowCounts_comp {i j t : Q} (p : Path i j) (q : Path j t) :
    scalarArrowCounts (p.comp q) = scalarArrowCounts p + scalarArrowCounts q :=
  Path.labelCounts_comp _ p q

variable {height : Q → ℕ} (hQ : ∀ i j : Q, (i ⟶ j) → height i < height j)

include hQ

/-- Any arrow occurring in a path has its head below or at the terminal vertex. -/
theorem scalarArrowCounts_head_le {i j : Q} (p : Path i j) (a : ScalarArrow Q)
    (ha : scalarArrowCounts p a ≠ 0) : height a.2.1 ≤ height j := by
  classical
  induction p with
  | nil => simp at ha
  | @cons j t p e ih =>
    by_cases he : (⟨j, t, e⟩ : ScalarArrow Q) = a
    · subst a
      exact le_rfl
    · have hp : scalarArrowCounts p a ≠ 0 := by
        simpa [scalarArrowCounts_cons, Finsupp.single_apply, he] using ha
      exact (ih hp).trans (hQ j t e).le

/-- Any arrow occurring in a path has its tail above or at the starting vertex. -/
theorem scalarArrowCounts_tail_le {i j : Q} (p : Path i j) (a : ScalarArrow Q)
    (ha : scalarArrowCounts p a ≠ 0) : height i ≤ height a.1 := by
  classical
  apply path_prepend_induction (C := fun i p ↦ scalarArrowCounts p a ≠ 0 →
    height i ≤ height a.1) ?_ ?_ i p ha
  · simp
  · intro i j e p ih hp
    by_cases he : (⟨i, j, e⟩ : ScalarArrow Q) = a
    · subst a
      exact le_rfl
    · have hc : scalarArrowCounts p a ≠ 0 := by
        simpa [scalarArrowCounts_comp, Hom.toPath, Finsupp.single_apply, he]
          using hp
      exact (hQ i j e).le.trans (ih hc)

/-- A path ending strictly before an arrow's head cannot contain that arrow. -/
theorem scalarArrowCounts_eq_zero_of_head_gt {i j : Q} (p : Path i j)
    (a : ScalarArrow Q) (ha : height j < height a.2.1) : scalarArrowCounts p a = 0 := by
  exact Classical.byContradiction fun hn ↦
    (not_lt_of_ge (scalarArrowCounts_head_le hQ p a hn)) ha

/-- A path beginning strictly after an arrow's tail cannot contain that arrow. -/
theorem scalarArrowCounts_eq_zero_of_tail_lt {i j : Q} (p : Path i j)
    (a : ScalarArrow Q) (ha : height a.1 < height i) : scalarArrowCounts p a = 0 := by
  exact Classical.byContradiction fun hn ↦
    (not_lt_of_ge (scalarArrowCounts_tail_le hQ p a hn)) ha

/-- If the multiplier ends at the path's endpoint, every other last-arrow term is zero. -/
theorem scalarArrowCounts_eq_zero_of_not_append
    {i s t : Q} (a : s ⟶ t) (p : Path i t)
    (hp : ∀ q : Path i s, p ≠ q.cons a) :
    scalarArrowCounts p ⟨s, t, a⟩ = 0 := by
  classical
  cases p with
  | nil => simp
  | @cons j t p e =>
    have he : (⟨j, t, e⟩ : ScalarArrow Q) ≠ ⟨s, t, a⟩ := by
      intro he
      obtain ⟨rfl, he⟩ := Sigma.mk.inj he
      obtain he := eq_of_heq he
      have he' : e = a := by simpa using he
      subst e
      exact hp p rfl
    have hc := scalarArrowCounts_eq_zero_of_head_gt hQ p
      (⟨s, t, a⟩ : ScalarArrow Q) (hQ j t e)
    simp [hc, he]

/-- If the multiplier starts at the path's start, every other first-arrow term is zero. -/
theorem scalarArrowCounts_eq_zero_of_not_prepend
    {i s t : Q} (a : i ⟶ s) (p : Path i t)
    (hp : ∀ q : Path s t, p ≠ a.toPath.comp q) :
    scalarArrowCounts p ⟨i, s, a⟩ = 0 := by
  classical
  cases hf : TauCeti.pathFirstArrowEquiv i t p with
  | inl hi =>
    obtain ⟨rfl⟩ := hi
    have he : p = Path.nil := (TauCeti.pathFirstArrowEquiv i i).injective
      (hf.trans (TauCeti.pathFirstArrowEquiv_nil i).symm)
    rw [he]
    simp
  | inr z =>
    rcases z with ⟨j, e, q⟩
    have heq : p = e.toPath.comp q := eq_prepend_of_first p e q hf
    rw [heq] at hp ⊢
    have he : (⟨i, j, e⟩ : ScalarArrow Q) ≠ ⟨i, s, a⟩ := by
      intro he
      have he := eq_of_heq (Sigma.mk.inj he).2
      obtain ⟨rfl, he⟩ := Sigma.mk.inj he
      have he' : e = a := eq_of_heq he
      subst e
      exact hp q rfl
    have hc := scalarArrowCounts_eq_zero_of_tail_lt hQ q
      (⟨i, s, a⟩ : ScalarArrow Q) (hQ i j e)
    simp [scalarArrowCounts_comp, Hom.toPath, hc, he]

/-- Polynomial coefficients away from the required terminal-arrow paths vanish. -/
theorem coeff_X_mul_eq_zero_of_not_append (P : MvPolynomial (ScalarArrow Q) k)
    {i s t : Q} (a : s ⟶ t) (p : Path i t)
    (hp : ∀ q : Path i s, p ≠ q.cons a) :
    (MvPolynomial.X (⟨s, t, a⟩ : ScalarArrow Q) * P).coeff (scalarArrowCounts p) = 0 := by
  classical
  have hz := scalarArrowCounts_eq_zero_of_not_append hQ a p hp
  simp only [MvPolynomial.coeff_X_mul', Finsupp.mem_support_iff, hz,
    ne_eq, not_true_eq_false, ite_false]

/-- Polynomial coefficients away from the required initial-arrow paths vanish. -/
theorem coeff_X_mul_eq_zero_of_not_prepend (P : MvPolynomial (ScalarArrow Q) k)
    {i s t : Q} (a : i ⟶ s) (p : Path i t)
    (hp : ∀ q : Path s t, p ≠ a.toPath.comp q) :
    (MvPolynomial.X (⟨i, s, a⟩ : ScalarArrow Q) * P).coeff (scalarArrowCounts p) = 0 := by
  classical
  have hz := scalarArrowCounts_eq_zero_of_not_prepend hQ a p hp
  simp only [MvPolynomial.coeff_X_mul', Finsupp.mem_support_iff, hz,
    ne_eq, not_true_eq_false, ite_false]

end Quiver.RepSpace.Spanning
