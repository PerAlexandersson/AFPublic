/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Basic.Complex.Basic
public import AFPublic.Shared.RingTheory.MvPolynomial.Generically
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.Module.PerfectSpace
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.LocallyCompactRegular
import AFPublic.Shared.AlgebraicGeometry.AffineVariety.AffineZariski

/-!
# Avoiding countably many hypersurfaces in complex affine space

Every nonempty principal open meets the common nonvanishing locus of a
countable family of nonzero polynomials. This follows by Baire's theorem
for the usual topology on the complex affine space.
-/

public section

namespace MvPolynomial.Generically

/-- A generic property holds at a point avoiding all zeros in a countable
family of nonzero polynomials on finite-dimensional complex affine space. -/
theorem exists_avoiding_countably_many {σ I : Type} [Finite σ] [Countable I]
    {P : (σ → ℂ) → Prop} (hp : Generically ℂ P) (F : I → MvPolynomial σ ℂ)
    (hF : ∀ i, F i ≠ 0) : ∃ x, P x ∧ ∀ i, eval x (F i) ≠ 0 := by
  classical
  obtain ⟨p, hp, hP⟩ := hp
  let U (q : MvPolynomial σ ℂ) : Set (σ → ℂ) := {x | eval x q ≠ 0}
  have hUopen (q : MvPolynomial σ ℂ) : IsOpen (U q) :=
    isOpen_ne_fun q.continuous_eval continuous_const
  have hUdense (q : MvPolynomial σ ℂ) (hq : q ≠ 0) : Dense (U q) := by
    apply interior_compl_eq_empty_iff_dense.mp
    by_contra hn
    apply hq
    refine eval_eq_zero_of_eq_zero_on_nonempty_interior (S := (U q)ᶜ)
      (Set.nonempty_iff_ne_empty.mpr hn) fun x hx ↦ ?_
    exact not_not.mp ((Set.mem_compl_iff (U q) x).mp hx)
  have hdense : Dense (⋂ i, U (F i)) :=
    dense_iInter_of_isOpen (fun i ↦ hUopen (F i)) fun i ↦ hUdense (F i) (hF i)
  obtain ⟨x, hxp, hxF⟩ := hdense.inter_open_nonempty (U p) (hUopen p) (hUdense p hp).nonempty
  exact ⟨x, hP x hxp, fun i ↦ Set.mem_iInter.mp hxF i⟩

end MvPolynomial.Generically
