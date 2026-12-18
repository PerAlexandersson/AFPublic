/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Moduli.RayOpen
import AFPublic.Shared.RepresentationTheory.Quiver.SemiInvariant.WeightSpaces
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic

/-! # A single level for the positive character ray -/

public section

namespace Quiver.RepSpace.Moduli

variable {k Q : Type} [Field k] [Fintype Q] [Quiver.{0} Q]
  [∀ i j : Q, Fintype (i ⟶ j)]

/-- One positive level, and all its positive multiples, cover the ray open
at every prime. The level may depend on the quiver, dimension and character. -/
theorem exists_rayOpen_level (b : Q → ℕ) (χ : Q → ℤ) :
    ∃ m : ℕ, 0 < m ∧ ∀ l : ℕ, 0 < l → m ∣ l →
      ∀ p : PrimeSpectrum (MvPolynomial (RepVar b) k),
        p ∈ rayOpen (k := k) b χ ↔
          ∃ s ∈ semiInvariants k b (l • χ), s ∉ p.asIdeal := by
  classical
  let R := MvPolynomial (RepVar b) k
  let S : Set R := {s | ∃ n : ℕ, 0 < n ∧ s ∈ semiInvariants k b (n • χ)}
  obtain ⟨t, ht, he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := R) S).mp
    (isNoetherian_def.mp (inferInstance : IsNoetherian R R) _)
  have h (s : t) : ∃ n : ℕ, 0 < n ∧ s.val ∈ semiInvariants k b (n • χ) :=
    ht s.property
  choose n hn hs using h
  refine ⟨∏ s : t, n s, Finset.prod_pos (fun i _ => hn i), fun l hl hml p => ?_⟩
  rw [mem_rayOpen_iff]
  constructor
  · rintro ⟨u, hu, f, hf, hfp⟩
    by_contra! hbad
    have hle : Submodule.span R S ≤ p.asIdeal := by
      rw [he, Submodule.span_le]
      intro x hx
      let i : t := ⟨x, hx⟩
      obtain ⟨d, hd⟩ := (Finset.dvd_prod_of_mem n (Finset.mem_univ i)).trans hml
      apply p.isPrime.mem_of_pow_mem d
      apply hbad
      rw [hd, mul_comm, mul_smul]
      exact pow_mem_semiInvariants (hs i) d
    exact hfp (hle (Submodule.subset_span (show f ∈ S from ⟨u, hu, hf⟩)))
  · rintro ⟨s, hs, hsp⟩
    exact ⟨l, hl, s, hs, hsp⟩

end Quiver.RepSpace.Moduli
