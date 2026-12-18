/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.CharacterStabilityFrontier
public import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.Tactic

/-!
# The geometric positive-character-ray open

## Main declarations

* `rayOpen`: the union of the principal opens of all positive-degree semi-invariants.
* `rayOpenScheme`, `rayOpenι`: its open subscheme and open immersion.
* `coordinatePoint_mem_rayOpen_iff`: its field points are exactly AF's
  `CharacterNonvanishing` locus.
* `semistable_of_mem_rayOpen`: the existing easy King direction on that open.
* `mem_rayOpen_comap_iff`: the all-prime, arbitrary-algebra interpretation of this open.

Source: fine-model roadmap, Steps 2 and 5. This is the geometric ray open, whose equality
with the full numerical semistable open is Step 6, not an assumption in this construction.
The arbitrary-algebra formula allows a different nonvanishing section at each prime.
-/

public section

noncomputable section

namespace Quiver.RepSpace.Moduli

open AlgebraicGeometry CategoryTheory

variable {k Q : Type} [Field k] [Fintype Q] [Quiver.{0} Q]
variable [∀ i j : Q, Fintype (i ⟶ j)] (b : Q → ℕ) (χ : Q → ℤ)

/-- The actual union of principal opens; every positive degree and every section is included. -/
@[expose] def rayOpen : (Spec (.of (MvPolynomial (RepVar b) k))).Opens :=
  ⨆ n : ℕ, ⨆ (_hn : 0 < n), ⨆ s : semiInvariants k b (n • χ),
    PrimeSpectrum.basicOpen (s : MvPolynomial (RepVar b) k)

/-- Membership includes arbitrary scheme points, without a closed-point restriction. -/
theorem mem_rayOpen_iff (p : PrimeSpectrum (MvPolynomial (RepVar b) k)) :
    p ∈ rayOpen (k := k) b χ ↔
      ∃ n : ℕ, 0 < n ∧ ∃ s ∈ semiInvariants k b (n • χ), s ∉ p.asIdeal := by
  change p ∈ (⨆ n : ℕ, ⨆ (_hn : 0 < n),
    ⨆ s : semiInvariants k b (n • χ), PrimeSpectrum.basicOpen s.val) ↔ _
  simp only [TopologicalSpace.Opens.mem_iSup, PrimeSpectrum.mem_basicOpen]
  constructor
  · rintro ⟨n, hn, s, hs⟩
    exact ⟨n, hn, s.val, s.property, hs⟩
  · rintro ⟨n, hn, s, hs, hv⟩
    exact ⟨n, hn, ⟨s, hs⟩, hv⟩

/-- The open subscheme, with its inherited structure sheaf. -/
abbrev rayOpenScheme : Scheme := (rayOpen (k := k) b χ).toScheme

/-- The presenting open immersion into the affine representation scheme. -/
@[expose] def rayOpenι : rayOpenScheme (k := k) b χ ⟶
    Spec (.of (MvPolynomial (RepVar b) k)) := (rayOpen (k := k) b χ).ι

instance : IsOpenImmersion (rayOpenι (k := k) b χ) := by
  unfold rayOpenι
  infer_instance

variable {b χ}

/-- The prime of a coordinate-valued point over the ground field. -/
@[expose] def coordinatePoint (x : RepVar b → k) :
    PrimeSpectrum (MvPolynomial (RepVar b) k) :=
  ⟨RingHom.ker (MvPolynomial.eval x), RingHom.ker_isPrime _⟩

/-- The geometric open agrees with the existing positive-ray field-point predicate. -/
theorem coordinatePoint_mem_rayOpen_iff (B : CoordRep k Q b) :
    coordinatePoint (arrowCoords b b k B) ∈ rayOpen (k := k) b χ ↔
      Reduction.CharacterNonvanishing b χ B := by
  rw [mem_rayOpen_iff]
  rfl

/-- Reusing AF's easy King direction gives numerical semistability and total balance. -/
theorem semistable_of_mem_rayOpen [Infinite k] (B : CoordRep k Q b)
    (hB : coordinatePoint (arrowCoords b b k B) ∈ rayOpen (k := k) b χ) :
    IsSemistable χ B ∧ weight χ b = 0 := by
  exact Reduction.semistable_and_balanced_of_characterNonvanishing b χ B
    ((coordinatePoint_mem_rayOpen_iff B).mp hB)

/-- Under the separately stated King converse, equality with the numerical locus follows.
This does not assume or construct a quotient. -/
theorem coordinatePoint_mem_rayOpen_iff_semistable [Infinite k]
    (hKing : Reduction.CharacterKingNonvanishingInput (k := k) b χ)
    (hχ : weight χ b = 0) (B : CoordRep k Q b) :
    coordinatePoint (arrowCoords b b k B) ∈ rayOpen (k := k) b χ ↔ IsSemistable χ B := by
  exact (coordinatePoint_mem_rayOpen_iff B).trans
    (Reduction.characterNonvanishing_iff b χ hKing hχ B)

/-- Over any value algebra, a prime lies in the inverse image exactly when some positive
section does not vanish at that prime. This includes nonclosed primes and nonreduced algebras. -/
theorem mem_rayOpen_comap_iff {T : Type} [CommRing T] [Algebra k T]
    (x : RepVar b → T) (p : PrimeSpectrum T) :
    PrimeSpectrum.comap (MvPolynomial.aeval x).toRingHom p ∈ rayOpen (k := k) b χ ↔
      ∃ n : ℕ, 0 < n ∧ ∃ s ∈ semiInvariants k b (n • χ),
        MvPolynomial.aeval x s ∉ p.asIdeal := by
  rw [mem_rayOpen_iff]
  rfl

end Quiver.RepSpace.Moduli
