/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.Reciprocity
import Mathlib.Tactic
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.ExceptionalLattice
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.GcdOne
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.Connectivity
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.ExceptionalExtension
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.GcdCodimension
import AFPublic.Shared.RingTheory.MvPolynomial.Generically
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.CharZero.Infinite

/-!
# Presenting opens and exceptional-divisor inputs

## Main declarations

* `StablePresentingOpen`: a polynomial-open presentation with stable points.
* `OrbitPresentation`: the orbit-quotient part of a presentation, without a GIT assertion.
* `ExceptionalDivisorWitness`, `ExistsExceptionalDivisorWitness`: the divisor input.
* `PerpendicularProjectionOpen`: the separate, unproved transport of the presenting open.
* `unitGcdOne_of_no_divisorial_complement`: the endpoint without a codimension detour.

Source: companion `models-proposition-1`; round-12 blueprint §§2a and 4.
Projectivity is used through the precise weight-space rigidity premise below. We do not
claim that an arbitrary stable open has a projective quotient. Orbit presentations only
record closed-point orbits; transporting schemes, families, torsors and polarizations is
strictly stronger and is not proved here. In particular open transport is not supplied
by a dimension-lattice embedding.
-/

@[expose] public section

noncomputable section

namespace Quiver.RepSpace.Reduction

variable {k : Type*} [Field k]
variable {Q : Type} [Fintype Q] [Quiver Q]

/-- The subdimension form of stability implies the weak subobject inequalities. -/
theorem IsDimensionStable.isSemistable {b : Q → ℕ} {θ : Q → ℤ}
    {B : CoordRep k Q b} (hB : IsDimensionStable θ B) : IsSemistable θ B := by
  intro K
  let d : Q → ℕ := fun v ↦ Module.finrank k (K.carrier v)
  change weight θ d ≤ 0
  by_cases hd : d = 0
  · simp [hd, weight]
  by_cases hdb : d = b
  · rw [hdb, hB.2.1]
  exact (hB.2.2 d hd hdb ⟨K, fun _ ↦ rfl⟩).le

/-- A nonempty stable open, with an explicit nonempty principal open inside it.
The latter lets downstream users obtain generic stability without an extra openness theorem. -/
structure StablePresentingOpen (b : Q → ℕ) (θ : Q → ℤ) where
  points : Set (CoordRep k Q b)
  isOpen : @IsOpen (RepVar b → k) (AlgebraicGeometry.affineZariskiTopology k (RepVar b))
    {x | (arrowCoords b b k).symm x ∈ points}
  generic_mem : MvPolynomial.Generically k fun x : RepVar b → k ↦
    (arrowCoords b b k).symm x ∈ points
  stable : ∀ B ∈ points, IsDimensionStable θ B

namespace StablePresentingOpen

variable {b : Q → ℕ} {θ : Q → ℤ} (O : StablePresentingOpen (k := k) b θ)

include O in
theorem generically_stable : MvPolynomial.Generically k fun x : RepVar b → k ↦
    IsDimensionStable θ ((arrowCoords b b k).symm x) :=
  MvPolynomial.Generically.mono O.generic_mem (fun _ hx ↦ O.stable _ hx)

theorem nonempty [Infinite k] : O.points.Nonempty := by
  exact O.generic_mem.exists_point.elim fun _ hx ↦ ⟨_, hx⟩

end StablePresentingOpen

variable [∀ i j : Q, Fintype (i ⟶ j)]

/-- An orbit presentation on closed points. No projective scheme or torsor is asserted.
The same `S` can be used on both sides to record preservation of this quotient. -/
structure OrbitPresentation {b : Q → ℕ} (O : Set (CoordRep k Q b)) (S : Type*) where
  quotientMap : O → S
  surjective : Function.Surjective quotientMap
  fiber_iff : ∀ A B : O, quotientMap A = quotientMap B ↔
    ∃ g : GaugeGroup k Q (fun v ↦ Fin (b v) → k), g • A.val = B.val

/-- A prime hypersurface contained in the complement. This equation-level condition is
sufficient for the reduction and avoids choices of irreducible-component schemes. -/
def HasDivisorialComplement {b : Q → ℕ} (O : Set (CoordRep k Q b)) : Prop :=
  ∃ f : MvPolynomial (RepVar b) k, Irreducible f ∧
    ∀ B ∈ O, MvPolynomial.eval (arrowCoords b b k B) f ≠ 0

/-- The exact consequence of a projective integral geometric quotient needed for divisor
extraction: a semi-invariant prime invertible on the open spans its complete weight space.
This is a premise, not a theorem about arbitrary stable opens. -/
def DivisorWeightRigidity {b : Q → ℕ} (O : Set (CoordRep k Q b)) : Prop :=
  ∀ (f : MvPolynomial (RepVar b) k) (χ : Q → ℤ), Irreducible f →
    (∀ B ∈ O, MvPolynomial.eval (arrowCoords b b k B) f ≠ 0) →
    f ∈ semiInvariants k b χ →
    semiInvariants k b χ = Submodule.span k {f}

/-- The exceptional representation cutting out the chosen complement prime. -/
structure ExceptionalDivisorWitness (b : Q → ℕ) (O : Set (CoordRep k Q b))
    (f : MvPolynomial (RepVar b) k) where
  e : Q → ℕ
  E : CoordRep k Q e
  nonzero : e ≠ 0
  stable : IsDimensionStable (eulerWeightRight b) E
  hom_self : Module.finrank k (homSpace E E) = 1
  ext_self : Subsingleton (extSpace E E)
  circ_one : circ k e b = 1
  indexing : AIdx e b ≃ VIdx e b
  determinant_component : Associated (schofieldPolyRight indexing E) f
  perp_open : ∀ W ∈ O, Subsingleton (homSpace E W) ∧ Subsingleton (extSpace E W)

namespace ExceptionalDivisorWitness

variable {b : Q → ℕ} {O : Set (CoordRep k Q b)} {f : MvPolynomial (RepVar b) k}

/-- The exceptional root has self-Euler one. -/
theorem selfEuler (W : ExceptionalDivisorWitness b O f) :
    eulerForm Q (fun v ↦ (W.e v : ℤ)) (fun v ↦ (W.e v : ℤ)) = 1 := by
  let _ := W.ext_self
  have h := finrank_homSpace_sub_finrank_extSpace W.E W.E
  simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, W.hom_self,
    Module.finrank_zero_of_subsingleton, Nat.cast_one, Nat.cast_zero, sub_zero] using h.symm

/-- A point of the old presenting open gives an actual natural target lift. -/
theorem exists_target_dimension (W : ExceptionalDivisorWitness b O f)
    (L : PerpendicularLatticeData k W.e) (hO : O.Nonempty) :
    ∃ b' : L.reduced.Vertex → ℕ, L.dimMap b' = b := by
  obtain ⟨B, hB⟩ := hO
  obtain ⟨hH, hE⟩ := W.perp_open B hB
  let _ := hH
  let _ := hE
  exact L.exists_dim_preimage_of_perp W.E B

end ExceptionalDivisorWitness

/-- The divisor-extraction input. The rigidity premise is the explicitly isolated
projective-quotient consequence. Generalized Fulton and determinant/Jordan--Hölder theory
are needed for this implication; none are asserted by defining this proposition. -/
def ExistsExceptionalDivisorWitness (k : Type*) [Field k] (Q : Type) [Fintype Q]
    [Quiver Q] [∀ i j : Q, Fintype (i ⟶ j)] : Prop :=
  ∀ (height : Q → ℕ), IsAcyclicBy height →
    ∀ (b : Q → ℕ) (θ : Q → ℤ) (O : StablePresentingOpen (k := k) b θ),
    (∀ v, 0 < b v) → DivisorWeightRigidity O.points →
    ∀ f : MvPolynomial (RepVar b) k, Irreducible f →
    (∀ B ∈ O.points, MvPolynomial.eval (arrowCoords b b k B) f ≠ 0) →
    Nonempty (ExceptionalDivisorWitness b O.points f)

/-- The DW existence assertion, separately from the numerical consequences proved earlier. -/
def ExistsPerpendicularLattice (k : Type*) [Field k] (Q : Type) [Fintype Q]
    [Quiver Q] [∀ i j : Q, Fintype (i ⟶ j)] : Prop :=
  ∀ (height : Q → ℕ), IsAcyclicBy height →
    ∀ (e : Q → ℕ) (E : CoordRep k Q e), e ≠ 0 →
    Module.finrank k (homSpace E E) = 1 → Subsingleton (extSpace E E) →
    Nonempty (PerpendicularLatticeData k e)

/-- The two named existence inputs produce an exceptional witness, a smaller numerical
quiver, and a natural target dimension. No coefficient or source-extension input is used. -/
theorem exists_exceptionalProjectionData [Infinite k]
    (hdivisor : ExistsExceptionalDivisorWitness k Q)
    (hDW : ExistsPerpendicularLattice k Q)
    (height : Q → ℕ) (hQ : IsAcyclicBy height)
    (b : Q → ℕ) (θ : Q → ℤ) (O : StablePresentingOpen (k := k) b θ)
    (hsincere : ∀ v, 0 < b v) (hrigid : DivisorWeightRigidity O.points)
    (f : MvPolynomial (RepVar b) k) (hf : Irreducible f)
    (hmiss : ∀ B ∈ O.points, MvPolynomial.eval (arrowCoords b b k B) f ≠ 0) :
    ∃ (W : ExceptionalDivisorWitness b O.points f) (L : PerpendicularLatticeData k W.e)
      (b' : L.reduced.Vertex → ℕ), L.dimMap b' = b := by
  obtain ⟨W⟩ := hdivisor height hQ b θ O hsincere hrigid f hf hmiss
  obtain ⟨L⟩ := hDW height hQ W.e W.E W.nonzero W.hom_self W.ext_self
  exact ⟨W, L, W.exists_target_dimension L O.nonempty⟩

/-- Family/open transport, kept separate from pointwise stability and the lattice input.
Even the closed-point quotient statement is additional to the numerical DW package. -/
def PerpendicularProjectionOpen {e b : Q → ℕ} (L : PerpendicularLatticeData k e)
    {θ : Q → ℤ} (O : StablePresentingOpen (k := k) b θ) {S : Type*}
    (_presentation : OrbitPresentation O.points S) (b' : L.reduced.Vertex → ℕ)
    (θ' : L.reduced.Vertex → ℤ) : Prop :=
  ∃ O' : StablePresentingOpen (k := k) b' θ',
    Nonempty (OrbitPresentation O'.points S)

omit [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] in
/-- Absence of complement primes is precisely the hypersurface-meeting endpoint. -/
theorem no_divisorial_complement_iff {b : Q → ℕ} (O : Set (CoordRep k Q b)) :
    ¬ HasDivisorialComplement O ↔ EveryPrimeHypersurfaceMeets O := by
  classical
  simp only [HasDivisorialComplement, EveryPrimeHypersurfaceMeets]
  push Not
  rfl

/-- Once no divisor remains, fixed-divisor instability gives gcd one directly.
This avoids needing the converse codimension theorem for closed affine subsets. -/
theorem unitGcdOne_of_no_divisorial_complement [IsAlgClosed k] [CharZero k]
    {b : Q → ℕ} {θ : Q → ℤ} (O : StablePresentingOpen (k := k) b θ)
    (hDS : DeterminantalSpanning k b) (hθ : semiInvariants k b θ ≠ ⊥)
    (hstop : ¬ HasDivisorialComplement O.points) :
    ∀ f : MvPolynomial (RepVar b) k, Irreducible f →
      ∃ s ∈ semiInvariants k b θ, ¬ f ∣ s :=
  unitGcdOne_of_hypersurface_meets hDS hθ O.points
    (fun B hB ↦ (O.stable B hB).isSemistable)
    ((no_divisorial_complement_iff O.points).mp hstop)

end Quiver.RepSpace.Reduction
