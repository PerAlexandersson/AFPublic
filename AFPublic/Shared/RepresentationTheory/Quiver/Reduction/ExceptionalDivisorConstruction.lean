/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.FintypeOpposite

public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.ExceptionalDivisorRepair
public import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.DescentAssembly
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.InjectiveStabilization
import AFPublic.Shared.RepresentationTheory.Quiver.SemiInvariant.King
import Mathlib.Tactic
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.SourceRigidity
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.GaugeDivisibility
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.TwoCharacterModel
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularProjectives
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableDecomposition
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.CharZero.Infinite

/-! # Construction of the exceptional boundary witness -/

public section

noncomputable section

namespace Quiver.RepSpace.Reduction

variable {k Q : Type} [Field k] [IsAlgClosed k] [CharZero k]
variable [Fintype Q] [Quiver.{0} Q] [∀ i j : Q, Fintype (i ⟶ j)]

/-- Every field of the boundary witness is constructed; the open need only be nonempty
and have the stated complete weight-space rigidity. -/
theorem exceptionalDivisorWitness_of_spanning
    (hD : ∀ a : Q → ℕ, DeterminantalSpanning k a)
    (hDop : ∀ a : Qᵒᵖ → ℕ, DeterminantalSpanning k a)
    {height : Q → ℕ} (hQ : IsAcyclicBy height)
    {b : Q → ℕ} {O : Set (CoordRep k Q b)} (hO : O.Nonempty)
    (hb : ∀ i, 0 < b i) (hrigid : DivisorWeightRigidity O)
    {f : MvPolynomial (RepVar b) k} {χ : Q → ℤ} (hf : Irreducible f)
    (hmiss : ∀ B ∈ O, MvPolynomial.eval (arrowCoords b b k B) f ≠ 0)
    (hχ : f ∈ semiInvariants k b χ) : Nonempty (ExceptionalDivisorWitness b O f) := by
  classical
  have hne : semiInvariants k b χ ≠ ⊥ := fun hz ↦
    hf.ne_zero (by simpa only [hz, Submodule.mem_bot] using hχ)
  obtain ⟨e, he⟩ := leftWeightEffectivityInput_of_determinantalSpanning_opposite
    (hDop (fun i ↦ b i.unop)) χ hne
  have hw : coordLeftEulerWeight e = χ :=
    funext fun i ↦ he i (Nat.ne_of_gt (hb i))
  obtain ⟨W, hW⟩ := hO
  have hbalance : eulerForm Q (fun i ↦ (e i : ℤ)) (fun i ↦ (b i : ℤ)) = 0 := by
    rw [← weight_coordLeftEulerWeight, hw]
    exact weight_eq_zero_of_eval_ne_zero hχ W (hmiss W hW)
  let τ := schofieldIndexOfEulerZero e b hbalance
  have ht := targetDeterminantalSpanningInput_of_acyclic hQ hDop e b τ
  have hline : semiInvariants k b (coordLeftEulerWeight e) = Submodule.span k {f} := by
    rw [hw]
    exact hrigid f χ hf hmiss hχ
  obtain ⟨E, hE⟩ : ∃ E : CoordRep k Q e, schofieldPolyRight τ E ≠ 0 := by
    by_contra hn
    have hz : semiInvariants k b (coordLeftEulerWeight e) = ⊥ := by
      rw [ht, Submodule.span_eq_bot]
      rintro _ ⟨E, rfl⟩
      exact not_ne_iff.mp (fun h ↦ hn ⟨E, h⟩)
    apply hne
    rwa [hw] at hz
  have hm := schofieldPolyRight_mem_semiInvariants τ E
  rw [hline] at hm
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hm
  have hc0 : c ≠ 0 := fun hz ↦ hE (by simpa only [hz, zero_smul] using hc.symm)
  have hassoc : Associated (schofieldPolyRight τ E) f := by
    rw [← hc, MvPolynomial.smul_eq_C_mul]
    exact associated_unit_mul_left f (MvPolynomial.C c) (hc0.isUnit.map MvPolynomial.C)
  have he0 : e ≠ 0 := by
    intro hz
    have hzero : coordLeftEulerWeight e = 0 := by
      ext i
      simp [hz, coordLeftEulerWeight]
    have hfzero : f ∈ semiInvariants k b 0 := by
      simpa only [← hw, hzero] using hχ
    change f ∈ (semiInvariants k b 0 : Set (MvPolynomial (RepVar b) k)) at hfzero
    rw [semiInvariants_zero_eq_range_C hQ] at hfzero
    obtain ⟨c, rfl⟩ := hfzero
    exact hf.not_isUnit ((MvPolynomial.C_ne_zero.mp hf.ne_zero).isUnit.map MvPolynomial.C)
  have heval (B : CoordRep k Q b) (hB : B ∈ O) : schofieldDet τ E B ≠ 0 := by
    rw [← eval_schofieldPolyRight, ← hc, MvPolynomial.smul_eval]
    exact smul_ne_zero hc0 (hmiss B hB)
  have hperp (B : CoordRep k Q b) (hB : B ∈ O) :
      homSpace E B = ⊥ ∧ Subsingleton (extSpace E B) := by
    have hHom := (schofieldDet_ne_zero_iff τ E B).mp (heval B hB)
    refine ⟨hHom, (homSpace_eq_bot_iff_subsingleton_extSpace E B ?_).mp hHom⟩
    simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using hbalance
  have hprime := hassoc.symm.irreducible hf
  have hstable := stable_of_prime_sourceDeterminant_of_sincere_acyclic hQ hb E W he0 τ
    hprime (hperp W hW).1 (hperp W hW).2
  have h1 : circ k e b = 1 := by
    rw [circleReciprocityInput_of_determinantalSpanning_acyclic hQ hD hDop, hline]
    exact finrank_span_singleton hf.ne_zero
  have hExt := stable_source_rigid_of_circ_one hQ (hD e) (hDop (fun i ↦ e i.unop))
    τ E W hstable (heval W hW) h1
  refine ⟨⟨e, E, he0, hstable, finrank_homSpace_stable_self hstable, hExt, h1, τ,
    hassoc, fun B hB ↦ ?_⟩⟩
  exact ⟨Submodule.subsingleton_iff_eq_bot.mpr (hperp B hB).1, (hperp B hB).2⟩

/-- The repaired named exceptional-divisor input follows from common DW spanning. -/
theorem existsSemiInvariantExceptionalDivisorWitness_of_spanning
    (hD : ∀ a : Q → ℕ, DeterminantalSpanning k a)
    (hDop : ∀ a : Qᵒᵖ → ℕ, DeterminantalSpanning k a) :
    ExistsSemiInvariantExceptionalDivisorWitness k Q := by
  intro height hQ b θ O hb hrigid f χ hf hmiss hχ
  exact exceptionalDivisorWitness_of_spanning hD hDop hQ O.nonempty hb hrigid hf hmiss hχ

/-- On the actual Euler presenting open, the proved gauge argument supplies the character. -/
theorem exceptionalDivisorWitness_eulerOpen
    (hD : ∀ a : Q → ℕ, DeterminantalSpanning k a)
    (hDop : ∀ a : Qᵒᵖ → ℕ, DeterminantalSpanning k a)
    {height : Q → ℕ} (hQ : IsAcyclicBy height)
    {b : Q → ℕ} {ψ : Q → ℤ} (O : EulerPresentingOpen (k := k) b ψ)
    (hb : ∀ i, 0 < b i) (hrigid : DivisorWeightRigidity O.points)
    {f : MvPolynomial (RepVar b) k} (hf : Irreducible f)
    (hmiss : ∀ B ∈ O.points, MvPolynomial.eval (arrowCoords b b k B) f ≠ 0) :
    Nonempty (ExceptionalDivisorWitness b O.points f) := by
  obtain ⟨χ, hχ⟩ := boundarySemiInvariantCharacterInput O f hf hmiss
  obtain ⟨x, hx⟩ := O.generic_mem.exists_point
  exact exceptionalDivisorWitness_of_spanning hD hDop hQ ⟨_, hx⟩ hb hrigid hf hmiss hχ

/-- The common sincere DW input supplies both orientations; exceptional extraction has
no additional representation-theoretic existence premise. -/
theorem existsSemiInvariantExceptionalDivisorWitness_of_algebraicallyClosedSincere
    (hS : Spanning.AlgebraicallyClosedSincereSpanningInput.{0, 0, 0}) :
    ExistsSemiInvariantExceptionalDivisorWitness k Q := by
  intro height hQ b θ O hb hrigid f χ hf hmiss hχ
  exact exceptionalDivisorWitness_of_spanning
    (fun a ↦ Spanning.determinantalSpanning_of_algebraicallyClosedSincere_input hS a hQ)
    (fun a ↦ Spanning.determinantalSpanning_of_algebraicallyClosedSincere_input hS a
      (isAcyclicBy_opposite hQ)) hQ O.nonempty hb hrigid hf hmiss hχ

end Quiver.RepSpace.Reduction
