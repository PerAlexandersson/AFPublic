/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.ExceptionalLattice
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.Connectivity
import Mathlib.Tactic
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.UniversalExtension
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.EulerBookkeeping

/-!
# Universal-extension arithmetic and perpendicular stability

## Main declarations

* `selfEuler_universalExtension`: the exact self-Euler identity.
* `sourceDegree_le_universalExtension`: the source-degree inequality.
* `sourceDegree_le_projected`: the inequality after DW transport.
* `UniversalExtensionFactorControl`: the explicit zero-weight factor condition.
* `universalExtension_stable_in_perp`: stability from that factor condition.

Source: companion `models-proposition-1`; round-12 blueprint §§2c and 4.
The stability theorem isolates the finite-length input from the numerical DW package.
A numerical embedding does not supply Jordan--Hölder filtrations or an exact functor.
The Hom/Ext equivalences and the connecting-map theorem remain those of
`Reduction.UniversalExtension`; they assert no equality of complete section spaces.
-/

@[expose] public section

noncomputable section

namespace Quiver.RepSpace.Reduction

variable {k : Type*} [Field k]
variable {Q : Type} [Fintype Q] [Quiver Q] [∀ i j : Q, Fintype (i ⟶ j)]

theorem eulerForm_add_left (x y z : Q → ℤ) :
    eulerForm Q (x + y) z = eulerForm Q x z + eulerForm Q y z := by
  simp only [eulerForm, Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib]
  ring

theorem eulerForm_add_right (x y z : Q → ℤ) :
    eulerForm Q x (y + z) = eulerForm Q x y + eulerForm Q x z := by
  simp only [eulerForm, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  ring

/-- The two quadratic terms cancel because `⟨e,a⟩ = -m` and `q(e)=1`. -/
theorem selfEuler_universalExtension (a e : Q → ℤ) (m : ℤ)
    (hee : eulerForm Q e e = 1) (hea : eulerForm Q e a = -m) :
    eulerForm Q (a + m • e) (a + m • e) =
      eulerForm Q a a + m * eulerForm Q a e := by
  simp only [eulerForm_add_left, eulerForm_add_right]
  simp only [show m • e = (fun v ↦ m * e v) from rfl,
    eulerForm_mul_left, eulerForm_mul_right, hee, hea]
  ring

/-- Pure arithmetic; `⟨a,e⟩ ≤ 0` follows from `Hom(U,E)=0`. -/
theorem sourceDegree_le_universalExtension (a e : Q → ℕ) (m : ℕ)
    (hee : eulerForm Q (fun v ↦ (e v : ℤ)) (fun v ↦ (e v : ℤ)) = 1)
    (hea : eulerForm Q (fun v ↦ (e v : ℤ)) (fun v ↦ (a v : ℤ)) = -(m : ℤ))
    (hae : eulerForm Q (fun v ↦ (a v : ℤ)) (fun v ↦ (e v : ℤ)) ≤ 0) :
    eulerDegree a ≤ eulerDegree (a + m • e) := by
  have hid := selfEuler_universalExtension (fun v ↦ (a v : ℤ))
    (fun v ↦ (e v : ℤ)) m hee hea
  have hcast : (fun v ↦ ((a + m • e) v : ℤ)) =
      (fun v ↦ (a v : ℤ)) + (m : ℤ) • (fun v ↦ (e v : ℤ)) := by
    simp [funext_iff]
  unfold eulerDegree
  rw [hcast, hid]
  have := mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg m) hae
  lia

/-- The representation-theoretic hypotheses give exactly the three Euler premises. -/
theorem sourceDegree_le_universalExtension_of_hom
    {a e : Q → ℕ} (U : CoordRep k Q a) (E : CoordRep k Q e)
    (hEnd : Module.finrank k (homSpace E E) = 1)
    [Subsingleton (extSpace E E)] [Subsingleton (homSpace E U)]
    [Subsingleton (homSpace U E)] :
    eulerDegree a ≤ eulerDegree (a + Module.finrank k (extSpace E U) • e) := by
  have hee := finrank_homSpace_sub_finrank_extSpace E E
  have hea := finrank_homSpace_sub_finrank_extSpace E U
  have hae := finrank_homSpace_sub_finrank_extSpace U E
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin,
    Module.finrank_zero_of_subsingleton, hEnd, Nat.cast_one, Nat.cast_zero,
    sub_zero, zero_sub] at hee hea hae
  apply sourceDegree_le_universalExtension a e _ hee.symm hea.symm
  rw [← hae]
  exact neg_nonpos.mpr (Int.natCast_nonneg _)

/-- DW isometry transports the elementary extension inequality to the smaller quiver. -/
theorem sourceDegree_le_projected {e a : Q → ℕ} (L : PerpendicularLatticeData k e)
    (a' : L.reduced.Vertex → ℕ) (m : ℕ) (ha' : L.dimMap a' = a + m • e)
    (hee : eulerForm Q (fun v ↦ (e v : ℤ)) (fun v ↦ (e v : ℤ)) = 1)
    (hea : eulerForm Q (fun v ↦ (e v : ℤ)) (fun v ↦ (a v : ℤ)) = -(m : ℤ))
    (hae : eulerForm Q (fun v ↦ (a v : ℤ)) (fun v ↦ (e v : ℤ)) ≤ 0) :
    eulerDegree a ≤ eulerDegree a' := by
  rw [L.degree_map, ha']
  exact sourceDegree_le_universalExtension a e m hee hea hae

/-- The finite-length consequence required from one old stable factor `U` and copies of `E`:
a zero-weight subobject or its quotient has only `E` factors. This proposition is an input,
not a consequence asserted from the lattice data. The quotient equation avoids truncated
subtraction of dimensions. -/
def UniversalExtensionFactorControl {e : Q → ℕ} (L : PerpendicularLatticeData k e)
    {a' : L.reduced.Vertex → ℕ} (A' : CoordRep k L.reduced.Vertex a')
    (θ' : L.reduced.Vertex → ℤ) : Prop :=
  ∀ d, HasSubrepOfDim A' d → weight θ' d = 0 →
    (∃ r : ℕ, L.dimMap d = r • e) ∨
    (∃ r : ℕ, L.dimMap a' = L.dimMap d + r • e)

/-- A numerical Jordan--Hölder certificate for a zero-weight subobject and its quotient.
The two sides partition one old stable factor of dimension `a` and `m` exceptional factors.
Producing these multiplicities from actual filtrations is the remaining finite-length input. -/
def UniversalExtensionFactorMultiplicities {e : Q → ℕ} (L : PerpendicularLatticeData k e)
    {a' : L.reduced.Vertex → ℕ} (A' : CoordRep k L.reduced.Vertex a')
    (θ' : L.reduced.Vertex → ℤ) (a : Q → ℕ) (m : ℕ) : Prop :=
  ∀ d, HasSubrepOfDim A' d → weight θ' d = 0 →
    ∃ c t r s : ℕ, c + t = 1 ∧ r + s = m ∧
      L.dimMap d = c • a + r • e ∧
      L.dimMap a' = L.dimMap d + (t • a + s • e)

/-- One of the two Jordan--Hölder multiplicities of the old stable source is zero. -/
theorem universalExtensionFactorControl_of_multiplicities {e : Q → ℕ}
    (L : PerpendicularLatticeData k e) {a' : L.reduced.Vertex → ℕ}
    (A' : CoordRep k L.reduced.Vertex a') (θ' : L.reduced.Vertex → ℤ)
    (a : Q → ℕ) (m : ℕ) (h : UniversalExtensionFactorMultiplicities L A' θ' a m) :
    UniversalExtensionFactorControl L A' θ' := by
  intro d hd hw
  obtain ⟨c, t, r, s, hct, _, hdim, hquot⟩ := h d hd hw
  have hzero : c = 0 ∨ t = 0 := by lia
  rcases hzero with hc | ht
  · exact Or.inl ⟨r, by simpa [hc] using hdim⟩
  · exact Or.inr ⟨s, by simpa [ht] using hquot⟩

/-- A nonzero pure exceptional dimension cannot lie in its perpendicular lattice. -/
theorem exceptional_multiple_eq_zero {e : Q → ℕ} (L : PerpendicularLatticeData k e)
    (hee : eulerForm Q (fun v ↦ (e v : ℤ)) (fun v ↦ (e v : ℤ)) = 1)
    (d : L.reduced.Vertex → ℕ) (r : ℕ) (hd : L.dimMap d = r • e) : r = 0 := by
  have hz := L.euler_exceptional_map d
  rw [hd] at hz
  have hcast : (fun v ↦ ((r • e) v : ℤ)) = fun v ↦ (r : ℤ) * (e v : ℤ) := by
    simp
  rw [hcast, eulerForm_mul_right, hee, mul_one] at hz
  exact_mod_cast hz

/-- Stability is elementary once semistability and the zero-weight factor condition have
been established in the exact perpendicular category. No presenting open enters this proof. -/
theorem universalExtension_stable_in_perp {e : Q → ℕ} (L : PerpendicularLatticeData k e)
    {a' : L.reduced.Vertex → ℕ} (A' : CoordRep k L.reduced.Vertex a')
    (θ' : L.reduced.Vertex → ℤ) (ha' : a' ≠ 0) (hweight : weight θ' a' = 0)
    (hsemi : ∀ d, HasSubrepOfDim A' d → weight θ' d ≤ 0)
    (hee : eulerForm Q (fun v ↦ (e v : ℤ)) (fun v ↦ (e v : ℤ)) = 1)
    (hfactors : UniversalExtensionFactorControl L A' θ') : IsDimensionStable θ' A' := by
  refine ⟨ha', hweight, ?_⟩
  intro d hd0 hda hd
  have hle := hsemi d hd
  by_contra hn
  have hw : weight θ' d = 0 := by lia
  rcases hfactors d hd hw with ⟨r, hr⟩ | ⟨r, hr⟩
  · have hr0 := exceptional_multiple_eq_zero L hee d r hr
    exact hd0 (L.dimMap_injective (by simpa [hr0] using hr))
  · have hz := L.euler_exceptional_map a'
    have hzd := L.euler_exceptional_map d
    rw [hr] at hz
    have hcast : (fun v ↦ ((L.dimMap d + r • e) v : ℤ)) =
        (fun v ↦ (L.dimMap d v : ℤ)) +
          (fun v ↦ (r : ℤ) * (e v : ℤ)) := by
      simp [funext_iff]
    rw [hcast, eulerForm_add_right, eulerForm_mul_right, hzd, hee] at hz
    have hr0 : r = 0 := by exact_mod_cast (show (r : ℤ) = 0 by lia)
    exact hda (L.dimMap_injective (by simpa [hr0] using hr.symm))

end Quiver.RepSpace.Reduction
