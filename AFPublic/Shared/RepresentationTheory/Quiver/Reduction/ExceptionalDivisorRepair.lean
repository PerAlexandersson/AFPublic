/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.JordanHolder
import AFPublic.Shared.RepresentationTheory.Quiver.SemiInvariant.PrimeFactor
import AFPublic.Shared.AlgebraicGeometry.AffineVariety.Hypersurface
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Tactic
import AFPublic.Shared.AlgebraicGeometry.AffineVariety.Generically
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! # Repairing exceptional-divisor extraction -/

@[expose] public section

noncomputable section

namespace Quiver.RepSpace.Reduction

variable {k : Type*} [Field k]
variable {Q : Type} [Fintype Q] [Quiver Q] [∀ i j : Q, Fintype (i ⟶ j)]

/-- Corrected extraction: the irreducible boundary equation already has a character.
This is a named external input, not a theorem asserting exceptional extraction. -/
def ExistsSemiInvariantExceptionalDivisorWitness (k : Type*) [Field k]
    (Q : Type) [Fintype Q] [Quiver Q] [∀ i j : Q, Fintype (i ⟶ j)] : Prop :=
  ∀ (height : Q → ℕ), IsAcyclicBy height →
    ∀ (b : Q → ℕ) (θ : Q → ℤ) (O : StablePresentingOpen (k := k) b θ),
    (∀ v, 0 < b v) → DivisorWeightRigidity O.points →
    ∀ (f : MvPolynomial (RepVar b) k) (χ : Q → ℤ), Irreducible f →
    (∀ B ∈ O.points, MvPolynomial.eval (arrowCoords b b k B) f ≠ 0) →
    f ∈ semiInvariants k b χ → Nonempty (ExceptionalDivisorWitness b O.points f)

/-- A principal chart in the actual open, with its polynomial character retained. -/
structure SemiInvariantPrincipalChart {b : Q → ℕ} (O : Set (CoordRep k Q b)) where
  sectionPoly : MvPolynomial (RepVar b) k
  character : Q → ℤ
  nonzero : sectionPoly ≠ 0
  semiInvariant : sectionPoly ∈ semiInvariants k b character
  chart_subset : ∀ B, MvPolynomial.eval (arrowCoords b b k B) sectionPoly ≠ 0 → B ∈ O

omit [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] in
/-- `V(f) ⊆ Oᶜ ⊆ V(s)` implies `f ∣ s`, by the hypersurface Nullstellensatz.
Neither stability nor gauge invariance of `O` is needed for this algebraic step. -/
theorem dvd_of_principalChart [IsAlgClosed k] {b : Q → ℕ}
    {O : Set (CoordRep k Q b)} {f s : MvPolynomial (RepVar b) k}
    (hf : Irreducible f)
    (hmiss : ∀ B ∈ O, MvPolynomial.eval (arrowCoords b b k B) f ≠ 0)
    (hchart : ∀ B, MvPolynomial.eval (arrowCoords b b k B) s ≠ 0 → B ∈ O) :
    f ∣ s := by
  apply MvPolynomial.dvd_of_forall_eval_eq_zero hf
  intro x hx
  by_contra hs
  let B : CoordRep k Q b := (arrowCoords b b k).symm x
  have hB : arrowCoords b b k B = x := (arrowCoords b b k).apply_symm_apply x
  exact hmiss B (hchart B (by rwa [hB])) (by rwa [hB])

/-- Prime factors of the chart section have determinant characters. -/
theorem exists_weight_of_principalChart [IsAlgClosed k] {b : Q → ℕ}
    {O : Set (CoordRep k Q b)} (C : SemiInvariantPrincipalChart O)
    {f : MvPolynomial (RepVar b) k} (hf : Irreducible f)
    (hmiss : ∀ B ∈ O, MvPolynomial.eval (arrowCoords b b k B) f ≠ 0) :
    ∃ χ : Q → ℤ, f ∈ semiInvariants k b χ := by
  exact exists_weight_of_irreducible_dvd C.semiInvariant C.nonzero hf
    (dvd_of_principalChart hf hmiss C.chart_subset)

/-- The corrected extraction input applies once the actual open supplies a character chart. -/
theorem exists_exceptionalDivisorWitness_of_principalChart [IsAlgClosed k]
    (hdivisor : ExistsSemiInvariantExceptionalDivisorWitness k Q)
    (height : Q → ℕ) (hQ : IsAcyclicBy height)
    (b : Q → ℕ) (θ : Q → ℤ) (O : StablePresentingOpen (k := k) b θ)
    (hsincere : ∀ v, 0 < b v) (hrigid : DivisorWeightRigidity O.points)
    (C : SemiInvariantPrincipalChart O.points)
    (f : MvPolynomial (RepVar b) k) (hf : Irreducible f)
    (hmiss : ∀ B ∈ O.points, MvPolynomial.eval (arrowCoords b b k B) f ≠ 0) :
    Nonempty (ExceptionalDivisorWitness b O.points f) := by
  obtain ⟨χ, hχ⟩ := exists_weight_of_principalChart C hf hmiss
  exact hdivisor height hQ b θ O hsincere hrigid f χ hf hmiss hχ

/-- The replacement for the sole direct consumer of the false extraction proposition. -/
theorem exists_exceptionalProjectionData_of_semiInvariant [Infinite k]
    (hdivisor : ExistsSemiInvariantExceptionalDivisorWitness k Q)
    (hDW : ExistsPerpendicularLattice k Q)
    (height : Q → ℕ) (hQ : IsAcyclicBy height)
    (b : Q → ℕ) (θ : Q → ℤ) (O : StablePresentingOpen (k := k) b θ)
    (hsincere : ∀ v, 0 < b v) (hrigid : DivisorWeightRigidity O.points)
    (f : MvPolynomial (RepVar b) k) (χ : Q → ℤ) (hf : Irreducible f)
    (hmiss : ∀ B ∈ O.points, MvPolynomial.eval (arrowCoords b b k B) f ≠ 0)
    (hχ : f ∈ semiInvariants k b χ) :
    ∃ (W : ExceptionalDivisorWitness b O.points f) (L : PerpendicularLatticeData k W.e)
      (b' : L.reduced.Vertex → ℕ), L.dimMap b' = b := by
  obtain ⟨W⟩ := hdivisor height hQ b θ O hsincere hrigid f χ hf hmiss hχ
  obtain ⟨L⟩ := hDW height hQ W.e W.E W.nonzero W.hom_self W.ext_self
  obtain ⟨b', hb'⟩ := W.exists_target_dimension L O.nonempty
  exact ⟨W, L, b', hb'⟩

/-- A reduction witness retaining the boundary character supplied at extraction.
The original witness already implies existence of some character; retaining the supplied
one makes the repaired extraction interface explicit at the step boundary. -/
structure SemiInvariantExceptionalDivisorWitness (b : Q → ℕ)
    (O : Set (CoordRep k Q b)) (f : MvPolynomial (RepVar b) k)
    extends ExceptionalDivisorWitness b O f where
  character : Q → ℤ
  semiInvariant : f ∈ semiInvariants k b character

/-- The corrected input constructs the witness used by the corrected step interfaces. -/
theorem exists_semiInvariantExceptionalDivisorWitness
    (hdivisor : ExistsSemiInvariantExceptionalDivisorWitness k Q)
    (height : Q → ℕ) (hQ : IsAcyclicBy height)
    (b : Q → ℕ) (θ : Q → ℤ) (O : StablePresentingOpen (k := k) b θ)
    (hsincere : ∀ v, 0 < b v) (hrigid : DivisorWeightRigidity O.points)
    (f : MvPolynomial (RepVar b) k) (χ : Q → ℤ) (hf : Irreducible f)
    (hmiss : ∀ B ∈ O.points, MvPolynomial.eval (arrowCoords b b k B) f ≠ 0)
    (hχ : f ∈ semiInvariants k b χ) :
    Nonempty (SemiInvariantExceptionalDivisorWitness b O.points f) := by
  obtain ⟨W⟩ := hdivisor height hQ b θ O hsincere hrigid f χ hf hmiss hχ
  exact ⟨⟨W, χ, hχ⟩⟩

/-- A chart of the actual open supplies the repaired witness without prescribing its weight. -/
theorem exists_semiInvariantExceptionalDivisorWitness_of_principalChart [IsAlgClosed k]
    (hdivisor : ExistsSemiInvariantExceptionalDivisorWitness k Q)
    (height : Q → ℕ) (hQ : IsAcyclicBy height)
    (b : Q → ℕ) (θ : Q → ℤ) (O : StablePresentingOpen (k := k) b θ)
    (hsincere : ∀ v, 0 < b v) (hrigid : DivisorWeightRigidity O.points)
    (C : SemiInvariantPrincipalChart O.points)
    (f : MvPolynomial (RepVar b) k) (hf : Irreducible f)
    (hmiss : ∀ B ∈ O.points, MvPolynomial.eval (arrowCoords b b k B) f ≠ 0) :
    Nonempty (SemiInvariantExceptionalDivisorWitness b O.points f) := by
  obtain ⟨χ, hχ⟩ := exists_weight_of_principalChart C hf hmiss
  exact exists_semiInvariantExceptionalDivisorWitness hdivisor height hQ b θ O
    hsincere hrigid f χ hf hmiss hχ

/-- The reduction step with the repaired boundary-character interface.
Open transport still uses the old Euler stability character, exactly as in the original
step; this does not assert that a perturbed GIT open satisfies that condition. -/
theorem exceptionalReductionStep_of_semiInvariantDivisor [Infinite k] {a b : Q → ℕ}
    {f : MvPolynomial (RepVar b) k}
    (O : StablePresentingOpen (k := k) b (coordLeftEulerWeight a))
    {S : Type*} (presentation : OrbitPresentation O.points S)
    (W : SemiInvariantExceptionalDivisorWitness b O.points f)
    (L : PerpendicularLatticeData k W.e)
    (U : CoordRep k Q a)
    [Subsingleton (homSpace W.E U)] [Subsingleton (homSpace U W.E)]
    (a' b' : L.reduced.Vertex → ℕ)
    (ha' : L.dimMap a' = a + Module.finrank k (extSpace W.E U) • W.e)
    (hb' : L.dimMap b' = b)
    (hOld : StableNegativePair k a b) (hcoeff : 0 < circ k a b)
    (hprim : IsPrimitiveDimension b)
    (hDS : DeterminantalSpanning k a')
    (hsource : ProjectedSourceControl L a' b')
    (hopen : PerpendicularProjectionOpen L O presentation b' (coordLeftEulerWeight a'))
    (hcirc : PerpendicularProjectionCirc L a b a' b')
    (hLR : AllPositivePairsHaveLRRealizations k Q) :
    ∃ O' : StablePresentingOpen (k := k) b' (coordLeftEulerWeight a'),
      Nonempty (OrbitPresentation O'.points S) ∧
      circ k a' b' = circ k a b ∧ StableNegativePair k a' b' ∧
      eulerDegree a ≤ eulerDegree a' ∧ eulerDegree b' = eulerDegree b ∧
      (eulerDegree a).toNat ≤ (eulerDegree a').toNat ∧
      (eulerDegree b').toNat = (eulerDegree b).toNat ∧
      IsPrimitiveDimension b' ∧
      Fintype.card L.reduced.Vertex < Fintype.card Q ∧
      AllPositivePairsHaveLRRealizations k L.reduced.Vertex := by
  exact exceptionalReductionStep O presentation W.toExceptionalDivisorWitness L U a' b'
    ha' hb' hOld hcoeff hprim hDS hsource hopen hcirc hLR

/-- The composition-flag variant with the same repaired extraction interface. -/
theorem exceptionalReductionStep_of_sourceFlag_of_semiInvariantDivisor
    [IsAlgClosed k] {a b : Q → ℕ} {f : MvPolynomial (RepVar b) k}
    (O : StablePresentingOpen (k := k) b (coordLeftEulerWeight a))
    {S : Type*} (presentation : OrbitPresentation O.points S)
    (W : SemiInvariantExceptionalDivisorWitness b O.points f)
    (L : PerpendicularLatticeData k W.e)
    (U : CoordRep k Q a)
    [Subsingleton (homSpace W.E U)] [Subsingleton (homSpace U W.E)]
    (a' b' : L.reduced.Vertex → ℕ)
    (ha' : L.dimMap a' = a + Module.finrank k (extSpace W.E U) • W.e)
    (hb' : L.dimMap b' = b)
    (hOld : StableNegativePair k a b) (hcoeff : 0 < circ k a b)
    (hprim : IsPrimitiveDimension b)
    (hDS : DeterminantalSpanning k a')
    (hsource : ∃ A' : CoordRep k L.reduced.Vertex a',
      Nonempty (UniversalExtensionSourceFlag L A' (eulerWeightRight b') a
        (Module.finrank k (extSpace W.E U))))
    (hopen : PerpendicularProjectionOpen L O presentation b' (coordLeftEulerWeight a'))
    (hcirc : PerpendicularProjectionCirc L a b a' b')
    (hLR : AllPositivePairsHaveLRRealizations k Q) :
    ∃ O' : StablePresentingOpen (k := k) b' (coordLeftEulerWeight a'),
      Nonempty (OrbitPresentation O'.points S) ∧
      circ k a' b' = circ k a b ∧ StableNegativePair k a' b' ∧
      eulerDegree a ≤ eulerDegree a' ∧ eulerDegree b' = eulerDegree b ∧
      (eulerDegree a).toNat ≤ (eulerDegree a').toNat ∧
      (eulerDegree b').toNat = (eulerDegree b).toNat ∧
      IsPrimitiveDimension b' ∧
      Fintype.card L.reduced.Vertex < Fintype.card Q ∧
      AllPositivePairsHaveLRRealizations k L.reduced.Vertex := by
  exact exceptionalReductionStep_of_sourceFlag O presentation W.toExceptionalDivisorWitness
    L U a' b' ha' hb' hOld hcoeff hprim hDS hsource hopen hcirc hLR

namespace ExceptionalDivisorCounterexample

/-- Two vertices and a single arrow `false → true`. -/
scoped instance oneArrowQuiver : Quiver Bool where
  Hom i j := PLift (i = false ∧ j = true)

scoped instance arrowFintype (i j : Bool) : Fintype (i ⟶ j) := by
  change Fintype (PLift (i = false ∧ j = true))
  exact Fintype.ofFinite _

/-- The sincere dimension `(1,1)`. -/
abbrev dimension : Bool → ℕ := fun _ ↦ 1

/-- The unique arrow of the counterexample quiver. -/
def arrow : false ⟶ true := PLift.up ⟨rfl, rfl⟩

/-- The unique arrow coordinate. -/
def coordinate : RepVar dimension := ⟨⟨false, true, arrow⟩, 0, 0⟩

instance coordinateUnique : Unique (RepVar dimension) where
  default := coordinate
  uniq := by
    rintro ⟨⟨i, j, a⟩, r, s⟩
    obtain ⟨rfl, rfl⟩ := a.down
    have hr : r = 0 := Subsingleton.elim _ _
    have hs : s = 0 := Subsingleton.elim _ _
    subst r
    subst s
    rfl

/-- The excluded prime `x - 1`. -/
def boundary : MvPolynomial (RepVar dimension) k := MvPolynomial.X coordinate - 1

theorem boundary_irreducible : Irreducible (boundary (k := k)) := by
  apply (MulEquiv.irreducible_iff
    (f := (MvPolynomial.uniqueAlgEquiv k (RepVar dimension)).toMulEquiv)).mp
  simpa [boundary] using Polynomial.irreducible_X_sub_C (1 : k)

/-- Scaling only the target vertex. -/
def targetGauge (c : kˣ) : GaugeGroup k Bool (fun v ↦ Fin (dimension v) → k) :=
  fun v ↦ if v then LinearEquiv.smulOfUnit c else LinearEquiv.refl k _

theorem inverseGaugeCoords_one (c : kˣ) :
    inverseGaugeCoords dimension (targetGauge c) (fun _ ↦ 1) =
      fun _ ↦ ((c⁻¹ : kˣ) : k) := by
  funext a
  have ha : a = coordinate := Subsingleton.elim _ _
  subst a
  change ((targetGauge c true).symm
    ((Matrix.of fun _ _ : Fin 1 ↦ (1 : k)).mulVec
      (targetGauge c false (Pi.single 0 1)))) 0 = _
  change ((LinearEquiv.smulOfUnit c).symm
    ((Matrix.of fun _ _ : Fin 1 ↦ (1 : k)).mulVec (Pi.single 0 1))) 0 = _
  rw [Matrix.mulVec_single_one]
  change ((c⁻¹ : kˣ) : k) * 1 = _
  exact mul_one _

/-- Evaluation at the nonzero arrow `1` determines a semi-invariant of fixed weight. -/
theorem semiInvariant_eq_zero_of_eval_one [Infinite k] {χ : Bool → ℤ}
    {p : MvPolynomial (RepVar dimension) k} (hp : p ∈ semiInvariants k dimension χ)
    (hzero : MvPolynomial.eval (fun _ ↦ 1) p = 0) : p = 0 := by
  have hprod : MvPolynomial.X coordinate * p = 0 := by
    apply MvPolynomial.funext
    intro x
    by_cases hx : x coordinate = 0
    · simp [hx]
    · have he := congrArg (MvPolynomial.eval (fun _ ↦ 1))
        (hp (targetGauge (Units.mk0 (x coordinate) hx)⁻¹))
      rw [eval_polynomialGaugePullback, inverseGaugeCoords_one,
        MvPolynomial.smul_eval, hzero, mul_zero] at he
      simp only [inv_inv, Units.val_mk0] at he
      have hxconst : x = fun _ ↦ x coordinate := by
        funext a
        exact congrArg x (Subsingleton.elim _ _)
      have he' : MvPolynomial.eval x p = 0 := by
        rw [hxconst]
        exact he
      simp [he']
  exact (mul_eq_zero.mp hprod).resolve_left (MvPolynomial.X_ne_zero coordinate)

/-- In particular, `x - 1` has no determinant character. -/
theorem boundary_not_semiInvariant [Infinite k] (χ : Bool → ℤ) :
    boundary (k := k) ∉ semiInvariants k dimension χ := by
  intro hp
  exact boundary_irreducible.ne_zero
    (semiInvariant_eq_zero_of_eval_one hp (by simp [boundary]))

/-- Every fixed-character space on the one-arrow representation line has dimension at most one.
Consequently even the old rigidity premise holds for the counterexample open. -/
theorem divisorWeightRigidity [Infinite k] (O : Set (CoordRep k Bool dimension)) :
    DivisorWeightRigidity O := by
  intro f χ hf _ hχ
  apply le_antisymm
  · intro p hp
    have hf1 : MvPolynomial.eval (fun _ ↦ 1) f ≠ 0 := by
      intro hz
      exact hf.ne_zero (semiInvariant_eq_zero_of_eval_one hχ hz)
    let c := MvPolynomial.eval (fun _ ↦ 1) p / MvPolynomial.eval (fun _ ↦ 1) f
    have hd : p - c • f ∈ semiInvariants k dimension χ :=
      (semiInvariants k dimension χ).sub_mem hp
        ((semiInvariants k dimension χ).smul_mem c hχ)
    have hz : p - c • f = 0 := by
      apply semiInvariant_eq_zero_of_eval_one hd
      simp [MvPolynomial.smul_eval, c, div_mul_cancel₀ _ hf1]
    exact Submodule.mem_span_singleton.mpr ⟨c, (sub_eq_zero.mp hz).symm⟩
  · exact Submodule.span_le.mpr (by simpa using hχ)

/-- The unique nonzero proper subdimension of a nonzero arrow is `(0,1)`. -/
theorem stable_of_coordinate_ne_zero (A : CoordRep k Bool dimension)
    (hx : arrowCoords dimension dimension k A coordinate ≠ 0) :
    IsDimensionStable (fun v ↦ if v then -1 else 1) A := by
  refine ⟨?_, ?_, ?_⟩
  · intro hz
    have := congrFun hz false
    simp [dimension] at this
  · simp [weight]
  · intro d hd0 hdb hd
    obtain ⟨K, hK⟩ := hd
    have hdf : d false ≤ 1 := by
      rw [← hK false]
      simpa [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le (K.carrier false)
    have hdt : d true ≤ 1 := by
      rw [← hK true]
      simpa [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le (K.carrier true)
    have hnot10 : ¬ (d false = 1 ∧ d true = 0) := by
      rintro ⟨hdf1, hdt0⟩
      have htop : K.carrier false = ⊤ := by
        apply Submodule.eq_top_of_finrank_eq
        simpa only [hK false, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
          using hdf1
      have hbot : K.carrier true = ⊥ :=
        Submodule.finrank_eq_zero.mp ((hK true).trans hdt0)
      have hm : A false true arrow (Pi.single 0 1) ∈ K.carrier true := by
        apply K.map_le false true arrow
        exact Submodule.mem_map_of_mem (by rw [htop]; trivial)
      rw [hbot, Submodule.mem_bot] at hm
      apply hx
      change (A false true arrow (Pi.single 0 1)) 0 = 0
      exact congrFun hm 0
    have hnot00 : ¬ (d false = 0 ∧ d true = 0) := by
      rintro ⟨hf, ht⟩
      apply hd0
      funext v
      cases v <;> assumption
    have hnot11 : ¬ (d false = 1 ∧ d true = 1) := by
      rintro ⟨hf, ht⟩
      apply hdb
      funext v
      cases v <;> assumption
    have hf : d false = 0 := by lia
    have ht : d true = 1 := by lia
    simp [weight, hf, ht]

/-- The stable presenting open `x ≠ 0,1`. It is deliberately not gauge invariant. -/
def presentingOpen : StablePresentingOpen (k := k) dimension
    (fun v ↦ if v then -1 else 1) where
  points := {A | arrowCoords dimension dimension k A coordinate ≠ 0 ∧
    arrowCoords dimension dimension k A coordinate ≠ 1}
  isOpen := by
    convert AlgebraicGeometry.isOpen_affineZariski_eval_ne_zero
      (MvPolynomial.X coordinate * boundary (k := k)) using 1
    ext x
    change ((arrowCoords dimension dimension k)
      ((arrowCoords dimension dimension k).symm x) coordinate ≠ 0 ∧
      (arrowCoords dimension dimension k)
        ((arrowCoords dimension dimension k).symm x) coordinate ≠ 1) ↔
      MvPolynomial.eval x (MvPolynomial.X coordinate * boundary) ≠ 0
    rw [LinearEquiv.apply_symm_apply]
    simp [boundary, sub_ne_zero]
  generic_mem := by
    refine ⟨MvPolynomial.X coordinate * boundary,
      mul_ne_zero (MvPolynomial.X_ne_zero coordinate) boundary_irreducible.ne_zero, ?_⟩
    intro x hx
    change (arrowCoords dimension dimension k)
      ((arrowCoords dimension dimension k).symm x) coordinate ≠ 0 ∧
      (arrowCoords dimension dimension k)
        ((arrowCoords dimension dimension k).symm x) coordinate ≠ 1
    rw [LinearEquiv.apply_symm_apply]
    simpa [boundary, sub_ne_zero] using hx
  stable := fun A hA ↦ stable_of_coordinate_ne_zero A hA.1

theorem boundary_misses_presentingOpen (A : CoordRep k Bool dimension)
    (hA : A ∈ (presentingOpen (k := k)).points) :
    MvPolynomial.eval (arrowCoords dimension dimension k A) boundary ≠ 0 := by
  simpa [boundary] using sub_ne_zero.mpr hA.2

/-- Generic stability does not supply the semi-invariant chart required by the repair. -/
theorem no_semiInvariantPrincipalChart [IsAlgClosed k] :
    ¬ Nonempty (SemiInvariantPrincipalChart (presentingOpen (k := k)).points) := by
  rintro ⟨C⟩
  obtain ⟨χ, hχ⟩ := exists_weight_of_principalChart C boundary_irreducible
    boundary_misses_presentingOpen
  exact boundary_not_semiInvariant χ hχ

/-- No exceptional determinant can be associated to `x - 1`, for any chosen point set. -/
theorem no_boundary_witness [Infinite k] (O : Set (CoordRep k Bool dimension)) :
    ¬ Nonempty (ExceptionalDivisorWitness dimension O (boundary (k := k))) := by
  rintro ⟨W⟩
  have hs0 : schofieldPolyRight W.indexing W.E ≠ 0 :=
    W.determinant_component.ne_zero_iff.mpr boundary_irreducible.ne_zero
  obtain ⟨χ, hχ⟩ := exists_weight_of_irreducible_dvd
    (schofieldPolyRight_mem_semiInvariants W.indexing W.E) hs0 boundary_irreducible
    W.determinant_component.dvd'
  exact boundary_not_semiInvariant χ hχ

/-- The original extraction proposition is false, even on the acyclic one-arrow quiver
at sincere dimension `(1,1)`, with stable open and weight rigidity both verified. -/
theorem not_existsExceptionalDivisorWitness [Infinite k] :
    ¬ ExistsExceptionalDivisorWitness k Bool := by
  intro h
  let height : Bool → ℕ := fun v ↦ if v then 1 else 0
  have hQ : IsAcyclicBy height := by
    rintro i j ⟨a⟩
    obtain ⟨rfl, rfl⟩ := a.down
    decide
  exact no_boundary_witness (presentingOpen (k := k)).points
    (h height hQ dimension _ presentingOpen (fun _ ↦ Nat.zero_lt_one)
      (divisorWeightRigidity _) boundary boundary_irreducible boundary_misses_presentingOpen)

end ExceptionalDivisorCounterexample

end Quiver.RepSpace.Reduction
