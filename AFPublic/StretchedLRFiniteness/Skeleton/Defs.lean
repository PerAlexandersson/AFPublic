/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.SemiInvariant.WeightSpaces
public import AFPublic.Shared.SymmetricFunctions.LittlewoodRichardson.StretchDefs
public import Mathlib.Basic.Complex.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Tactic
import AFPublic.Shared.RepresentationTheory.Quiver.GenericHomExt
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.CharZero.Infinite

/-! # Concrete objects for the conditional Stage-II argument -/

@[expose] public section

noncomputable section

namespace StretchedLRFiniteness.Skeleton

open Quiver Quiver.RepSpace LittlewoodRichardson

/-- Finite acyclic quivers, packaged so that reduction may change the quiver. -/
structure FiniteAcyclicQuiver where
  Vertex : Type
  quiver : Quiver Vertex
  vertices : Fintype Vertex
  arrows : ∀ i j : Vertex, Fintype (i ⟶ j)
  height : Vertex → ℕ
  increasing : ∀ i j : Vertex, Nonempty (i ⟶ j) → height i < height j

attribute [instance] FiniteAcyclicQuiver.quiver FiniteAcyclicQuiver.vertices
  FiniteAcyclicQuiver.arrows

/-- Three arms of length `W`, with a common central vertex. -/
abbrev ThreeArm (W : ℕ) := (Fin 3 × Fin W) ⊕ Unit

/-- Consecutive arm vertices point towards the center. -/
def threeArmRel {W : ℕ} : ThreeArm W → ThreeArm W → Prop
  | .inl (a, i), .inl (b, j) => a = b ∧ i.val + 1 = j.val
  | .inl (_, i), .inr _ => i.val + 1 = W
  | .inr _, _ => False

instance (W : ℕ) : Quiver (ThreeArm W) where
  Hom i j := PLift (threeArmRel i j)

instance (W : ℕ) (i j : ThreeArm W) : Fintype (i ⟶ j) := by
  classical
  exact inferInstanceAs (Fintype (PLift (threeArmRel i j)))

/-- Height along an arm, ending at height `W`. -/
def threeArmHeight {W : ℕ} : ThreeArm W → ℕ
  | .inl (_, i) => i.val
  | .inr _ => W

/-- The concrete three-arm quiver as finite acyclic data. -/
def threeArmQuiver (W : ℕ) : FiniteAcyclicQuiver where
  Vertex := ThreeArm W
  quiver := inferInstance
  vertices := inferInstance
  arrows := inferInstance
  height := threeArmHeight
  increasing := by
    rintro (⟨a, i⟩ | u) (⟨b, j⟩ | v) ⟨⟨h⟩⟩ <;>
      simp only [threeArmRel, threeArmHeight] at h ⊢
    · lia
    · lia

/-- A dimension pair; support/perpendicular reductions may change its quiver. -/
structure Pair where
  quiver : FiniteAcyclicQuiver
  source : quiver.Vertex → ℕ
  target : quiver.Vertex → ℕ

section FixedQuiver

variable {Q : Type} [Fintype Q] [Quiver Q] [∀ i j : Q, Fintype (i ⟶ j)]

/-- The positive Euler character on the target, `⟨α,·⟩`. -/
def eulerWeightLeft (α : Q → ℕ) : Q → ℤ := by
  classical
  exact fun i ↦ eulerForm Q (fun j ↦ (α j : ℤ)) (Pi.single i 1)

/-- King's stability, including total weight zero and strict proper-subobject inequalities.
We use coordinate representations over `ℂ`; no existing shared definition is changed. -/
def IsStable {α : Q → ℕ} (θ : Q → ℤ) (A : CoordRep ℂ Q α) : Prop :=
  weight θ α = 0 ∧
    ∀ K : Subrep A, (∃ i, K.carrier i ≠ ⊥) → (∃ i, K.carrier i ≠ ⊤) →
      weight θ (fun i ↦ Module.finrank ℂ (K.carrier i)) < 0

/-- Stability on a nonempty polynomial open of the representation space. -/
def GenericallyStable (α : Q → ℕ) (θ : Q → ℤ) : Prop :=
  MvPolynomial.Generically ℂ fun x : RepVar α → ℂ ↦
    IsStable θ ((arrowCoords α α ℂ).symm x)

/-- Positivity means Euler orthogonality and vanishing generic Hom. -/
def IsPositivePair (α β : Q → ℕ) : Prop :=
  eulerForm Q (fun i ↦ (α i : ℤ)) (fun i ↦ (β i : ℤ)) = 0 ∧
    genericHom α β ℂ = 0

/-- Self-Euler degree, as an integer to avoid natural subtraction. -/
def srcDeg (α : Q → ℕ) : ℤ :=
  1 - eulerForm Q (fun i ↦ (α i : ℤ)) (fun i ↦ (α i : ℤ))

/-- Sincerity is positivity at every vertex. -/
def Sincere (α : Q → ℕ) : Prop := ∀ i, 0 < α i

/-- Primitivity in the integral dimension lattice, with the zero vector excluded. -/
def PrimitiveDimension (α : Q → ℕ) : Prop :=
  α ≠ 0 ∧ ∀ n : ℕ, (∃ δ : Q → ℕ, α = n • δ) → n = 1

/-- No prime divides the complete character space. -/
def characterGcdOne (α : Q → ℕ) (θ : Q → ℤ) : Prop :=
  ∀ f : MvPolynomial (RepVar α) ℂ, Irreducible f →
    ∃ s ∈ semiInvariants ℂ α θ, ¬ f ∣ s

/-- Every nonzero section in the complete character space is squarefree. -/
def characterSquarefree (α : Q → ℕ) (θ : Q → ℤ) : Prop :=
  ∀ s ∈ semiInvariants ℂ α θ, s ≠ 0 → Squarefree s

/-- Source unit space has constant polynomial gcd. -/
def unitGcdOne (α β : Q → ℕ) : Prop := characterGcdOne α (eulerWeightRight β)

/-- Source unit sections are squarefree. -/
def unitSquarefree (α β : Q → ℕ) : Prop := characterSquarefree α (eulerWeightRight β)

/-- The determinant over `ℂ`, retaining the two disjoint variable sets. -/
def determinantPolynomial {α β : Q → ℕ} (τ : AIdx α β ≃ VIdx α β) :
    MvPolynomial (RepVar α ⊕ RepVar β) ℂ :=
  MvPolynomial.map (Int.castRingHom ℂ) (schofieldDetPoly α β τ)

/-- Target polynomial obtained by fixing a source. -/
def targetDeterminant {α β : Q → ℕ} (τ : AIdx α β ≃ VIdx α β)
    (A : CoordRep ℂ Q α) : MvPolynomial (RepVar β) ℂ :=
  MvPolynomial.eval₂Hom (Int.castRingHom _)
    (Sum.elim (fun i ↦ MvPolynomial.C (arrowCoords α α ℂ A i)) MvPolynomial.X)
    (schofieldDetPoly α β τ)

/-- A genuine greatest common divisor of all source determinant evaluations. -/
def IsDeterminantGcd {α β : Q → ℕ} (τ : AIdx α β ≃ VIdx α β)
    (g : MvPolynomial (RepVar α) ℂ) : Prop :=
  g ≠ 0 ∧ (∀ B : CoordRep ℂ Q β, g ∣ schofieldPolyLeft τ B) ∧
    ∀ h : MvPolynomial (RepVar α) ℂ,
      (∀ B : CoordRep ℂ Q β, h ∣ schofieldPolyLeft τ B) → h ∣ g

/-- The universal determinant after removing its pure source gcd. -/
structure ReducedDeterminant (α β : Q → ℕ) where
  indexing : AIdx α β ≃ VIdx α β
  gcd : MvPolynomial (RepVar α) ℂ
  isGcd : IsDeterminantGcd indexing gcd
  polynomial : MvPolynomial (RepVar α ⊕ RepVar β) ℂ
  factorization : determinantPolynomial indexing = MvPolynomial.rename Sum.inl gcd * polynomial

/-- Primitivity of a source character on its actual support. -/
def PrimitiveWeight (α : Q → ℕ) (χ : Q → ℤ) : Prop :=
  (∃ i, α i ≠ 0 ∧ χ i ≠ 0) ∧ ∀ n : ℕ,
    (∃ η : Q → ℤ, ∀ i, α i ≠ 0 → χ i = (n : ℤ) * η i) → n = 1

end FixedQuiver

namespace Pair

/-- The circle coefficient of DW Definition 2.5 (the defining finrank of `circ`). -/
def coeff (p : Pair) : ℕ :=
  circ ℂ p.source p.target

/-- Source degree, defined by its self-Euler expression. -/
def sourceDegree (p : Pair) : ℕ := (srcDeg p.source).toNat

/-- Reciprocal degree. -/
def targetDegree (p : Pair) : ℕ := (srcDeg p.target).toNat

/-- General representations are stable for the opposite Euler characters,
and both self-pairings are negative. -/
def IsStableNegative (p : Pair) : Prop :=
  IsPositivePair p.source p.target ∧
    GenericallyStable p.source (eulerWeightRight p.target) ∧
    GenericallyStable p.target (eulerWeightLeft p.source) ∧
    1 < srcDeg p.source ∧ 1 < srcDeg p.target

/-- Affine reduced-pair conditions, on both source and target character spaces. -/
def IsReduced (p : Pair) : Prop :=
  p.IsStableNegative ∧ Sincere p.source ∧ Sincere p.target ∧
    PrimitiveDimension p.source ∧ PrimitiveDimension p.target ∧
    unitGcdOne p.source p.target ∧ unitSquarefree p.source p.target ∧
    characterGcdOne p.target (eulerWeightLeft p.source) ∧
    characterSquarefree p.target (eulerWeightLeft p.source)

/-- Irreducibility is tested over `ℂ`, rather than over the integral coefficient ring. -/
def DetIrreducible (p : Pair) : Prop :=
  ∃ τ : AIdx p.source p.target ≃ VIdx p.source p.target,
    Irreducible (determinantPolynomial τ)

end Pair

/-- Dimension pairs on an actual three-arm quiver, before perpendicular reduction. -/
structure ThreeArmPair where
  width : ℕ
  source : ThreeArm width → ℕ
  target : ThreeArm width → ℕ

/-- Regard a three-arm pair as a pair on a packaged finite acyclic quiver. -/
def ThreeArmPair.toPair (p : ThreeArmPair) : Pair :=
  ⟨threeArmQuiver p.width, p.source, p.target⟩

/-- An ordinary LR triple. -/
structure LRTriple where
  lam : YoungDiagram
  mu : YoungDiagram
  nu : YoungDiagram

/-- Repeat each row `M` times, then stretch horizontally by the argument of `lrStretch`. -/
def repeatRows (M : ℕ) (lam : YoungDiagram) : YoungDiagram :=
  (lam.transpose.stretch M).transpose

/-- The simultaneous two-direction LR coefficient of `reciprocal-theorem-1`. -/
def LRTriple.biStretch (T : LRTriple) (M N : ℕ) : ℕ :=
  lrStretch (repeatRows M T.lam) (repeatRows M T.mu) (repeatRows M T.nu) N

/-- Source and reciprocal rays are realized by an ordinary LR triple. -/
def LRRealization (p : Pair) (T : LRTriple) : Prop :=
  (∀ N : ℕ, 1 ≤ N → lrStretch T.lam T.mu T.nu N =
    Module.finrank ℂ (semiInvariants ℂ p.source (eulerWeightRight (N • p.target)))) ∧
  (∀ M : ℕ, 1 ≤ M → lrStretch T.lam.transpose T.mu.transpose T.nu.transpose M =
    Module.finrank ℂ (semiInvariants ℂ (M • p.source) (eulerWeightRight p.target)))

/-- Every positive pairing on a reduced quiver retains both ordinary LR realizations.
This is the extra admissibility supplied by perpendicular-category reduction. -/
def HasLRSubpairRealizations (p : Pair) : Prop :=
  ∀ α β : p.quiver.Vertex → ℕ, IsPositivePair α β →
    ∃ T : LRTriple, LRRealization ⟨p.quiver, α, β⟩ T

/-- A degree bound at every smaller positive ordinary LR coefficient. -/
def SmallerLRBound (k D : ℕ) : Prop :=
  ∀ T : LRTriple, 0 < lrStretch T.lam T.mu T.nu 1 →
    lrStretch T.lam T.mu T.nu 1 < k → lrDim T.lam T.mu T.nu ≤ D

/-- The field of rational functions in the target arrow coordinates. -/
abbrev TargetFunctionField {Q : Type} [Quiver Q] (β : Q → ℕ) :=
  FractionRing (MvPolynomial (RepVar β) ℂ)

/-- Coefficients at a geometric generic target. -/
abbrev TargetAlgebraicClosure {Q : Type} [Quiver Q] (β : Q → ℕ) :=
  AlgebraicClosure (TargetFunctionField β)

/-- Specialize only the target variables to independent rational functions. -/
def atGenericTarget {σ τ : Type} (P : MvPolynomial (σ ⊕ τ) ℂ) :
    MvPolynomial σ (FractionRing (MvPolynomial τ ℂ)) :=
  MvPolynomial.eval₂Hom (algebraMap ℂ _)
    (Sum.elim MvPolynomial.X (fun j ↦ MvPolynomial.C
      (algebraMap (MvPolynomial τ ℂ) _ (MvPolynomial.X j)))) P

/-- The geometric generic fibre of a joint polynomial. -/
def atGeometricGenericTarget {σ τ : Type} (P : MvPolynomial (σ ⊕ τ) ℂ) :
    MvPolynomial σ (AlgebraicClosure (FractionRing (MvPolynomial τ ℂ))) :=
  MvPolynomial.map (algebraMap _ _) (atGenericTarget P)

/-- Complete distinct geometric factor labels, up to scalar association. -/
structure GeometricFactorLabels {σ τ : Type} (P : MvPolynomial (σ ⊕ τ) ℂ) where
  count : ℕ
  factor : Fin count → MvPolynomial σ (AlgebraicClosure (FractionRing (MvPolynomial τ ℂ)))
  irreducible : ∀ i, Irreducible (factor i)
  distinct : ∀ i j, Associated (factor i) (factor j) → i = j
  complete : Associated (atGeometricGenericTarget P) (∏ i, factor i)

/-- Finite coordinate direct sum, in the order of the finite index set. The equality
transport only identifies the sum dimension with the displayed target dimension. -/
def coordinateDirectSum {k Q : Type} [Field k] [Quiver Q] :
    ∀ {n : ℕ} (β : Fin n → Q → ℕ),
      (∀ g, CoordRep k Q (β g)) → CoordRep k Q (fun v ↦ ∑ g, β g v)
  | 0, _, _ => by
    simpa only [Fin.sum_univ_zero] using (0 : CoordRep k Q (fun _ ↦ 0))
  | n + 1, β, B => by
    have h : (fun v ↦ β 0 v + ∑ g : Fin n, β g.succ v) =
        (fun v ↦ ∑ g : Fin (n + 1), β g v) := by
      funext v
      exact (Fin.sum_univ_succ (fun g ↦ β g v)).symm
    exact h ▸ coordProd (B 0) (coordinateDirectSum (fun g ↦ β g.succ) (fun g ↦ B g.succ))

/-- Test dimensions refine a source decomposition. Reduced determinants are actual
quotients by their source gcds. Their products span the full target unit system. -/
structure TestDecomposition (p : Pair) where
  count : ℕ
  dimension : Fin count → p.quiver.Vertex → ℕ
  dimension_sum : ∀ v, ∑ i, dimension i v = p.source v
  nonzero : ∀ i, dimension i ≠ 0
  groupCount : ℕ
  group : Fin count → Fin groupCount
  groups_nonempty : Function.Surjective group
  groupSource : Fin groupCount → p.quiver.Vertex → ℕ
  groupTarget : Fin groupCount → p.quiver.Vertex → ℕ
  source_refines : ∀ g v, ∑ i, (if group i = g then dimension i v else 0) = groupSource g v
  target_sum : ∀ v, ∑ g, groupTarget g v = p.target v
  group_source_nonzero : ∀ g, groupSource g ≠ 0
  group_target_nonzero : ∀ g, groupTarget g ≠ 0
  /-- The cross circle coefficients in factors-proposition-1. -/
  cross_circ_one : ∀ g h, g ≠ h → circ ℂ (groupSource g) (groupTarget h) = 1
  test : ∀ i, ReducedDeterminant (dimension i) p.target
  generic_irreducible : ∀ i, Irreducible (atGenericTarget (test i).polynomial)
  target_integral : ∀ i, MvPolynomial.Generically ℂ
    fun x : RepVar (dimension i) → ℂ ↦
      Irreducible (targetDeterminant (test i).indexing
        ((arrowCoords (dimension i) (dimension i) ℂ).symm x))
  indexing : AIdx p.source p.target ≃ VIdx p.source p.target
  groupPolynomial : Fin groupCount → MvPolynomial (RepVar p.source ⊕ RepVar p.target) ℂ
  group_irreducible : ∀ g, Irreducible (groupPolynomial g)
  group_distinct : ∀ g h, Associated (groupPolynomial g) (groupPolynomial h) → g = h
  group_factorization : Associated (determinantPolynomial indexing) (∏ g, groupPolynomial g)
  group_source_character : ∀ g,
    atGenericTarget (groupPolynomial g) ∈ semiInvariants (TargetFunctionField p.target)
      p.source (eulerWeightRight (groupTarget g))
  group_target_character : ∀ g,
    atGenericTarget (MvPolynomial.rename Sum.swap (groupPolynomial g)) ∈
      semiInvariants (TargetFunctionField p.source) p.target (eulerWeightLeft (groupSource g))
  spans_group : ∀ g, Submodule.span ℂ (Set.range
      fun A : ∀ i, CoordRep ℂ p.quiver.Vertex (dimension i) ↦
        ∏ i, if group i = g then targetDeterminant (test i).indexing (A i) else 1) =
    semiInvariants ℂ p.target (eulerWeightLeft (groupSource g))
  spans : Submodule.span ℂ (Set.range
      fun A : ∀ i, CoordRep ℂ p.quiver.Vertex (dimension i) ↦
      ∏ i, targetDeterminant (test i).indexing (A i)) =
    Submodule.span ℂ (Set.range fun A : CoordRep ℂ p.quiver.Vertex p.source ↦
      targetDeterminant indexing A)
  full_unit : Submodule.span ℂ (Set.range
      fun A : CoordRep ℂ p.quiver.Vertex p.source ↦ targetDeterminant indexing A) =
    semiInvariants ℂ p.target (eulerWeightLeft p.source)
  /-- Split-target evaluations span the dual of each complete group character space.
  This is the split-target spanning conclusion in the proof of factors-proposition-1,
  expressed as separation so no tensor-product choices enter the interface. -/
  group_split_evaluation_separates : ∀ g (s : MvPolynomial (RepVar p.target) ℂ),
    s ∈ semiInvariants ℂ p.target (eulerWeightLeft (groupSource g)) →
    (∀ B : ∀ h, CoordRep ℂ p.quiver.Vertex (groupTarget h),
      MvPolynomial.eval (arrowCoords p.target p.target ℂ
        ((funext target_sum) ▸ coordinateDirectSum groupTarget B)) s = 0) → s = 0

end StretchedLRFiniteness.Skeleton
