/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.ResidueCycleEdgeData
public import AFPublic.StretchedLRFiniteness.Skeleton.ResidueCycleModelAssembly
import AFPublic.StretchedLRFiniteness.Skeleton.CoreLemma1
import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.GaugeBaseChange
import Mathlib.Tactic
import AFPublic.StretchedLRFiniteness.Skeleton.ResidueCycleProducts
public import AFPublic.StretchedLRFiniteness.Skeleton.ResidueCycleTuple
public import AFPublic.StretchedLRFiniteness.Skeleton.ResidueCycleLinearization
import AFPublic.Shared.LinearAlgebra.Matrix.AdjugateResidue
import AFPublic.Shared.RepresentationTheory.Quiver.PolynomialDifferential
import Mathlib.Topology.Path
import AFPublic.Shared.LinearAlgebra.Matrix.CorankOneResidueNormalization
public import AFPublic.Shared.LinearAlgebra.Matrix.BlockRankNormalization
import AFPublic.StretchedLRFiniteness.Skeleton.ResidueCycleSplitDifferential
public import AFPublic.StretchedLRFiniteness.Skeleton.ResidueCycleTorus
public import AFPublic.StretchedLRFiniteness.Skeleton.ResidueCycleGroupVanishing
public import TauCeti.RingTheory.MvPolynomial.Rescale
import Mathlib.Algebra.CharZero.Infinite
import AFPublic.Shared.RingTheory.MvPolynomial.CycleRescaling

/-! # Actual cycle algebra with witnesses only on the chosen edges -/

public section

noncomputable section

open Quiver Quiver.RepSpace

namespace StretchedLRFiniteness.Skeleton
namespace EdgeLabelledCycle

variable {p : Pair} {D : TestDecomposition p} {labels : ∀ t, GeometricFactorLabels (D.test
  t).polynomial}
  {t u : Fin D.count}

/-- A cycle of length at least two has no fixed successor. -/
theorem next_ne (C : EdgeLabelledCycle labels t u) (i : Fin C.length) : i ≠ C.next i := by
  intro h
  let : Nontrivial (Fin C.length) := Fin.nontrivial_iff_two_le.mpr C.length_ge_two
  obtain ⟨j, hji⟩ := exists_ne i
  obtain ⟨n, hn⟩ := C.cyclic i j
  have hfix (n : ℕ) : C.next^[n] i = i := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, ← h]
  exact hji (hn.symm.trans (hfix n))

end EdgeLabelledCycle

open Quiver.RepSpace

/-- Nonzero polynomial residue witnesses on all edges of a labelled cycle have
one simultaneous geometric specialization. The same canonical residue system is
used to select the witnesses and to choose the labelled cycle. -/
theorem edge_exists_simultaneous_polynomial_residues {p : Pair} (D : TestDecomposition p)
    (labels : ∀ t, GeometricFactorLabels (D.test t).polynomial)
    {t u : Fin D.count}
    (C : EdgeLabelledCycle labels t u) :
    ∃ x : ∀ i, RepVar (D.dimension (C.test i)) → TargetAlgebraicClosure p.target,
    ∃ w : ∀ i, D.ResidueIndex (C.test i) (C.test (C.next i)),
      (∀ i, MvPolynomial.aeval (x i) ((labels (C.test i)).factor (C.label i)) = 0) ∧
      ∀ i, MvPolynomial.aeval (Sum.elim (x i) (x (C.next i)))
        (MvPolynomial.map (algebraMap (TargetFunctionField p.target)
          (TargetAlgebraicClosure p.target))
          (D.rawResiduePolynomial (C.test i) (C.test (C.next i)) (w i))) ≠ 0 := by
  classical
  have hrel i : ∃ w : D.ResidueIndex (C.test i) (C.test (C.next i)),
      MvPolynomial.map (algebraMap (TargetFunctionField p.target)
        (TargetAlgebraicClosure p.target))
        (D.rawResiduePolynomial (C.test i) (C.test (C.next i)) w) ∉
      ResiduePolynomial.pairIdeal ((labels (C.test i)).factor (C.label i))
        ((labels (C.test (C.next i))).factor (C.label (C.next i))) := C.related i
  choose w hw using hrel
  obtain ⟨x, hx, hP⟩ := ResiduePolynomial.exists_simultaneous_component_values
    (fun i ↦ RepVar (D.dimension (C.test i)))
    (fun i ↦ (labels (C.test i)).factor (C.label i))
    (fun i ↦ (labels (C.test i)).irreducible (C.label i)) C.next C.next_ne
    (fun i ↦ MvPolynomial.map (algebraMap (TargetFunctionField p.target)
      (TargetAlgebraicClosure p.target))
      (D.rawResiduePolynomial (C.test i) (C.test (C.next i)) (w i))) hw
  exact ⟨x, w, hx, hP⟩

end StretchedLRFiniteness.Skeleton

namespace StretchedLRFiniteness.Skeleton

private theorem edge_exists_dependent_extension {ι κ : Type*} (f : ι → κ)
    (hf : Function.Injective f) (β : κ → Type*) (x : ∀ i, β (f i))
    (P : ∀ j, β j → Prop) (hP : ∀ j, (¬ ∃ i, f i = j) → ∃ v, P j v) :
    ∃ y : ∀ j, β j, (∀ i, y (f i) = x i) ∧
      ∀ j, (¬ ∃ i, f i = j) → P j (y j) := by
  classical
  have h j : ∃ v : β j, (∀ i (hi : f i = j), hi ▸ x i = v) ∧
      ((¬ ∃ i, f i = j) → P j v) := by
    by_cases hj : ∃ i, f i = j
    · obtain ⟨i, rfl⟩ := hj
      refine ⟨x i, ?_, fun hn ↦ (hn ⟨i, rfl⟩).elim⟩
      intro i' hi
      have he : i' = i := hf hi
      subst i'
      rfl
    · obtain ⟨v, hv⟩ := hP j hj
      exact ⟨v, fun i hi ↦ (hj ⟨i, hi⟩).elim, fun _ ↦ hv⟩
  choose y hy using h
  exact ⟨y, fun i ↦ ((hy (f i)).1 i rfl).symm, fun j ↦ (hy j).2⟩

open scoped Classical in
/-- Complete all test sources, keeping every selected cycle residue nonzero. All off-cycle
full differentials are invertible, and every cycle full differential has corank one. -/
theorem edge_exists_complete_polynomial_residue_tuple {p : Pair} (D : TestDecomposition p)
    (labels : ∀ t, GeometricFactorLabels (D.test t).polynomial)
    {t u : Fin D.count}
    (C : EdgeLabelledCycle labels t u) :
    ∃ x : ∀ j, RepVar (D.dimension j) → TargetAlgebraicClosure p.target,
    ∃ w : ∀ i, D.ResidueIndex (C.test i) (C.test (C.next i)),
      (∀ i, MvPolynomial.aeval (x (C.test i))
        ((labels (C.test i)).factor (C.label i)) = 0) ∧
      (∀ j, (¬ ∃ i, C.test i = j) → (D.specializedResidueMatrix j (x j)).det ≠ 0) ∧
      (∀ i, (D.specializedResidueMatrix (C.test i) (x (C.test i))).det = 0) ∧
      (∀ i, ((D.specializedResidueMatrix (C.test i) (x (C.test i))).adjugate *
        (extensionMatrix ((arrowCoords (D.dimension (C.test i))
          (D.dimension (C.test (C.next i))) (TargetAlgebraicClosure p.target)).symm
            (Pi.single (w i).1 1))).submatrix id (D.test (C.test (C.next i))).indexing *
        (D.specializedResidueMatrix (C.test (C.next i))
          (x (C.test (C.next i)))).adjugate) (w i).2.1 (w i).2.2 ≠ 0) ∧
      ∀ i, (D.specializedResidueMatrix (C.test i) (x (C.test i))).rank + 1 =
        Fintype.card (AIdx (D.dimension (C.test i)) p.target) := by
  classical
  obtain ⟨x₀, w, hx₀, hw⟩ := edge_exists_simultaneous_polynomial_residues D labels C
  obtain ⟨x, hx, hoff⟩ := edge_exists_dependent_extension C.test C.simple
    (fun j ↦ RepVar (D.dimension j) → TargetAlgebraicClosure p.target) x₀
    (fun j y ↦ (D.specializedResidueMatrix j y).det ≠ 0)
    (fun j _ ↦ D.exists_nonsingular_residue_test j)
  have hlabel i : MvPolynomial.aeval (x (C.test i))
      ((labels (C.test i)).factor (C.label i)) = 0 := by rw [hx]; exact hx₀ i
  have hdet i : (D.specializedResidueMatrix (C.test i) (x (C.test i))).det = 0 := by
    rw [D.det_specializedResidueMatrix]
    obtain ⟨q, hq⟩ := ResiduePolynomial.label_dvd_full_test D labels (C.test i) (C.label i)
    rw [hq, map_mul, hlabel i, zero_mul]
  have hres i := hw i
  simp only [← hx] at hres
  simp only [D.eval_rawResiduePolynomial] at hres
  refine ⟨x, w, hlabel, hoff, hdet, hres, fun i ↦ ?_⟩
  exact (Matrix.coranks_one_of_adjugate_residue_ne_zero _ _ _
    (hdet i) (hdet (C.next i)) _ _ (hres i)).1

end StretchedLRFiniteness.Skeleton

namespace StretchedLRFiniteness.Skeleton

namespace EdgeLabelledCycle

variable {p : Pair} {D : TestDecomposition p} {labels : ∀ t, GeometricFactorLabels (D.test
  t).polynomial}
  {t u : Fin D.count}

open scoped Classical in
/-- One residual coordinate for a selected cycle test and zero for every other test. -/
@[expose]
def residualCount (C : EdgeLabelledCycle labels t u) (j : Fin D.count) : ℕ :=
  if ∃ i, C.test i = j then 1 else 0

open scoped Classical in
theorem residualCount_test (C : EdgeLabelledCycle labels t u) (i : Fin C.length) :
    C.residualCount (C.test i) = 1 := by
  simp only [residualCount, ite_eq_left (show ∃ j, C.test j = C.test i from ⟨i, rfl⟩)]

open scoped Classical in
/-- The residual direct sum is canonically enumerated by the cycle itself. -/
@[expose]
def residualEnumeration (C : EdgeLabelledCycle labels t u) :
    (Σ j, Fin (C.residualCount j)) ≃ Fin C.length := by
  let f : Fin C.length → Σ j, Fin (C.residualCount j) :=
    fun i ↦ ⟨C.test i, ⟨0, by rw [C.residualCount_test]; decide⟩⟩
  apply Equiv.symm
  apply Equiv.ofBijective f
  constructor
  · intro i j h
    exact C.simple (congrArg Sigma.fst h)
  · rintro ⟨j, k⟩
    have hj : ∃ i, C.test i = j := by
      by_contra hn
      have hk := k.isLt
      simp only [residualCount, ite_eq_right hn] at hk
      lia
    obtain ⟨i, rfl⟩ := hj
    refine ⟨i, ?_⟩
    dsimp only [f]
    apply congrArg (Sigma.mk (C.test i))
    apply Fin.ext
    have hk : k.val < 1 := k.isLt.trans_eq (C.residualCount_test i)
    change 0 = k.val
    lia

open scoped Classical in
/-- The inverse enumeration sends each cycle vertex to its unique residual coordinate. -/
theorem residualEnumeration_symm_apply (C : EdgeLabelledCycle labels t u) (i : Fin C.length) :
    C.residualEnumeration.symm i =
      ⟨C.test i, ⟨0, by rw [C.residualCount_test]; decide⟩⟩ := rfl

end EdgeLabelledCycle

end StretchedLRFiniteness.Skeleton

namespace StretchedLRFiniteness.Skeleton

open Quiver Quiver.RepSpace

open scoped Classical in
/-- Coherent simultaneous choices, retaining the actual matrix witnesses for later bases. -/
structure EdgeCompletedResidueTuple {p : Pair} (D : TestDecomposition p)
    (labels : ∀ t, GeometricFactorLabels (D.test t).polynomial)
    {t u : Fin D.count}
    (C : EdgeLabelledCycle labels t u) where
  source : ∀ j, RepVar (D.dimension j) → TargetAlgebraicClosure p.target
  witness : ∀ i, D.ResidueIndex (C.test i) (C.test (C.next i))
  label_zero : ∀ i, MvPolynomial.aeval (source (C.test i))
    ((labels (C.test i)).factor (C.label i)) = 0
  off_cycle : ∀ j, (¬ ∃ i, C.test i = j) →
    (D.specializedResidueMatrix j (source j)).det ≠ 0
  singular : ∀ i, (D.specializedResidueMatrix (C.test i) (source (C.test i))).det = 0
  residue_ne_zero : ∀ i,
    ((D.specializedResidueMatrix (C.test i) (source (C.test i))).adjugate *
      (extensionMatrix ((arrowCoords (D.dimension (C.test i))
        (D.dimension (C.test (C.next i))) (TargetAlgebraicClosure p.target)).symm
          (Pi.single (witness i).1 1))).submatrix id (D.test (C.test (C.next i))).indexing *
      (D.specializedResidueMatrix (C.test (C.next i))
        (source (C.test (C.next i)))).adjugate) (witness i).2.1 (witness i).2.2 ≠ 0

namespace EdgeCompletedResidueTuple

variable {p : Pair} {D : TestDecomposition p}
  {labels : ∀ t, GeometricFactorLabels (D.test t).polynomial}
  {t u : Fin D.count}
  {C : EdgeLabelledCycle labels t u}

/-- Complete tuple selection as data, with all original witnesses retained. -/
theorem exists_tuple (D : TestDecomposition p)
    (labels : ∀ t, GeometricFactorLabels (D.test t).polynomial)
    {t u : Fin D.count}
    (C : EdgeLabelledCycle labels t u) :
    Nonempty (EdgeCompletedResidueTuple D labels C) := by
  obtain ⟨x, w, hl, ho, hd, hr, _⟩ :=
    edge_exists_complete_polynomial_residue_tuple D labels C
  exact ⟨⟨x, w, hl, ho, hd, hr⟩⟩

variable (T : EdgeCompletedResidueTuple D labels C)

/-- The selected extension is an actual standard arrow cochain. -/
@[expose]
def extension (i : Fin C.length) :
    AIdx (D.dimension (C.test i)) (D.dimension (C.test (C.next i))) →
      TargetAlgebraicClosure p.target := by
  classical
  exact Pi.single (T.witness i).1 1

/-- Its actual contravariant differential, in the chosen full test coordinates. -/
@[expose]
def extensionBlock (i : Fin C.length) :
    Matrix (AIdx (D.dimension (C.test i)) p.target)
      (AIdx (D.dimension (C.test (C.next i))) p.target)
      (TargetAlgebraicClosure p.target) :=
  (extensionMatrix ((arrowCoords (D.dimension (C.test i))
    (D.dimension (C.test (C.next i))) _).symm (T.extension i))).submatrix
      id (D.test (C.test (C.next i))).indexing

open scoped Classical in
/-- Corank one follows from the actual nonzero residue. -/
theorem rank_cycle (i : Fin C.length) :
    (D.specializedResidueMatrix (C.test i) (T.source (C.test i))).rank + 1 =
      Fintype.card (AIdx (D.dimension (C.test i)) p.target) :=
  (Matrix.coranks_one_of_adjugate_residue_ne_zero _ _ _
    (T.singular i) (T.singular (C.next i)) _ _ (T.residue_ne_zero i)).1

open scoped Classical in
/-- Constant local bases exist also on every test omitted by the cycle. -/
@[expose]
def localNormalization (j : Fin D.count) : Matrix.ConstantRankNormalization
    (D.specializedResidueMatrix j (T.source j)) (C.residualCount j) := by
  apply Classical.choice
  apply Matrix.ConstantRankNormalization.exists_of_corank
  by_cases hj : ∃ i, C.test i = j
  · obtain ⟨i, rfl⟩ := hj
    rw [C.residualCount_test]
    exact T.rank_cycle i
  · rw [EdgeLabelledCycle.residualCount, ite_eq_right hj, add_zero]
    exact Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_ne_zero.mpr (T.off_cycle j hj)))

open scoped Classical in
/-- Exactly the residual coordinate of this cycle test. -/
@[expose]
def residualCoordinate (i : Fin C.length) : Fin (C.residualCount (C.test i)) :=
  ⟨0, by rw [C.residualCount_test]; decide⟩

open scoped Classical in
/-- The actual matrix entry between the chosen kernel and cokernel lines. -/
@[expose]
def residueScalar (i : Fin C.length) : TargetAlgebraicClosure p.target :=
  ((T.localNormalization (C.test i)).left * T.extensionBlock i *
    (T.localNormalization (C.test (C.next i))).right)
      ((T.localNormalization (C.test i)).index.symm (Sum.inr (residualCoordinate (C := C) i)))
      ((T.localNormalization (C.test (C.next i))).index.symm
        (Sum.inr (residualCoordinate (C := C) (C.next i))))

open scoped Classical in
/-- The normalized residue is nonzero for the chosen constant local bases. -/
theorem residueScalar_ne_zero (i : Fin C.length) : T.residueScalar i ≠ 0 := by
  apply Matrix.ConstantRankNormalization.residual_ne_zero_of_eq_one _ _
    (C.residualCount_test i) (C.residualCount_test (C.next i))
  intro hz
  exact T.residue_ne_zero i (congrArg (fun M ↦ M (T.witness i).2.1 (T.witness i).2.2) hz)

open scoped Classical in
/-- The unit used by the cycle determinant coefficient is derived from the actual
normalized standard-cochain matrix entry. -/
@[expose]
def residueUnit (i : Fin C.length) : (TargetAlgebraicClosure p.target)ˣ :=
  Units.mk0 (T.residueScalar i) (T.residueScalar_ne_zero i)

open scoped Classical in
/-- The full direct sum has the same block-preserving constant bases. -/
@[expose]
def splitNormalization : Matrix.ConstantRankNormalization
    (Matrix.blockDiagonal' (fun j ↦ D.specializedResidueMatrix j (T.source j))) C.length :=
  Matrix.ConstantRankNormalization.blockDiagonal T.localNormalization C.residualEnumeration

end EdgeCompletedResidueTuple

end StretchedLRFiniteness.Skeleton

namespace StretchedLRFiniteness.Skeleton.TestDecomposition
open Quiver Quiver.RepSpace
variable {p : Pair} {D : TestDecomposition p} {K : Type*} [Field K]

variable {labels : ∀ t, GeometricFactorLabels (D.test t).polynomial} {t u : Fin D.count}

/-- Embed an extension cochain on the selected source-to-successor arrow into the
original source coordinates. Equality tests avoid dependent casts between summands. -/
@[expose]
def edge_cycleExtensionEntry (C : EdgeLabelledCycle labels t u)
    (ξ : ∀ i, AIdx (D.dimension (C.test i)) (D.dimension (C.test (C.next i))) → K)
    (i : Fin C.length) (a : RepVar p.source) : K := by
  classical
  exact ∑ r : Fin (D.dimension (C.test (C.next i)) a.1.2.1),
    ∑ s : Fin (D.dimension (C.test i) a.1.1),
      if D.sourceBlockIndex a.1.2.1 ⟨C.test (C.next i), r⟩ = a.2.1 ∧
          D.sourceBlockIndex a.1.1 ⟨C.test i, s⟩ = a.2.2 then ξ i ⟨a.1, r, s⟩ else 0

/-- The extension parameters enter linearly, in the chosen actual source blocks. -/
@[expose]
def edge_cycleSourceVariation (C : EdgeLabelledCycle labels t u)
    (ξ : ∀ i, AIdx (D.dimension (C.test i)) (D.dimension (C.test (C.next i))) → K)
    (a : RepVar p.source) : MvPolynomial (Fin C.length) K :=
  ∑ i, MvPolynomial.C (edge_cycleExtensionEntry C ξ i a) * MvPolynomial.X i

/-- Polynomial coordinates of the full deformed source representation. -/
@[expose]
def edge_cycleSourcePolynomial (C : EdgeLabelledCycle labels t u)
    (A : ∀ t, CoordRep K p.quiver.Vertex (D.dimension t))
    (ξ : ∀ i, AIdx (D.dimension (C.test i)) (D.dimension (C.test (C.next i))) → K)
    (a : RepVar p.source) : MvPolynomial (Fin C.length) K :=
  MvPolynomial.C (D.splitSourceEntry A a) + edge_cycleSourceVariation C ξ a

/-- The perturbation is homogeneous of degree one, exactly as required by the
normalized-corank determinant theorem. -/
theorem edge_cycleSourceVariation_isHomogeneous (C : EdgeLabelledCycle labels t u)
    (ξ : ∀ i, AIdx (D.dimension (C.test i)) (D.dimension (C.test (C.next i))) → K)
    (a : RepVar p.source) : (edge_cycleSourceVariation C ξ a).IsHomogeneous 1 := by
  apply MvPolynomial.IsHomogeneous.sum
  intro i _
  exact MvPolynomial.isHomogeneous_C_mul_X _ _

/-- At zero parameters the source has exactly the split-source coordinates. -/
theorem edge_eval_zero_cycleSourcePolynomial (C : EdgeLabelledCycle labels t u)
    (A : ∀ t, CoordRep K p.quiver.Vertex (D.dimension t))
    (ξ : ∀ i, AIdx (D.dimension (C.test i)) (D.dimension (C.test (C.next i))) → K)
    (a : RepVar p.source) :
    MvPolynomial.eval (fun _ ↦ 0) (edge_cycleSourcePolynomial C A ξ a) = D.splitSourceEntry A a
      := by
  simp [edge_cycleSourcePolynomial, edge_cycleSourceVariation]

variable [Algebra ℂ K]

/-- The actual polynomial pullback, on all original source and target variables. -/
@[expose]
def edge_cyclePolynomialPullback (C : EdgeLabelledCycle labels t u)
    (A : ∀ t, CoordRep K p.quiver.Vertex (D.dimension t))
    (ξ : ∀ i, AIdx (D.dimension (C.test i)) (D.dimension (C.test (C.next i))) → K)
    (B : CoordRep K p.quiver.Vertex p.target) :
    MvPolynomial (RepVar p.source ⊕ RepVar p.target) ℂ →+*
      MvPolynomial (Fin C.length) K :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp (algebraMap ℂ K))
    (Sum.elim (edge_cycleSourcePolynomial C A ξ)
      (fun a ↦ MvPolynomial.C (arrowCoords p.target p.target K B a)))

end StretchedLRFiniteness.Skeleton.TestDecomposition

namespace StretchedLRFiniteness.Skeleton.TestDecomposition

open Quiver Quiver.RepSpace

variable {p : Pair} {D : TestDecomposition p} {labels : ∀ t, GeometricFactorLabels (D.test
  t).polynomial}
  {t u : Fin D.count} {K : Type*} [Field K] [Algebra ℂ K]

/-- Full differential with the original indexing, after the actual source substitution. -/
@[expose]
def edge_cycleDifferential (C : EdgeLabelledCycle labels t u)
    (A : ∀ j, CoordRep K p.quiver.Vertex (D.dimension j))
    (ξ : ∀ i, AIdx (D.dimension (C.test i)) (D.dimension (C.test (C.next i))) → K)
    (B : CoordRep K p.quiver.Vertex p.target) :
    Matrix (AIdx p.source p.target) (AIdx p.source p.target) (MvPolynomial (Fin C.length) K) :=
  ((diffMatrixPoly p.source p.target).submatrix id D.indexing).map
    ((D.edge_cyclePolynomialPullback C A ξ B).comp (MvPolynomial.map (Int.castRingHom ℂ)))

open scoped Classical in
/-- The extension contribution to the full differential, including its minus sign. -/
@[expose]
def edge_cycleDifferentialVariation (C : EdgeLabelledCycle labels t u)
    (ξ : ∀ i, AIdx (D.dimension (C.test i)) (D.dimension (C.test (C.next i))) → K) :
    Matrix (AIdx p.source p.target) (AIdx p.source p.target) (MvPolynomial (Fin C.length) K) :=
  fun a c ↦ -∑ j : Fin (p.source a.1.2.1),
    MvPolynomial.C ((Pi.single (D.indexing c) 1 : VIdx p.source p.target → K)
      ⟨a.1.2.1, a.2.1, j⟩) * edge_cycleSourceVariation C ξ ⟨a.1, j, a.2.2⟩

omit [Algebra ℂ K] in
open scoped Classical in
/-- Every entry of the actual extension contribution is homogeneous of degree one. -/
theorem edge_cycleDifferentialVariation_isHomogeneous (C : EdgeLabelledCycle labels t u)
    (ξ : ∀ i, AIdx (D.dimension (C.test i)) (D.dimension (C.test (C.next i))) → K)
    (a c : AIdx p.source p.target) :
    (edge_cycleDifferentialVariation C ξ a c).IsHomogeneous 1 := by
  apply MvPolynomial.IsHomogeneous.neg
  apply MvPolynomial.IsHomogeneous.sum
  intro j _
  exact (edge_cycleSourceVariation_isHomogeneous C ξ _).C_mul _

open scoped Classical in
set_option backward.isDefEq.respectTransparency false in
/-- Exact affine linearity in the actual original source coordinates. -/
theorem edge_cycleDifferential_eq (C : EdgeLabelledCycle labels t u)
    (A : ∀ j, CoordRep K p.quiver.Vertex (D.dimension j))
    (ξ : ∀ i, AIdx (D.dimension (C.test i)) (D.dimension (C.test (C.next i))) → K)
    (B : CoordRep K p.quiver.Vertex p.target) :
    edge_cycleDifferential C A ξ B = (D.cycleSplitDifferential A B).map MvPolynomial.C +
      edge_cycleDifferentialVariation C ξ := by
  have he : (D.edge_cyclePolynomialPullback C A ξ B).comp
      (MvPolynomial.map (Int.castRingHom ℂ)) =
      MvPolynomial.eval₂Hom (Int.castRingHom (MvPolynomial (Fin C.length) K))
        (Sum.elim (edge_cycleSourcePolynomial C A ξ)
          (fun a ↦ MvPolynomial.C (arrowCoords p.target p.target K B a))) := by
    apply MvPolynomial.ringHom_ext
    · intro n
      simp [edge_cyclePolynomialPullback]
    · intro a
      cases a <;> simp [edge_cyclePolynomialPullback]
  rw [edge_cycleDifferential, ← Matrix.submatrix_map, he, eval₂_diffMatrixPoly]
  have h := congrArg (fun M ↦ M.submatrix id D.indexing)
    (matrixDifferential_affine_source (D.splitSourceEntry A)
      (arrowCoords p.target p.target K B) (edge_cycleSourceVariation C ξ))
  refine h.trans ?_
  apply Matrix.ext
  rintro ⟨⟨i, j, a⟩, r, s⟩ c
  rfl

open scoped Classical in
set_option backward.isDefEq.respectTransparency false in
/-- The original determinant pullback is the determinant of this very matrix. -/
theorem edge_det_cycleDifferential (C : EdgeLabelledCycle labels t u)
    (A : ∀ j, CoordRep K p.quiver.Vertex (D.dimension j))
    (ξ : ∀ i, AIdx (D.dimension (C.test i)) (D.dimension (C.test (C.next i))) → K)
    (B : CoordRep K p.quiver.Vertex p.target) :
    (edge_cycleDifferential C A ξ B).det =
      D.edge_cyclePolynomialPullback C A ξ B (determinantPolynomial D.indexing) := by
  exact (((D.edge_cyclePolynomialPullback C A ξ B).comp
    (MvPolynomial.map (Int.castRingHom ℂ))).map_det _).symm

open scoped Classical in
/-- For the actual full family, constant normalization supplies the exact `hlin` and
`hdet`. Its residual matrix remains the explicit projected extension contribution. -/
theorem edge_normalized_cycle_determinant (C : EdgeLabelledCycle labels t u)
    (A : ∀ j, CoordRep K p.quiver.Vertex (D.dimension j))
    (ξ : ∀ i, AIdx (D.dimension (C.test i)) (D.dimension (C.test (C.next i))) → K)
    (B : CoordRep K p.quiver.Vertex p.target)
    (q : Matrix.ConstantRankNormalization (D.cycleSplitDifferential A B) C.length) :
    (∀ i j, (q.perturbation (edge_cycleDifferentialVariation C ξ) i j).IsHomogeneous 1) ∧
      D.edge_cyclePolynomialPullback C A ξ B (determinantPolynomial D.indexing) =
        MvPolynomial.C (q.determinantUnit : K) *
          ((Matrix.fromBlocks (1 : Matrix (Fin q.regular) (Fin q.regular) K) 0 0
            (0 : Matrix (Fin C.length) (Fin C.length) K)).map MvPolynomial.C +
              q.perturbation (edge_cycleDifferentialVariation C ξ)).det := by
  refine ⟨q.perturbation_isHomogeneous _ 1
    (edge_cycleDifferentialVariation_isHomogeneous C ξ), ?_⟩
  rw [← edge_det_cycleDifferential, edge_cycleDifferential_eq]
  exact q.det_eq _

end StretchedLRFiniteness.Skeleton.TestDecomposition

namespace StretchedLRFiniteness.Skeleton.TestDecomposition
open Quiver Quiver.RepSpace
variable {p : Pair} {D : TestDecomposition p} {labels : ∀ t, GeometricFactorLabels (D.test
  t).polynomial}
  {t u : Fin D.count}
open scoped Classical in
theorem edge_cycleExtensionEntry_block {K : Type*} [Field K] (C : EdgeLabelledCycle labels t u)
    (ξ : ∀ i, AIdx (D.dimension (C.test i)) (D.dimension (C.test (C.next i))) → K)
    (i : Fin C.length)
    (a : Σ v : p.quiver.Vertex, Σ w : p.quiver.Vertex, (v ⟶ w))
    (r : Fin (D.dimension (C.test (C.next i)) a.2.1))
    (s : Fin (D.dimension (C.test i) a.1)) :
    edge_cycleExtensionEntry C ξ i ⟨a,
      D.sourceBlockIndex a.2.1 ⟨C.test (C.next i), r⟩,
      D.sourceBlockIndex a.1 ⟨C.test i, s⟩⟩ = ξ i ⟨a, r, s⟩ := by
  simp [edge_cycleExtensionEntry, ite_and]

open scoped Classical in
/-- No entry of this cochain lies in a different source summand. -/
theorem edge_cycleExtensionEntry_eq_zero_of_source_ne {K : Type*} [Field K]
    (C : EdgeLabelledCycle labels t u)
    (ξ : ∀ i, AIdx (D.dimension (C.test i)) (D.dimension (C.test (C.next i))) → K)
    (i : Fin C.length)
    (a : Σ v : p.quiver.Vertex, Σ w : p.quiver.Vertex, (v ⟶ w))
    (r : Fin (p.source a.2.1)) (j : Fin D.count)
    (s : Fin (D.dimension j a.1)) (hj : C.test i ≠ j) :
    edge_cycleExtensionEntry C ξ i ⟨a, r, D.sourceBlockIndex a.1 ⟨j, s⟩⟩ = 0 := by
  apply Finset.sum_eq_zero
  intro r' _
  apply Finset.sum_eq_zero
  intro s' _
  have hne : D.sourceBlockIndex a.1 ⟨C.test i, s'⟩ ≠ D.sourceBlockIndex a.1 ⟨j, s⟩ :=
    fun h ↦ hj (congrArg Sigma.fst ((D.sourceBlockIndex _).injective h))
  simp [hne]

open scoped Classical in
/-- No entry of this cochain lies in a different target summand. -/
theorem edge_cycleExtensionEntry_eq_zero_of_target_ne {K : Type*} [Field K]
    (C : EdgeLabelledCycle labels t u)
    (ξ : ∀ i, AIdx (D.dimension (C.test i)) (D.dimension (C.test (C.next i))) → K)
    (i : Fin C.length)
    (a : Σ v : p.quiver.Vertex, Σ w : p.quiver.Vertex, (v ⟶ w))
    (j : Fin D.count) (r : Fin (D.dimension j a.2.1))
    (s : Fin (p.source a.1)) (hj : C.test (C.next i) ≠ j) :
    edge_cycleExtensionEntry C ξ i ⟨a, D.sourceBlockIndex a.2.1 ⟨j, r⟩, s⟩ = 0 := by
  apply Finset.sum_eq_zero
  intro r' _
  apply Finset.sum_eq_zero
  intro s' _
  have hne : D.sourceBlockIndex a.2.1 ⟨C.test (C.next i), r'⟩ ≠
      D.sourceBlockIndex a.2.1 ⟨j, r⟩ :=
    fun h ↦ hj (congrArg Sigma.fst ((D.sourceBlockIndex _).injective h))
  simp [hne]

end StretchedLRFiniteness.Skeleton.TestDecomposition

namespace StretchedLRFiniteness.Skeleton.TestDecomposition

open Quiver Quiver.RepSpace

variable {p : Pair} {D : TestDecomposition p} {labels : ∀ t, GeometricFactorLabels (D.test
  t).polynomial}
  {t u : Fin D.count} {K : Type*} [Field K]

/-- The extension cochain on the full source in the frozen constant source frames. -/
@[expose]
def edge_embeddedCycleCochain (C : EdgeLabelledCycle labels t u)
    (ξ : ∀ i, AIdx (D.dimension (C.test i)) (D.dimension (C.test (C.next i))) → K)
    (i : Fin C.length) :
    ArrowMaps K p.quiver.Vertex (fun v ↦ Fin (p.source v) → K)
      (fun v ↦ Fin (p.source v) → K) :=
  (arrowCoords p.source p.source K).symm (edge_cycleExtensionEntry C ξ i)

/-- Coefficient matrix of one parameter in the original full determinant indexing. -/
@[expose]
def edge_fullExtensionCoefficient (C : EdgeLabelledCycle labels t u)
    (ξ : ∀ i, AIdx (D.dimension (C.test i)) (D.dimension (C.test (C.next i))) → K)
    (i : Fin C.length) : Matrix (AIdx p.source p.target) (AIdx p.source p.target) K :=
  (extensionMatrix (edge_embeddedCycleCochain C ξ i)).submatrix id D.indexing

open scoped Classical in
set_option backward.isDefEq.respectTransparency false in
/-- The actual full perturbation is the linear pencil in the embedded actual cochains. -/
theorem edge_cycleDifferentialVariation_eq_pencil (C : EdgeLabelledCycle labels t u)
    (ξ : ∀ i, AIdx (D.dimension (C.test i)) (D.dimension (C.test (C.next i))) → K) :
    edge_cycleDifferentialVariation C ξ =
      ∑ i, (MvPolynomial.X i : MvPolynomial (Fin C.length) K) • (edge_fullExtensionCoefficient C
        ξ i).map
        (MvPolynomial.C : K →+* MvPolynomial (Fin C.length) K) := by
  apply Matrix.ext
  rintro ⟨⟨v, w, a⟩, r, s⟩ c
  simp only [edge_cycleDifferentialVariation, edge_cycleSourceVariation, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, edge_fullExtensionCoefficient, Matrix.map_apply,
    Matrix.submatrix_apply, id_eq, extensionMatrix_apply, edge_embeddedCycleCochain,
    LinearEquiv.apply_symm_apply, map_neg, map_sum, map_mul, Finset.mul_sum, mul_neg,
    ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

open scoped Classical in
private theorem edge_single_vertex_block (j : Fin D.count)
    (c : VIdx (D.dimension j) p.target) (v : p.quiver.Vertex)
    (r : Fin (p.target v)) (s : Fin (D.dimension j v)) :
    (Pi.single (D.sourceVertexBlockIndex ⟨j, c⟩) (1 : K) :
      VIdx p.source p.target → K)
      ⟨v, r, D.sourceBlockIndex v ⟨j, s⟩⟩ =
        (Pi.single c (1 : K) : VIdx (D.dimension j) p.target → K) ⟨v, r, s⟩ := by
  change (Pi.single (D.sourceVertexBlockIndex ⟨j, c⟩) (1 : K) :
      VIdx p.source p.target → K)
    (D.sourceVertexBlockIndex ⟨j, v, r, s⟩) = _
  simp only [Pi.single_apply, Equiv.apply_eq_iff_eq, Sigma.mk.inj_iff, heq_eq_eq, true_and]

open scoped Classical in
set_option backward.isDefEq.respectTransparency false in
/-- The selected full-source block has exactly the original extension differential. -/
theorem edge_extensionMatrix_cycle_block (C : EdgeLabelledCycle labels t u)
    (ξ : ∀ i, AIdx (D.dimension (C.test i)) (D.dimension (C.test (C.next i))) → K)
    (i : Fin C.length) :
    (extensionMatrix (edge_embeddedCycleCochain C ξ i)).submatrix
        (fun a ↦ D.sourceArrowBlockIndex ⟨C.test i, a⟩)
        (fun c ↦ D.sourceVertexBlockIndex ⟨C.test (C.next i), c⟩) =
      extensionMatrix ((arrowCoords (D.dimension (C.test i))
        (D.dimension (C.test (C.next i))) K).symm (ξ i)) := by
  apply Matrix.ext
  rintro ⟨⟨v, w, a⟩, r, s⟩ c
  simp only [Matrix.submatrix_apply, extensionMatrix_apply, edge_embeddedCycleCochain,
    LinearEquiv.apply_symm_apply, sourceArrowBlockIndex, Equiv.coe_fn_mk]
  congr 1
  rw [← (D.sourceBlockIndex w).sum_comp (fun j ↦
    (Pi.single (D.sourceVertexBlockIndex ⟨C.test (C.next i), c⟩) (1 : K) :
      VIdx p.source p.target → K) ⟨w, r, j⟩ *
      edge_cycleExtensionEntry C ξ i ⟨⟨v, w, a⟩, j, D.sourceBlockIndex v ⟨C.test i, s⟩⟩)]
  simp only [Fintype.sum_sigma]
  rw [Fintype.sum_eq_single (C.test (C.next i))]
  · simp only [edge_single_vertex_block]
    apply Finset.sum_congr rfl
    intro x _
    rw [edge_cycleExtensionEntry_block C ξ i ⟨v, w, a⟩ x s]
  · intro j hj
    apply Finset.sum_eq_zero
    intro r' _
    rw [edge_cycleExtensionEntry_eq_zero_of_target_ne C ξ i ⟨v, w, a⟩ j r'
      (D.sourceBlockIndex v ⟨C.test i, s⟩) hj.symm, mul_zero]

open scoped Classical in
set_option backward.isDefEq.respectTransparency false in
/-- Every other source summand has zero Hom-differential row block for this cochain. -/
theorem edge_extensionMatrix_cycle_block_eq_zero_of_source_ne (C : EdgeLabelledCycle labels t u)
    (ξ : ∀ i, AIdx (D.dimension (C.test i)) (D.dimension (C.test (C.next i))) → K)
    (i : Fin C.length) (j : Fin D.count) (hj : C.test i ≠ j) :
    (extensionMatrix (edge_embeddedCycleCochain C ξ i)).submatrix
        (fun a ↦ D.sourceArrowBlockIndex ⟨j, a⟩) id = 0 := by
  apply Matrix.ext
  rintro ⟨⟨v, w, a⟩, r, s⟩ c
  simp only [Matrix.submatrix_apply, id_eq, extensionMatrix_apply, edge_embeddedCycleCochain,
    LinearEquiv.apply_symm_apply, sourceArrowBlockIndex, Equiv.coe_fn_mk]
  rw [show (∑ k : Fin (p.source w), _ *
      edge_cycleExtensionEntry C ξ i ⟨⟨v, w, a⟩, k, D.sourceBlockIndex v ⟨j, s⟩⟩) = 0 from
    Finset.sum_eq_zero (fun k _ ↦ by
      rw [edge_cycleExtensionEntry_eq_zero_of_source_ne C ξ i _ k j s hj, mul_zero]), neg_zero]
  rfl

open scoped Classical in
set_option backward.isDefEq.respectTransparency false in
/-- Every other target summand has zero Hom-differential column block for this cochain. -/
theorem edge_extensionMatrix_cycle_block_eq_zero_of_target_ne (C : EdgeLabelledCycle labels t u)
    (ξ : ∀ i, AIdx (D.dimension (C.test i)) (D.dimension (C.test (C.next i))) → K)
    (i : Fin C.length) (j : Fin D.count) (hj : C.test (C.next i) ≠ j) :
    (extensionMatrix (edge_embeddedCycleCochain C ξ i)).submatrix
        (fun a ↦ D.sourceArrowBlockIndex ⟨C.test i, a⟩)
        (fun c ↦ D.sourceVertexBlockIndex ⟨j, c⟩) = 0 := by
  apply Matrix.ext
  rintro ⟨⟨v, w, a⟩, r, s⟩ c
  simp only [Matrix.submatrix_apply, extensionMatrix_apply, edge_embeddedCycleCochain,
    LinearEquiv.apply_symm_apply, sourceArrowBlockIndex, Equiv.coe_fn_mk]
  have hs (k : Fin (D.dimension (C.test (C.next i)) w)) :
      (Pi.single (D.sourceVertexBlockIndex ⟨j, c⟩) (1 : K) :
      VIdx p.source p.target → K)
        ⟨w, r, D.sourceBlockIndex w ⟨C.test (C.next i), k⟩⟩ = 0 := by
    change (Pi.single (D.sourceVertexBlockIndex ⟨j, c⟩) (1 : K) :
      VIdx p.source p.target → K)
      (D.sourceVertexBlockIndex ⟨C.test (C.next i), w, r, k⟩) = 0
    simp [hj]
  have hsum : (∑ k : Fin (p.source w),
      (Pi.single (D.sourceVertexBlockIndex ⟨j, c⟩) (1 : K) :
      VIdx p.source p.target → K) ⟨w, r, k⟩ *
        edge_cycleExtensionEntry C ξ i ⟨⟨v, w, a⟩, k, D.sourceBlockIndex v ⟨C.test i, s⟩⟩) = 0 := by
    rw [← (D.sourceBlockIndex w).sum_comp (fun k ↦
      (Pi.single (D.sourceVertexBlockIndex ⟨j, c⟩) (1 : K) :
      VIdx p.source p.target → K) ⟨w, r, k⟩ *
        edge_cycleExtensionEntry C ξ i ⟨⟨v, w, a⟩, k, D.sourceBlockIndex v ⟨C.test i, s⟩⟩)]
    simp only [Fintype.sum_sigma]
    rw [Fintype.sum_eq_single (C.test (C.next i))]
    · simp only [hs, zero_mul, Finset.sum_const_zero]
    · intro k hk
      apply Finset.sum_eq_zero
      intro r' _
      rw [edge_cycleExtensionEntry_eq_zero_of_target_ne C ξ i ⟨v, w, a⟩ k r'
        (D.sourceBlockIndex v ⟨C.test i, s⟩) hk.symm, mul_zero]
  rw [hsum, neg_zero]
  rfl

open scoped Classical in
set_option backward.isDefEq.respectTransparency false in
/-- The square-indexed full coefficient restricts to the selected square cochain block. -/
theorem edge_fullExtensionCoefficient_block (C : EdgeLabelledCycle labels t u)
    (ξ : ∀ i, AIdx (D.dimension (C.test i)) (D.dimension (C.test (C.next i))) → K)
    (i : Fin C.length) :
    ((edge_fullExtensionCoefficient C ξ i).submatrix
      D.sourceArrowBlockIndex D.sourceColumnBlockIndex).submatrix
        (Sigma.mk (C.test i)) (Sigma.mk (C.test (C.next i))) =
      (extensionMatrix ((arrowCoords (D.dimension (C.test i))
        (D.dimension (C.test (C.next i))) K).symm (ξ i))).submatrix
          id (D.test (C.test (C.next i))).indexing := by
  have h := congrArg (fun M ↦ M.submatrix id (D.test (C.test (C.next i))).indexing)
    (edge_extensionMatrix_cycle_block C ξ i)
  convert h using 1
  ext a c
  simp [edge_fullExtensionCoefficient, sourceColumnBlockIndex]

open scoped Classical in
set_option backward.isDefEq.respectTransparency false in
/-- The square-indexed full coefficient has no block on any other source summand. -/
theorem edge_fullExtensionCoefficient_block_eq_zero_of_source_ne (C : EdgeLabelledCycle labels t u)
    (ξ : ∀ i, AIdx (D.dimension (C.test i)) (D.dimension (C.test (C.next i))) → K)
    (i : Fin C.length) (j k : Fin D.count) (hj : C.test i ≠ j) :
    ((edge_fullExtensionCoefficient C ξ i).submatrix
      D.sourceArrowBlockIndex D.sourceColumnBlockIndex).submatrix
        (Sigma.mk j) (Sigma.mk k) = 0 := by
  apply Matrix.ext
  intro a c
  have h := congrArg (fun M ↦ M a (D.sourceVertexBlockIndex ⟨k, (D.test k).indexing c⟩))
    (edge_extensionMatrix_cycle_block_eq_zero_of_source_ne C ξ i j hj)
  simpa [edge_fullExtensionCoefficient, sourceColumnBlockIndex] using h

open scoped Classical in
set_option backward.isDefEq.respectTransparency false in
/-- The square-indexed full coefficient has no block on any other target summand. -/
theorem edge_fullExtensionCoefficient_block_eq_zero_of_target_ne (C : EdgeLabelledCycle labels t u)
    (ξ : ∀ i, AIdx (D.dimension (C.test i)) (D.dimension (C.test (C.next i))) → K)
    (i : Fin C.length) (j : Fin D.count) (hj : C.test (C.next i) ≠ j) :
    ((edge_fullExtensionCoefficient C ξ i).submatrix
      D.sourceArrowBlockIndex D.sourceColumnBlockIndex).submatrix
        (Sigma.mk (C.test i)) (Sigma.mk j) = 0 := by
  have h := congrArg (fun M ↦ M.submatrix id (D.test j).indexing)
    (edge_extensionMatrix_cycle_block_eq_zero_of_target_ne C ξ i j hj)
  convert h using 1
  · ext a c
    simp [edge_fullExtensionCoefficient, sourceColumnBlockIndex]
  · rfl

end StretchedLRFiniteness.Skeleton.TestDecomposition

namespace StretchedLRFiniteness.Skeleton.EdgeCompletedResidueTuple

open Quiver Quiver.RepSpace

variable {p : Pair} {D : TestDecomposition p}
  {labels : ∀ t, GeometricFactorLabels (D.test t).polynomial}
  {t u : Fin D.count}
  {C : EdgeLabelledCycle labels t u}
  (T : EdgeCompletedResidueTuple D labels C)

/-- Every chosen coordinate tuple is an actual source representation. -/
@[expose]
def sourceRep (j : Fin D.count) :
    CoordRep (TargetAlgebraicClosure p.target) p.quiver.Vertex (D.dimension j) :=
  (arrowCoords (D.dimension j) (D.dimension j) _).symm (T.source j)

open scoped Classical in
/-- The actual full split differential has precisely the cycle's residual lines. -/
@[expose]
def fullNormalization : Matrix.ConstantRankNormalization
    (D.cycleSplitDifferential T.sourceRep
      (TestDecomposition.geometricGenericTarget (p := p))) C.length :=
  T.splitNormalization.of_submatrix D.sourceArrowBlockIndex D.sourceColumnBlockIndex (by
    rw [D.cycleSplitDifferential_block]
    congr 1
    funext j
    exact (D.specializedResidueMatrix_eq_diffMatrix j (T.source j)).symm)

/-- The polynomial map uses this same complete tuple, these standard cochains,
and the single geometric generic target fixed before specialization. -/
@[expose]
def sourcePullback : MvPolynomial (RepVar p.source ⊕ RepVar p.target) ℂ →+*
    MvPolynomial (Fin C.length) (TargetAlgebraicClosure p.target) :=
  D.edge_cyclePolynomialPullback C T.sourceRep T.extension
    (TestDecomposition.geometricGenericTarget (p := p))

open scoped Classical in
/-- Both `hlin` and `hdet` hold for the actual chosen tuple and the block-preserving
constant full-source bases. Neither is an additional algebraic input. -/
theorem normalized_full_determinant :
    (∀ i j, (T.fullNormalization.perturbation
      (TestDecomposition.edge_cycleDifferentialVariation C T.extension) i j).IsHomogeneous 1) ∧
      T.sourcePullback (determinantPolynomial D.indexing) =
        MvPolynomial.C (T.fullNormalization.determinantUnit : TargetAlgebraicClosure p.target) *
          ((Matrix.fromBlocks
            (1 : Matrix (Fin T.fullNormalization.regular) (Fin T.fullNormalization.regular)
              (TargetAlgebraicClosure p.target)) 0 0
            (0 : Matrix (Fin C.length) (Fin C.length) (TargetAlgebraicClosure p.target))).map
              MvPolynomial.C + T.fullNormalization.perturbation
                (TestDecomposition.edge_cycleDifferentialVariation C T.extension)).det :=
  D.edge_normalized_cycle_determinant C T.sourceRep T.extension
    (TestDecomposition.geometricGenericTarget (p := p)) T.fullNormalization

end StretchedLRFiniteness.Skeleton.EdgeCompletedResidueTuple

namespace StretchedLRFiniteness.Skeleton

open Quiver Quiver.RepSpace

namespace EdgeCompletedResidueTuple

variable {p : Pair} {D : TestDecomposition p}
  {labels : ∀ t, GeometricFactorLabels (D.test t).polynomial}
  {t u : Fin D.count}
  {C : EdgeLabelledCycle labels t u}
  (T : EdgeCompletedResidueTuple D labels C)

open scoped Classical in
set_option backward.isDefEq.respectTransparency false in
/-- The full coefficient has only its selected cyclic residual entry after constant bases. -/
theorem normalized_coefficient_entry (k i j : Fin C.length) :
    (T.fullNormalization.left * TestDecomposition.edge_fullExtensionCoefficient C T.extension k *
      T.fullNormalization.right) (T.fullNormalization.index.symm (Sum.inr i))
        (T.fullNormalization.index.symm (Sum.inr j)) =
      if k = i ∧ C.next i = j then T.residueScalar i else 0 := by
  unfold fullNormalization
  rw [Matrix.ConstantRankNormalization.of_submatrix_entry, splitNormalization,
    Matrix.ConstantRankNormalization.blockDiagonal_residual_entry]
  simp only [C.residualEnumeration_symm_apply]
  by_cases hki : k = i
  · subst k
    by_cases hij : C.next i = j
    · subst j
      rw [TestDecomposition.edge_fullExtensionCoefficient_block, ite_eq_left ⟨rfl, rfl⟩]
      rfl
    · rw [TestDecomposition.edge_fullExtensionCoefficient_block_eq_zero_of_target_ne
        C T.extension i (C.test j) (fun h ↦ hij (C.simple h))]
      simp [hij]
  · rw [TestDecomposition.edge_fullExtensionCoefficient_block_eq_zero_of_source_ne
      C T.extension k (C.test i) (C.test j) (fun h ↦ hki (C.simple h))]
    simp [hki]

open scoped Classical in
set_option backward.isDefEq.respectTransparency false in
/-- The exact cyclic residual identity for the actual source family and the proved unit residues. -/
theorem normalized_residual_block :
    (T.fullNormalization.perturbation
      (TestDecomposition.edge_cycleDifferentialVariation C T.extension)).toBlocks₂₂ =
      fun i j ↦ if C.next i = j then
        MvPolynomial.C (T.residueUnit i : TargetAlgebraicClosure p.target) *
          MvPolynomial.X i else 0 := by
  rw [TestDecomposition.edge_cycleDifferentialVariation_eq_pencil,
    Matrix.ConstantRankNormalization.perturbation_pencil]
  apply Matrix.ext
  intro i j
  simp only [Matrix.toBlocks₂₂, Matrix.of_apply, Matrix.submatrix_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.map_apply]
  simp_rw [T.normalized_coefficient_entry]
  rw [Fintype.sum_eq_single i]
  · by_cases hij : C.next i = j <;> simp [hij, residueUnit, mul_comm]
  · intro k hki
    simp [hki]

end EdgeCompletedResidueTuple

end StretchedLRFiniteness.Skeleton

namespace StretchedLRFiniteness.Skeleton.TestDecomposition
open Quiver Quiver.RepSpace
variable {p : Pair} {D : TestDecomposition p} {labels : ∀ t, GeometricFactorLabels (D.test
  t).polynomial}
  {t u : Fin D.count} {K : Type*} [Field K]
open scoped Classical in
theorem edge_summandRatio_mul_cycleExtensionEntry (C : EdgeLabelledCycle labels t u)
    (scales : Fin D.count → Kˣ)
    (ξ : ∀ i, AIdx (D.dimension (C.test i)) (D.dimension (C.test (C.next i))) → K)
    (i : Fin C.length) (a : RepVar p.source) :
    D.summandRatio scales a * edge_cycleExtensionEntry C ξ i a =
      ((scales (C.test i) : K) / scales (C.test (C.next i))) * edge_cycleExtensionEntry C ξ i a
        := by
  classical
  rcases a with ⟨a, r, s⟩
  simp only [edge_cycleExtensionEntry, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r' _
  apply Finset.sum_congr rfl
  intro s' _
  split_ifs with h
  · rw [← h.1, ← h.2]
    simp [summandRatio, summandUnits, div_eq_mul_inv, mul_comm]
  · simp

/-- Exact polynomial equivariance in the actual original source variables. -/
theorem edge_rescale_cycleSourcePolynomial (C : EdgeLabelledCycle labels t u)
    (A : ∀ j, CoordRep K p.quiver.Vertex (D.dimension j))
    (ξ : ∀ i, AIdx (D.dimension (C.test i)) (D.dimension (C.test (C.next i))) → K)
    (scales : Fin D.count → Kˣ) (a : RepVar p.source) :
    MvPolynomial.rescale (fun i ↦ (scales (C.test i) : K) / scales (C.test (C.next i)))
        (edge_cycleSourcePolynomial C A ξ a) =
      MvPolynomial.C (D.summandRatio scales a) * edge_cycleSourcePolynomial C A ξ a := by
  have hc (c : K) : MvPolynomial.rescale
      (fun i ↦ (scales (C.test i) : K) / scales (C.test (C.next i)))
        (MvPolynomial.C c) = MvPolynomial.C c := by
    simp [MvPolynomial.rescale_eq_aeval]
  simp only [edge_cycleSourcePolynomial, edge_cycleSourceVariation, map_add, map_sum,
    map_mul, MvPolynomial.rescale_X, hc, mul_add, Finset.mul_sum]
  congr 1
  · rw [← map_mul, D.summandRatio_mul_splitSourceEntry]
  · apply Finset.sum_congr rfl
    intro i _
    have he := congrArg (fun c : K ↦
      (MvPolynomial.C c : MvPolynomial (Fin C.length) K) * MvPolynomial.X i)
      (edge_summandRatio_mul_cycleExtensionEntry C scales ξ i a)
    simpa only [map_mul, mul_assoc, mul_comm, mul_left_comm] using he.symm

/-- The source substitution intertwines the actual polynomial gauge and parameter scalings. -/
theorem edge_rescale_cycle_aeval (C : EdgeLabelledCycle labels t u)
    (A : ∀ j, CoordRep K p.quiver.Vertex (D.dimension j))
    (ξ : ∀ i, AIdx (D.dimension (C.test i)) (D.dimension (C.test (C.next i))) → K)
    (scales : Fin D.count → Kˣ) (f : MvPolynomial (RepVar p.source) K) :
    MvPolynomial.rescale
      (fun i ↦ (scales (C.test i) : K) / scales (C.test (C.next i)))
        (MvPolynomial.aeval (edge_cycleSourcePolynomial C A ξ) f) =
      MvPolynomial.aeval (edge_cycleSourcePolynomial C A ξ)
        (polynomialGaugePullback p.source (D.summandGauge scales) f) := by
  have he : (MvPolynomial.rescale
      (fun i ↦ (scales (C.test i) : K) / scales (C.test (C.next i)))).comp
        (MvPolynomial.aeval (edge_cycleSourcePolynomial C A ξ)) =
      (MvPolynomial.aeval (edge_cycleSourcePolynomial C A ξ)).comp
        (polynomialGaugePullback p.source (D.summandGauge scales)) := by
    apply MvPolynomial.algHom_ext
    intro a
    rw [AlgHom.comp_apply, MvPolynomial.aeval_X, AlgHom.comp_apply,
      summandGauge, polynomialGaugePullback_coordinateDiagonalGauge, MvPolynomial.rescale_X,
      map_mul, MvPolynomial.aeval_C]
    simpa only [MvPolynomial.algebraMap_eq, MvPolynomial.aeval_X, summandRatio] using
      edge_rescale_cycleSourcePolynomial C A ξ scales a
  exact AlgHom.congr_fun he f

set_option backward.isDefEq.respectTransparency false in
/-- The joint pullback at the fixed geometric generic target is ordinary source substitution. -/
theorem edge_cyclePolynomialPullback_genericTarget (C : EdgeLabelledCycle labels t u)
    (A : ∀ j, CoordRep (TargetAlgebraicClosure p.target) p.quiver.Vertex (D.dimension j))
    (ξ : ∀ i, AIdx (D.dimension (C.test i)) (D.dimension (C.test (C.next i))) →
      TargetAlgebraicClosure p.target)
    (P : MvPolynomial (RepVar p.source ⊕ RepVar p.target) ℂ) :
    D.edge_cyclePolynomialPullback C A ξ (geometricGenericTarget (p := p)) P =
      MvPolynomial.aeval (edge_cycleSourcePolynomial C A ξ) (atGeometricGenericTarget P) := by
  rw [atGeometricGenericTarget_eq_eval₂]
  have he : (D.edge_cyclePolynomialPullback C A ξ (geometricGenericTarget (p := p))) =
      (MvPolynomial.aeval (edge_cycleSourcePolynomial C A ξ)).toRingHom.comp
        (MvPolynomial.eval₂Hom (algebraMap ℂ _)
          (Sum.elim MvPolynomial.X (fun a ↦ MvPolynomial.C
            (algebraMap (TargetFunctionField p.target) (TargetAlgebraicClosure p.target)
              (algebraMap (MvPolynomial (RepVar p.target) ℂ) _ (MvPolynomial.X a)))))) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [edge_cyclePolynomialPullback]
    · intro a
      cases a with
      | inl a => simp [edge_cyclePolynomialPullback]
      | inr a =>
        simp [edge_cyclePolynomialPullback, geometricGenericTarget,
          IsScalarTower.algebraMap_apply (MvPolynomial (RepVar p.target) ℂ)
            (TargetFunctionField p.target) (TargetAlgebraicClosure p.target)]
  exact RingHom.congr_fun he P

end StretchedLRFiniteness.Skeleton.TestDecomposition

namespace StretchedLRFiniteness.Skeleton

open Quiver Quiver.RepSpace

namespace TestDecomposition

variable {p : Pair} (D : TestDecomposition p) {labels : ∀ t, GeometricFactorLabels (D.test
  t).polynomial}
  {t u : Fin D.count}

open scoped Classical in
set_option backward.isDefEq.respectTransparency false in
/-- All group factors have a nonzero value at one fixed split-source point. -/
theorem edge_exists_split_group_anchor (C : EdgeLabelledCycle labels t u) :
    ∃ A : ∀ j, CoordRep (TargetAlgebraicClosure p.target) p.quiver.Vertex (D.dimension j),
      ∀ g, MvPolynomial.aeval (D.splitSourceEntry A)
        (atGeometricGenericTarget (D.groupPolynomial g)) ≠ 0 := by
  classical
  let K := TargetAlgebraicClosure p.target
  choose x hx using D.exists_nonsingular_residue_test
  let A (j : Fin D.count) : CoordRep K p.quiver.Vertex (D.dimension j) :=
    (arrowCoords (D.dimension j) (D.dimension j) K).symm (x j)
  let B := geometricGenericTarget (p := p)
  have hu : IsUnit (Matrix.blockDiagonal' (fun j ↦
      (diffMatrix (A j) B).submatrix id (D.test j).indexing)) := by
    apply (Pi.isUnit_iff.mpr (show ∀ j, IsUnit
      ((diffMatrix (A j) B).submatrix id (D.test j).indexing) from ?_)).map
        (Matrix.blockDiagonal'RingHom (fun j ↦ AIdx (D.dimension j) p.target) K)
    intro j
    rw [← D.specializedResidueMatrix_eq_diffMatrix j (x j)]
    exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (hx j))
  have hfull : (D.cycleSplitDifferential A B).det ≠ 0 := by
    apply ((Matrix.isUnit_iff_isUnit_det _).mp
      ((Matrix.isUnit_submatrix_equiv D.sourceArrowBlockIndex D.sourceColumnBlockIndex).mp
        (D.cycleSplitDifferential_block A B ▸ hu))).ne_zero
  let ξ : ∀ i, AIdx (D.dimension (C.test i)) (D.dimension (C.test (C.next i))) → K :=
    fun _ _ ↦ 0
  have hvar : edge_cycleDifferentialVariation C ξ = 0 := by
    apply Matrix.ext
    intro a c
    simp [edge_cycleDifferentialVariation, edge_cycleSourceVariation, edge_cycleExtensionEntry, ξ]
  have hpoly : D.edge_cyclePolynomialPullback C A ξ B (determinantPolynomial D.indexing) =
      MvPolynomial.C (D.cycleSplitDifferential A B).det := by
    rw [← D.edge_det_cycleDifferential C A ξ B, edge_cycleDifferential_eq, hvar, add_zero]
    simpa only [RingHom.mapMatrix_apply] using
      (MvPolynomial.C.map_det (D.cycleSplitDifferential A B)).symm
  have heval (P : MvPolynomial (RepVar p.source ⊕ RepVar p.target) ℂ) :
      MvPolynomial.eval (fun _ : Fin C.length ↦ 0)
          (D.edge_cyclePolynomialPullback C A ξ B P) =
        MvPolynomial.aeval (D.splitSourceEntry A) (atGeometricGenericTarget P) := by
    rw [edge_cyclePolynomialPullback_genericTarget]
    change MvPolynomial.aeval (fun _ : Fin C.length ↦ (0 : K))
      (MvPolynomial.aeval (edge_cycleSourcePolynomial C A ξ) _) = _
    rw [MvPolynomial.comp_aeval_apply]
    have hecoords : (fun i : RepVar p.source ↦
        MvPolynomial.aeval (R := K) (fun _ : Fin C.length ↦ (0 : K))
          (edge_cycleSourcePolynomial C A ξ i)) = D.splitSourceEntry A := by
      funext a
      simpa only [MvPolynomial.aeval_def, Algebra.algebraMap_self, MvPolynomial.eval,
        MvPolynomial.coe_eval₂Hom] using edge_eval_zero_cycleSourcePolynomial C A ξ a
    rw [hecoords]
  have hdet : MvPolynomial.aeval (D.splitSourceEntry A)
      (atGeometricGenericTarget (determinantPolynomial D.indexing)) ≠ 0 := by
    rw [← heval, hpoly, MvPolynomial.eval_C]
    exact hfull
  refine ⟨A, fun g hg ↦ hdet ?_⟩
  have hdiv : D.groupPolynomial g ∣ determinantPolynomial D.indexing :=
    (Finset.dvd_prod_of_mem _ (Finset.mem_univ g)).trans D.group_factorization.symm.dvd
  obtain ⟨q, hq⟩ := hdiv
  rw [hq]
  simp only [atGeometricGenericTarget, atGenericTarget, map_mul] at hg ⊢
  rw [hg, zero_mul]

open scoped Classical in
set_option backward.isDefEq.respectTransparency false in
/-- The actual group factors have zero cycle weight for every chosen source tuple
and every selected family of extension cochains. -/
theorem edge_hasCycleWeightZero_group (C : EdgeLabelledCycle labels t u)
    (A : ∀ j, CoordRep (TargetAlgebraicClosure p.target) p.quiver.Vertex (D.dimension j))
    (ξ : ∀ i, AIdx (D.dimension (C.test i)) (D.dimension (C.test (C.next i))) →
      TargetAlgebraicClosure p.target) (g : Fin D.groupCount) :
    MvPolynomial.HasCycleWeightZero C.next
      (D.edge_cyclePolynomialPullback C A ξ (geometricGenericTarget (p := p))
        (D.groupPolynomial g)) := by
  classical
  let K := TargetAlgebraicClosure p.target
  let f := atGeometricGenericTarget (D.groupPolynomial g)
  have hf : f ∈ semiInvariants K p.source (eulerWeightRight (D.groupTarget g)) :=
    Spanning.map_mem_semiInvariants (K := K) (D.group_source_character g)
  obtain ⟨A₀, hA₀⟩ := D.edge_exists_split_group_anchor C
  have hc (scales : Fin D.count → Kˣ) :
      (weightCharacter (eulerWeightRight (D.groupTarget g)) (D.summandGauge scales) : K) = 1 := by
    apply weightCharacter_eq_one_of_fixed_nonzero hf _ (D.splitSourceEntry A₀) _ (hA₀ g)
    funext a
    rw [summandGauge, inverseGaugeCoords_coordinateDiagonalGauge]
    exact D.summandRatio_mul_splitSourceEntry scales A₀ a
  rw [edge_cyclePolynomialPullback_genericTarget]
  apply MvPolynomial.hasCycleWeightZero_of_rescale_ratios C.next
  intro scales
  let allScales := Function.extend C.test scales (fun _ ↦ 1)
  have hall (i : Fin C.length) : allScales (C.test i) = scales i :=
    C.simple.extend_apply scales (fun _ ↦ 1) i
  have he := edge_rescale_cycle_aeval C A ξ allScales f
  rw [hf (D.summandGauge allScales), map_smul,
    hc allScales, one_smul] at he
  simpa only [hall] using he

end TestDecomposition

namespace EdgeCompletedResidueTuple

variable {p : Pair} {D : TestDecomposition p}
  {labels : ∀ t, GeometricFactorLabels (D.test t).polynomial}
  {t u : Fin D.count}
  {C : EdgeLabelledCycle labels t u}

/-- In particular, both assigned crossing factors satisfy the frozen model's weight condition. -/
theorem group_weight_zero (T : EdgeCompletedResidueTuple D labels C) (g : Fin D.groupCount) :
    MvPolynomial.HasCycleWeightZero C.next (T.sourcePullback (D.groupPolynomial g)) :=
  D.edge_hasCycleWeightZero_group C T.sourceRep T.extension g

end EdgeCompletedResidueTuple

end StretchedLRFiniteness.Skeleton

namespace StretchedLRFiniteness.Skeleton
open Quiver Quiver.RepSpace
namespace TestDecomposition
variable {p : Pair} {D : TestDecomposition p}
variable {labels : ∀ t, GeometricFactorLabels (D.test t).polynomial} {t u : Fin D.count}

set_option backward.isDefEq.respectTransparency false in
/-- The constant term of the actual cycle pullback is evaluation on the actual split source. -/
theorem edge_coeff_zero_cyclePolynomialPullback_genericTarget (C : EdgeLabelledCycle labels t u)
    (A : ∀ j, CoordRep (TargetAlgebraicClosure p.target) p.quiver.Vertex (D.dimension j))
    (ξ : ∀ i, AIdx (D.dimension (C.test i)) (D.dimension (C.test (C.next i))) →
      TargetAlgebraicClosure p.target)
    (P : MvPolynomial (RepVar p.source ⊕ RepVar p.target) ℂ) :
    (D.edge_cyclePolynomialPullback C A ξ (geometricGenericTarget (p := p)) P).coeff 0 =
      MvPolynomial.aeval (D.splitSourceEntry A) (atGeometricGenericTarget P) := by
  let K := TargetAlgebraicClosure p.target
  change MvPolynomial.constantCoeff _ = _
  rw [← MvPolynomial.eval_zero', edge_cyclePolynomialPullback_genericTarget]
  change MvPolynomial.aeval (R := K) (fun _ : Fin C.length ↦ (0 : K))
    (MvPolynomial.aeval (edge_cycleSourcePolynomial C A ξ) _) = _
  rw [MvPolynomial.comp_aeval_apply]
  have he : (fun i : RepVar p.source ↦
      MvPolynomial.aeval (R := K) (fun _ : Fin C.length ↦ (0 : K))
        (edge_cycleSourcePolynomial C A ξ i)) = D.splitSourceEntry A := by
    funext a
    simpa only [MvPolynomial.aeval_def, Algebra.algebraMap_self, MvPolynomial.eval,
      MvPolynomial.coe_eval₂Hom] using edge_eval_zero_cycleSourcePolynomial C A ξ a
  rw [he]

end TestDecomposition

namespace EdgeCompletedResidueTuple

variable {p : Pair} {D : TestDecomposition p}
  {labels : ∀ t, GeometricFactorLabels (D.test t).polynomial}
  {t u : Fin D.count}
  {C : EdgeLabelledCycle labels t u}

/-- Actual assigned-group vanishing follows by specializing a polynomial divisibility
identity. No source-only denominator is evaluated at the labelled tuple. -/
theorem group_zero_of_label_dvd (T : EdgeCompletedResidueTuple D labels C)
    (i : Fin C.length)
    (hdiv : MvPolynomial.rename (Sigma.mk (C.test i))
        ((labels (C.test i)).factor (C.label i)) ∣
      D.splitGroupPolynomial (D.group (C.test i))) :
    (T.sourcePullback (D.groupPolynomial (D.group (C.test i)))).coeff 0 = 0 := by
  rw [sourcePullback, TestDecomposition.edge_coeff_zero_cyclePolynomialPullback_genericTarget]
  rw [← D.aeval_splitSourceSubstitution T.sourceRep]
  change MvPolynomial.aeval _ (D.splitGroupPolynomial (D.group (C.test i))) = 0
  obtain ⟨q, hq⟩ := hdiv
  rw [hq, map_mul, MvPolynomial.aeval_rename]
  have hl := T.label_zero i
  simp only [sourceRep, Function.comp_def, LinearEquiv.apply_symm_apply, hl, zero_mul]

end EdgeCompletedResidueTuple

end StretchedLRFiniteness.Skeleton
