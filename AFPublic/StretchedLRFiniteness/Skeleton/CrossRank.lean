/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.GenericCross
public import AFPublic.StretchedLRFiniteness.Skeleton.InteriorLoss
import AFPublic.StretchedLRFiniteness.Skeleton.GenericMarkedRank
import AFPublic.StretchedLRFiniteness.Skeleton.HomRankTransfer
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.GraphDifference

/-! # The common rank of every pair of distinct solutions -/

public section

namespace StretchedLRFiniteness.Skeleton

open MvPolynomial AlgebraicGeometry Quiver.RepSpace

variable {Q : FiniteAcyclicQuiver} {a b c s t : Q.Vertex → ℕ}
variable {N : Type} [Field N]

private theorem marked_kernel_rank (τ : AIdx (a + b) (b + c) ≃ VIdx (a + b) (b + c))
    (hf : Irreducible (determinantPolynomial τ)) (hb : b ≠ 0)
    (hcl : @closure _ (affineZariskiTopology ℂ _)
      (rankLocus (k := ℂ) (a + b) (b + c) b) =
        {x | eval x (determinantPolynomial τ) = 0})
    [Algebra ℂ N] (x : RepVar (a + b) ⊕ RepVar (b + c) → N)
    (hx : ∀ g, aeval x g = 0 ↔ determinantPolynomial τ ∣ g)
    (v : VIdx (a + b) (b + c) → N) (hv : v ≠ 0)
    (hk : (evalMatrix (homDifferentialPoly (a + b) (b + c) N) x).mulVec v = 0)
    (i : Q.Vertex) : (Matrix.of fun r s ↦ v ⟨i, r, s⟩).rank = b i := by
  obtain ⟨K, _, _, y, w, hy, hw, hl, hr⟩ := exists_generic_marked_rank hb hf hcl
  exact (transfer_hom_rank τ hf hx hy hv hw hk hl i).trans (hr i)

local notation "L" => SolutionField s t
local notation "F" => AmbientField s t

/-- In `ordered-proposition-1`, the dimension vector of the image of the
graph difference is the image dimension of the interior rank locus. -/
theorem graph_difference_rank [Algebra F N] [FiniteDimensional F N] [IsGalois F N]
    (hp : Pair.IsReduced ⟨Q, s, t⟩) (hr : InteriorRank ⟨Q, s, t⟩ a b c)
    (x y : L →ₐ[F] N) (hne : y ≠ x) (i : Q.Vertex) :
    ((chartPtEquiv (y ∘ solutionPoint s t)).C i -
      (chartPtEquiv (x ∘ solutionPoint s t)).C i).rank = b i := by
  have hs : s = a + b := hr.source
  have ht : t = b + c := hr.target
  subst s t
  obtain ⟨τ, hf, hcl⟩ := hr.locus
  let _ : Algebra ℂ N :=
    (x.toRingHom.comp ((algebraMap (MvPolynomial (ChartVar (a + b) (b + c)) ℂ) _).comp C)).toAlgebra
  obtain ⟨he, hn⟩ := embedding_graphs x y hne
  let u := x ∘ solutionPoint (a + b) (b + c)
  let v := y ∘ solutionPoint (a + b) (b + c)
  obtain ⟨hd, hk⟩ := graph_difference_kernel u v he hn
  let z := Sum.elim (fun i ↦ u (.inr (.inl i))) (fun i ↦ v (.inr (.inr (.inl i))))
  have hz (g) : aeval z g = 0 ↔ determinantPolynomial τ ∣ g := generic_cross hp τ hf x y hne g
  exact marked_kernel_rank τ hf hr.image_ne hcl z hz _ hd hk i

end StretchedLRFiniteness.Skeleton
