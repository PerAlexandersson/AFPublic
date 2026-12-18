/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.Algebra.Algebra.Basic

/-! # Specializing sections along a map to the residue field -/

public section

namespace Submodule

variable {B K E F : Type} [CommRing B] [Field K] [AddCommGroup E] [Module B E]
  [AddCommGroup F] [Module K F]

/-- The restriction of a map to a submodule realizes its reduction. We allow
the same ambient function on both chart modules and on their intersection. -/
structure Reduces (p : B →+* K) (f : E → F) (I : Submodule B E) (P : Submodule K F) : Prop where
  add : ∀ x ∈ I, ∀ y ∈ I, f (x + y) = f x + f y
  smul : ∀ b : B, ∀ x ∈ I, f (b • x) = p b • f x
  mem : ∀ x ∈ I, f x ∈ P
  onto : ∀ z ∈ P, ∃ x ∈ I, f x = z
  ker : ∀ x ∈ I, f x = 0 ↔ x ∈ RingHom.ker p • I

end Submodule
