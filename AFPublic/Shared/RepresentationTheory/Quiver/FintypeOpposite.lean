/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Combinatorics.Quiver.Basic
public import Mathlib.Data.Fintype.EquivFin

/-!
# Fintype instances for opposite quivers

We use one explicitly named instance for opposite vertices and one for opposite arrows.
These are the coordinate enumerations used by quiver duality in LR finiteness.
-/

public section

namespace Quiver

instance fintypeOpposite {X : Type*} [Fintype X] : Fintype Xᵒᵖ :=
  Fintype.ofEquiv X Opposite.equivToOpposite

instance fintypeOppositeHom {Q : Type*} [Quiver Q]
    [∀ i j : Q, Fintype (i ⟶ j)] (i j : Qᵒᵖ) : Fintype (i ⟶ j) := by
  change Fintype (j.unop ⟶ i.unop)ᵒᵖ
  infer_instance

end Quiver
