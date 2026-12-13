/- Adapted for Lean 4.36 and the AFPublic module hierarchy. -/
module

public import RealRooted.MultivariateStability.Lorentzian
public import AFPublic.Shared.Polynomials.FactorialNormalization

/-! # Lorentzian factorial normalization

We use the homogeneous Lorentzian predicate from the pinned RealRooted library.
-/

@[expose] public section

namespace MvPolynomial

/-- The factorial normalization of a real polynomial is Lorentzian of degree `d`. -/
def HasLorentzianNormalization {n : ℕ} (d : ℕ) (p : MvPolynomial (Fin n) ℝ) : Prop :=
  RealRooted.Lorentzian.IsLorentzian d (factorialNormalize p)

end MvPolynomial
