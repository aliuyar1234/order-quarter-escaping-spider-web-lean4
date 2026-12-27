module

public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.EReal.Basic

/-- Review target. This file imports no part of the construction. A single
unbounded connected open set of local uniform escape suffices. -/
@[expose] public def StandardWitness : Prop :=
  ∃ (f : Complex → Complex) (maximum : Real → Real) (domain : Set Complex),
    Differentiable Complex f ∧
    (¬ ∃ p : Polynomial Complex, ∀ x : Complex, f x = Polynomial.eval x p) ∧
    (∀ r : Real, r > 0 → IsGreatest
      (Set.image (fun z : Complex => ‖f z‖) {z : Complex | ‖z‖ = r}) (maximum r)) ∧
    (∀ r : Real, r ≥ 3 → maximum r > 1) ∧
    Filter.limsup (fun r : Real =>
      (↑(Real.log (Real.log (maximum r)) / Real.log r) : EReal)) Filter.atTop = ↑((1 : Real) / 4) ∧
    IsOpen domain ∧ IsConnected domain ∧
    (∀ r : Real, ∃ z : Complex, z ∈ domain ∧ ‖z‖ > r) ∧
    ∀ x : Complex, x ∈ domain → ∃ radius : Real, radius > 0 ∧
      ∀ bound : Real, ∃ threshold : Nat, ∀ n : Nat, n ≥ threshold →
        ∀ z : Complex, ‖z - x‖ < radius → ‖Nat.iterate f n z‖ > bound
