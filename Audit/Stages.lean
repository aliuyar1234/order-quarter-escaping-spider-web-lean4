module

public import Audit.Dynamics
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
From the one-step conclusions for the limiting function to an unbounded
component. In particular neither termination of the blocks nor the existence
of an unreachable excursion is a premise of `Stages.unbounded`.
-/

@[expose] public section

open Set Metric
open scoped unitInterval

namespace Baker

noncomputable def epsilon (d : ℕ) : ℝ := Real.exp (-((d : ℝ) ^ (0.95 : ℝ)))

noncomputable def disk (c : ℂ) (d : ℕ) := ball c (‖c‖ * epsilon d)

def target (d q : ℕ) (E : ℝ) := (d : ℝ) ^ q * E

/-- The path and the continuous choice of log displacement in Section 2. -/
def request (c : ℂ) (d q : ℕ) (E : ℝ) (H : Set ℂ) : Prop :=
  disk c d ⊆ H ∧ ∃ γ Z : I → ℂ, Continuous γ ∧ Continuous Z ∧ γ 0 = c ∧ Z 0 = 0 ∧
    range γ ⊆ H ∧ ‖γ 1‖ = ‖c‖ ^ target d q E ∧
    ∀ t, γ t = c * Complex.exp (Z t) ∧
      |(Z t).im| ≤ Real.exp (-((d : ℝ) ^ (0.80 : ℝ))) ∧
      (epsilon d / 2 ≤ ‖γ t / c - 1‖ → |(Z t).im| ≤ 20 * (Z t).re)

/-- Estimates to be supplied by the analytic construction. `pull` includes
all three rows: only in the terminal row does the implication in its last
premise have a false antecedent. The time `s i` is cumulative. -/
structure Stages (f : ℂ → ℂ) where
  c : ℕ → ℂ
  d : ℕ → ℕ
  q : ℕ → ℕ
  s : ℕ → ℕ
  E : ℕ → ℝ
  positive : ∀ i, 0 < d i
  large : ∀ i : ℕ, (i : ℝ) + 1 < ‖c i‖ / 2
  start : s 0 = 0
  times : StrictMono s
  enter : ∀ i, MapsTo (f^[s (i+1) - s i]) (disk (c i) (d i)) (disk (c (i+1)) (d (i+1)))
  far : ∀ i, ∀ k < s (i+1) - s i, ∀ z ∈ disk (c i) (d i), ‖c i‖ / 2 ≤ ‖f^[k] z‖
  shrink : ∀ i, 1.22 < E i → q (i+1) = q i ∧ E (i+1) = 0.88 * E i
  drop : ∀ i, E i ≤ 1.22 → 0 < q i → q (i+1) + 1 = q i ∧ E (i+1) = 0.001 * d (i+1)
  restart : ∀ i, E i ≤ 1.22 → q i = 0 →
    target (d (i+1)) (q (i+1)) (E (i+1)) = (((2 * d (i+1)) ^ (s (i+1) + 2) : ℕ) : ℝ)
  pull : ∀ i H, f ⁻¹' H ⊆ H → disk (c (i+1)) (d (i+1)) ⊆ H →
    ((1.22 < E i ∨ 0 < q i) → request (c (i+1)) (d (i+1)) (q (i+1)) (E (i+1)) H) →
    request (c i) (d i) (q i) (E i) H
  bound : ∀ i r, ‖c i‖ ≤ r → r ≤ ‖c i‖ ^ target (d i) (q i) (E i) →
    ∀ z : ℂ, ‖z‖ ≤ r → ‖f z‖ ≤ r ^ (2 * d i)

namespace Stages

variable {f : ℂ → ℂ} (A : Stages f)

private theorem center (i : ℕ) : A.c i ∈ disk (A.c i) (A.d i) := by
  have hp : 0 < ‖A.c i‖ := by linarith [A.large i, Nat.cast_nonneg (α := ℝ) i]
  exact mem_ball_self (mul_pos hp (Real.exp_pos _))

private theorem smaller {e : ℝ} (he : 1.22 < e) : ⌈10 * (0.88 * e)⌉₊ < ⌈10 * e⌉₊ := by
  have h : 0 ≤ 10 * (0.88 * e) := by linarith
  have h' : (⌈10 * (0.88 * e)⌉₊ : ℝ) < ⌈10 * e⌉₊ := by
    linarith [Nat.ceil_lt_add_one h, Nat.le_ceil (10 * e)]
  exact_mod_cast h'

/-- Well-founded descent even though a drop can increase `E` without bound.
The next restart is strictly later than the index supplied. -/
theorem paths {H : Set ℂ} (hH : f ⁻¹' H ⊆ H) (hD : ∀ j, disk (A.c j) (A.d j) ⊆ H)
    (i : ℕ) : request (A.c i) (A.d i) (A.q i) (A.E i) H ∧
      ∃ j > i, target (A.d j) (A.q j) (A.E j) = (((2 * A.d j) ^ (A.s j + 2) : ℕ) : ℝ) := by
  by_cases h : 1.22 < A.E i ∨ 0 < A.q i
  · obtain ⟨hr, j, hj, ht⟩ := paths hH hD (i + 1)
    exact ⟨A.pull i H hH (hD _) (fun _ => hr), j, by omega, ht⟩
  · push Not at h
    exact ⟨A.pull i H hH (hD _) (by simp [not_lt.mpr h.1, Nat.eq_zero_of_le_zero h.2]),
      i + 1, Nat.lt_succ_self i, A.restart i h.1 (Nat.eq_zero_of_le_zero h.2)⟩
termination_by (A.q i, ⌈10 * A.E i⌉₊)
decreasing_by
  rcases lt_or_ge 1.22 (A.E i) with hi | hi
  · obtain ⟨hq, he⟩ := A.shrink i hi
    rw [hq, he]
    exact Prod.Lex.right _ (smaller hi)
  · obtain ⟨hq, _⟩ := A.drop i hi (h.resolve_left (not_lt.mpr hi))
    exact Prod.Lex.left _ _ (show A.q (i + 1) < A.q i by omega)

private theorem unreachable (i : ℕ)
    (ht : target (A.d i) (A.q i) (A.E i) = (((2 * A.d i) ^ (A.s i + 2) : ℕ) : ℝ))
    (z : ℂ) (hz : ‖z‖ ≤ ‖A.c i‖) : ‖f^[A.s i] z‖ < ‖A.c i‖ ^ target (A.d i) (A.q i) (A.E i) := by
  have hc : 1 < ‖A.c i‖ := by linarith [A.large i, Nat.cast_nonneg (α := ℝ) i]
  have hd : 1 < 2 * A.d i := by have := A.positive i; omega
  have hs (k : ℕ) (hk : k ≤ A.s i) :
      ‖A.c i‖ ^ ((2 * A.d i) ^ k) < ‖A.c i‖ ^ target (A.d i) (A.q i) (A.E i) := by
    rw [ht, Real.rpow_natCast]
    exact pow_lt_pow_right₀ hc (pow_lt_pow_right₀ hd (by omega))
  have hind (k : ℕ) (hk : k ≤ A.s i) : ‖f^[k] z‖ ≤ ‖A.c i‖ ^ ((2 * A.d i) ^ k) := by
    induction k with
    | zero => simpa using hz
    | succ k ih =>
      have h := Nat.le_of_succ_le hk
      rw [Function.iterate_succ_apply', pow_succ (2 * A.d i), pow_mul]
      exact A.bound i _ (le_self_pow₀ hc.le (by positivity)) (hs k h).le _ (ih h)
  exact lt_of_le_of_lt (hind _ le_rfl) (hs _ le_rfl)

theorem unbounded (hf : AnalyticOnNhd ℂ f univ) (hnc : ¬ ∃ w, ∀ z, f z = w) :
    A.c 0 ∈ uniformEscape f ∧
    ¬ Bornology.IsBounded (connectedComponentIn (uniformEscape f) (A.c 0)) := by
  refine unbounded_escape_component (B := fun i => disk (A.c i) (A.d i)) hf hnc A.times A.start
    (fun _ => isOpen_ball) (fun _ => (convex_ball _ _).isPreconnected) A.enter ?_ ?_ (A.center 0)
  · intro i k hk z hz
    exact lt_of_lt_of_le (by linarith [A.large i]) (A.far i k hk z hz)
  · intro H hH hD R
    obtain ⟨i, hi⟩ := exists_nat_gt R
    obtain ⟨j, hj, ht⟩ := (A.paths hH hD i).2
    obtain ⟨_, γ, _, hγ, _, h0, _, hsub, h1, _⟩ := (A.paths hH hD j).1
    refine ⟨j, range γ, γ 1, isPreconnected_range hγ, hsub, ⟨_, ⟨0, h0⟩, A.center j⟩,
      mem_range_self _, ?_⟩
    intro z hz
    rw [h1]
    exact A.unreachable j ht z (by linarith [A.large j, (Nat.cast_lt (α := ℝ)).mpr hj])

end Stages
end Baker

#print axioms Baker.Stages.unbounded
