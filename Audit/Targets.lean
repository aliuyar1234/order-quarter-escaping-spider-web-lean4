module

public import Audit.Step
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
Uniform bounds for the finite step. The same degree threshold works at
every restart. The target decomposition uses a strict lower bound on E,
including when 100T is an exact power of the new degree.
-/

@[expose] public section

open Real Filter

namespace Baker

noncomputable def Input.k (x : Input) := ⌊(x.d : ℝ) ^ (0.90 : ℝ) / log x.d⌋₊

noncomputable def Input.time (x : Input) := x.s + (x.k + x.q + 2)

/-- A convenient, non-optimal uniform threshold for absorbing powers. -/
structure Large (d : ℝ) : Prop where
  one : 1 ≤ d
  logLo : 1 ≤ log d
  logHi : log d ≤ d ^ (0.01 : ℝ)
  gap : 1000000 ≤ d ^ (0.01 : ℝ)

namespace Large

theorem eventually : ∀ᶠ d : ℕ in atTop, Large d := by
  apply tendsto_natCast_atTop_atTop.eventually
  filter_upwards [eventually_ge_atTop (1 : ℝ), tendsto_log_atTop.eventually_ge_atTop 1,
    (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 0.01)).bound one_pos,
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.01)).eventually_ge_atTop 1000000]
    with d hd hl hh hg
  refine ⟨hd, hl, ?_, hg⟩
  simpa only [Real.norm_eq_abs, abs_of_nonneg (log_nonneg hd), one_mul,
    abs_of_nonneg (by positivity : 0 ≤ d ^ (0.01 : ℝ))] using hh

variable {d : ℝ} (h : Large d)

include h

theorem spread {C a b : ℝ} (hc : C ≤ 1000000) (hab : a + 0.01 ≤ b) : C * d ^ a ≤ d ^ b := by
  calc
    _ ≤ d ^ (0.01 : ℝ) * d ^ a := mul_le_mul_of_nonneg_right (hc.trans h.gap)
      (rpow_nonneg (zero_le_one.trans h.one) _)
    _ ≤ _ := by
      rw [← rpow_add (zero_lt_one.trans_le h.one)]
      exact rpow_le_rpow_of_exponent_le h.one (by linarith)

theorem big : 1000000 ≤ d := h.gap.trans (rpow_le_self_of_one_le h.one (by norm_num))

theorem logSpread {C a : ℝ} (hc : C ≤ 1000000) (ha : 0.02 ≤ a) : C * log d ≤ d ^ a := by
  exact (mul_le_mul hc h.logHi (log_nonneg h.one) (by norm_num)).trans
    (h.spread le_rfl (by linarith))

theorem restart {s : ℕ} (hs : (s : ℝ) ≤ d ^ (0.1 : ℝ)) :
    (2 * d) ^ (s + 2) ≤ exp (d ^ (1/4 : ℝ)) := by
  have hd := zero_lt_one.trans_le h.one
  rw [← log_le_iff_le_exp (by positivity), log_pow, log_mul (by norm_num) hd.ne']
  push_cast
  have hi : 1000000 ≤ d ^ (0.1 : ℝ) := h.gap.trans
    (rpow_le_rpow_of_exponent_le h.one (by norm_num))
  calc
    _ ≤ (2 * d ^ (0.1 : ℝ)) * (2 * d ^ (0.01 : ℝ)) := by
      gcongr
      · exact add_nonneg (log_nonneg one_le_two) (log_nonneg h.one)
      · linarith
      · linarith [h.logHi, h.gap, log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
    _ = 4 * d ^ ((0.1:ℝ) + 0.01) := by rw [rpow_add hd]; ring
    _ ≤ _ := h.spread (by norm_num) (by norm_num)

end Large

theorem split_target {d T : ℝ} (hd : 1 < d) (ht : 1 < T) :
    ∃ (q : ℕ) (E : ℝ), 1/100 < E ∧ E ≤ d/100 ∧ d ^ q * E = T := by
  have hp : 0 < d := by linarith
  have hp' : 1 < 100 * T := by linarith
  obtain ⟨q, hlo, hhi⟩ : ∃ q : ℕ, d ^ q < 100 * T ∧ 100 * T ≤ d ^ q * d := by
    obtain ⟨n, hn, hnext⟩ := exists_nat_pow_near hp'.le hd
    rcases hn.eq_or_lt with he | hl
    · cases n with
      | zero => simp only [pow_zero] at he; exact (hp'.ne he).elim
      | succ n =>
        rw [← he, pow_succ]
        exact ⟨n, lt_mul_of_one_lt_right (by positivity) hd, le_rfl⟩
    · rw [pow_succ] at hnext
      exact ⟨n, hl, hnext.le⟩
  have hq : 0 < d ^ q := by positivity
  refine ⟨q, T / d ^ q, (lt_div_iff₀ hq).mpr ?_, (div_le_iff₀ hq).mpr ?_,
    mul_div_cancel₀ _ hq.ne'⟩ <;> linarith

namespace Input.Legal

variable {x : Input} {N : ℕ} (hx : x.Legal N)

include hx

theorem weaken {M : ℕ} (h : M ≤ N) : x.Legal M := {hx with threshold := h.trans hx.threshold}

omit hx in
theorem k_range (x : Input) (hd : Large x.d) :
    (x.d : ℝ) ^ (0.90 : ℝ) - log x.d ≤ (x.k : ℝ) * log x.d ∧
    (x.k : ℝ) * log x.d ≤ (x.d : ℝ) ^ (0.90 : ℝ) := by
  have hl : 0 < log x.d := by linarith [hd.logLo]
  have hu := Nat.lt_floor_add_one ((x.d : ℝ) ^ (0.90 : ℝ) / log x.d)
  rw [div_lt_iff₀ hl] at hu
  exact ⟨by unfold k; linarith, (le_div_iff₀ hl).mp (Nat.floor_le (by positivity))⟩

theorem q_range (hd : Large x.d) :
    (x.q : ℝ) * log x.d ≤ (x.d : ℝ) ^ (1/4 : ℝ) + 100 := by
  have hd' : 0 < (x.d : ℝ) := by linarith [hd.one]
  have he : 0 < x.E := by linarith [hx.mantissa.1]
  have hb := (log_le_iff_le_exp (one_pos.trans hx.target_lo)).mpr hx.target_hi
  rw [T, target, log_mul (by positivity) he.ne', log_pow] at hb
  have he' := log_le_log (by norm_num : (0:ℝ) < 1/100) hx.mantissa.1.le
  rw [one_div, log_inv] at he'
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 100)]

theorem time_bound (hd : Large x.d) : (x.time : ℝ) ≤ (x.d : ℝ) ^ 2 := by
  have hs := hx.time.trans (rpow_le_self_of_one_le hd.one (by norm_num))
  have hk := (le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) x.k) hd.logLo).trans
    ((k_range x hd).2.trans (rpow_le_self_of_one_le hd.one (by norm_num)))
  have hq := (le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) x.q) hd.logLo).trans
    (hx.q_range hd)
  unfold Input.time
  push_cast
  nlinarith [rpow_le_self_of_one_le hd.one (by norm_num : (1:ℝ)/4 ≤ 1), hd.big]

end Input.Legal

structure Label (x : Input) (D q : ℕ) (E : ℝ) : Prop where
  mantissa : 1/100 < E ∧ E ≤ D/100
  lo : 1 < target D q E
  hi : target D q E ≤ exp ((D : ℝ) ^ (1/4 : ℝ))
  shrink : 1.22 < x.E → q = x.q ∧ E = 0.88 * x.E
  drop : x.E ≤ 1.22 → 0 < x.q → q + 1 = x.q ∧ E = 0.001 * D
  restart : x.E ≤ 1.22 → x.q = 0 → target D q E = (((2 * D) ^ (x.time + 2) : ℕ) : ℝ)

theorem next_label {x : Input} {N D : ℕ} (hx : x.Legal N) (hD : Large D) (h : x.d ≤ D)
    (hs : (x.time : ℝ) ≤ (D : ℝ) ^ (0.1 : ℝ)) : ∃ q E, Label x D q E := by
  have hbig := hD.big
  have hd : 1 < (D : ℝ) := by linarith
  have hmax {q : ℕ} {E : ℝ} (hq : q ≤ x.time) (he : E ≤ (D : ℝ) / 100) :
      target D q E ≤ exp ((D : ℝ) ^ (1/4 : ℝ)) := by
    apply le_trans _ (hD.restart hs)
    calc
      _ ≤ (D : ℝ)^q * D := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (D : ℝ)^(q+1) := (pow_succ _ _).symm
      _ ≤ (D : ℝ)^(x.time + 2) := pow_le_pow_right₀ hd.le (by omega)
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (by linarith) _
  have hq : x.q ≤ x.time := by unfold Input.time; omega
  rcases lt_or_ge 1.22 x.E with he | he
  · have hlo : 1 < 0.88 * x.E := by linarith
    have hhi : 0.88 * x.E ≤ D / (100:ℝ) := by
      linarith [hx.mantissa.2, Nat.cast_le (α := ℝ) |>.mpr h]
    refine ⟨x.q, 0.88 * x.E, ⟨by linarith, hhi⟩, ?_, hmax hq hhi, fun _ => ⟨rfl, rfl⟩,
      fun h => (he.not_ge h).elim, fun h => (he.not_ge h).elim⟩
    exact hlo.trans_le (le_mul_of_one_le_left (by linarith) (one_le_pow₀ hd.le))
  rcases Nat.eq_zero_or_pos x.q with hz | hz
  · let T := (((2 * D) ^ (x.time + 2) : ℕ) : ℝ)
    have ht : 1 < T := by
      unfold T; push_cast
      exact one_lt_pow₀ (by linarith) (by omega)
    obtain ⟨q, E, lo, hi, eq⟩ := split_target hd ht
    change target D q E = T at eq
    refine ⟨q, E, ⟨lo, hi⟩, ht.trans_eq eq.symm, ?_, fun h => (h.not_ge he).elim,
      fun _ h => (h.ne' hz).elim, fun _ _ => eq⟩
    rw [eq]; unfold T; push_cast; exact hD.restart hs
  · have hlo : 1 < 0.001 * (D:ℝ) := by linarith
    have hhi : 0.001 * (D:ℝ) ≤ D / (100:ℝ) := by linarith
    refine ⟨x.q - 1, 0.001 * D, ⟨by linarith, hhi⟩, ?_, hmax (by omega) hhi,
      fun h => (h.not_ge he).elim, fun _ _ => ⟨by omega, rfl⟩, fun _ h => (hz.ne' h).elim⟩
    exact hlo.trans_le (le_mul_of_one_le_left (by linarith) (one_le_pow₀ hd.le))

end Baker

#print axioms Baker.next_label
