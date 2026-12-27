module

public import Audit.Transition

/-! The three choices of log R, including the implicit equation in case II.
`u i` denotes log Uᵢ and `base i` denotes dⁱ L. -/

@[expose] public noncomputable section

open Real Set

namespace Baker.Input

variable (x : Input)

def L := log ‖x.y‖
def n := x.k + x.q
def base (i : ℕ) := (x.d : ℝ)^i * x.L
def u (i : ℕ) := x.base i + ((x.d : ℝ)^i - 1) * (log ‖x.a‖ / (x.d - 1 : ℝ))
def ν : ℝ := if x.E ≤ 1.22 ∧ x.q = 0 then 0.96 else 0.94

theorem u_zero : x.u 0 = x.L := by simp [u, base]

theorem target_base : x.T * x.base x.k = x.E * x.base x.n := by
  unfold T target base n; rw [pow_add]; ring

structure Scale (r : ℝ) : Prop where
  first : 1.22 < x.E → x.T * x.base x.k = 0.90 * r
  middle : x.E ≤ 1.22 → 0 < x.q →
    0.75*r + log (10000 * x.d * r) = x.u x.n ∧ 0.75*r ≤ x.u x.n ∧ x.u x.n ≤ 0.751*r
  last : x.E ≤ 1.22 → x.q = 0 → x.base x.k = 0.78 * r

namespace Legal

variable {x : Input} {N : ℕ} (hx : x.Legal N) (hd : Large x.d)

include hx

theorem L_ge : (x.d : ℝ) ≤ x.L := hx.lower

theorem L_pos : 0 < x.L := by linarith [hx.L_ge, hx.degree]

theorem base_ge (i : ℕ) : x.L ≤ x.base i :=
  le_mul_of_one_le_left hx.L_pos.le (one_le_pow₀ (by linarith [hx.degree]))

theorem base_mono : Monotone x.base := fun _ _ h =>
  mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith [hx.degree]) h) hx.L_pos.le

theorem u_succ (i : ℕ) : x.u (i+1) = x.d * x.u i + log ‖x.a‖ := by
  have hne : (x.d : ℝ) - 1 ≠ 0 := by linarith [hx.degree]
  unfold u Input.base; rw [pow_succ]; field_simp; ring

theorem u_ge (i : ℕ) : x.L ≤ x.u i := by
  have ha : |log ‖x.a‖| ≤ x.L := hx.lead
  induction i with
  | zero => exact x.u_zero.ge
  | succ i ih =>
    rw [hx.u_succ]
    nlinarith [hx.degree, hx.L_pos, (abs_le.mp ha).1]

include hd

theorem u_bounds (i : ℕ) : 0.9999 * x.base i ≤ x.u i ∧ x.u i ≤ 1.0001 * x.base i := by
  have ha : |log ‖x.a‖| ≤ x.L := hx.lead
  have hp : 0 < (x.d : ℝ) - 1 := by linarith [hd.big]
  have he : |log ‖x.a‖ / (x.d - 1 : ℝ)| ≤ 0.0001 * x.L := by
    rw [abs_div, abs_of_pos hp, div_le_iff₀ hp]
    nlinarith [hd.big, hx.L_pos]
  have h₁ := sub_nonneg.mpr (one_le_pow₀ hd.one (n := i))
  have hm := mul_le_mul_of_nonneg_left he h₁
  rw [← abs_of_nonneg h₁, ← abs_mul] at hm
  rw [abs_of_nonneg h₁] at hm
  unfold u Input.base
  constructor <;> linarith [(abs_le.mp hm).1, (abs_le.mp hm).2, hx.L_pos]

theorem reserve_n : (x.d : ℝ)^x.n ≤ exp (2 * (x.d : ℝ) ^ (0.90 : ℝ)) := by
  have hp := zero_lt_one.trans_le hd.one
  rw [← log_le_iff_le_exp (by positivity), log_pow, n, Nat.cast_add]
  linarith [(k_range x hd).2, hx.q_range hd, hd.logLo,
    hd.logSpread (by norm_num : (1000:ℝ) ≤ 1000000) (by norm_num : (0.02:ℝ) ≤ 0.90),
    hd.spread (by norm_num : (100:ℝ) ≤ 1000000) (by norm_num : (1:ℝ)/4 + 0.01 ≤ 0.90)]

private theorem middle_root (hq : 0 < x.q) : ∃ r : ℝ,
    0.75*r + log (10000 * x.d * r) = x.u x.n ∧ 0.75*r ≤ x.u x.n ∧ x.u x.n ≤ 0.751*r := by
  let a := x.u x.n / 0.751
  let b := x.u x.n / 0.75
  let f := fun r : ℝ => 0.75*r + log (10000 * x.d * r)
  have hl : (x.d : ℝ)^2 ≤ a := by
    have hi : 1 ≤ x.n := by unfold n; omega
    have hb := hx.base_mono hi
    rw [Input.base, pow_one] at hb
    unfold a
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 0.751)]
    nlinarith [(hx.u_bounds hd x.n).1, hx.L_ge, hd.big]
  have hd' : (x.d : ℝ) ≤ a := (le_self_pow₀ hd.one (by norm_num : (2:ℕ) ≠ 0)).trans hl
  have hp : 0 < (x.d : ℝ) := by linarith [hd.one]
  have ha := hp.trans_le hd'
  have hab : a ≤ b := div_le_div_of_nonneg_left (hx.L_pos.le.trans (hx.u_ge x.n))
    (by norm_num) (by norm_num)
  have hc : ContinuousOn f (Icc a b) := by
    refine (continuous_const.mul continuous_id).continuousOn.add
      ((continuous_const.mul continuous_id).continuousOn.log ?_)
    intro t ht
    have := ha.trans_le ht.1
    exact (by positivity : (10000 : ℝ) * x.d * t ≠ 0)
  have hfa : f a ≤ x.u x.n := by
    have hs := Real.sq_sqrt ha.le
    have hh : (x.d : ℝ) ≤ Real.sqrt a := Real.le_sqrt_of_sq_le hl
    have hlog : log a ≤ 2 * Real.sqrt a := by
      have := log_le_sub_one_of_pos (Real.sqrt_pos_of_pos ha)
      rw [Real.log_sqrt ha.le] at this; linarith
    have he : x.u x.n = 0.751 * a := by unfold a; ring
    change 0.75*a + log (10000 * x.d * a) ≤ x.u x.n
    rw [log_mul (by positivity) ha.ne', log_mul (by norm_num) hp.ne']
    nlinarith [log_le_log hp hd', hd.big, log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10000)]
  have hfb : x.u x.n ≤ f b := by
    have hb : 1 ≤ 10000 * (x.d : ℝ) * b := one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) hd.one) (hd.one.trans (hd'.trans hab))
    have he : x.u x.n = 0.75 * b := by unfold b; ring
    change x.u x.n ≤ 0.75*b + log (10000 * x.d * b)
    linarith [log_nonneg hb]
  obtain ⟨r, ⟨hr, hR⟩, he⟩ := intermediate_value_Icc hab hc ⟨hfa, hfb⟩
  unfold a at hr; unfold b at hR
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 0.751)] at hr
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 0.75)] at hR
  exact ⟨r, he, by linarith, by linarith⟩

theorem choose_scale : ∃ r, x.Scale r := by
  rcases lt_or_ge 1.22 x.E with he | he
  · exact ⟨x.T * x.base x.k / 0.90, fun _ => by ring,
      fun h => (he.not_ge h).elim, fun h => (he.not_ge h).elim⟩
  rcases Nat.eq_zero_or_pos x.q with hq | hq
  · exact ⟨x.base x.k / 0.78, fun h => (h.not_ge he).elim,
      fun _ h => (h.ne' hq).elim, fun _ _ => by ring⟩
  obtain ⟨r, hr⟩ := hx.middle_root hd hq
  exact ⟨r, fun h => (h.not_ge he).elim, fun _ _ => hr, fun _ h => (hq.ne' h).elim⟩

end Legal

namespace Scale

variable {x : Input} {r : ℝ} {N : ℕ} (hs : x.Scale r) (hx : x.Legal N) (hd : Large x.d)

include hs hx hd

theorem base_bounds : x.base x.k ≤ r ∧ x.u x.n ≤ 0.8 * r ∧ x.T * x.base x.k ≤ (x.ν - 0.005)*r := by
  have hp := hx.L_pos.trans_le (hx.base_ge x.k)
  have hb := hx.base_mono (show x.k ≤ x.n by unfold n; omega)
  have hu := hx.u_bounds hd x.n
  have ht := x.target_base
  rcases lt_or_ge 1.22 x.E with he | he
  · have hf := hs.first he
    have hnu : x.ν = 0.94 := ite_eq_right (fun h => he.not_ge h.1)
    rw [hnu]
    have hl := mul_le_mul_of_nonneg_right he.le (hp.le.trans hb)
    constructor <;> [skip; constructor] <;> linarith [hu.2]
  have he' := mul_le_mul_of_nonneg_right he (hp.le.trans hb)
  rcases Nat.eq_zero_or_pos x.q with hq | hq
  · have hnu : x.ν = 0.96 := ite_eq_left ⟨he, hq⟩
    rw [hnu]
    have hn : x.n = x.k := by simp [n, hq]
    rw [hn] at he' ht hu ⊢
    constructor <;> [skip; constructor] <;> linarith [hs.last he hq, hu.2]
  · have hnu : x.ν = 0.94 := ite_eq_right (fun h => hq.ne' h.2)
    rw [hnu]
    obtain ⟨_, hl, hh⟩ := hs.middle he hq
    constructor <;> [skip; constructor] <;> linarith [hu.1]

theorem lower : exp (0.99 * (x.d : ℝ) ^ (0.90 : ℝ)) ≤ r := by
  have hp := zero_lt_one.trans_le hd.one
  apply le_trans _ (hs.base_bounds hx hd).1
  apply le_trans _ (le_mul_of_one_le_right (pow_nonneg hp.le x.k) (hd.one.trans hx.L_ge))
  rw [← le_log_iff_exp_le (by positivity), log_pow]
  linarith [(Legal.k_range x hd).1, hd.logSpread (by norm_num : (100:ℝ) ≤ 1000000)
    (by norm_num : (0.02:ℝ) ≤ 0.90)]

theorem before {i : ℕ} (hi : i < x.n) : x.u i ≤ 0.01 * r := by
  have hu := hx.u_bounds hd x.n
  have hm := hx.base_mono hi
  rw [base, pow_succ, mul_right_comm] at hm
  change x.base i * x.d ≤ x.base x.n at hm
  have hh := mul_le_mul_of_nonneg_right hd.big (hx.L_pos.le.trans (hx.base_ge i))
  linarith [hu.1, (hx.u_bounds hd i).2, (hs.base_bounds hx hd).2.1, hx.L_pos, hx.base_ge i]

end Scale
end Baker.Input

#print axioms Baker.Input.Legal.choose_scale
#print axioms Baker.Input.Scale.base_bounds
