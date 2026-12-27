module

public import Audit.Chord

/-! Both circles used to trap the ramified component are dominated by
the p factors at h. On the inner circle an individual old-root ratio
can be large, so its square, summed over the old roots, must be checked. -/

@[expose] public noncomputable section

open Real Set

namespace Baker

def Rates (u : ℂ) (l m : ℝ) := l ≤ 1 - ‖1-u‖ ∧ ‖u‖ ≤ m

theorem rates_abs {u : ℂ} {m : ℝ} (h : ‖u‖ ≤ m) : Rates u (-m) m := by
  exact ⟨by linarith [norm_sub_le (1:ℂ) u, norm_one (α := ℂ)], h⟩

namespace Trial

variable {C : Trial} {x : Input} {a z : ℂ} {N : ℕ}

theorem good_groups {l m l₁ m₁ l₂ m₂ M : ℝ} (hp : 0 < M)
    (h : ∀ i, Rates ((z-a)/(z-x.roots i)) l m)
    (h₁ : Rates ((z-a)/(z-C.h)) l₁ m₁) (h₂ : Rates ((z-a)/(z-C.X)) l₂ m₂)
    (hl : M ≤ (↑(x.d-1:ℕ):ℝ)*l + C.p*l₁ + C.m*l₂)
    (hu : (↑(x.d-1:ℕ):ℝ)*m + C.p*m₁ + C.m*m₂ ≤ 10*M)
    (hs : (↑(x.d-1:ℕ):ℝ)*m^2 + C.p*m₁^2 + C.m*m₂^2 ≤ 100*M) :
    Pencil.Good (C.pencil x a z) M := by
  let f := fun b : ℂ => (z-a)/(z-b)
  refine ⟨hp, hl.trans ?_, (norm_sum_le _ _).trans (le_trans ?_ hu), le_trans ?_ hs⟩
  · change _ ≤ ∑ i, (1-‖1-f (C.roots x i)‖)
    rw [C.sum_roots x (fun b => 1-‖1-f b‖), nsmul_eq_mul, nsmul_eq_mul]
    refine add_le_add (add_le_add ?_ (mul_le_mul_of_nonneg_left h₁.1 (by positivity)))
      (mul_le_mul_of_nonneg_left h₂.1 (by positivity))
    simpa using Finset.card_nsmul_le_sum Finset.univ (fun i => 1-‖1-f (x.roots i)‖) l
      (fun i _ => (h i).1)
  · change ∑ i, ‖f (C.roots x i)‖ ≤ _
    rw [C.sum_roots x (fun b => ‖f b‖), nsmul_eq_mul, nsmul_eq_mul]
    refine add_le_add (add_le_add ?_ (mul_le_mul_of_nonneg_left h₁.2 (by positivity)))
      (mul_le_mul_of_nonneg_left h₂.2 (by positivity))
    simpa using Finset.sum_le_card_nsmul Finset.univ (fun i => ‖f (x.roots i)‖) m (fun i _ => (h i).2)
  · change ∑ i, ‖f (C.roots x i)‖^2 ≤ _
    rw [C.sum_roots x (fun b => ‖f b‖^2), nsmul_eq_mul, nsmul_eq_mul]
    refine add_le_add (add_le_add ?_ (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) h₁.2 _) (by positivity)))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h₂.2 _) (by positivity))
    simpa using Finset.sum_le_card_nsmul Finset.univ (fun i => ‖f (x.roots i)‖^2) (m^2)
      (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (h i).2 _)

def reach (C : Trial) := exp (0.94*log C.R)
def gap (C : Trial) := exp (-0.06*log C.R)

variable (h : C.Placed x) (hd : Large x.d) (hx : x.Legal N)

include h hd

omit hd in
theorem Placed.reach_eq : C.reach = C.R * C.gap := by
  unfold reach gap
  conv_rhs => lhs; rw [← exp_log (zero_lt_one.trans h.one)]
  rw [← exp_add]; congr 1; ring

theorem Placed.gap_small : C.gap ≤ 1/100 := by
  rw [gap, neg_mul]; exact small_exp (by linarith [h.r_large hd])

theorem Placed.gap_room : (x.d:ℝ)*(10/C.gap)^2 ≤ C.p/100 := by
  have hp : 0 < (C.p:ℝ) := by linarith [h.p_big hd]
  have hn := zero_lt_one.trans_le hd.one
  rw [gap, ← log_le_log_iff (by positivity) (by positivity), log_mul hn.ne' (by positivity),
    log_pow, log_div (by norm_num) (exp_pos _).ne', log_exp, log_div hp.ne' (by norm_num)]
  push_cast
  linarith [h.r_d hd, h.r_large hd, (h.log_p hd).1, log_le_sub_one_of_pos hn,
    log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10), log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 100)]

include hx

theorem Placed.stride (hz : C.reach ≤ ‖z‖) (i : Fin (x.d-1)) :
    C.reach/2 ≤ ‖z-x.roots i‖ ∧ 1 ≤ ‖z-x.roots i‖ := by
  have hl : 2*exp (log ‖x.y‖ / 10) ≤ C.reach :=
    exp_margin (by norm_num) (by linarith [hx.upper, h.r_big hd, h.r_large hd])
  have hs : 1 ≤ exp (log ‖x.y‖ / 10) := one_le_exp_iff.mpr (by linarith [hx.lower, hd.one])
  constructor <;> linarith [hx.old i, norm_sub_norm_le z (x.roots i)]

theorem Placed.circle_good (hz : C.reach ≤ ‖z‖) (hz' : ‖z‖ ≤ 4*C.R)
    (ha : ‖a‖ ≤ C.R) (hh : ‖1-(z-a)/(z-C.h)‖ ≤ 1/3) :
    Pencil.Good (C.pencil x a z) (C.p/2) := by
  have hr := zero_lt_one.trans h.one
  have hg : 0 < C.gap := exp_pos _
  have hu : ‖z-a‖ ≤ 5*C.R := by linarith [norm_sub_le z a]
  have h1 (i) : ‖(z-a)/(z-x.roots i)‖ ≤ 10/C.gap := by
    have hi := h.stride hd hx hz i
    rw [norm_div, div_le_div_iff₀ (by linarith [hi.2]) hg]
    have ht := hi.1
    rw [h.reach_eq] at ht
    linarith [mul_le_mul_of_nonneg_right hu hg.le]
  have h2 : ‖(z-a)/(z-C.X)‖ ≤ 1 := by
    have hf : 10*C.R ≤ ‖C.X‖ := by nlinarith [h.far hd, h.one]
    have hh' := norm_sub_norm_le C.X z
    rw [norm_sub_rev] at hh'
    rw [norm_div, div_le_one (by linarith)]
    linarith
  have h3 : Rates ((z-a)/(z-C.h)) (2/3) 2 := by
    have hh' := norm_sub_norm_le ((z-a)/(z-C.h)) 1
    rw [norm_one, norm_sub_rev] at hh'
    exact ⟨by linarith, by linarith⟩
  have h4 : 1 ≤ 10/C.gap := (le_div_iff₀ hg).mpr (by linarith [h.gap_small hd])
  have h5 := Nat.cast_le (α := ℝ) |>.mpr (Nat.sub_le x.d 1)
  have h6 := (mul_le_mul_of_nonneg_right h5 (sq_nonneg (10/C.gap))).trans (h.gap_room hd)
  have h7 := mul_le_mul_of_nonneg_left (le_self_pow₀ h4 (by norm_num : (2:ℕ) ≠ 0))
    (Nat.cast_nonneg (α := ℝ) (x.d-1))
  apply good_groups (by linarith [h.p_big hd]) (fun i => rates_abs (h1 i)) h3 (rates_abs h2)
    <;> linarith [C.m_bounds.2, h.p_big hd]

end Trial
end Baker
