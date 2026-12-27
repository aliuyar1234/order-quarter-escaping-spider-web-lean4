module

public import Audit.Reduction

/-! A common endpoint estimate for straight segments. If αᵢ is the
ratio (z-a)/(z-bᵢ), then the normalized derivative at a+t(z-a) is the
product of 1+(t-1)αᵢ. Individual factors may increase away from the
endpoint, but a positive sum of the decay rates suffices. -/

@[expose] public noncomputable section

open Real Set

namespace Baker.Pencil

variable {n : ℕ} (α : Fin n → ℂ)

def decay := ∑ i, (1 - ‖1-α i‖)
def tilt := ∑ i, α i
def spread := ∑ i, ‖α i‖^2
def value (t : ℝ) := ∏ i, (1 + ↑(t-1)*α i)

theorem spread_nn : 0 ≤ spread α := Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem tilt_re : decay α ≤ (tilt α).re := by
  rw [tilt, Complex.re_sum]
  exact Finset.sum_le_sum fun i _ => by
    have h := Complex.re_le_norm (1-α i)
    rwa [Complex.sub_re, Complex.one_re, sub_le_comm] at h

variable {α} {M t : ℝ} (hm : M ≤ decay α) (ht : t ∈ Icc (0:ℝ) 1)

include hm ht

theorem value_le : ‖value α t‖ ≤ exp (M*(t-1)) := by
  have ht1 := sub_nonpos.mpr ht.2
  refine le_trans ?_ (exp_le_exp.mpr (mul_le_mul_of_nonpos_right hm ht1))
  rw [value, norm_prod, decay, Finset.sum_mul, exp_sum]
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
  rw [show 1+↑(t-1)*α i = (t:ℂ) + ↑(1-t)*(1-α i) by push_cast; ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul, Complex.norm_real, Complex.norm_real, norm_of_nonneg ht.1,
    norm_of_nonneg (sub_nonneg.mpr ht.2)]
  linarith [add_one_le_exp ((1-‖1-α i‖)*(t-1))]

theorem exp_le : ‖Complex.exp (↑(t-1)*tilt α)‖ ≤ exp (M*(t-1)) := by
  rw [Complex.norm_exp, Complex.re_ofReal_mul, exp_le_exp, mul_comm]
  exact mul_le_mul_of_nonpos_right (hm.trans (tilt_re α)) (sub_nonpos.mpr ht.2)

theorem value_error : ‖value α t - Complex.exp (↑(t-1)*tilt α)‖ ≤
    8 * ((t-1)^2 * spread α) * exp (M*(t-1)) := by
  let f := fun i => (↑(t-1):ℂ)*α i
  let s := (t-1)^2 * spread α
  have hs : ∑ i, ‖f i‖^2 = s := by
    simp only [f, s, spread, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      mul_pow, sq_abs, Finset.mul_sum]
  have hp := exp_pos (M*(t-1))
  rcases le_or_gt s (1/4) with h | h
  · have h1 (i) : ‖f i‖ ≤ 1/2 := by
      have hi : ‖f i‖^2 ≤ ∑ j, ‖f j‖^2 :=
        Finset.single_le_sum (fun j _ => sq_nonneg ‖f j‖) (Finset.mem_univ i)
      nlinarith
    let e := ∑ i, (Complex.log (1 + f i) - f i)
    have he : ‖e‖ ≤ s := by
      exact (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun i _ => log_quadratic (h1 i))).trans_eq hs)
    have hn (i) : 1 + f i ≠ 0 := by
      intro heq
      have hh := h1 i
      rw [eq_neg_of_add_eq_zero_right heq, norm_neg, norm_one] at hh; linarith
    have hv : value α t = Complex.exp e * Complex.exp (↑(t-1)*tilt α) := by
      have hsum : ↑(t-1)*tilt α = ∑ i, f i := by rw [tilt, Finset.mul_sum]
      unfold e
      rw [← Complex.exp_add, hsum, Finset.sum_sub_distrib, sub_add_cancel, Complex.exp_sum]
      exact Finset.prod_congr rfl fun i _ => (Complex.exp_log (hn i)).symm
    rw [hv, ← sub_one_mul, norm_mul]
    apply mul_le_mul _ (exp_le hm ht) (norm_nonneg _) (by have := spread_nn α; positivity)
    have hh := Complex.norm_exp_sub_one_le (he.trans (by linarith))
    change _ ≤ 8*s
    linarith [norm_nonneg e]
  apply (norm_sub_le _ _).trans
  have h1 := mul_le_mul_of_nonneg_right h.le hp.le
  change _ ≤ 8*s*_
  linarith [value_le hm ht, exp_le hm ht]

omit hm ht in
private theorem quadratic {M t : ℝ} (hp : 0 < M) (ht : t ≤ 1) :
    (t-1)^2 * exp (M*(t-1)) ≤ 16/M^2 * exp (M/2*(t-1)) := by
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  have hi := pow_le_pow_left₀ (by positivity : 0 ≤ M/4*(1-t))
    (show M/4*(1-t) ≤ exp (M/4*(1-t)) by linarith [add_one_le_exp (M/4*(1-t))]) 2
  have hh := mul_le_mul_of_nonneg_right hi (exp_pos (M*(t-1))).le
  rw [← exp_natCast_mul, ← exp_add, show (↑(2:ℕ):ℝ) * (M/4*(1-t)) + M*(t-1) = M/2*(t-1) by
    push_cast; ring] at hh
  linarith

theorem perturbed {δ : ℝ} {e : ℂ} (hp : 0 < M) (he : ‖e‖ ≤ δ) :
    ‖value α t * (1+e) - Complex.exp (↑(t-1)*tilt α)‖ ≤
      (δ + 128 * spread α / M^2) * exp (M/2*(t-1)) := by
  rw [show value α t * (1+e) - Complex.exp (↑(t-1)*tilt α) =
      e * value α t + (value α t - Complex.exp (↑(t-1)*tilt α)) by ring, add_mul δ]
  refine (norm_add_le _ _).trans (add_le_add ?_ ((value_error hm ht).trans ?_))
  · rw [norm_mul]
    exact mul_le_mul he ((value_le hm ht).trans (exp_le_exp.mpr (by nlinarith [ht.2])))
      (norm_nonneg _) ((norm_nonneg _).trans he)
  have hh := mul_le_mul_of_nonneg_left (quadratic hp ht.2) (spread_nn α)
  rw [div_mul_eq_mul_div, ← mul_div_assoc, le_div_iff₀ (by positivity)] at hh
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith

end Baker.Pencil
