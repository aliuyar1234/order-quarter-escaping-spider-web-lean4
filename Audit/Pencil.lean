module

public import Audit.Decay

/-! The logarithmic derivative of a normalized primitive is close to the
sum of the ratios. Comparing two normalized primitives directly gives
the much higher precision needed for the alignment argument. -/

@[expose] public section

open Real Set

namespace Baker.Pencil

structure Good {n : ℕ} (α : Fin n → ℂ) (M : ℝ) : Prop where
  pos : 0 < M
  low : M ≤ decay α
  high : ‖tilt α‖ ≤ 10*M
  sq : spread α ≤ 100*M

variable {n : ℕ} {α : Fin n → ℂ} {M δ : ℝ} (h : Good α M)
  {F G : ℂ → ℂ} (hf : Differentiable ℂ F) (h0 : F 0 = 0) (hd : 0 ≤ δ)
  (hv : ∀ t ∈ Icc (0:ℝ) 1, ∃ e : ℂ, ‖e‖ ≤ δ ∧ deriv F t = value α t * (1+e))

include h

theorem Good.re : M ≤ (tilt α).re := h.low.trans (tilt_re α)

theorem Good.ne : tilt α ≠ 0 := norm_pos_iff.mp
  (h.pos.trans_le (h.re.trans (Complex.re_le_norm _)))

include hf h0 hd hv

theorem Good.estimate (hc : δ*M ≤ 1) : ‖F 1 * tilt α - 1‖ ≤ 300000/M := by
  let B := fun t : ℝ => Complex.exp (↑(t-1)*tilt α)
  let A := fun t : ℝ => F t * tilt α - B t
  have hm := h.pos
  have hA (t : ℝ) : HasDerivAt A ((deriv F t - B t) * tilt α) t := by
    have hb := ((((hasDerivAt_id' t).sub_const 1).ofReal_comp).mul_const (tilt α)).cexp
    rw [Complex.ofReal_one, one_mul] at hb
    rw [sub_mul]
    exact ((hf t).hasDerivAt.comp_ofReal.mul_const _).sub hb
  have hinit : ‖A 0‖ ≤ 1/M := by
    simp only [A, Complex.ofReal_zero, h0, zero_mul, zero_sub, norm_neg]
    apply (exp_le h.low (left_mem_Icc.mpr zero_le_one)).trans
    rw [zero_sub, mul_neg, mul_one, exp_neg, one_div]
    exact inv_anti₀ hm (by linarith [add_one_le_exp M])
  have hb : ‖A 1‖ ≤ ‖A 0‖ + 130000/(M/2) := by
    apply envelope zero_le_one (half_pos hm) (by norm_num : (0:ℝ) ≤ 130000) hA
    intro t ht
    have ht' := Ico_subset_Icc_self ht
    obtain ⟨e, he, heq⟩ := hv t ht'
    rw [norm_mul, heq]
    apply le_trans (mul_le_mul (perturbed h.low ht' hm he) h.high (norm_nonneg _)
      (by have := spread_nn α; positivity))
    rw [mul_right_comm]
    apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    field_simp
    linarith [mul_le_mul_of_nonneg_right hc hm.le, h.sq]
  simp only [A, B, Complex.ofReal_one, sub_self, Complex.ofReal_zero, zero_mul, Complex.exp_zero] at hb
  apply hb.trans
  apply le_trans (add_le_add hinit le_rfl)
  field_simp; norm_num

theorem Good.compare (hg : Differentiable ℂ G) (hg0 : G 0 = 0)
    (hg' : ∀ t ∈ Icc (0:ℝ) 1, deriv G t = value α t) :
    ‖(F 1 - G 1) * tilt α‖ ≤ 10*δ := by
  have he : ‖F (↑(1:ℝ)) - G (↑(1:ℝ))‖ ≤ ‖F (↑(0:ℝ)) - G (↑(0:ℝ))‖ + δ/M := by
    apply envelope zero_le_one h.pos hd (fun t =>
      (hf t).hasDerivAt.comp_ofReal.sub (hg t).hasDerivAt.comp_ofReal)
    intro t ht
    have ht' := Ico_subset_Icc_self ht
    obtain ⟨e, he, heq⟩ := hv t ht'
    rw [heq, hg' t ht', mul_add, mul_one, add_sub_cancel_left, norm_mul, mul_comm]
    exact mul_le_mul he (value_le h.low ht') (norm_nonneg _) hd
  simp only [Complex.ofReal_one, Complex.ofReal_zero, h0, hg0, sub_zero, norm_zero, zero_add] at he
  rw [norm_mul]
  have hm := h.pos
  exact (mul_le_mul he h.high (norm_nonneg _) (by positivity)).trans_eq (by field_simp)

end Baker.Pencil
