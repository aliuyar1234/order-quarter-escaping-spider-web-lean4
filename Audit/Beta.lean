module

public import Audit.Trap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Comparison with the incomplete beta integral including the short
initial segment, where estimates relative to the leading term fail.
Replacing each normalized old root by a negative real of modulus δ
gives an absolute majorant whose integral is a translated beta integral. -/

@[expose] public noncomputable section

open Real Set MeasureTheory

namespace Baker

def mass (l p : ℕ) (v : ℝ) := ∫ t in (0:ℝ)..v, t^l * (1-t)^p

theorem mass_deriv (l p : ℕ) (v : ℝ) : HasDerivAt (mass l p) (v^l * (1-v)^p) v := by
  have hc : Continuous (fun t : ℝ => t^l * (1-t)^p) := by fun_prop
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 v)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

theorem mass_mono (l p : ℕ) : MonotoneOn (mass l p) (Icc (0:ℝ) 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    (fun t _ => (mass_deriv l p t).continuousAt.continuousWithinAt)
    (fun t _ => (mass_deriv l p t).differentiableAt.differentiableWithinAt)
  intro t ht
  rw [(mass_deriv l p t).deriv]
  exact mul_nonneg (pow_nonneg (interior_subset ht).1 _) (pow_nonneg (sub_nonneg.mpr (interior_subset ht).2) _)

theorem mass_nonneg (l p : ℕ) {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1) : 0 ≤ mass l p v :=
  intervalIntegral.integral_nonneg hv.1 fun _ ht => mul_nonneg (pow_nonneg ht.1 _)
    (pow_nonneg (sub_nonneg.mpr (ht.2.trans hv.2)) _)

theorem mass_lower (l : ℕ) {p : ℕ} (hp : 1 ≤ (p:ℝ)) :
    (1 / (4 * (p:ℝ)))^(l+1) / 2 ≤ mass l p 1 := by
  have hp' := zero_lt_one.trans_le hp
  let s := 1 / (4 * (p:ℝ))
  have hs : 0 < s := by unfold s; positivity
  have hs' : s ≤ 1/4 := by unfold s; gcongr; linarith
  obtain ⟨v, hv, he⟩ := exists_hasDerivAt_eq_slope (mass l p) (fun t => t^l * (1-t)^p)
    (by linarith : s < 2*s) (fun t _ => (mass_deriv l p t).continuousAt.continuousWithinAt)
    (fun t _ => mass_deriv l p t)
  have hv' : 1/2 ≤ (1-v)^p := by
    have heq : (p:ℝ) * (2*s) = 1/2 := by unfold s; field_simp; ring
    have hb := one_add_mul_le_pow (show -2 ≤ -v by linarith [hv.2]) p
    rw [← sub_eq_add_neg] at hb
    linarith [mul_le_mul_of_nonneg_left hv.2.le hp'.le]
  have hh := mul_le_mul (pow_le_pow_left₀ hs.le hv.1.le l) hv' (by norm_num)
    (pow_nonneg (hs.trans hv.1).le _)
  rw [he, le_div_iff₀ (by linarith : 0 < 2*s - s)] at hh
  have h0 := mass_nonneg l p (v := s) ⟨hs.le, by linarith⟩
  have h1 := mass_mono l p (a := 2*s) (b := 1) ⟨by linarith, by linarith⟩
    ⟨zero_le_one, le_rfl⟩ (by linarith)
  change s^(l+1)/2 ≤ _
  rw [pow_succ]; linarith

theorem mass_upper {l p : ℕ} (hl : 0 < (l:ℝ)) (hp : 0 < (p:ℝ)) :
    mass l p 1 ≤ ((l:ℝ)/p)^l := by
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope (mass l p) (fun t => t^l * (1-t)^p)
    zero_lt_one (fun t _ => (mass_deriv l p t).continuousAt.continuousWithinAt)
    (fun t _ => mass_deriv l p t)
  rw [show mass l p 0 = 0 by simp [mass], sub_zero, sub_zero, div_one] at he
  rw [← he]
  have hv : t ≤ l/p * exp (p*t/l) := by
    have hi : (l:ℝ)/p * (p*t/l) = t := by field_simp
    have := mul_le_mul_of_nonneg_left (add_one_le_exp (p*t/l)) (div_nonneg hl.le hp.le)
    linarith [div_nonneg hl.le hp.le]
  apply le_trans (mul_le_mul (pow_le_pow_left₀ ht.1.le hv l)
    (pow_exp (sub_nonneg.mpr ht.2.le) (by rw [sub_eq_add_neg] : 1-t ≤ 1 + -t) p)
    (pow_nonneg (sub_nonneg.mpr ht.2.le) _) (by positivity))
  rw [mul_pow, ← exp_natCast_mul, mul_assoc, ← exp_add, mul_div_cancel₀ _ hl.ne', mul_neg,
    add_neg_cancel, exp_zero, mul_one]

theorem prod_error {l : ℕ} (a : Fin l → ℂ) {z : ℂ} {δ : ℝ} (hδ : 0 ≤ δ) (ha : ∀ i, ‖a i‖ ≤ δ) :
    ‖(∏ i, (z - a i)) - z^l‖ ≤ (‖z‖ + δ)^l - ‖z‖^l := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Fin.prod_univ_succ, pow_succ', pow_succ', pow_succ']
    let b := fun j : Fin l => a j.succ
    let P := ∏ j, (z - b j)
    change ‖(z-a 0) * P - _‖ ≤ _
    rw [show (z-a 0)*P-z*z^l = z*(P-z^l)-a 0*P by ring]
    apply (norm_sub_le _ _).trans
    rw [norm_mul, norm_mul]
    have hb (j) : ‖b j‖ ≤ δ := ha j.succ
    have h1 := mul_le_mul_of_nonneg_left (ih b hb) (norm_nonneg z)
    have h2 := mul_le_mul (ha 0) (prod_bound b z hb) (norm_nonneg _) hδ
    change _ + ‖a 0‖ * ‖∏ j, (z - b j)‖ ≤ _
    exact (add_le_add h1 h2).trans (le_of_eq (by ring))

private def shiftMass (l p : ℕ) (δ t : ℝ) :=
  (1+δ)^(l+p+1) * mass l p ((t+δ)/(1+δ))

private theorem shift_deriv (l p : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) (t : ℝ) :
    HasDerivAt (shiftMass l p δ) ((t+δ)^l * (1-t)^p) t := by
  have hd : 0 < 1+δ := by positivity
  have hh := (((mass_deriv l p ((t+δ)/(1+δ))).comp t
    (((hasDerivAt_id' t).add_const δ).div_const (1+δ))).const_mul ((1+δ)^(l+p+1)))
  rw [show (1+δ)^(l+p+1) * (((t+δ)/(1+δ))^l * (1-(t+δ)/(1+δ))^p * (1/(1+δ))) =
    (t+δ)^l * (1-t)^p by
      rw [show 1-(t+δ)/(1+δ) = (1-t)/(1+δ) by field_simp; ring,
        pow_succ, pow_add, div_pow, div_pow]; field_simp] at hh
  exact hh

theorem mass_compare {F : ℂ → ℂ} (hf : Differentiable ℂ F) (h0 : F 0 = 0)
    {δ ε : ℝ} (hδ : 0 ≤ δ) (hε : 0 ≤ ε) {l p : ℕ} (a : Fin l → ℂ) (ha : ∀ i, ‖a i‖ ≤ δ)
    (h : ∀ t ∈ Icc (0:ℝ) 1, ∃ e : ℂ, ‖e‖ ≤ ε ∧
      deriv F t = (1+e) * (∏ i, ((t:ℂ) - a i)) * (1-t:ℂ)^p) :
    ‖F 1 - (mass l p 1:ℂ)‖ ≤ ((1+ε) * (1+δ)^(l+p+1) - 1) * mass l p 1 := by
  let A := fun t : ℝ => F t - (mass l p t:ℂ)
  let B := fun t => (1+ε) * shiftMass l p δ t - mass l p t
  have hdA (t : ℝ) : HasDerivAt A (deriv F t - ((t^l * (1-t)^p : ℝ):ℂ)) t :=
    (hf t).hasDerivAt.comp_ofReal.sub (mass_deriv l p t).ofReal_comp
  have hdB (t : ℝ) : HasDerivAt B ((1+ε) * ((t+δ)^l * (1-t)^p) - t^l * (1-t)^p) t :=
    ((shift_deriv l p hδ t).const_mul (1+ε)).sub (mass_deriv l p t)
  have hb : ‖A 0‖ ≤ B 0 := by
    have hm := mass_nonneg l p (v := (0+δ)/(1+δ))
      ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩
    simp only [A, B, shiftMass, Complex.ofReal_zero, h0, show mass l p 0 = 0 by simp [mass],
      sub_zero, norm_zero]; positivity
  have he := image_norm_le_of_norm_deriv_right_le_deriv_boundary (b := 1)
    (fun t _ => (hdA t).continuousAt.continuousWithinAt)
    (fun t _ => (hdA t).hasDerivWithinAt) hb hdB
  have hle : ‖A 1‖ ≤ B 1 := by
    apply he _ (right_mem_Icc.mpr zero_le_one)
    intro t ht
    obtain ⟨e, he', heq⟩ := h t ⟨ht.1, ht.2.le⟩
    let P := ∏ i, ((t:ℂ) - a i)
    rw [heq, Complex.ofReal_mul, show (1-t:ℂ)^p = ↑((1-t)^p) by push_cast; rfl,
      ← sub_mul, norm_mul, Complex.norm_real,
      norm_of_nonneg (pow_nonneg (sub_nonneg.mpr ht.2.le) _)]
    have hh : ‖(1+e)*P - ↑(t^l)‖ ≤ (1+ε)*(t+δ)^l - t^l := by
      rw [show (1+e)*P - ↑(t^l) = e*P + (P - (t:ℂ)^l) by push_cast; ring]
      apply (norm_add_le _ _).trans
      rw [norm_mul]
      have h1 := prod_bound a (t:ℂ) ha
      have h2 := prod_error (z := t) a hδ ha
      rw [Complex.norm_real, norm_of_nonneg ht.1] at h1 h2
      exact (add_le_add (mul_le_mul he' h1 (norm_nonneg _) hε) h2).trans (le_of_eq (by ring))
    exact (mul_le_mul_of_nonneg_right hh (pow_nonneg (sub_nonneg.mpr ht.2.le) _)).trans (le_of_eq (by ring))
  simpa only [A, B, shiftMass, Complex.ofReal_one, div_self (by positivity : 1+δ ≠ 0),
    sub_mul, one_mul, mul_assoc] using hle

end Baker

#print axioms Baker.mass_compare
