module

public import Audit.Profile
public import Audit.Capture342
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Tune the critical value by a quadratic factor. We bound the error
in the logarithm of each beta integral independently of the old degree. -/

@[expose] public noncomputable section

open Set Real

namespace Baker.Web

theorem upper_mass {l p : ℕ} (hl : 0 < (l:ℝ)) (hp : 0 < (p:ℝ)) :
    mass l p 1 ≤ ((2*l:ℝ)/p)^l * (2/p) := by
  let c := ((2*l:ℝ)/p)^l
  let f := fun t : ℝ => mass l p t + c * (2/p) * exp (-(p:ℝ)/2*t)
  have h (t : ℝ) : HasDerivAt f (t^l * (1-t)^p - c * exp (-(p:ℝ)/2*t)) t := by
    have hh := (mass_deriv l p t).add
      ((((hasDerivAt_id' t).const_mul (-(p:ℝ)/2)).exp).const_mul (c * (2/p)))
    convert hh using 1
    field_simp
    ring
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope f _ zero_lt_one
    (fun t _ => (h t).continuousAt.continuousWithinAt) (fun t _ => h t)
  have hv : t ≤ 2*l/p * exp (p*t/(2*l)) := by
    have hi : (2*l:ℝ)/p * (p*t/(2*l)) = t := by field_simp
    have := mul_le_mul_of_nonneg_left (add_one_le_exp (p*t/(2*l))) (by positivity : 0 ≤ (2*l:ℝ)/p)
    linarith [show 0 ≤ (2*l:ℝ)/p by positivity]
  have hb := mul_le_mul (pow_le_pow_left₀ ht.1.le hv l)
    (pow_exp (sub_nonneg.mpr ht.2.le) (by rw [sub_eq_add_neg] : 1-t ≤ 1 + -t) p)
    (pow_nonneg (sub_nonneg.mpr ht.2.le) _) (by positivity)
  rw [mul_pow, ← exp_natCast_mul, mul_assoc, ← exp_add,
    show (l:ℝ)*(p*t/(2*l)) + p*(-t) = -(p:ℝ)/2*t by field_simp; ring] at hb
  change _ ≤ c * _ at hb
  rw [sub_zero,div_one] at he
  have hf0 : f 0 = c * (2/p) := by simp [f,mass]
  rw [hf0] at he
  unfold f at he
  change _ ≤ c * _
  have hc : 0 ≤ c := by unfold c; positivity
  linarith [show 0 ≤ c * (2/p) * exp (-(p:ℝ)/2*1) by positivity]

end Baker.Web

namespace Baker.Trial.Placed

variable {C : Trial} {x : Input} {N : ℕ} (h : C.Placed x) (hd : Large x.d) (hx : x.Legal N)
include h hd

theorem sharp_mass : -0.25 * x.d * log C.R - 0.002 * log C.R ≤ log (mass (x.d-1) C.p 1) ∧
    log (mass (x.d-1) C.p 1) ≤ -0.25 * x.d * log C.R + 0.002 * log C.R := by
  have hp : 1 ≤ (C.p:ℝ) := by linarith [h.p_big hd]
  have hp' := zero_lt_one.trans_le hp
  have h1 : 1 ≤ x.d := by exact_mod_cast hd.one
  have he : ((x.d - 1 : ℕ):ℝ) = (x.d:ℝ)-1 := by rw [Nat.cast_sub h1, Nat.cast_one]
  have h2 : 0 < ((x.d-1 : ℕ):ℝ) := by rw [he]; linarith [hd.big]
  have hr := h.r_large hd
  have h3 := mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α := ℝ) x.d)
  constructor
  · have hl := log_le_log (by positivity) (mass_lower (x.d-1) hp)
    rw [Nat.sub_add_cancel h1, log_div (by positivity) (by norm_num), log_pow,
      log_div one_ne_zero (by positivity), log_one, log_mul (by norm_num) hp'.ne'] at hl
    nlinarith [hd.one, hd.big, h.r_big hd, log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2),
      mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4))
        (Nat.cast_nonneg (α := ℝ) x.d),
      mul_le_mul_of_nonneg_left (h.log_p hd).2 (Nat.cast_nonneg (α := ℝ) x.d)]
  have hu := log_le_log (h.mass_pos hd) (Web.upper_mass h2 hp')
  rw [log_mul (by positivity) (by positivity),log_pow,log_div (by positivity) hp'.ne',
    log_mul (by norm_num) h2.ne',log_div (by norm_num) hp'.ne'] at hu
  have h4 := mul_le_mul_of_nonneg_left (h.log_p hd).1 h2.le
  have h5 := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos h2) h2.le
  rw [he] at hu h4 h5
  nlinarith [h.r_big hd, (h.log_p hd).1, log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2), hd.big]

include hx

theorem sharp_value : 0.75 * x.d * log C.R - 0.004 * log C.R ≤ log ‖C.V₀ x‖ ∧
    log ‖C.V₀ x‖ ≤ 0.75 * x.d * log C.R + 0.004 * log C.R := by
  have hr := zero_lt_one.trans h.one
  have hp := zero_lt_one.trans_le hd.one
  have ha := norm_pos_iff.mpr hx.nz
  have hm := h.mass_pos hd
  rw [V₀, norm_mul, Complex.norm_real, norm_of_nonneg hm.le,
    log_mul (norm_pos_iff.mpr (h.basis_ne hd hx)).ne' hm.ne', basis,
    norm_mul, norm_mul, norm_mul, C.unit, one_mul, Complex.norm_natCast,
    norm_pow, ← show C.R = ‖C.h‖ from rfl, log_mul (by positivity) (by positivity),
    log_mul hp.ne' ha.ne', log_pow]
  obtain ⟨hl, hu⟩ := h.sharp_mass hd
  constructor <;> nlinarith [hd.logLo, log_le_sub_one_of_pos hp, (abs_le.mp hx.lead).1,
    (abs_le.mp hx.lead).2, h.r_big hd, hx.upper, h.r_d hd,
    mul_le_mul_of_nonneg_right hd.big (log_pos h.one).le]

theorem value_sub (hX : log ‖C.X‖ ≤ 20000 * x.d * log C.R)
    {t : ℂ} (ht : ‖t‖ ≤ 2) :
    C.Q x C.h - t ≠ 0 ∧
    |log ‖C.Q x C.h - t‖ - 0.75 * x.d * log C.R| ≤ 0.005 * log C.R := by
  have ho := h.output hd hx hX
  have hp : C.Perturb x (C.Q x) 1 := h.fits 0 0
  have hh := hp.critical_value h hd hx ho
  have hn := norm_pos_iff.mpr (h.V₀_ne hd hx)
  obtain ⟨hl,hu⟩ := h.sharp_value hd hx
  have hb : 20 ≤ ‖C.V₀ x‖ := by
    linarith [log_le_sub_one_of_pos hn,h.r_large hd,
      mul_le_mul_of_nonneg_right hd.big (log_pos h.one).le]
  rw [div_sub_one (h.V₀_ne hd hx),norm_div,div_le_iff₀ hn] at hh
  have ha := mul_le_mul_of_nonneg_right narrow_small hn.le
  have hv : ‖(C.Q x C.h - t) - C.V₀ x‖ ≤ ‖C.V₀ x‖/2 := by
    rw [sub_right_comm]
    exact (norm_sub_le _ _).trans (by linarith)
  have hlo : ‖C.V₀ x‖ ≤ 2 * ‖C.Q x C.h - t‖ := by
    have := norm_sub_norm_le (C.V₀ x) (C.Q x C.h - t)
    rw [norm_sub_rev (C.V₀ x)] at this
    linarith
  have hhi : ‖C.Q x C.h - t‖ ≤ 2 * ‖C.V₀ x‖ := by
    linarith [norm_sub_norm_le (C.Q x C.h - t) (C.V₀ x)]
  have hn' : 0 < ‖C.Q x C.h - t‖ := by linarith
  have ha1 := log_le_log hn hlo
  have ha2 := log_le_log hn' hhi
  rw [log_mul (by norm_num) hn'.ne'] at ha1
  rw [log_mul (by norm_num) hn.ne'] at ha2
  refine ⟨norm_pos_iff.mp hn',abs_le.mpr ?_⟩
  constructor <;> linarith [h.r_large hd, log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

end Baker.Trial.Placed

namespace Baker.Web

def extra (x : Input) (v a : ℂ) : Input :=
  ⟨x.d - 1 + 2 + 1, a, Fin.append x.roots ![v,-v], (exp (x.L+2):ℝ),0,0,2⟩

def shifted (x : Input) := extra x 0 x.a

variable {x : Input} {N : ℕ} (hx : x.Legal N)
include hx

theorem degree (v a : ℂ) : (extra x v a).d = x.d + 2 := by
  change x.d - 1 + 2 + 1 = _
  have := hx.big; omega

theorem shifted_degree : (shifted x).d = x.d + 2 := degree hx 0 x.a

theorem shifted_legal (hd0 : Large x.d) : (shifted x).Legal N := by
  have he : log ‖(shifted x).y‖ = x.L + 2 := by
    change log ‖(↑(exp (x.L+2)):ℂ)‖ = _
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _),log_exp]
  have hd := shifted_degree hx
  have hL : x.L ≤ (x.d:ℝ)^2 := hx.upper
  have ha : |log ‖x.a‖| ≤ x.L := hx.lead
  refine ⟨by rw [hd]; have := hx.threshold; omega,by rw [hd]; have := hx.big; omega,
    by rw [hd]; exact hx.even.add (by decide),hx.nz,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [he,hd]; push_cast; linarith [hx.L_ge]
  · rw [he,hd]; push_cast; nlinarith [hx.degree]
  · rw [he]; exact ha.trans (by linarith)
  · rw [he]
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · change ‖Fin.append x.roots ![(0:ℂ),-0] (Fin.castAdd 2 j)‖ ≤ _
      rw [Fin.append_left]
      exact (hx.old j).trans (exp_le_exp.mpr (by unfold Input.L; linarith))
    · change ‖Fin.append x.roots ![(0:ℂ),-0] (Fin.natAdd _ j)‖ ≤ _
      rw [Fin.append_right]
      fin_cases j <;> simp <;> positivity
  · change ((0:ℕ):ℝ) ≤ _; rw [Nat.cast_zero]; positivity
  · change 1 < ((_ : ℝ)^ (0:ℕ)) * 2; norm_num
  · unfold Input.T target
    rw [hd]; change (_ : ℝ)^(0:ℕ)*2 ≤ _
    rw [pow_zero,one_mul]
    have hp : (1:ℝ) ≤ ((↑(x.d+2:ℕ):ℝ)) ^ (1/4:ℝ) :=
      one_le_rpow (by push_cast; linarith [hx.degree]) (by norm_num)
    linarith [add_one_le_exp (((↑(x.d+2:ℕ):ℝ)) ^ (1/4:ℝ))]
  · rw [hd]; change 1/100 < (2:ℝ) ∧ (2:ℝ) ≤ _; push_cast
    constructor <;> linarith [hd0.big]

end Baker.Web

namespace Baker.Web
variable {x : Input} {N : ℕ} (hx : x.Legal N)

theorem extra_prod (x : Input) (v a z : ℂ) :
    (∏ i, (z - (extra x v a).roots i)) = (∏ i, (z-x.roots i)) * (z-v) * (z+v) := by
  change (∏ i, (z - Fin.append x.roots ![v,-v] i)) = _
  rw [Fin.prod_univ_add]
  simp [Fin.append_left, Fin.append_right, Fin.prod_univ_two, mul_assoc]

def lifted (x : Input) (v u : ℂ) := extra x v (-u*x.a)

structure Adjustment (x : Input) (C : Trial) (t : ℂ) (v u : ℂ) : Prop where
  lower : 0.74 * log C.R ≤ log ‖v‖
  upper : log ‖v‖ ≤ 0.76 * log C.R
  nonzero : v ≠ 0
  deriv : ∀ z, (lifted x v u).P' z = x.P' z * ((1-z/v)*(1-z/(-v)))
  value : C.Q (lifted x v u) C.h = t
  wide : C.Wide (lifted x v u)

include hx

theorem adjust {C : Trial} (h : C.Placed x) (hd : Large x.d)
    (h' : C.Placed (shifted x)) (hd' : Large (shifted x).d)
    (hX : log ‖C.X‖ ≤ 20000 * x.d * log C.R)
    {t : ℂ} (ht : ‖t‖ ≤ 2) : ∃ v u, Adjustment x C t v u := by
  have hd2 := shifted_degree hx
  have hd3 : ((shifted x).d:ℝ) = x.d + (2:ℝ) := by rw [hd2]; push_cast; rfl
  have hh : log ‖C.X‖ ≤ 20000 * (shifted x).d * log C.R := by
    rw [hd3]; linarith [h.r_large hd]
  obtain ⟨hn,hb⟩ := h.value_sub hd hx hX ht
  obtain ⟨hn',hb'⟩ := h'.value_sub hd' (shifted_legal hx hd) hh
    (t := 0) (by norm_num)
  rw [sub_zero] at hn' hb'
  rw [hd3] at hb'
  let u := (C.Q x C.h - t) / C.Q (shifted x) C.h
  have hu : u ≠ 0 := div_ne_zero hn hn'
  have hu' : |log ‖u‖ + 1.5 * log C.R| ≤ 0.01 * log C.R := by
    rw [show u = _ from rfl, norm_div,log_div (norm_ne_zero_iff.mpr hn)
      (norm_ne_zero_iff.mpr hn'),abs_le]
    constructor <;> linarith [(abs_le.mp hb).1,(abs_le.mp hb).2,(abs_le.mp hb').1,(abs_le.mp hb').2]
  have hp : (x.d:ℂ) ≠ 0 := by exact_mod_cast (show x.d ≠ 0 by have := hx.big; omega)
  have hq : ((shifted x).d:ℂ) ≠ 0 := by exact_mod_cast (show (shifted x).d ≠ 0 by omega)
  obtain ⟨v,hv⟩ := IsAlgClosed.exists_pow_nat_eq
    ((x.d:ℂ) / (((shifted x).d:ℂ) * u)) (by norm_num : 0 < (2:ℕ))
  have hv0 : v ≠ 0 := fun h0 => by
    rw [h0,zero_pow (by decide : (2:ℕ) ≠ 0)] at hv
    exact (div_ne_zero hp (mul_ne_zero hq hu)) hv.symm
  have hv2 : v^2 * (((shifted x).d:ℂ) * u) = (x.d:ℂ) :=
    (eq_div_iff (mul_ne_zero hq hu)).mp hv
  have hvb : 0.74 * log C.R ≤ log ‖v‖ ∧ log ‖v‖ ≤ 0.76 * log C.R := by
    have hh' := congrArg (fun z : ℂ => log ‖z‖) hv2
    have hdp := zero_lt_one.trans_le hd.one
    have hdp' := zero_lt_one.trans_le hd'.one
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_natCast,
      log_mul (by positivity) (by positivity), log_pow, log_mul hdp'.ne' (norm_ne_zero_iff.mpr hu)] at hh'
    norm_num at hh'
    constructor <;> nlinarith [hd3, (abs_le.mp hu').1, (abs_le.mp hu').2,
      h.r_big hd, hd.big, log_le_sub_one_of_pos hdp, log_le_sub_one_of_pos hdp', hd.logLo,hd'.logLo]
  have he (z : ℂ) : (lifted x v u).P' z = x.P' z - u * (shifted x).P' z := by
    unfold lifted Input.P'
    rw [extra_prod,show (extra x v (-u*x.a)).d = (shifted x).d from rfl]
    unfold shifted
    rw [extra_prod]
    change _ = _ - u * (((extra x 0 x.a).d:ℂ) * x.a * _)
    change v^2 * (((extra x 0 x.a).d:ℂ) * u) = _ at hv2
    rw [show (extra x v (-u*x.a)).a = -u*x.a from rfl]
    linear_combination x.a * (∏ i, (z-x.roots i)) * hv2
  have hvd (z : ℂ) : (lifted x v u).P' z = x.P' z * ((1-z/v)*(1-z/(-v))) := by
    rw [he]; unfold Input.P' shifted
    rw [extra_prod]
    rw [show (extra x 0 x.a).a = x.a from rfl]
    change v^2 * (((extra x 0 x.a).d:ℂ) * u) = _ at hv2
    rw [← hv2]
    field_simp
    ring
  refine ⟨v,u,hvb.1,hvb.2,hv0,hvd,?_,?_⟩
  · let Q := fun z => C.Q x z - u * C.Q (shifted x) z
    have hF := C.polynomial (lifted x v u)
    have hA := C.polynomial x
    have hB := C.polynomial (shifted x)
    have hQ (z : ℂ) := (hA.1 z).hasDerivAt.sub ((hB.1 z).hasDerivAt.const_mul u)
    have heq : EqOn (deriv (C.Q (lifted x v u))) (deriv Q) univ := by
      intro z _
      rw [hF.2.2,show deriv Q z = _ from (hQ z).deriv,hA.2.2,hB.2.2]
      unfold Trial.Q'
      rw [he]
      ring
    have hh' := isOpen_univ.eqOn_of_deriv_eq isPreconnected_univ hF.1.differentiableOn
      (show Differentiable ℂ Q from fun z => (hQ z).differentiableAt).differentiableOn
      heq (mem_univ 0) (by simp [Q,hF.2.1,hA.2.1,hB.2.1]) (mem_univ C.h)
    rw [hh']
    unfold Q u
    rw [div_mul_cancel₀ _ hn']; ring
  · have hb' : (lifted x v u).d = x.d + 2 := hd2
    refine ⟨by rw [hb']; have := hx.big; omega, mul_ne_zero (neg_ne_zero.mpr hu) hx.nz,?_,?_⟩
    · change |log ‖-u*x.a‖| ≤ _
      rw [norm_mul,norm_neg,log_mul (norm_ne_zero_iff.mpr hu) (norm_ne_zero_iff.mpr hx.nz),abs_le]
      constructor <;> linarith [(abs_le.mp hx.lead).1,(abs_le.mp hx.lead).2,
        (abs_le.mp hu').1,(abs_le.mp hu').2,hx.upper,h.r_big hd, h.r_large hd]
    intro i
    change ‖Fin.append x.roots ![v,-v] i‖ ≤ _
    have hl := zero_lt_one.trans h.one
    have hs : ‖v‖ ≤ C.R := (log_le_log_iff (norm_pos_iff.mpr hv0) hl).mp
      (by linarith [hvb.2,h.r_large hd])
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left]
      exact (hx.old j).trans ((le_log_iff_exp_le hl).mp (by linarith [hx.upper,h.r_big hd,h.r_large hd]))
    rw [Fin.append_right]
    fin_cases j <;> simpa using hs

end Baker.Web
#print axioms Baker.Web.adjust
