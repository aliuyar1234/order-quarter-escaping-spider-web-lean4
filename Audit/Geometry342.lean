module

public import Audit.Tune342
import Mathlib.Analysis.MeanInequalitiesPow

/-! Two monomial orbits. The first ends at h and the second ends at X. -/

@[expose] public noncomputable section

open Set Real

namespace Baker.Web

def flight (x : Input) (v : ℂ) (i : ℕ) := (fun z : ℂ => x.a * z^x.d)^[i] v

def craft (x : Input) (w : ℂ) : Trial := ⟨flight x x.y x.k,flight x w (x.k+1),0⟩

theorem flight_zero (x : Input) (v : ℂ) : flight x v 0 = v := rfl
theorem flight_succ (x : Input) (v : ℂ) (i : ℕ) :
    flight x v (i+1) = x.a * (flight x v i)^x.d := Function.iterate_succ_apply' _ _ _

variable {x : Input} {N : ℕ} (hx : x.Legal N) (hd : Large x.d)
include hx

theorem flight_norm {v : ℂ} {a : ℝ} (hv : ‖v‖ = exp (a*x.L)) (i : ℕ) :
    ‖flight x v i‖ = exp (x.u i + (a-1)*x.base i) := by
  induction i with
  | zero =>
    rw [flight_zero,hv,x.u_zero,Input.base,pow_zero]
    ring_nf
  | succ i ih =>
    rw [flight_succ,norm_mul,norm_pow,ih,← exp_natCast_mul, hx.u_succ,
      show x.base (i+1) = x.d*x.base i by unfold Input.base; rw [pow_succ']; ring,
      show (x.d:ℝ)*x.u i + log ‖x.a‖ + (a-1)*(x.d*x.base i) =
        log ‖x.a‖ + x.d*(x.u i+(a-1)*x.base i) by ring,exp_add,exp_log (norm_pos_iff.mpr hx.nz)]

theorem input_norm : ‖x.y‖ = exp (1*x.L) := by
  rw [one_mul,Input.L,exp_log (by linarith [hx.degree,hx.scale])]

theorem logR (w : ℂ) : log (craft x w).R = x.u x.k := by
  change log ‖flight x x.y x.k‖ = _
  rw [flight_norm hx (input_norm hx),log_exp]; ring

theorem logX {w : ℂ} (hw : ‖w‖ = exp (0.60*x.L)) :
    log ‖(craft x w).X‖ = x.u (x.k+1) + (0.60-1)*x.base (x.k+1) := by
  change log ‖flight x w (x.k+1)‖ = _
  rw [flight_norm hx hw,log_exp]

include hd

theorem ratioX {w : ℂ} (hw : ‖w‖ = exp (0.60*x.L)) :
    0.59*x.d*log (craft x w).R ≤ log ‖(craft x w).X‖ ∧
    log ‖(craft x w).X‖ ≤ 0.61*x.d*log (craft x w).R := by
  rw [logR hx,logX hx hw]
  obtain ⟨hl,hu⟩ := hx.u_bounds hd (x.k+1)
  have he : x.base (x.k+1) = x.d*x.base x.k := by unfold Input.base; rw [pow_succ']; ring
  rw [he] at hl hu ⊢
  have ha := mul_le_mul_of_nonneg_left (hx.u_bounds hd x.k).1 (Nat.cast_nonneg (α := ℝ) x.d)
  have hb := mul_le_mul_of_nonneg_left (hx.u_bounds hd x.k).2 (Nat.cast_nonneg (α := ℝ) x.d)
  constructor <;> linarith

theorem high : exp (0.99 * ((x.d:ℝ)+2)^(0.90:ℝ)) ≤ x.u x.k := by
  apply le_trans _ (hx.u_bounds hd _).1
  have hp := zero_lt_one.trans_le hd.one
  have ha := Real.rpow_add_le_add_rpow (le_of_lt hp) (by norm_num : (0:ℝ) ≤ 2)
    (by norm_num : (0:ℝ) ≤ 0.90) (by norm_num)
  have hb := Real.rpow_le_self_of_one_le (by norm_num : (1:ℝ) ≤ 2) (by norm_num : (0.90:ℝ) ≤ 1)
  have hL : 1 ≤ 0.9999*x.L := by linarith [hx.L_ge,hd.big]
  rw [Input.base,← mul_assoc,mul_comm (0.9999:ℝ),mul_assoc]
  apply le_trans _ (le_mul_of_one_le_right (by positivity) hL)
  rw [← le_log_iff_exp_le (by positivity),log_pow]
  linarith [(Input.Legal.k_range x hd).1, hd.logSpread (by norm_num : (1000:ℝ) ≤ 1000000)
    (by norm_num : (0.02:ℝ) ≤ 0.90), hd.logLo]

theorem position {w : ℂ} (hw : ‖w‖ = exp (0.60*x.L)) :
    (craft x w).Placed x ∧ (craft x w).Placed (shifted x) ∧
    log ‖(craft x w).X‖ ≤ 20000 * x.d * log (craft x w).R := by
  have hhi := high hx hd
  have hr : 0 < (craft x w).R := by
    change 0 < ‖flight x x.y x.k‖
    rw [flight_norm hx (input_norm hx)]; positivity
  have hx' : 0 < ‖(craft x w).X‖ := by
    change 0 < ‖flight x w (x.k+1)‖
    rw [flight_norm hx hw]; positivity
  have hb := mul_le_mul_of_nonneg_right hd.big (show 0 ≤ log (craft x w).R by
    rw [logR hx]; exact hx.L_pos.le.trans (hx.u_ge _))
  have hg : (craft x w).R ^ 70 ≤ ‖(craft x w).X‖ := by
    rw [← log_le_log_iff (by positivity) hx',log_pow]
    push_cast
    nlinarith [(ratioX hx hd hw).1,show 0 ≤ log (craft x w).R by
      rw [logR hx]; exact hx.L_pos.le.trans (hx.u_ge _)]
  refine ⟨⟨?_,hg,?_⟩,⟨?_,hg,?_⟩,?_⟩
  · rw [logR hx]
    apply le_trans _ hhi
    gcongr; linarith
  · change |(0:ℝ)| ≤ _; rw [abs_zero]; positivity
  · rw [logR hx,shifted_degree hx]; push_cast; exact hhi
  · change |(0:ℝ)| ≤ _; rw [abs_zero]; positivity
  linarith [(ratioX hx hd hw).2,show 0 ≤ log (craft x w).R by
    rw [logR hx]; exact hx.L_pos.le.trans (hx.u_ge _)]

theorem course {w : ℂ} {a : ℝ} {n : ℕ}
    (h : a = 1 ∧ n = x.k ∨ a = 0.60 ∧ n = x.k+1) (i : ℕ) (hi : i < n) :
    0.59*x.L ≤ x.u i + (a-1)*x.base i ∧
    x.u i + (a-1)*x.base i ≤ 0.62*log (craft x w).R := by
  rw [logR hx]
  have hb := hx.u_bounds hd i
  have hc := hx.u_bounds hd x.k
  have he : x.base (i+1) = x.d*x.base i := by unfold Input.base; rw [pow_succ']; ring
  have hl := hx.base_ge i
  have hp := hx.L_pos
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have hh := hx.base_mono (show i + 1 ≤ x.k by omega)
    rw [he] at hh
    constructor <;> linarith [hb.1,hb.2,hc.1,
      mul_le_mul_of_nonneg_right hd.big (hp.le.trans hl)]
  constructor <;> linarith [hb.1,hb.2,hc.1,hx.base_mono (show i ≤ x.k by omega)]

end Baker.Web
#print axioms Baker.Web.position
