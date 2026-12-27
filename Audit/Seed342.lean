module

public import Audit.WebStep
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Topology.Order.IntermediateValue

/-! A bounded seed whose polynomial orbit makes a controlled first crossing. -/
public section

open Set Real Filter Metric Topology
namespace Baker.Web

theorem leading {P u : ℂ → ℂ} {l : ℕ} (hP : Differentiable ℂ P) (h0 : P 0 = 0)
    (hl : 2 ≤ l) (hu : Differentiable ℂ u) (hu0 : ‖u 0‖ = 1)
    (h : ∀ z, deriv P z = l * z^(l-1) * u z) :
    ∃ G : ℂ → ℂ, Differentiable ℂ G ∧ ‖G 0‖ = 1 ∧ ∀ z, P z = z^l * G z := by
  classical
  let G := fun z : ℂ => if z = 0 then u 0 else P z / z^l
  have hg : G 0 = u 0 := by simp [G]
  have hn : u 0 ≠ 0 := norm_ne_zero_iff.mp (by rw [hu0]; norm_num)
  have hc : ContinuousAt G 0 := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    have hl' : 0 < (l:ℝ) := by exact_mod_cast (show 0 < l by omega)
    obtain ⟨δ,hδ,ha⟩ := Metric.continuousAt_iff.mp (hu 0).continuousAt
      (ε/(2*l)) (by positivity)
    refine ⟨δ,hδ,fun z hz => ?_⟩
    rw [dist_zero_right] at hz
    by_cases hz0 : z = 0
    · simpa [hz0] using hε
    have hh := primitive_error hP h0 (by omega : 0 < l) hn hz0 (e := ε/(2*l))
      (fun w hw => by
        have hw' : w ≠ 0 := norm_pos_iff.mp (hw.symm ▸ norm_pos_iff.mpr hz0)
        have hwl : (l:ℂ) ≠ 0 := by exact_mod_cast (by omega : l ≠ 0)
        rw [h, show (l:ℂ) * w^(l-1) * u w / (u 0 * (l * w^(l-1))) = u w / u 0 by field_simp,
          div_sub_one hn,norm_div,hu0,div_one,← dist_eq_norm]
        exact (ha (by rwa [dist_zero_right,hw])).le)
    rw [dist_eq_norm,hg,show G z = P z / z^l by simp [G,hz0]]
    rw [mul_comm (u 0), ← div_div, div_sub_one hn,norm_div,hu0,div_one] at hh
    exact hh.trans_lt (by field_simp; linarith)
  have hd : Differentiable ℂ G := by
    rw [← differentiableOn_univ]
    apply (Complex.differentiableOn_compl_singleton_and_continuousAt_iff
      (Filter.univ_mem : (univ : Set ℂ) ∈ 𝓝 (0:ℂ))).mp
    refine ⟨?_,hc⟩
    have hd' : DifferentiableOn ℂ (fun z => P z / z^l) (univ \ {(0:ℂ)}) :=
      hP.differentiableOn.div (by fun_prop) (fun z hz => pow_ne_zero _ hz.2)
    exact hd'.congr (fun z hz => ite_eq_right hz.2)
  refine ⟨G,hd,by rwa [hg],fun z => ?_⟩
  by_cases hz : z = 0
  · simp [hz,h0,zero_pow (show l ≠ 0 by omega)]
  simp [G,hz,mul_div_cancel₀]

theorem growIterates {P G : ℂ → ℂ} {l : ℕ} (hP : Differentiable ℂ P) (h0 : P 0 = 0)
    (hG : Differentiable ℂ G) (hg : ‖G 0‖ = 1) (h : ∀ z, P z = z^l * G z) (n : ℕ) :
    ∃ t : ℂ, ‖t‖ = 2 ∧ 2^(l^n) ≤ ‖P^[n] t‖ := by
  have decomp (i : ℕ) : ∃ U : ℂ → ℂ, Differentiable ℂ U ∧ ‖U 0‖ = 1 ∧
      ∀ z, P^[i] z = z^(l^i) * U z := by
    induction i with
    | zero => exact ⟨fun _ => 1,differentiable_const _,norm_one,by simp⟩
    | succ i ih =>
      obtain ⟨U,hu,hunit,heq⟩ := ih
      refine ⟨fun z => (U z)^l * G (P^[i] z),
        (hu.pow l).mul (hG.comp (hP.iterate i)),?_,fun z => ?_⟩
      · dsimp only; rw [Function.iterate_fixed h0, norm_mul,norm_pow,hunit,hg,one_pow,one_mul]
      dsimp only; rw [Function.iterate_succ_apply',h,heq,mul_pow,pow_succ,pow_mul,mul_assoc]
  obtain ⟨U,hu,hunit,heq⟩ := decomp n
  obtain ⟨t,ht,hm⟩ := (isCompact_sphere (0:ℂ) 2).exists_isMaxOn
    (NormedSpace.sphere_nonempty.mpr (by norm_num)) hu.continuous.norm.continuousOn
  have hb : ‖U 0‖ ≤ ‖U t‖ := by
    apply Complex.norm_le_of_forall_mem_frontier_norm_le
      (isBounded_ball (x := (0:ℂ)) (r := 2)) hu.diffContOnCl
    · rw [frontier_ball _ (by norm_num : (2:ℝ) ≠ 0)]
      exact fun _ hx => hm hx
    · exact subset_closure (mem_ball_self (by norm_num))
  rw [mem_sphere,dist_zero_right] at ht
  refine ⟨t,ht,?_⟩
  rw [heq,norm_mul,norm_pow,ht]
  exact le_mul_of_one_le_right (by positivity) (hunit.symm.trans_le hb)

theorem crossing {x : Input} {N : ℕ} (hx : x.Legal N) (hn : Normalized x)
    {P : ℂ → ℂ} (hP : Differentiable ℂ P) (h0 : P 0 = 0) (hd : deriv P = x.P') :
    ∃ (j : ℕ) (t : ℂ), j ≤ x.d^3 ∧ ‖t‖ ≤ 2 ∧
      (∀ i ≤ j, ‖P^[i] t‖ ≤ exp (0.60*x.L)) ∧ ‖P^[j] t‖ = exp (0.60*x.L) := by
  classical
  obtain ⟨l,u,hl,hu,hu0,he⟩ := hn
  obtain ⟨G,hG,hg,h⟩ := leading hP h0 hl hu hu0 (fun z => by rw [hd]; exact he z)
  let r := exp (0.60*x.L)
  have upper : ∃ t : ℂ, ‖t‖ ≤ 2 ∧ r ≤ ‖P^[x.d^3] t‖ := by
    obtain ⟨t,ht,ht'⟩ := growIterates hP h0 hG hg h (x.d^3)
    refine ⟨t,ht.le,le_trans ?_ ht'⟩
    rw [show r = exp (0.60*x.L) by rfl, ← le_log_iff_exp_le (by positivity),log_pow]
    have ha : x.d^3 ≤ l^(x.d^3) := (Nat.lt_two_pow_self).le.trans
      (Nat.pow_le_pow_left hl _)
    have hb : (x.d:ℝ)^3 ≤ ((l^(x.d^3):ℕ):ℝ) := by exact_mod_cast ha
    have hc : 0.5 ≤ log 2 := by
      have hh := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
      rw [log_inv] at hh
      linarith
    have hd2 : x.L ≤ (x.d:ℝ)^2 := hx.upper
    have h3 := mul_le_mul hb hc (by norm_num) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_right hx.degree.le (sq_nonneg (x.d:ℝ))]
  have ex : ∃ j : ℕ, ∃ t : ℂ, ‖t‖ ≤ 2 ∧ r ≤ ‖P^[j] t‖ := ⟨_,upper⟩
  let j := Nat.find ex
  obtain ⟨t,ht,ht'⟩ := Nat.find_spec ex
  have hj : j ≤ x.d^3 := Nat.find_min' ex upper
  have ht'' : t ∈ closedBall (0:ℂ) 2 := by simpa using ht
  obtain ⟨w,hw,hw'⟩ := (convex_closedBall (0:ℂ) (2:ℝ)).isPreconnected.intermediate_value
    (mem_closedBall_self (by norm_num)) ht'' (hP.continuous.iterate j).norm.continuousOn
    (show r ∈ Icc ‖P^[j] 0‖ ‖P^[j] t‖ from ⟨by
      rw [Function.iterate_fixed h0,norm_zero]; exact (exp_pos _).le,ht'⟩)
  rw [mem_closedBall,dist_zero_right] at hw
  refine ⟨j,w,hj,hw,fun i hi => ?_,hw'⟩
  rcases hi.eq_or_lt with rfl | hi
  · exact hw'.le
  exact le_of_not_ge (fun hh => Nat.find_min ex hi ⟨w,hw,hh⟩)

end Baker.Web
#print axioms Baker.Web.crossing
