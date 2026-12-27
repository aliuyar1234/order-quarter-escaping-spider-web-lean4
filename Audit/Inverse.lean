module

public import Audit.Orbit
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
A small holomorphic self-map of the unit disk is contracting on the half
disk by Cauchy's estimate. We minimize the displacement there. This proves
existence, uniqueness and continuity in a parameter without a choice of
roots by analytic continuation. We apply it to the normalized k-fold map.
-/

@[expose] public section

open Set Metric Real Filter Topology

namespace Baker

theorem small_fixed {T : Type*} [TopologicalSpace T] {F : T → ℂ → ℂ} {δ : ℝ}
    (hδ : δ ≤ 1/10) (hc : ∀ z, ‖z‖ ≤ 1 → Continuous (fun t => F t z))
    (hd : ∀ t z, ‖z‖ ≤ 1 → DifferentiableAt ℂ (F t) z)
    (hb : ∀ t z, ‖z‖ ≤ 1 → ‖F t z‖ ≤ δ) :
    ∃ p : T → ℂ, Continuous p ∧ ∀ t, ‖p t‖ ≤ δ ∧ F t (p t) = p t ∧
      ∀ z, ‖z‖ ≤ 1 → F t z = z → z = p t := by
  let K := closedBall (0 : ℂ) (1/2)
  have inside {z : ℂ} (hz : z ∈ K) : ‖z‖ ≤ 1 := by
    rw [show K = _ from rfl, mem_closedBall, dist_zero_right] at hz
    linarith
  have deriv_bound (t : T) (z : ℂ) (hz : z ∈ K) : ‖deriv (F t) z‖ ≤ 1/2 := by
    have sub (w : ℂ) (hw : w ∈ closedBall z (1/2)) : ‖w‖ ≤ 1 := by
      change z ∈ closedBall (0:ℂ) (1/2) at hz
      rw [mem_closedBall, dist_zero_right] at hz
      rw [mem_closedBall, dist_eq_norm] at hw
      linarith [norm_le_norm_sub_add w z]
    have hf : DifferentiableOn ℂ (F t) (closure (ball z (1/2))) := by
      rw [closure_ball _ (by norm_num : (1:ℝ)/2 ≠ 0)]
      exact fun w hw => (hd _ _ (sub w hw)).differentiableWithinAt
    exact (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0:ℝ) < 1/2)
      hf.diffContOnCl (fun w hw => hb _ _ (sub w (sphere_subset_closedBall hw)))).trans (by linarith)
  have contract (t : T) {z w : ℂ} (hz : z ∈ K) (hw : w ∈ K) :
      dist (F t z) (F t w) ≤ 1/2 * dist z w := by
    rw [dist_eq_norm, dist_eq_norm]
    exact (convex_closedBall (0:ℂ) (1/2)).norm_image_sub_le_of_norm_deriv_le
      (fun z hz => hd t z (inside hz)) (deriv_bound t) hw hz
  have maps (t : T) (z : ℂ) (hz : ‖z‖ ≤ 1) : F t z ∈ K := by
    simp only [K, mem_closedBall, dist_zero_right]; linarith [hb t z hz]
  have ex (t) : ∃ z ∈ K, F t z = z := by
    have hf : ContinuousOn (F t) K := fun z hz => (hd t z (inside hz)).continuousAt.continuousWithinAt
    have hc' : ContinuousOn (fun z => dist (F t z) z) K := by
      simp_rw [dist_eq_norm]
      exact (hf.sub continuousOn_id).norm
    obtain ⟨z, hz, hmin⟩ := (isCompact_closedBall (0:ℂ) (1/2)).exists_isMinOn
      ⟨0, mem_closedBall_self (by norm_num)⟩ hc'
    have hi := maps t z (inside hz)
    have hl : dist (F t z) z ≤ dist (F t (F t z)) (F t z) := hmin hi
    exact ⟨z, hz, dist_le_zero.mp (by linarith [contract t hi hz])⟩
  choose p hp he using ex
  refine ⟨p, continuous_iff_continuousAt.mpr ?_, fun t =>
    ⟨by simpa [he] using hb t (p t) (inside (hp t)), he t, ?_⟩⟩
  · intro t
    apply tendsto_iff_dist_tendsto_zero.mpr
    have h0 := tendsto_iff_dist_tendsto_zero.mp ((hc _ (inside (hp t))).tendsto t)
    have ht : Tendsto (fun s => 2 * dist (F s (p t)) (F t (p t))) (𝓝 t) (𝓝 0) := by
      simpa using h0.const_mul (2:ℝ)
    apply squeeze_zero (fun _ => dist_nonneg) _ ht
    intro s
    have hh := contract s (hp s) (hp t)
    rw [he] at hh
    rw [he t]
    linarith [dist_triangle (p s) (F s (p t)) (p t)]
  · intro z hz hfix
    have hh := contract t (show z ∈ K from hfix ▸ maps t z hz) (hp t)
    rw [hfix, he] at hh
    exact dist_le_zero.mp (by linarith)

namespace Trial

variable {C : Trial} {x : Input} {g : ℂ → ℂ} {b : ℂ} {N : ℕ}
  (h : C.Placed x) (hx : x.Legal N) (hd : Large x.d) (hs : x.Scale (log C.R))
  (hi : C.Inner x g b)

/-- In log coordinates the model is the identity after rescaling the
source by d⁻ᵏ. The quotient below is entire, even where the log is not. -/
noncomputable def ratio (C : Trial) (x : Input) (g : ℂ → ℂ) (b w : ℂ) :=
  g^[x.k] (C.entrance x b * Complex.exp (w / ((x.d : ℝ)^x.k : ℝ))) /
    (x.model C.t x.k * Complex.exp w)

include hx hi in
theorem Inner.entire_ratio : Differentiable ℂ (C.ratio x g b) := by
  unfold ratio
  refine Differentiable.div ((hi.entire.iterate x.k).comp (by fun_prop))
    (by fun_prop) (fun w => mul_ne_zero (Input.model_ne hx _ _) (Complex.exp_ne_zero _))

include h hx hd hs hi

theorem Inner.ratio_bound {w : ℂ} (hl : -2 ≤ w.re) (hu : w.re ≤ 2 * log C.R) :
    C.ratio x g b w ∈ Complex.slitPlane ∧
    ‖Complex.log (C.ratio x g b w)‖ ≤ epsilon x.d / 1000 := by
  have hp : 0 < (x.d : ℝ)^x.k := by have := hd.one; positivity
  have hne := Complex.ofReal_ne_zero.mpr hp.ne'
  have hk : x.k ≤ x.n := Nat.le_add_right _ _
  obtain ⟨e, he, heq⟩ := hi.strip h hx hd hs (w / (((x.d : ℝ)^x.k : ℝ) : ℂ)) hk
    (by rw [Complex.div_ofReal_re, mul_div_cancel₀ _ hp.ne']; exact hl)
    (by rw [Complex.div_ofReal_re, mul_div_cancel₀ _ hp.ne']; exact hu)
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_pow, mul_div_cancel₀ _ hne,
    Complex.exp_add, ← mul_assoc (x.model C.t x.k)] at heq
  have he' := he.trans ((hx.errors hd hk).trans (hx.small_log hd (by norm_num)))
  have hε := (Input.Legal.eps_tube hd).trans (Input.Legal.tube_small hd)
  have hr : ‖C.ratio x g b w - 1‖ ≤ epsilon x.d / 5000 := by
    rw [ratio, heq, mul_div_cancel_left₀ _ (mul_ne_zero (Input.model_ne hx _ _) (Complex.exp_ne_zero _))]
    exact (Complex.norm_exp_sub_one_le (by linarith : ‖e‖ ≤ 1)).trans (by linarith)
  obtain ⟨hz, hm⟩ := log_near_one hr (by linarith)
  exact ⟨hz, by linarith [norm_nonneg (C.ratio x g b w - 1)]⟩

theorem Inner.inverse {T : Type*} [TopologicalSpace T] {V : T → ℂ} (hv : Continuous V)
    (lo : ∀ t, -1 ≤ (V t).re) (up : ∀ t, (V t).re ≤ 1.5 * log C.R) :
    ∃ E : T → ℂ, Continuous E ∧ ∀ t, ‖E t‖ ≤ epsilon x.d / 1000 ∧
      g^[x.k] (C.entrance x b * Complex.exp ((V t + E t) / ((x.d : ℝ)^x.k : ℝ))) =
        x.model C.t x.k * Complex.exp (V t) := by
  let F := fun t z => -Complex.log (C.ratio x g b (V t + z))
  have bound (t) (z : ℂ) (hz : ‖z‖ ≤ 1) :
      C.ratio x g b (V t + z) ∈ Complex.slitPlane ∧ ‖F t z‖ ≤ epsilon x.d / 1000 := by
    have hr := (Complex.abs_re_le_norm _).trans hz
    have hR := hd.big.trans (hx.L_ge.trans ((hx.base_ge x.k).trans (hs.base_bounds hx hd).1))
    unfold F; rw [norm_neg]
    apply hi.ratio_bound h hx hd hs <;> rw [Complex.add_re]
    · linarith [lo t, (abs_le.mp hr).1]
    · linarith [up t, (abs_le.mp hr).2]
  have hJ := hi.entire_ratio hx
  have hc (z) (hz : ‖z‖ ≤ 1) : Continuous (fun t => F t z) :=
    ((hJ.continuous.comp (hv.add continuous_const)).clog (fun t => (bound t z hz).1)).neg
  have hf (t z) (hz : ‖z‖ ≤ 1) : DifferentiableAt ℂ (F t) z :=
    (((hJ _).comp z (differentiableAt_const (V t) |>.add differentiableAt_id)).clog
      (bound t z hz).1).neg
  have hε := (Input.Legal.eps_tube hd).trans (Input.Legal.tube_small hd)
  obtain ⟨p, hp, heq⟩ := small_fixed (F := F) (δ := epsilon x.d / 1000) (by linarith) hc hf
    (fun t z hz => (bound t z hz).2)
  refine ⟨p, hp, fun t => ⟨(heq t).1, ?_⟩⟩
  have hh := (heq t).2.1
  unfold F at hh
  rw [neg_eq_iff_eq_neg] at hh
  have he := congrArg Complex.exp hh
  rw [Complex.exp_log (Complex.slitPlane_ne_zero (bound t _ ((heq t).1.trans (by linarith))).1),
    ratio, div_eq_iff (mul_ne_zero (Input.model_ne hx _ _) (Complex.exp_ne_zero _))] at he
  rw [he, Complex.exp_add, Complex.exp_neg]
  have := Complex.exp_ne_zero (p t)
  field_simp

end Trial
end Baker

#print axioms Baker.small_fixed
#print axioms Baker.Trial.Inner.inverse
