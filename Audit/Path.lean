module

public import Audit.Top

/-! Stop at the first requested radius and change the path only inside
the prescribed disk. Neither operation requires a simple path. -/

@[expose] public noncomputable section

open Real Set Metric
open scoped unitInterval

namespace Baker

theorem halt {f : I → ℝ} {r : ℝ} (hf : Continuous f) (h₀ : f 0 < r) (h₁ : r ≤ f 1) :
    ∃ a : I, f a = r ∧ ∀ t : I, t < 1 → f (t*a) < r := by
  obtain ⟨a, ha, hl⟩ := (isClosed_le (continuous_const (y := r)) hf).isCompact.exists_isLeast ⟨1,h₁⟩
  have hp : 0 < a := unitInterval.pos_iff_ne_zero.mpr (fun he => h₀.not_ge (he ▸ ha))
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc hp.le hf.continuousOn ⟨h₀.le, ha⟩
  refine ⟨a, (le_antisymm (hl he.ge) ht.2).symm ▸ he, fun s hs => lt_of_not_ge fun h => ?_⟩
  have hu : s*a < a := mul_lt_of_lt_one_left (show 0 < (a:ℝ) from hp) (show (s:ℝ) < 1 from hs)
  exact hu.not_ge (hl h)

namespace Trial

structure PathTo (C : Trial) (x : Input) (g : ℂ → ℂ) (H : Set ℂ) (v : I → ℂ) : Prop where
  cont : Continuous v
  start : v 0 = 0
  finish : C.endlog x ≤ log ‖g C.X+C.Y x*v 1‖
  slit : ∀ t, v t ≠ 0 → v t ∈ Complex.slitPlane
  bound : ∀ t, ‖v t‖ ≤ C.roof x
  dir : ∀ t, Directed (C.D x) (v t)
  inside : ∀ t, g C.X+C.Y x*v t ∈ H

variable {C : Trial} {x : Input} {N : ℕ} {g : ℂ → ℂ} {b : ℂ} {H : Set ℂ}
  (h : C.Placed x) (hd : Large x.d) (hx : x.Legal N) (ho : C.Output x) (hp : C.Perturb x g b)
  (hD : Large (C.D x))

include h hd hx ho hp hD

private theorem top_point {z A : ℂ} {a : ℝ} (hdisk : disk (C.exit x b) (C.D x) ⊆ H)
    (hz : z ∈ H) (hr : ‖z‖ ≤ C.roof x) (he : z = C.exit x b * Complex.exp A)
    (hi : |A.im| ≤ eta (C.D x)) (hc : epsilon (C.D x)/2 ≤ ‖z/C.exit x b-1‖ → |A.im| ≤ 20*A.re)
    (ha : a ∈ I) (ha₀ : a ≠ 0 → epsilon (C.D x)/2 ≤ ‖z/C.exit x b-1‖)
    (ha₁ : a ≠ 1 → z ∈ disk (C.exit x b) (C.D x)) :
    let v := (z-g C.X)/C.Y x * a
    (v ≠ 0 → v ∈ Complex.slitPlane) ∧ ‖v‖ ≤ C.roof x ∧ Directed (C.D x) v ∧ g C.X+C.Y x*v ∈ H := by
  let u := (z-g C.X)/C.Y x
  have hy := zero_lt_one.trans ho.Y_large
  have hy' := norm_pos_iff.mp hy
  have hn := norm_pos_iff.mp (hp.exit_norm.symm ▸ hy : 0 < ‖C.exit x b‖)
  have hx' : g C.X ∈ disk (C.exit x b) (C.D x) := hp.trap h hd hx ho
    (by rw [div_self h.nz.2, sub_self, norm_zero]; exact narrow_pos.le)
  have h₁ : ‖u*a‖ ≤ ‖u‖ := by
    rw [norm_mul, Complex.norm_real, norm_of_nonneg ha.1]; exact mul_le_of_le_one_right (norm_nonneg _) ha.2
  have h₂ : ‖u‖ ≤ C.roof x := by
    have ht : 10 ≤ ‖C.Y x‖ := by linarith [log_le_sub_one_of_pos hy, ho.lower, hD.big]
    have hh : ‖C.Y x‖ ≤ C.roof x := ho.B_large
    have hg : ‖g C.X‖ ≤ 2*‖C.Y x‖ := by
      have hw := hp.recenter h hd hx ho
      rw [norm_div, div_le_iff₀ hy] at hw
      have he' := norm_le_norm_sub_add (g C.X) (C.exit x b)
      rw [hp.exit_norm] at he'
      linarith [mul_le_of_le_one_left hy.le (show epsilon (C.D x)/1000 ≤ 1 by
        linarith [show epsilon (C.D x) ≤ 1 from exp_le_one_iff.mpr (by simp; positivity)])]
    unfold u; rw [norm_div, div_le_iff₀ hy]
    linarith [norm_sub_le z (g C.X), mul_le_mul_of_nonneg_left ht ho.pos.le]
  have h₃ : g C.X+C.Y x*(u*a) ∈ H := by
    rw [show u = _ from rfl, ← mul_assoc, mul_div_cancel₀ _ hy', mul_comm _ (a:ℂ), ← Complex.real_smul]
    by_cases h' : a = 1
    · simpa [h'] using hz
    exact hdisk ((convex_ball _ _).add_smul_sub_mem hx' (ha₁ h') ha)
  change (u*a ≠ 0 → _) ∧ _ ∧ _ ∧ _
  by_cases h' : a = 0
  · simp only [h', Complex.ofReal_zero, mul_zero] at h₃ ⊢
    exact ⟨fun h => (h rfl).elim, by rw [norm_zero]; exact ho.pos.le, fun he => by norm_num at he, h₃⟩
  have he' := ha₀ h'
  have hc' := hc he'
  rw [he, mul_div_cancel_left₀ _ hn] at he'
  have hb := bend hD (hp.rot.trans (sigma_eta hd)) (hp.recenter h hd hx ho) hi he' hc'
  have eq : b*(Complex.exp A-1)-(g C.X-C.exit x b)/C.Y x = u := by
    unfold u; rw [he, exit]; field_simp; ring
  rw [eq] at hb
  have ha' := lt_of_le_of_ne ha.1 (Ne.symm h')
  refine ⟨fun _ => Complex.mem_slitPlane_iff.mpr (.inl ?_), h₁.trans h₂, fun hlarge => ?_, h₃⟩
  · rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    exact mul_pos hb.1 ha'
  rw [Complex.log_im, Complex.arg_mul_ofReal _ ha', ← Complex.log_im]; exact hb.2 (hlarge.trans h₁)

theorem Perturb.path (hk : x.active) (hreq : C.demand x b H) : ∃ v, C.PathTo x g H v := by
  obtain ⟨q, E, heq, hdisk, γ, A, hγ, _, h₀, _, hH, h₁, hA⟩ := hreq.path hk
  have hy := zero_lt_one.trans ho.Y_large
  have hn : 0 < ‖C.exit x b‖ := by rwa [hp.exit_norm]
  have hε : 0 < epsilon (C.D x) := exp_pos _
  obtain ⟨hl, hu⟩ := h.endlog_span hd hx ho hk hD
  have ht : 2*‖C.Y x‖ ≤ exp (C.endlog x) := by
    rw [← log_le_iff_le_exp (by positivity), log_mul (by norm_num) hy.ne']
    linarith [ho.lower, hD.big, log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  obtain ⟨s, hs, hs'⟩ := halt hγ.norm (r := exp (C.endlog x))
    (by rw [h₀, hp.exit_norm]; linarith) (by rw [h₁, hp.exit_norm, ← heq, endlog, rpow_def_of_pos hy, mul_comm])
  let z := fun t => γ (t*s)
  let r := fun t => ‖z t/C.exit x b-1‖
  let a := fun t => max 0 (min 1 (4*r t/epsilon (C.D x)-2))
  let v := fun t => (z t-g C.X)/C.Y x * a t
  have hz : Continuous z := hγ.comp (continuous_id.mul continuous_const)
  have ha (t) : a t ∈ I := ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have ha₀ (t) (he : a t ≠ 0) : epsilon (C.D x)/2 ≤ r t := by
    by_contra! hh
    exact he (max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr ((div_le_iff₀ hε).mpr (by linarith)))))
  have ha₁ (t) (he : a t ≠ 1) : z t ∈ disk (C.exit x b) (C.D x) := by
    have hlt : r t < epsilon (C.D x) := by
      by_contra! hle
      apply he
      unfold a; rw [min_eq_left (by rw [le_sub_iff_add_le, le_div_iff₀ hε]; linarith), max_eq_right zero_le_one]
    unfold r at hlt
    rw [div_sub_one (norm_pos_iff.mp hn), norm_div, div_lt_iff₀ hn, mul_comm] at hlt
    exact mem_ball.mpr (by rw [dist_eq_norm]; exact hlt)
  have pt (t : I) := top_point h hd hx ho hp hD hdisk (hH (mem_range_self (t*s)))
    (show ‖z t‖ ≤ C.roof x by
      apply le_trans _ ((le_log_iff_exp_le ho.pos).mp hu)
      rcases lt_or_eq_of_le (show t ≤ 1 from t.property.2) with hlt | rfl
      · exact (hs' t hlt).le
      simpa [z] using hs.le) (hA (t*s)).1 (hA (t*s)).2.1 (hA (t*s)).2.2 (ha t) (ha₀ t) (ha₁ t)
  refine ⟨v, ?_, ?_, ?_, fun t => (pt t).1, fun t => (pt t).2.1, fun t => (pt t).2.2.1,
    fun t => (pt t).2.2.2⟩
  · unfold v a r; fun_prop
  · have h0 : r 0 = 0 := by simp [r, z, h₀, div_self (norm_pos_iff.mp hn)]
    have he : a 0 = 0 := by by_contra hh; linarith [ha₀ 0 hh]
    simp [v, he]
  have h1 : ‖z 1‖ = exp (C.endlog x) := by simpa [z] using hs
  have he : a 1 = 1 := by
    by_contra hh
    have hb := ha₁ 1 hh
    rw [disk, mem_ball, dist_eq_norm, hp.exit_norm] at hb
    have hi := norm_le_norm_sub_add (z 1) (C.exit x b)
    rw [hp.exit_norm] at hi
    linarith [mul_le_of_le_one_right hy.le (show epsilon (C.D x) ≤ 1 from exp_le_one_iff.mpr (by simp; positivity))]
  unfold v
  rw [he, Complex.ofReal_one, mul_one, mul_div_cancel₀ _ (norm_pos_iff.mp hy),
    add_sub_cancel, h1, log_exp]

end Trial
end Baker
