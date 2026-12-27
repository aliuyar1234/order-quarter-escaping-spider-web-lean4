module

public import Audit.Joint

/-! Continuity through the branch point. Only the increment s is
continuous there, not its logarithm. -/

@[expose] public noncomputable section

open Real Set Filter Topology
open scoped unitInterval

namespace Baker

variable {x : Input} {N : ℕ} {b : ℂ} (hx : x.Legal N) (hd : Large x.d)

include hx hd

theorem Trial.Pick.ceiling {C : Trial} {g : ℂ → ℂ} {v u : ℂ}
    (h : C.Placed x) (ho : C.Output x) (hp : C.Perturb x g b) (hu : C.Pick x g v u)
    (hv : v ≠ 0) : ((C.m:ℝ)+1)*(Complex.log u).re ≤ 4*C.D x+Real.log ‖v‖ := by
  obtain ⟨hz, _, he⟩ := hu.log hv
  have hh := hp.wing_lower h hd hx ho hz
  rw [he, Complex.add_re, Complex.log_re v] at hh
  linarith [(abs_le.mp (h.base_bounds hd hx).2.1).2]

namespace Family

variable {T : Type*} [TopologicalSpace T] {s : T → I} {g : T → ℂ → ℂ} {v u : T → ℂ}
  (F : Family x) (hs : Continuous s) (hp : ∀ t, (F.trial (s t)).Perturb x (g t) b)
  (hg : ∀ f : T → ℂ, Continuous f → Continuous fun t => g t (f t))

include hs hp hg

theorem ceast {a : T} {Z : ℂ} (hz : Z ∈ (F.trial (s a)).wing x) :
    ContinuousAt (fun t => (F.trial (s t)).outward x (g t) Z) a := by
  have h := F.placed hx hd (s a)
  have hX : Continuous (fun t => (F.trial (s t)).X) := F.cX.comp hs
  have hQ := (hg _ (hX.mul_const (1+Complex.exp Z))).sub (hg _ hX)
  have hK := (F.cK hx hd).comp hs
  have hP : Continuous (fun t => (F.trial (s t)).eastPhase x Z) := by
    simp only [Trial.eastPhase, Trial.count, Trial.m, Trial.p, F.radius]; exact continuous_const
  exact hP.continuousAt.add (((hQ.continuousAt.div hK.continuousAt (h.K_ne hd hx)).div
    hP.continuousAt.cexp (Complex.exp_ne_zero _)).clog
    ((hp a).wing_info h hd hx (F.output hx hd (s a)) hz).res.slit)

theorem cpick (hv : Continuous v) (hu : ∀ t, (F.trial (s t)).Pick x (g t) (v t) (u t))
    (hl : ∀ t, v t ≠ 0 → v t ∈ Complex.slitPlane)
    (hb : ∀ t, ‖v t‖ ≤ (F.trial (s t)).roof x) : Continuous u := by
  let C := fun t => F.trial (s t)
  have h (t) := F.placed hx hd (s t)
  have ho (t) := F.output hx hd (s t)
  have hc (t) := (hu t).ceiling hx hd (h t) (ho t) (hp t)
  apply continuous_iff_continuousAt.mpr
  intro a
  by_cases ha : v a = 0
  · have he := hu a
    rw [ha] at he
    apply Metric.continuousAt_iff'.mpr
    intro ε hε
    let r := ((↑(C a).m:ℝ)+1)*log ε - 4*(C a).D x
    have hr : ‖v a‖ < exp r := by rw [ha, norm_zero]; exact exp_pos _
    filter_upwards [hv.norm.continuousAt.eventually_lt continuousAt_const hr] with t ht
    rw [he.zero, dist_zero_right]
    by_cases he' : v t = 0
    · have hz := hu t; rw [he'] at hz; rwa [hz.zero, norm_zero]
    have hw := (log_lt_iff_lt_exp (norm_pos_iff.mpr he')).mpr ht
    rw [← ((hu t).log he').2.1, Complex.norm_exp, ← lt_log_iff_exp_lt hε]
    apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ (↑(C t).m:ℝ)+1)
    apply (hc t he').trans_lt
    simp only [r, C, Trial.D, Trial.m, Trial.p, F.radius] at hw ⊢
    linarith
  let Z := fun t => Complex.log (u t)
  let w := fun t => (C t).baseLog x + Complex.log (v t)
  obtain ⟨hz, _, he⟩ := (hu a).log ha
  have ha' : (Z a).re < (C a).cap x := by
    apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ (↑(C a).m:ℝ)+1)
    apply (hc a ha).trans_lt
    have h₁ : 100*(↑((C a).D x):ℝ) ≤ (C a).cap x := by
      linarith [(ho a).lower, (ho a).cap (h a) hd]
    have h₂ : log ‖v a‖ ≤ 2*(C a).cap x := by
      rw [Trial.cap, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]; exact log_le_log (norm_pos_iff.mpr ha) (hb a)
    have h₃ : 0 < (C a).cap x := by linarith [(h a).lab hd]
    linarith [mul_le_mul_of_nonneg_right ((h a).m_large hd) h₃.le]
  have hw : ContinuousAt w a := ((F.cbase hx hd).comp hs).continuousAt.add
    (hv.continuousAt.clog (hl a ha))
  have hu' : ContinuousAt Z a := by
    apply Metric.continuousAt_iff'.mpr
    intro ε hε
    have hh := (hw.sub (F.ceast hx hd hs hp hg hz)).norm
    have ht : ‖w a-(C a).outward x (g a) (Z a)‖ < ε := by
      unfold w Z C; rw [he, sub_self, norm_zero]; exact hε
    filter_upwards [hv.continuousAt.eventually_ne ha, hh.eventually_lt continuousAt_const ht,
      continuousAt_const.eventually_lt ((F.ccap hx hd).comp hs).continuousAt ha'] with t hn ht' hr
    obtain ⟨hz', _, he'⟩ := (hu t).log hn
    have h₀ : Z a ∈ (C t).wing x := ⟨hr.le, hz.2⟩
    have h₁ := ((hp t).wing_expands (h t) hd hx (ho t)).bound h₀ hz'
    rw [he'] at h₁
    rw [dist_eq_norm]
    exact lt_of_le_of_lt ((le_mul_of_one_le_left (norm_nonneg _) (by linarith [(h t).m_large hd])).trans h₁) ht'
  apply hu'.cexp.congr
  filter_upwards [hv.continuousAt.eventually_ne ha] with t ht
  exact ((hu t).log ht).2.1

end Family
end Baker
