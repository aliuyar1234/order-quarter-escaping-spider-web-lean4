module

public import Audit.Wing

/-! The target is expressed in units of Y rather than g(X), so the log
sheet chosen at the top is the same for Q and its perturbations. -/

@[expose] public noncomputable section

open Real Set

namespace Baker

def shift (Z : ℂ) := Complex.log (1+Complex.exp Z)

theorem shift_size {Z : ℂ} (hi : |Z.im| ≤ 0.005) : 0 ≤ (shift Z).re ∧ Z.re ≤ (shift Z).re ∧
    (Z.re ≤ 0 → (shift Z).re ≤ 1) := by
  have hh := (Complex.abs_re_le_norm _).trans (exp_direction hi)
  rw [Complex.sub_re, Complex.ofReal_re] at hh
  have hr : 0 ≤ (Complex.exp Z).re := by linarith [(abs_le.mp hh).1, exp_pos Z.re]
  have hl : 1 ≤ ‖1+Complex.exp Z‖ := by
    apply le_trans _ (Complex.re_le_norm _); rw [Complex.add_re, Complex.one_re]; linarith
  rw [shift, Complex.log_re]
  refine ⟨log_nonneg hl, (le_log_iff_exp_le (zero_lt_one.trans_le hl)).mpr ?_, fun hz => ?_⟩
  · rw [← Complex.norm_exp, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm,
      Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.one_re, Complex.one_im]; linarith
  apply (log_le_sub_one_of_pos (zero_lt_one.trans_le hl)).trans
  have hu := norm_add_le (1:ℂ) (Complex.exp Z)
  rw [norm_one, Complex.norm_exp] at hu; linarith [exp_le_one_iff.mpr hz]

namespace Trial

def baseLog (C : Trial) (x : Input) := Complex.log (C.Y x/C.K x)

def Pick (C : Trial) (x : Input) (g : ℂ → ℂ) (v s : ℂ) :=
  (v = 0 ∧ s = 0) ∨ (v ≠ 0 ∧ ∃ Z ∈ C.wing x, s = Complex.exp Z ∧
    C.outward x g Z = C.baseLog x + Complex.log v)

variable {C : Trial} {x : Input} {N : ℕ} {Z s v b : ℂ} {g : ℂ → ℂ} (h : C.Placed x)
  (hd : Large x.d) (hx : x.Legal N) (ho : C.Output x) (hp : C.Perturb x g b)

include h hd hx

theorem Placed.base_bounds : C.Y x/C.K x ∈ Complex.slitPlane ∧ |(C.baseLog x).re| ≤ 2*C.D x ∧
    |(C.baseLog x).im| ≤ 4 := by
  have hh := h.peak_size hd hx
  have hn := (exp_pos _).trans_le hh.1
  rw [baseLog, Complex.log_re, Complex.log_im]
  exact ⟨Complex.mem_slitPlane_iff.mpr (.inl ((exp_pos _).trans_le (h.peak_real hd hx).1)),
    abs_le.mpr ⟨by linarith [(le_log_iff_exp_le hn).mpr hh.1, (h.degree_bounds hd).1, h.p_big hd],
      by linarith [(log_le_iff_le_exp hn).mpr hh.2, (h.degree_bounds hd).1]⟩,
    (Complex.abs_arg_le_pi _).trans pi_le_four⟩

include ho hp

theorem Perturb.wing_lower (hz : Z ∈ C.wing x) :
    ((C.m:ℝ)+1)*Z.re - 2*C.D x ≤ (C.outward x g Z).re := by
  have hs : 0 ≤ log ‖1+Complex.exp Z‖ := by simpa only [shift, Complex.log_re] using (shift_size hz.2).1
  linarith [(abs_le.mp (hp.wing_size h hd hx ho hz)).1,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) (C.count x)) hs]

theorem Perturb.pick (hu : ‖v‖ ≤ (C.out x 0 0).B) : ∃ s, C.Pick x g v s := by
  by_cases hv : v = 0
  · exact ⟨0, Or.inl ⟨hv, rfl⟩⟩
  let w := C.baseLog x + Complex.log v
  let l := -(3*(C.D x:ℝ) + |w.re|)
  have hd' : 0 < (C.D x:ℝ) := by unfold D; positivity
  have h₀ : l ≤ 0 := neg_nonpos.mpr (by positivity)
  have h₁ : 100*(C.D x:ℝ) ≤ C.cap x := by linarith [ho.lower, ho.cap h hd]
  have h₂ := h.base_bounds hd hx
  have h₃ : |w.im| ≤ 8 := by
    rw [show w = _ from rfl, Complex.add_im]
    exact (abs_add_le _ _).trans (add_le_add h₂.2.2 ((Complex.log_im v ▸ Complex.abs_arg_le_pi v).trans
      pi_le_four) |>.trans (by norm_num))
  have h₄ : w.re ≤ 3*C.cap x := by
    rw [show w = _ from rfl, Complex.add_re, Complex.log_re]
    have hh := log_le_log (norm_pos_iff.mpr hv) hu
    unfold cap at *; linarith [(abs_le.mp h₂.2.1).2]
  have sub : rect l (C.cap x) 0.005 ⊆ C.wing x := fun _ hz => ⟨hz.1.2, hz.2⟩
  have hb := hp.wing_expands h hd hx ho
  have he : Expands (C.outward x g) (rect l (C.cap x) 0.005) (C.m/2) :=
    ⟨convex_rect _ _ _, hb.pos, fun z hz => hb.diff z (sub hz), fun z hz => hb.lower z (sub hz)⟩
  suffices ∃ Z ∈ rect l (C.cap x) 0.005, C.outward x g Z = w by
    obtain ⟨Z, hz, heq⟩ := this
    exact ⟨_, Or.inr ⟨hv, Z, sub hz, rfl, heq⟩⟩
  apply solve_rect he (by linarith) (by norm_num)
  · intro z hz hl
    have hh := (shift_size hz.2).2.2 (hl.le.trans h₀)
    rw [shift, Complex.log_re] at hh
    have h5 : (C.count x:ℝ) ≤ C.D x := Nat.cast_le.mpr (by rw [D_eq]; omega)
    have h6 : z.re + 3*C.D x ≤ w.re := by rw [hl]; unfold l; linarith [(abs_le.mp (le_refl |w.re|)).1]
    linarith [(abs_le.mp (hp.wing_size h hd hx ho (sub hz))).2,
      mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) (C.count x)) hh,
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) C.m) (hl.le.trans h₀)]
  · intro z hz hr
    apply le_trans _ (hp.wing_lower h hd hx ho (sub hz))
    rw [hr]; linarith [mul_le_mul_of_nonneg_right (h.m_large hd) (show 0 ≤ C.cap x by linarith)]
  intro t ht
  have hz : (t:ℂ) ∈ C.wing x := ⟨ht.2, by norm_num⟩
  have hi := (hp.wing_info h hd hx ho hz).res.angle
  have hr : (Complex.log (1+Complex.exp t)).im = 0 := by
    rw [← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_add,
      ← Complex.ofReal_log (by positivity), Complex.ofReal_im]
  refine ⟨C.m/2, ?_, hb.pos, fun z hz _ => hb.lower z (sub hz)⟩
  have hh := abs_sub_le (C.outward x g t).im 0 w.im
  rw [sub_zero, zero_sub, abs_neg] at hh
  refine hh.trans ?_
  simp only [outward, chart, Complex.add_im, eastPhase, Complex.mul_im, Complex.natCast_im,
    Complex.ofReal_im, hr, mul_zero, zero_mul, zero_add, add_zero] at hi ⊢
  linarith [h.m_large hd]

theorem Pick.apply (hv : C.Pick x g v s) : g (C.X * (1+s)) = g C.X + C.Y x * v ∧
    ‖C.X * (1+s)‖ < (C.out x 0 0).B := by
  rcases hv with ⟨rfl, rfl⟩ | ⟨hv, Z, hz, rfl, he⟩
  · simpa using (show ‖C.X‖ < (C.out x 0 0).B from
      lt_of_lt_of_le (by linarith [h.X_Y hd ho, norm_pos_iff.mpr h.nz.2]) ho.B_large)
  have hh := (hp.wing_info h hd hx ho hz).exp
  rw [he, Complex.exp_add, baseLog, Complex.exp_log (Complex.slitPlane_ne_zero (h.base_bounds hd hx).1),
    Complex.exp_log hv, div_mul_eq_mul_div, div_left_inj₀ (h.K_ne hd hx)] at hh
  exact ⟨by change g (C.east Z) = _; linear_combination -hh, h.east_in hd ho hz⟩

end Trial
end Baker
