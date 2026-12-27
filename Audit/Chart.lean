module

public import Audit.Rectangle
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-! Both inverse charts use a large, explicit part P of the logarithm.
Only the residual is put on the principal sheet. The normalized chord
estimate controls its phase; the much smaller perturbation of the same
chord controls the difference between the two logarithms. -/

@[expose] public noncomputable section

open Real Set

namespace Baker

def chart (F P : ℂ → ℂ) (Z : ℂ) := P Z + Complex.log (F Z / Complex.exp (P Z))

variable {F P : ℂ → ℂ} {Z : ℂ}

theorem chart_deriv {d : ℂ} (hf : HasDerivAt F d Z) (hp : DifferentiableAt ℂ P Z)
    (hs : F Z / Complex.exp (P Z) ∈ Complex.slitPlane) :
    HasDerivAt (chart F P) (d / F Z) Z ∧ Complex.exp (chart F P Z) = F Z := by
  have hn : F Z ≠ 0 := fun he => Complex.slitPlane_ne_zero hs (by rw [he, zero_div])
  have he := Complex.exp_ne_zero (P Z)
  have h := hp.hasDerivAt.add ((hf.div hp.hasDerivAt.cexp he).clog hs)
  refine ⟨?_, ?_⟩
  · change HasDerivAt (chart F P) (deriv P Z +
      ((d*Complex.exp (P Z) - F Z*(Complex.exp (P Z)*deriv P Z)) / Complex.exp (P Z)^2) /
      (F Z/Complex.exp (P Z))) Z at h
    convert h using 1; field_simp; ring
  rw [chart, Complex.exp_add, Complex.exp_log (Complex.slitPlane_ne_zero hs), mul_div_cancel₀ _ he]

structure Residue (u : ℂ) : Prop where
  slit : u ∈ Complex.slitPlane
  angle : |(Complex.log u).im| ≤ 0.25

theorem Residue.of_scaled {u : ℂ} {J : ℝ} (hj : 0 < J) (hu : ‖u*J-1‖ ≤ 0.125) : Residue u := by
  have h := log_near_one hu (by norm_num)
  have hn := left_ne_zero_of_mul (Complex.slitPlane_ne_zero h.1)
  have hi := (Complex.abs_im_le_norm _).trans h.2
  rw [Complex.log_mul_ofReal J hj u hn, Complex.add_im, Complex.ofReal_im, zero_add] at hi
  refine ⟨Complex.mem_slitPlane_iff_arg.mpr ⟨?_, hn⟩, by linarith⟩
  rw [← Complex.log_im]; linarith [(abs_le.mp hi).2, two_le_pi]

theorem Residue.compare {u v : ℂ} {δ : ℝ} (hu : Residue u) (hv : Residue v)
    (he : ‖u/v-1‖ ≤ δ) (hd : δ ≤ 1/2) : ‖Complex.log u - Complex.log v‖ ≤ 2*δ := by
  have hi : |(Complex.log u - Complex.log v).im| ≤ 1/2 := by
    rw [Complex.sub_im, abs_le]
    constructor <;> linarith [abs_le.mp hu.angle, abs_le.mp hv.angle]
  rw [← Complex.log_exp (x := Complex.log u - Complex.log v) (by linarith [(abs_le.mp hi).1, two_le_pi])
    (by linarith [(abs_le.mp hi).2, two_le_pi]), Complex.exp_sub,
    Complex.exp_log (Complex.slitPlane_ne_zero hu.slit), Complex.exp_log (Complex.slitPlane_ne_zero hv.slit)]
  exact (log_near_one he hd).2

theorem norm_near {u : ℂ} {δ : ℝ} (hu : ‖u-1‖ ≤ δ) : 1-δ ≤ ‖u‖ ∧ ‖u‖ ≤ 1+δ := by
  have h := norm_sub_norm_le (1:ℂ) u
  have h' := norm_sub_norm_le u 1
  rw [norm_one, norm_sub_rev] at h; rw [norm_one] at h'; constructor <;> linarith

namespace Trial

def tilt (C : Trial) (x : Input) (a z : ℂ) := Pencil.tilt (C.pencil x a z)

structure Field (C : Trial) (x : Input) (a z A : ℂ) (J : ℝ) : Prop where
  large : 1e11 ≤ J
  start : ‖a‖ ≤ (C.out x 0 0).B
  finish : ‖z‖ ≤ (C.out x 0 0).B
  good : Pencil.Good (C.pencil x a z) (J/2)
  steer : ‖C.tilt x a z - J‖ ≤ 0.03*J
  scale : ‖C.Q' x z * (z-a) / A - 1‖ ≤ 0.001

variable {C : Trial} {x : Input} {a z A b : ℂ} {J : ℝ} {g : ℂ → ℂ}
  (h : C.Placed x) (hd : Large x.d) (hp : C.Perturb x g b) (f : C.Field x a z A J)

include hd in
theorem sigma_small : (C.out x 0 0).σ ≤ 1e-10 := by
  have hD : (x.d:ℝ) ≤ C.D x := Nat.cast_le.mpr (C.increases x)
  refine le_trans (below_narrow (s := (C.D x:ℝ) ^ (0.88:ℝ)) ?_) (by linarith [narrow_precise])
  exact le_trans (by linarith [hd.enormous] : 100001000 ≤ (x.d:ℝ) ^ (0.02:ℝ))
    ((rpow_le_rpow_of_exponent_le hd.one (by norm_num)).trans (rpow_le_rpow (by positivity) hD (by norm_num)))

include hd in
theorem delta_le_sigma : (C.out x 0 0).δ ≤ (C.out x 0 0).σ := by
  have hD : 1 ≤ (C.D x:ℝ) := hd.one.trans (Nat.cast_le.mpr (C.increases x))
  exact exp_le_exp.mpr (neg_le_neg ((rpow_le_self_of_one_le hD (by norm_num : (0.88:ℝ) ≤ 1)).trans
    (le_self_pow₀ hD (by norm_num : (4:ℕ) ≠ 0))))

include h hd hp f

theorem Perturb.field_estimate : Residue ((g z-g a)/A) ∧
    ‖deriv g z * (z-a) / (g z-g a) - C.tilt x a z‖ ≤ 10000000 ∧
    ‖(g z-g a)/(C.Q x z-C.Q x a) - 1‖ ≤ 100*(C.out x 0 0).σ := by
  let L := C.tilt x a z
  let H := fun (g : ℂ → ℂ) (b : ℂ) => (g z-g a)/(b*C.Q' x z*(z-a))*L
  have hj : 0 < J := by linarith [f.large]
  have hs := Complex.slitPlane_ne_zero (log_near_one f.scale (by norm_num)).1
  have hq := left_ne_zero_of_mul (show C.Q' x z * (z-a) ≠ 0 by intro e; simp [e] at hs)
  have hn : z-a ≠ 0 := by intro e; simp [e] at hs
  have hb := norm_pos_iff.mp (by rw [hp.unit]; norm_num : 0 < ‖b‖)
  have hl : L ≠ 0 := f.good.ne
  have ha : A ≠ 0 := by intro e; simp [e] at hs
  have he := hp.chord_estimate h f.good hq (sub_ne_zero.mp hn) f.start f.finish
  have he' := (Perturb.chord_estimate h (h.fits 0 0) f.good hq (sub_ne_zero.mp hn) f.start f.finish).1
  simp only [chord_one] at he he'
  have h1 : ‖H g b - 1‖ ≤ 600000/J := he.1.trans_eq (by ring)
  have h2 : ‖H (C.Q x) 1 - 1‖ ≤ 0.001 := he'.trans ((div_le_iff₀ (by positivity)).mpr (by linarith [f.large]))
  have h3 : ‖H g b - 1‖ ≤ 0.001 := h1.trans ((div_le_iff₀ hj).mpr (by linarith [f.large]))
  have hg : H g b ≠ 0 := Complex.slitPlane_ne_zero (log_near_one h3 (by norm_num)).1
  have hQ : H (C.Q x) 1 ≠ 0 := Complex.slitPlane_ne_zero (log_near_one h2 (by norm_num)).1
  have hgz : g z-g a ≠ 0 := by intro e; simp [H, e] at hg
  have hQz : C.Q x z-C.Q x a ≠ 0 := by intro e; simp [H, e] at hQ
  have hσ := hp.rot.trans (sigma_small hd)
  have hJ : ‖L / (J:ℂ) - 1‖ ≤ 0.03 := by
    rw [div_sub_one (Complex.ofReal_ne_zero.mpr hj.ne'), norm_div, Complex.norm_real,
      norm_of_nonneg hj.le, div_le_iff₀ hj]; exact f.steer
  refine ⟨Residue.of_scaled hj ?_, ?_, ?_⟩
  · have ht : ‖(J:ℂ)/L - 1‖ ≤ 0.04 := by
      rw [← inv_div, inv_eq_one_div, div_sub_one (div_ne_zero hl (Complex.ofReal_ne_zero.mpr hj.ne')),
        norm_div, norm_sub_rev, div_le_iff₀ (norm_pos_iff.mpr (div_ne_zero hl (Complex.ofReal_ne_zero.mpr hj.ne')))]
      linarith [(norm_near hJ).1]
    have hi := near_one (near_one (near_one hσ h3 (by norm_num)) f.scale (by norm_num)) ht (by norm_num)
    rw [show (g z-g a)/A*J = b * H g b * (C.Q' x z * (z-a)/A) * (J/L) by unfold H; field_simp]
    exact hi.trans (by norm_num)
  · obtain ⟨e, _, herr, eq⟩ := hp.err
    have hu : ‖e z‖ ≤ 1/J := by
      have hD : J/2 ≤ C.D x := by
        apply f.good.low.trans
        exact (Finset.sum_le_sum (fun i _ => sub_le_self (1:ℝ) (norm_nonneg
          (1 - C.pencil x a z i)))).trans (by simp)
      apply (herr _ f.finish).trans
      change exp (-((C.D x:ℝ)^4)) ≤ _
      rw [exp_neg, one_div]; apply inv_anti₀ hj
      nlinarith [add_one_le_exp ((C.D x:ℝ)^4), pow_le_pow_right₀ (show 1 ≤ (C.D x:ℝ) by
        linarith [f.large]) (by norm_num : (2:ℕ) ≤ 4), f.large]
    rw [eq, h.derivative]
    change ‖_ - L‖ ≤ _
    rw [show b*C.Q' x z*(1+e z)*(z-a)/(g z-g a)-L = (e z - (H g b-1))*L / H g b by
      unfold H; field_simp; ring, norm_div, div_le_iff₀ (norm_pos_iff.mpr hg), norm_mul]
    apply le_trans (mul_le_mul ((norm_sub_le _ _).trans (add_le_add hu h1)) f.good.high
      (norm_nonneg _) (by positivity))
    rw [show (1/J + 600000/J)*(10*(J/2)) = 3000005 by field_simp; ring]
    linarith [(norm_near h3).1]
  have hh : ‖H g b / H (C.Q x) 1 - 1‖ ≤ 20*(C.out x 0 0).σ := by
    rw [div_sub_one hQ, norm_div, div_le_iff₀ (norm_pos_iff.mpr hQ)]
    have ht := he.2
    rw [sub_mul] at ht
    apply ht.trans
    have hpos : 0 ≤ (C.out x 0 0).σ := (exp_pos _).le
    linarith [delta_le_sigma (C := C) hd, mul_le_mul_of_nonneg_left (norm_near h2).1 hpos]
  rw [show (g z-g a)/(C.Q x z-C.Q x a) = H g b / H (C.Q x) 1 * b by unfold H; field_simp]
  exact (near_one hh hp.rot (by linarith [sigma_small (C := C) hd])).trans (by linarith [norm_nonneg (b-1), hp.rot])

end Trial
end Baker
