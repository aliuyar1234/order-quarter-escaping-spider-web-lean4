module

public import Audit.Slope

/-! A trail records the outward lift and j regular lifts by their exact
log equations. All phases are referred to -h. -/

@[expose] public noncomputable section

open Real Set
open scoped unitInterval

namespace Baker

namespace Trial

def Trail (C : Trial) (x : Input) (g : ℂ → ℂ) (v : ℂ) : ℕ → ℂ → Prop
  | 0, Z => ∃ s, C.Pick x g v s ∧ Z = C.loc C.X + Complex.log (1+s)
  | j+1, Z => ∃ W, C.Rung x g Z W ∧ C.Trail x g v j W

variable {C : Trial} {x : Input} {N : ℕ} {Z U v b : ℂ} {g : ℂ → ℂ}
  (h : C.Placed x)

theorem Trail.origin (hz : C.Trail x g 0 0 Z) : Z = C.loc C.X := by
  obtain ⟨s, hs, rfl⟩ := hz
  simp [hs.zero]

theorem Trail.first_cone (hz : C.Trail x g v 0 Z) (hu : C.Trail x g 0 0 U) :
    |(Z-U).im| ≤ 0.01*(Z-U).re := by
  obtain ⟨s, hs, rfl⟩ := hz
  rw [hu.origin, add_sub_cancel_left]; exact hs.cone.2.2

theorem west_add (C : Trial) (Z W : ℂ) : C.west (Z+W) = C.west Z * Complex.exp W := by
  rw [west, west, Complex.exp_add, mul_assoc]

include h in
theorem Trail.first (hd : Large x.d) (hx : x.Legal N) (ho : C.Output x) (hp : C.Perturb x g b)
    (hz : C.Trail x g v 0 Z) : g (C.west Z) = g C.X + C.Y x*v ∧
      log ‖C.X‖ ≤ C.alt Z ∧ C.alt Z < log (C.roof x) := by
  obtain ⟨s, hs, rfl⟩ := hz
  have hw := C.west_add (C.loc C.X) (Complex.log (1+s))
  rw [h.unloc h.nz.2, Complex.exp_log (Complex.slitPlane_ne_zero hs.cone.1)] at hw
  obtain ⟨he, hb⟩ := hs.apply h hd hx ho hp
  refine ⟨hw.symm ▸ he, ?_, ?_⟩
  · rw [alt, Complex.add_re, h.loc_re h.nz.2]; linarith [hs.cone.2.2, abs_nonneg (Complex.log (1+s)).im]
  rw [alt, ← h.west_log, hw]
  exact log_lt_log (norm_pos_iff.mpr (mul_ne_zero h.nz.2 (Complex.slitPlane_ne_zero hs.cone.1))) hb

end Trial

namespace Family

variable {x : Input} {N j : ℕ} {Z U b v : ℂ} {g : ℂ → ℂ} (hx : x.Legal N) (hd : Large x.d)
  (F : Family x) (s : I) (hp : (F.trial s).Perturb x g b)

include hx hd

theorem trail_angle (hz : (F.trial s).Trail x g v j Z) : |Z.im| ≤ 1 := by
  cases j with
  | zero =>
    obtain ⟨u, hu, rfl⟩ := hz
    have hf : |x.φ| ≤ 0.7 := by unfold Input.φ; split <;> norm_num
    rw [Complex.add_im, abs_le]
    constructor <;> linarith [abs_le.mp (F.X_angle hx hd s), abs_le.mp hu.cone.2.1, abs_le.mp hf]
  | succ j =>
    obtain ⟨_, hh, _⟩ := hz
    exact hh.1.2.trans (by norm_num)

theorem bottom_angle (hz : (F.trial s).Trail x g v x.q Z) : |Z.im| ≤ 0.02 := by
  by_cases hq : x.q = 0
  · rw [hq] at hz
    obtain ⟨u, hu, rfl⟩ := hz
    have hh := F.X_angle hx hd s
    rw [Input.φ, ite_eq_right (by omega), sub_zero] at hh
    rw [Complex.add_im]; exact (abs_add_le _ _).trans (by linarith [hu.cone.2.1])
  rw [show x.q = x.q-1+1 by omega] at hz
  obtain ⟨_, hh, _⟩ := hz
  exact hh.1.2.trans (by norm_num)

include hp

theorem trail_start (hj : j ≤ x.q) (hz : (F.trial s).Trail x g 0 j Z) :
    ‖Z-(F.trial s).mark x (x.n+1-j)‖ ≤ epsilon x.d/2 := by
  induction j generalizing Z with
  | zero =>
    rw [Nat.sub_zero, F.last_mark, hz.origin, sub_self, norm_zero]
    exact (half_pos (exp_pos _)).le
  | succ j ih =>
    obtain ⟨W, hw, hh⟩ := hz
    have hj' : j ≤ x.n := by unfold Input.n; omega
    apply F.close_rung hx hd s (by unfold Input.n; omega) (by omega) hp hw
    rw [show x.n+1-(j+1)+1 = x.n+1-j by omega]; exact ih (by omega) hh

theorem trail_low (hj : j ≤ x.q) (hz : (F.trial s).Trail x g 0 j Z) :
    2*x.d*x.L < (F.trial s).alt Z := by
  have h := F.placed hx hd s
  cases j with
  | zero => rw [hz.origin, Trial.alt, h.loc_re h.nz.2]; linarith [h.logX, h.floor_low hd hx, h.r_large hd]
  | succ j =>
    have hh := (Complex.abs_re_le_norm _).trans (F.trail_start hx hd s hp hj hz)
    have hl := (F.mark_range hx hd s (by unfold Input.n; omega)
      (show x.n+1-(j+1) ≤ x.n by omega)).1
    rw [Complex.sub_re] at hh
    unfold Trial.alt at hl ⊢
    linarith [abs_le.mp hh, Input.Legal.eps_tube hd, Input.Legal.tube_small hd,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) x.d) hx.L_pos.le]

theorem bottom_entry (hz : (F.trial s).Trail x g 0 x.q Z) :
    ∃ a, (F.trial s).Entry x g a ∧ g a = (F.trial s).west Z := by
  let C := F.trial s
  have h := F.placed hx hd s
  have hh := F.trail_start hx hd s hp le_rfl hz
  rw [show x.n+1-x.q = x.k+1 by unfold Input.n; omega] at hh
  obtain ⟨w, hw, he⟩ := F.next_error hx hd s
  have hu : ‖w + (Z - C.mark x (x.k+1))‖ ≤ epsilon x.d := (norm_add_le _ _).trans (by linarith)
  obtain ⟨a, ha, hg⟩ := F.enter hx hd s hp hu
  refine ⟨a, ha, hg.trans ?_⟩
  rw [Complex.exp_add, ← mul_assoc, ← he]
  have ht : C.start x (x.k+1) = C.west (C.mark x (x.k+1)) :=
    (h.unloc (F.start_ne hx hd s (by unfold Input.n; omega))).symm
  rw [ht, ← C.west_add, add_sub_cancel]

end Family
end Baker
