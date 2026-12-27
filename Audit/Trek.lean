module

public import Audit.Chain

/-! A single coarse turn at n is harmless. At earlier points either the
displacement is already long or the whole chord is in the inner region. -/

@[expose] public noncomputable section

open Real Set
open scoped unitInterval

namespace Baker

variable {x : Input} {N j : ℕ} {Z U b v : ℂ} {g : ℂ → ℂ}

theorem Input.fine_range (hd : Large x.d) : 0 ≤ x.fine ∧ x.fine ≤ 0.05 := by
  rw [fine]; exact ⟨by positivity, (div_le_iff₀ (zero_lt_one.trans_le hd.one)).mpr (by linarith [hd.trillion])⟩

namespace Family

variable (hx : x.Legal N) (hd : Large x.d) (F : Family x) (s : I) (hp : (F.trial s).Perturb x g b)

include hx hd hp

theorem trail_cone (hj : j ≤ x.q) (hu : (F.trial s).Trail x g 0 j U)
    (hz : (F.trial s).Trail x g v j Z) : |(Z-U).im| ≤ (0.15+2*j*x.fine)*(Z-U).re := by
  let C := F.trial s
  have h := F.placed hx hd s
  have hf := Input.fine_range hd
  induction j generalizing U Z with
  | zero =>
    rw [Nat.cast_zero, mul_zero, zero_mul, add_zero]
    linarith [hz.first_cone hu, abs_nonneg (Z-U).im]
  | succ j ih =>
    have h₀ := (Complex.abs_re_le_norm _).trans (F.trail_start hx hd s hp hj hu)
    obtain ⟨V, hu, hv⟩ := hu
    obtain ⟨W, hz, hw⟩ := hz
    have hc := F.long hx hd s (by omega)
    have he := hc.expands h hd hx hp
    have eq : C.regular x g Z-C.regular x g U = W-V := by rw [hz.2, hu.2, add_sub_add_left_eq_sub]
    have hd' : 10 ≤ (x.d:ℝ)/2 := by linarith [hd.big]
    rw [Nat.cast_add, Nat.cast_one]
    by_cases first : j = 0
    · subst j
      have hi := he.oriented hd' (by norm_num : (0:ℝ) ≤ 0.05) le_rfl
        (fun _ hZ => (hc.info h hd hx hp hZ).angle) hu.1 hz.1 (by norm_num : (0:ℝ) < 0.01)
        (by norm_num) (by rw [eq]; exact hw.first_cone hv)
      exact hi.trans (mul_le_mul_of_nonneg_right (by rw [Nat.cast_zero]; linarith [hf.1])
        (by linarith [abs_nonneg (Z-U).im]))
    by_cases large : 1 ≤ (Z-U).re
    · have ha : |(Z-U).im| ≤ 0.01 := by
        rw [Complex.sub_im]; exact (abs_sub _ _).trans (by linarith [hz.1.2, hu.1.2])
      have hp : 0 ≤ 2*((j:ℝ)+1)*x.fine := by have := hf.1; positivity
      linarith [mul_nonneg hp (zero_le_one.trans large)]
    have hl : x.n+1-(j+1) < x.n := by unfold Input.n; omega
    have hb := (abs_le.mp (F.mark_alt hx hd s hl.le)).2
    rw [Complex.sub_re] at h₀ large
    rw [Trial.alt] at hb
    have h₁ : U.re ≤ -0.5*log C.R-1 := by
      linarith [((F.scaled s).before hx hd hl), h.r_large hd, abs_le.mp h₀,
        Input.Legal.eps_tube hd, Input.Legal.tube_small hd]
    let S := C.strip x ∩ {a : ℂ | a.re ≤ -0.5*log C.R}
    have hh := he.sub (show Convex ℝ S from he.cv.inter (convex_halfSpace_re_le _)) inter_subset_left
    have ha := hx.fine hd (show j ≤ x.q+1 by omega)
    have hb' := ih (by omega) hv hw
    rw [← eq] at hb'
    have hc' := hh.oriented hd' hf.1 hf.2 (fun _ hZ => hc.fine h hd hx hp hZ.1 (.inl hZ.2))
      (show U ∈ S from ⟨hu.1, by change U.re ≤ _; linarith⟩)
      (show Z ∈ S from ⟨hz.1, by change Z.re ≤ _; linarith⟩)
      (by have := hf.1; positivity) (by linarith) hb'
    exact hc'.trans_eq (by ring)

theorem trail_zero (hj : j ≤ x.q) : ∃ U, (F.trial s).Trail x g 0 j U ∧ (F.trial s).Admit x U := by
  let C := F.trial s
  have h := F.placed hx hd s
  have ho := F.output hx hd s
  induction j with
  | zero =>
    have hu : C.Trail x g 0 0 (C.loc C.X) := ⟨0, .inl ⟨rfl,rfl⟩, by simp⟩
    exact ⟨_, hu, F.trail_low hx hd s hp hj hu, (hu.first h hd hx ho hp).2.2, F.trail_angle hx hd s hu⟩
  | succ j ih =>
    obtain ⟨W, hw, ha⟩ := ih (by omega)
    have hc := F.long hx hd s (by omega)
    obtain ⟨Z, hz⟩ := hc.rung h hd hx ho hp (F.pole_angle hx hd s).2 ha
    have ht : C.Trail x g 0 (j+1) Z := ⟨W, hz, hw⟩
    exact ⟨Z, ht, F.trail_low hx hd s hp hj ht, hz.below h hd hx ho hp hc ha, F.trail_angle hx hd s ht⟩

theorem trail_admissible (hj : j ≤ x.q) (hz : (F.trial s).Trail x g v j Z) :
    (F.trial s).Admit x Z := by
  have h := F.placed hx hd s
  have ho := F.output hx hd s
  suffices low : ∀ j ≤ x.q, ∀ Z, (F.trial s).Trail x g v j Z → 2*x.d*x.L < (F.trial s).alt Z by
    induction j generalizing Z with
    | zero => exact ⟨low _ hj Z hz, (hz.first h hd hx ho hp).2.2, F.trail_angle hx hd s hz⟩
    | succ j ih =>
      refine ⟨low _ hj Z hz, ?_, F.trail_angle hx hd s hz⟩
      obtain ⟨W, hZ, hw⟩ := hz
      exact hZ.below h hd hx ho hp (F.long hx hd s (by omega)) (ih (by omega) hw)
  · intro j hj Z hz
    obtain ⟨U, hu, hl⟩ := F.trail_zero hx hd s hp hj
    have hh := F.trail_cone hx hd s hp hj hu hz
    have h₀ := (Input.fine_range hd).1
    have ht := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans hh)
      (by positivity : 0 < 0.15+2*j*x.fine)
    rw [Complex.sub_re] at ht
    exact hl.1.trans_le (add_le_add_right (sub_nonneg.mp ht) _)

end Family
end Baker
