module

public import Audit.Flat

/-! The two final iterates. `Landing` is just an estimate for g at the
model tube at time n. There are no assumptions on iterates in this file. -/

@[expose] public section

open Set Real Metric

namespace Baker.Trial

def Landing (C : Trial) (x : Input) (g : ℂ → ℂ) := ∀ z : ℂ,
  ‖z / x.model C.t x.n - 1‖ ≤ tube x.d → ‖g z / C.X - 1‖ ≤ narrow

variable {C : Trial} {x : Input} {N : ℕ} {g : ℂ → ℂ} {b : ℂ} {H : Set ℂ}
  (h : C.Placed x) (hd : Large x.d) (hx : x.Legal N) (hs : x.Scale (log C.R)) (ho : C.Output x)

theorem demand.disk (hD : C.demand x b H) : Baker.disk (C.exit x b) (C.D x) ⊆ H := by
  unfold Trial.demand at hD
  split at hD
  · exact hD.1
  split at hD
  · exact hD.1
  exact hD

include h hd hx hs ho

theorem Perturb.flight (hp : C.Perturb x g b) (hl : C.Landing x g)
    {z : ℂ} (hz : z ∈ disk (C.entrance x b) x.d) :
    g^[x.n + 2] z ∈ disk (C.exit x b) (C.D x) ∧ ∀ i ≤ x.n + 2, ‖x.y‖/2 ≤ ‖g^[i] z‖ := by
  have hi := hp.inner h hx hd ho
  have hv : ‖g^[x.n+1] z / C.X - 1‖ ≤ narrow := by
    rw [Function.iterate_succ_apply']
    exact hl _ (hi.orbit h hx hd hs le_rfl hz).1
  have he : g^[x.n + 2] z ∈ disk (C.exit x b) (C.D x) := by
    rw [Function.iterate_succ_apply']; exact hp.trap h hd hx ho hv
  refine ⟨he, fun i ht => ?_⟩
  rcases le_or_gt i x.n with hh | hh
  · exact (hi.orbit h hx hd hs hh hz).2
  have hX := h.y_X hd hx
  rcases show i = x.n + 1 ∨ i = x.n + 2 by omega with rfl | rfl
  · rw [div_sub_one h.nz.2, norm_div, div_le_iff₀ (norm_pos_iff.mpr h.nz.2)] at hv
    have hh := norm_sub_norm_le C.X (g^[x.n+1] z)
    rw [norm_sub_rev] at hh
    linarith [mul_le_mul_of_nonneg_right narrow_small (norm_nonneg C.X), norm_nonneg C.X]
  have hε : epsilon (C.D x) ≤ 1/100 := by
    apply small_exp
    exact le_trans (by linarith [hd.gap] : 100 ≤ (x.d:ℝ) ^ (0.01:ℝ))
      ((rpow_le_rpow (by positivity) (Nat.cast_le.mpr (C.increases x)) (by norm_num : (0:ℝ) ≤ 0.01)).trans
      (rpow_le_rpow_of_exponent_le (hd.one.trans (Nat.cast_le.mpr (C.increases x))) (by norm_num)))
  rw [disk, mem_ball, dist_eq_norm, hp.exit_norm] at he
  have hh := norm_sub_norm_le (C.exit x b) (g^[x.n+2] z)
  rw [norm_sub_rev, hp.exit_norm] at hh
  linarith [mul_le_mul_of_nonneg_left hε (norm_nonneg (C.Y x)), h.X_Y hd ho, norm_nonneg C.X]

theorem Perturb.works (hp : C.Perturb x g b) (hl : C.Landing x g)
    (hr : ∀ H, g ⁻¹' H ⊆ H → C.demand x b H → C.Route x H) : C.Works x g b := by
  refine ⟨fun _ hz => (hp.flight h hd hx hs ho hl hz).1,
    fun i ht _ hz => (hp.flight h hd hx hs ho hl hz).2 i ht, ?_⟩
  intro H hH hD
  refine hp.return_path h hx hd hs ho hH ?_ (hr H hH hD)
  exact fun _ hz => back hH (x.n+2) (hD.disk (hp.flight h hd hx hs ho hl hz).1)

end Baker.Trial

#print axioms Baker.Trial.Perturb.works
