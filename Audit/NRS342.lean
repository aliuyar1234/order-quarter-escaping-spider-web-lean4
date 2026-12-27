module

public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.MonotoneConvergence

/-! No regularity assumption on maximum modulus is needed. If the increasing
iterated radii had finite supremum, test on one fixed maximizing direction
at that radius and use continuity on that single ray. -/

public section
open Real Set Filter Topology
namespace Baker.Web

theorem quite_escapes {f : ℂ → ℂ} (hf : Continuous f) {z : ℂ}
    (h : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
        let μ := fun r : ℝ => (sSup ((fun w => ‖f w‖) '' {w : ℂ | ‖w‖ = r})) ^ ε
        ∃ R : ℝ, 0 < R ∧ (∀ r ≥ R, r < μ r) ∧
          ∃ L : ℕ, ∀ n : ℕ, μ^[n] R ≤ ‖f^[n+L] z‖) :
    Tendsto (fun n : ℕ => ‖f^[n] z‖) atTop atTop := by
  obtain ⟨ε,hε,_,R,hR,hr,L,hL⟩ := h
  let M := fun r : ℝ => sSup ((fun w => ‖f w‖) '' {w : ℂ | ‖w‖ = r})
  let μ := fun r : ℝ => (M r)^ε
  let a := fun n : ℕ => μ^[n] R
  change ∀ r ≥ R, r < μ r at hr
  change ∀ n, a n ≤ ‖f^[n+L] z‖ at hL
  have step (n : ℕ) : a (n+1) = μ (a n) := Function.iterate_succ_apply' _ _ _
  have low (n : ℕ) : R ≤ a n := by
    induction n with
    | zero => exact le_rfl
    | succ n ih => rw [step]; exact ih.trans (hr _ ih).le
  have hm : Monotone a :=
    monotone_nat_of_le_succ (fun n => (hr _ (low n)).le.trans_eq (step n).symm)
  have attained (r : ℝ) (hr : 0 < r) :
      IsGreatest ((fun w => ‖f w‖) '' {w : ℂ | ‖w‖ = r}) (M r) := by
    unfold M
    rw [show {w : ℂ | ‖w‖ = r} = Metric.sphere (0:ℂ) r by ext; simp]
    exact ((isCompact_sphere (0:ℂ) r).image hf.norm).isGreatest_sSup
      ((NormedSpace.sphere_nonempty.mpr hr.le).image _)
  have hup : ¬ BddAbove (range a) := by
    intro hb
    let s := ⨆ n, a n
    have hu (n : ℕ) : a n ≤ s := le_ciSup hb n
    have hs : R ≤ s := (low 0).trans (hu 0)
    have hsp := hR.trans_le hs
    obtain ⟨w,hw,hmax⟩ := (attained s hsp).1
    change ‖w‖ = s at hw
    change ‖f w‖ = M s at hmax
    let F := fun r : ℝ => ‖f ((↑(r/s):ℂ)*w)‖ ^ ε
    have hc : Continuous F :=
      (Real.continuous_rpow_const hε.le).comp (by fun_prop)
    have ht : Tendsto (fun n => F (a n)) atTop (𝓝 (F s)) :=
      (hc.tendsto s).comp (tendsto_atTop_ciSup hm hb)
    have he : F s = μ s := by simp only [F,μ,Complex.ofReal_one,one_mul,div_self hsp.ne',hmax]
    apply (hr s hs).not_ge
    rw [← he]
    apply le_of_tendsto ht
    filter_upwards with n
    have hp := hR.trans_le (low n)
    have hrad : ‖(↑(a n/s):ℂ)*w‖ = a n := by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity),hw,div_mul_cancel₀ _ hsp.ne']
    have hv : ‖f ((↑(a n/s):ℂ)*w)‖ ≤ M (a n) :=
      (attained (a n) hp).2 ⟨_,hrad,rfl⟩
    exact (rpow_le_rpow (norm_nonneg _) hv hε.le).trans ((step n).symm.trans_le (hu (n+1)))
  refine tendsto_atTop.mpr fun b => ?_
  obtain ⟨n,hn⟩ : ∃ n, b < a n := by
    by_contra! hle
    exact hup ⟨b,by rintro _ ⟨j,rfl⟩; exact hle j⟩
  apply eventually_atTop.mpr
  refine ⟨n+L,fun m hmn => ?_⟩
  have h1 := (hm (show n ≤ m-L by omega)).trans (hL (m-L))
  rw [Nat.sub_add_cancel (by omega)] at h1
  exact hn.le.trans h1

end Baker.Web
#print axioms Baker.Web.quite_escapes
