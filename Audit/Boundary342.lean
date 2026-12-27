module

public import Audit.Return342
public import Audit.Normality
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-! A uniformly escaping boundary forces normality in the enclosed domain
in the presence of the unbounded connected set of recurrent visits.
It suffices to apply the maximum principle to one reciprocal. -/
public section
open Set Filter Topology

namespace Baker.Web

theorem interior_normal {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hnc : ¬ ∃ w, ∀ z, f z = w) {U : Set ℂ} (hU : IsConnected U)
    (hu : ¬ Bornology.IsBounded U)
    (hr : ∀ z ∈ U, ∀ N : ℕ, ∃ n ≥ N, ‖f^[n] z‖ ≤ 3)
    {V : Set ℂ} (ho : IsOpen V) (hb : Bornology.IsBounded V)
    (he : ∀ R : ℝ, ∃ N : ℕ, ∀ n ≥ N, ∀ z ∈ frontier V, R < ‖f^[n] z‖) :
    SphericalNormalOn f V := by
  have hop := (show AnalyticOnNhd ℂ f univ from fun z _ => hf.analyticAt z).is_constant_or_isOpenMap.resolve_left hnc
  have op (n : ℕ) : IsOpenMap (f^[n]) := by
    induction n with
    | zero => exact IsOpenMap.id
    | succ n ih => exact ih.comp hop
  have out (n : ℕ) (z : ℂ) (hz : z ∈ frontier V) : f^[n] z ∉ U := by
    intro hm
    obtain ⟨N,hN⟩ := he 3
    obtain ⟨j,hj,hj'⟩ := hr _ hm N
    rw [← Function.iterate_add_apply] at hj'
    exact (hN (j+n) (by omega) z hz).not_ge hj'
  obtain ⟨a,ha⟩ := hU.nonempty
  have avoids (n : ℕ) (z : ℂ) (hz : z ∈ closure V) : f^[n] z - a ≠ 0 := by
    intro hz'
    have hza := sub_eq_zero.mp hz'
    have hzt : z ∈ V := by
      by_contra hn
      exact out n z ⟨hz,by rwa [ho.interior_eq]⟩ (by rwa [hza])
    have hc := hb.isCompact_closure.image (hf.continuous.iterate n)
    have hcl : closure (f^[n] '' V) ⊆ f^[n] '' closure V :=
      closure_minimal (image_mono subset_closure) hc.isClosed
    apply hu
    apply hc.isBounded.subset
    apply Subset.trans _ (image_mono subset_closure : f^[n] '' V ⊆ f^[n] '' closure V)
    apply hU.isPreconnected.subset_of_closure_inter_subset (op n V ho) ⟨a,ha,z,hzt,hza⟩
    rintro y ⟨hy,hy'⟩
    obtain ⟨w,hw,rfl⟩ := hcl hy
    refine ⟨w,?_,rfl⟩
    by_contra hn
    exact out n w ⟨hw,by rwa [ho.interior_eq]⟩ hy'
  apply normalOn_of_escape hf.continuous ho
  intro x hx
  refine ⟨V,ho.mem_nhds hx,fun R => ?_⟩
  let L := |R| + ‖a‖ + 1
  have hl : 0 < L := by unfold L; positivity
  obtain ⟨N,hN⟩ := he (L+‖a‖)
  refine ⟨N,fun n hn z hz => ?_⟩
  let F := fun w : ℂ => (f^[n] w - a)⁻¹
  have hd : DiffContOnCl ℂ F V := by
    have hh : DifferentiableOn ℂ (fun w : ℂ => f^[n] w - a) (closure V) :=
      ((hf.iterate n).sub (differentiable_const _)).differentiableOn
    have hu' := hh.inv (avoids n)
    exact ⟨hu'.mono subset_closure, hu'.continuousOn⟩
  have hu' (w : ℂ) (hw : w ∈ frontier V) : ‖F w‖ ≤ L⁻¹ := by
    rw [show F w = _ from rfl,norm_inv]
    exact inv_anti₀ hl (by linarith [hN n hn w hw, norm_sub_norm_le (f^[n] w) a])
  have hm := Complex.norm_le_of_forall_mem_frontier_norm_le hb hd hu' (subset_closure hz)
  rw [show F z = _ from rfl, norm_inv,inv_le_inv₀ (norm_pos_iff.mpr (avoids n z (subset_closure hz))) hl] at hm
  unfold L at hm
  linarith [le_abs_self R,norm_sub_le (f^[n] z) a]

end Baker.Web
#print axioms Baker.Web.interior_normal
