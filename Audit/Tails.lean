module

public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
The future factors, including the separate product of scalar rotations.
Only bounds on one new factor and the change in the error budget are needed.
-/

@[expose] public section

open Filter Topology Set

namespace Baker

noncomputable def tail (F : ℕ → ℂ → ℂ) (i : ℕ) (z : ℂ) := ∏' j : ℕ, F (j+i) z

structure SmallFactors (B δ : ℕ → ℝ) (F : ℕ → ℂ → ℂ) : Prop where
  entire : ∀ i, Differentiable ℂ (F i)
  large : ∀ i : ℕ, (i : ℝ) ≤ B i
  grow : Monotone B
  size : ∀ i, 0 ≤ δ i ∧ δ i ≤ 1
  decay : ∀ i, δ (i+1) ≤ δ i / 2
  small : ∀ i z, ‖z‖ ≤ B i → ‖F i z - 1‖ ≤ δ i / 4

namespace SmallFactors

variable {B δ : ℕ → ℝ} {F : ℕ → ℂ → ℂ} (h : SmallFactors B δ F)

include h

private theorem budget (i n : ℕ) : δ (n+i) ≤ δ i * (1/2 : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_add, pow_succ]
    linarith [h.decay (n+i)]

theorem limit (i : ℕ) : TendstoLocallyUniformly
    (fun n z => ∏ j ∈ Finset.range n, F (j+i) z) (tail F i) atTop := by
  apply tendstoLocallyUniformly_iff_forall_isCompact.mpr
  intro K hK
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  have major : ∀ᶠ n : ℕ in atTop, ∀ z ∈ K, ‖F (n+i) z - 1‖ ≤ (1/2 : ℝ) ^ n := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop R)] with n hn z hz
    have hi : ‖z‖ ≤ B (n+i) :=
      ((hR z hz).trans hn).trans ((h.large n).trans (h.grow (Nat.le_add_right _ _)))
    have he := (h.budget i n).trans (mul_le_of_le_one_left (by positivity) (h.size i).2)
    linarith [h.small _ _ hi, (h.size (n+i)).1]
  have hp := Summable.hasProdUniformlyOn_nat_one_add
    (f := fun n z => F (n+i) z - 1) hK hasSum_geometric_two.summable major
    (fun n => ((h.entire _).continuous.sub continuous_const).continuousOn)
  unfold tail
  simpa only [add_comm (1 : ℂ), sub_add_cancel] using hp.tendstoUniformlyOn_finsetRange

theorem differentiable (i : ℕ) : Differentiable ℂ (tail F i) := by
  apply differentiableOn_univ.mp
  apply (tendstoLocallyUniformlyOn_univ.mpr (h.limit i)).differentiableOn _ isOpen_univ
  filter_upwards with n
  exact DifferentiableOn.fun_finsetProd (fun j _ => (h.entire (j+i)).differentiableOn)

theorem point (i : ℕ) (z : ℂ) : Tendsto
    (fun n => ∏ j ∈ Finset.range n, F (j+i) z) atTop (𝓝 (tail F i z)) :=
  (tendstoLocallyUniformlyOn_univ.mpr (h.limit i)).tendsto_at (mem_univ z)

theorem shift (i : ℕ) (z : ℂ) : tail F i z = tail F (i+1) z * F i z := by
  refine tendsto_nhds_unique ((h.point i z).comp (tendsto_add_atTop_nat 1))
    (((h.point (i+1) z).mul_const (F i z)).congr ?_)
  intro n
  simp only [Function.comp_apply, Finset.prod_range_succ', zero_add, add_assoc, add_comm 1 i]

theorem close (i : ℕ) (z : ℂ) (hz : ‖z‖ ≤ B i) : ‖tail F i z - 1‖ ≤ δ i := by
  apply le_of_tendsto ((h.point i z).sub_const 1).norm
  filter_upwards with n
  have hs : ∑ j ∈ Finset.range n, ‖F (j+i) z - 1‖ ≤ δ i / 2 := by
    calc
      _ ≤ ∑ j ∈ Finset.range n, δ i * (1/2 : ℝ) ^ j / 4 := by
        apply Finset.sum_le_sum
        intro j _
        apply (h.small _ _ (hz.trans (h.grow (Nat.le_add_left i j)))).trans
        exact div_le_div_of_nonneg_right (h.budget i j) (by norm_num)
      _ ≤ _ := by
        rw [← Finset.sum_div, ← Finset.mul_sum]
        linarith [mul_le_mul_of_nonneg_left (sum_geometric_two_le n) (h.size i).1]
  have hp0 : 0 ≤ δ i / 2 := by linarith [(h.size i).1]
  have he : |δ i / 2| ≤ 1 := by rw [abs_of_nonneg hp0]; linarith [(h.size i).2]
  have hp := (Finset.range n).norm_prod_one_add_sub_one_le (fun j => F (j+i) z - 1)
  simp only [add_comm (1 : ℂ), sub_add_cancel] at hp
  apply hp.trans
  have hh := (abs_le.mp (Real.abs_exp_sub_one_le he)).2
  rw [abs_of_nonneg hp0] at hh
  linarith [Real.exp_le_exp.mpr hs]

end SmallFactors
end Baker
