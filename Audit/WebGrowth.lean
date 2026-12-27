module

public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.EReal.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
An order computation for primitives of genus-zero products. The lower estimate
uses the maximum principle on the finite products with one factor removed.
-/

@[expose] public section

open Set Filter Metric Topology Real

namespace Baker.Web

noncomputable def maxModulus (f : ℂ → ℂ) (r : ℝ) : ℝ :=
  sSup ((fun z => ‖f z‖) '' sphere (0 : ℂ) r)

/-- Take the limsup in the extended reals so that the strict upper bound
also excludes infinite order. The quotient itself is real. -/
noncomputable def order (f : ℂ → ℂ) : EReal :=
  limsup (fun r => (↑(log (log (maxModulus f r)) / log r) : EReal)) atTop

noncomputable def lowerOrder (f : ℂ → ℂ) : EReal :=
  liminf (fun r => (↑(log (log (maxModulus f r)) / log r) : EReal)) atTop

/-- List `h₀, X₀, h₁, X₁, ...` as `root` and the corresponding exponents
as `mult`. Truncate after each complete group of four. The total phase belongs to `a`. -/
structure ProductData (f : ℂ → ℂ) where
  a : ℂ
  d : ℕ
  root : ℕ → ℂ
  mult : ℕ → ℕ
  nz : ∀ i, root i ≠ 0
  conv : TendstoLocallyUniformly
    (fun n z => a * z ^ d * ∏ i ∈ Finset.range (4*n), (1 - z / root i) ^ mult i) (deriv f) atTop
  sum : ∀ τ : ℝ, 1/4 < τ → τ < 1 → Summable (fun i => (mult i : ℝ) / ‖root i‖ ^ τ)
  spikes : ∀ B : ℝ, ∃ i, B ≤ ‖root i‖ ∧ ‖root i‖ ^ (1/4 : ℝ) ≤ 2 * (mult i : ℝ)

namespace ProductData

variable {f : ℂ → ℂ} (P : ProductData f)

private theorem pointwise (z : ℂ) : Tendsto
    (fun n => P.a * z ^ P.d * ∏ i ∈ Finset.range (4*n), (1 - z / P.root i) ^ P.mult i)
    atTop (𝓝 (deriv f z)) :=
  (tendstoLocallyUniformly_iff_forall_isCompact.mp P.conv {z} isCompact_singleton).tendsto_at
    (mem_singleton z)

private theorem spike (B : ℝ) : ∃ i, B ≤ ‖P.root i‖ ∧
    ‖P.root i‖ ^ (1/4 : ℝ) ≤ 2 * (P.mult i : ℝ) ∧ 0 < P.mult i := by
  obtain ⟨i, hi, h⟩ := P.spikes B
  have hp := Real.rpow_pos_of_pos (norm_pos_iff.mpr (P.nz i)) (1/4)
  refine ⟨i, hi, h, ?_⟩
  exact_mod_cast (show 0 < (P.mult i : ℝ) by linarith)

include P in
theorem transcendental (h1 : 1 ≤ ‖deriv f 1‖) :
    ¬ ∃ p : Polynomial ℂ, ∀ z, f z = p.eval z := by
  rintro ⟨p, hp⟩
  have he (z : ℂ) : deriv f z = p.derivative.eval z := by
    rw [funext hp]; exact p.deriv
  have hn : p.derivative ≠ 0 := by
    intro h
    norm_num [he, h] at h1
  obtain ⟨B, hB⟩ := (Polynomial.finite_setOfPred_isRoot hn).isBounded.exists_norm_le
  obtain ⟨i, hi, _, hm⟩ := P.spike (B + 1)
  have hz : deriv f (P.root i) = 0 := by
    refine tendsto_nhds_unique (P.pointwise _) (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_gt_atTop i] with n h
    rw [Finset.prod_eq_zero (Finset.mem_range.mpr (show i < 4*n by omega)), mul_zero]
    simp [P.nz, zero_pow hm.ne']
  rw [he] at hz
  exact (not_lt.mpr (hB _ hz)) (by linarith)

private theorem factor_bound {z h : ℂ} (m : ℕ) {r τ : ℝ} (hz : ‖z‖ ≤ r)
    (ht : 0 < τ) (ht' : τ < 1) :
    ‖(1 - z / h) ^ m‖ ≤ exp ((r ^ τ / τ) * ((m : ℝ) / ‖h‖ ^ τ)) := by
  let x := r / ‖h‖
  have hr := (norm_nonneg z).trans hz
  have hx : 0 ≤ x := by unfold x; positivity
  have h₁ : 0 < 1 + x := by positivity
  have hlog : log (1 + x) ≤ x ^ τ / τ := by
    have h₂ := log_le_sub_one_of_pos (rpow_pos_of_pos h₁ τ)
    rw [log_rpow h₁] at h₂
    have h₃ := rpow_add_le_add_rpow (by norm_num : (0:ℝ) ≤ 1) hx ht.le ht'.le
    rw [one_rpow] at h₃
    apply (le_div_iff₀ ht).mpr
    linarith
  rw [norm_pow]
  calc
    _ ≤ (1 + x) ^ m := by
      apply pow_le_pow_left₀ (norm_nonneg _)
      refine (norm_sub_le _ _).trans ?_
      rw [norm_one, norm_div]
      exact add_le_add_right (div_le_div_of_nonneg_right hz (norm_nonneg _)) _
    _ ≤ exp ((m : ℝ) * (x ^ τ / τ)) := by
      rw [exp_natCast_mul]
      exact pow_le_pow_left₀ h₁.le ((log_le_iff_le_exp h₁).mp hlog) _
    _ = _ := by
      unfold x
      rw [Real.div_rpow hr (norm_nonneg h)]
      congr 1
      ring

include P in
private theorem upper {τ : ℝ} (ht : 1/4 < τ) (ht' : τ < 1) (hf : Differentiable ℂ f)
    (h0 : f 0 = 0) : ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 1 ≤ r →
      1 < maxModulus f r → log (maxModulus f r) ≤ C * r ^ τ := by
  let b := fun i => (P.mult i : ℝ) / ‖P.root i‖ ^ τ
  let S := ∑' i, b i
  have hb (i : ℕ) : 0 ≤ b i := by unfold b; positivity
  have hS : 0 ≤ S := tsum_nonneg hb
  have ht0 : 0 < τ := by linarith
  let A := 1 + ‖P.a‖
  have hA : 1 ≤ A := by unfold A; linarith [norm_nonneg P.a]
  have ha : 0 < A := by linarith
  have hla := log_nonneg hA
  refine ⟨log A + ((P.d : ℝ) + 1 + S) / τ, by positivity, ?_⟩
  intro r hr hM
  have hr0 : 0 < r := by linarith
  let C := A * r ^ P.d * exp ((r ^ τ / τ) * S)
  have hbnd (z : ℂ) (hz : ‖z‖ ≤ r) : ‖deriv f z‖ ≤ C := by
    apply le_of_tendsto (P.pointwise z).norm
    filter_upwards with n
    rw [norm_mul, norm_mul, norm_pow, norm_prod]
    refine mul_le_mul (mul_le_mul (by unfold A; linarith : ‖P.a‖ ≤ A)
      (pow_le_pow_left₀ (norm_nonneg _) hz _) (by positivity) ha.le) ?_ (by positivity) (by positivity)
    calc
      _ ≤ ∏ i ∈ Finset.range (4*n), exp ((r ^ τ / τ) * b i) :=
        Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun _ _ => factor_bound _ hz ht0 ht'
      _ ≤ _ := by
        rw [← Real.exp_sum, ← Finset.mul_sum]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
          ((P.sum τ ht ht').sum_le_tsum _ fun i _ => hb i) (by positivity))
  have hmax : maxModulus f r ≤ C * r := by
    apply csSup_le ((NormedSpace.sphere_nonempty.mpr hr0.le).image _)
    rintro _ ⟨z, hz, rfl⟩
    have hz' : ‖z‖ = r := by simpa [mem_sphere] using hz
    have hu := (convex_closedBall (0 : ℂ) r).norm_image_sub_le_of_norm_deriv_le
      (fun x _ => hf x) (fun x hx => hbnd x (by simpa [mem_closedBall] using hx))
      (mem_closedBall_self hr0.le) (sphere_subset_closedBall hz)
    simpa [h0, hz'] using hu
  refine (log_le_log (by linarith : 0 < maxModulus f r) hmax).trans ?_
  unfold C
  rw [log_mul (by positivity) hr0.ne', log_mul (by positivity) (by positivity),
    log_mul ha.ne' (by positivity), log_pow, log_exp]
  have hlg := log_le_rpow_div hr0.le ht0
  have hla' := le_mul_of_one_le_right hla (one_le_rpow hr ht0.le)
  have hlin := mul_le_mul_of_nonneg_left hlg (by positivity : 0 ≤ (P.d : ℝ) + 1)
  simp only [div_eq_mul_inv] at hlin ⊢
  linarith only [hla', hlin]

private theorem cauchy (hf : Differentiable ℂ f) {z : ℂ} {r t : ℝ} (ht : 0 < t)
    (hz : ‖z‖ + t ≤ r) : ‖deriv f z‖ ≤ maxModulus f r / t := by
  have hr : 0 < r := by linarith [norm_nonneg z]
  apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le ht hf.diffContOnCl
  intro w hw
  refine Complex.norm_le_of_forall_mem_frontier_norm_le (isBounded_ball (x := (0 : ℂ)) (r := r))
    hf.diffContOnCl ?_ ?_
  · rw [frontier_ball _ hr.ne']
    intro v hv
    exact le_csSup ((isCompact_sphere (0:ℂ) r).image hf.continuous.norm).bddAbove ⟨v, hv, rfl⟩
  · rw [closure_ball _ hr.ne', mem_closedBall, dist_zero_right]
    rw [mem_sphere, dist_eq_norm] at hw
    linarith [norm_sub_norm_le w z]

theorem grows (hf : Differentiable ℂ f) (h1 : 1 ≤ ‖deriv f 1‖) {r : ℝ}
    (hr : 3 ≤ r) : r - 1 ≤ maxModulus f r := by
  have hr' : 0 < r - 1 := by linarith
  have h := h1.trans (cauchy (r := r) hf hr' (by simp))
  simpa using (le_div_iff₀ hr').mp h

/-- On `|z| = 5R` the deleted base factor has modulus at least 4, while at
`z = 1` it has modulus at most 2. Cauchy's estimate and compact convergence
control the full product there by `M(6R)`. -/
private theorem lower (hf : Differentiable ℂ f) (h1 : 1 ≤ ‖deriv f 1‖)
    (i : ℕ) (hi : 2 ≤ ‖P.root i‖) :
    (2 : ℝ) ^ P.mult i ≤ maxModulus f (6 * ‖P.root i‖) := by
  let R := ‖P.root i‖
  let M := maxModulus f (6 * R)
  have hR : 2 ≤ R := hi
  have hR0 : 0 < R := by linarith
  have hM : 2 ≤ M := by
    have h := grows hf h1 (show 3 ≤ 6 * R by linarith)
    unfold M; linarith
  have hconv := tendstoLocallyUniformly_iff_forall_isCompact.mp P.conv _
    (isCompact_sphere (0 : ℂ) (5 * R))
  refine (le_mul_of_one_le_left (by positivity) h1).trans ?_
  apply le_of_tendsto ((P.pointwise 1).norm.mul_const _)
  filter_upwards [eventually_gt_atTop i, Metric.tendstoUniformlyOn_iff.mp hconv 1 one_pos]
    with n hn hu
  have hi' : i < 4*n := by omega
  let F := fun z : ℂ => P.a * z ^ P.d * ∏ j ∈ Finset.range (4*n), (1 - z / P.root j) ^ P.mult j
  let G := fun z : ℂ => P.a * z ^ P.d *
      ∏ j ∈ (Finset.range (4*n)).erase i, (1 - z / P.root j) ^ P.mult j
  have hg : Differentiable ℂ G := by
    unfold G
    fun_prop
  have he (z : ℂ) : ‖F z‖ = ‖G z‖ * ‖1 - z / P.root i‖ ^ P.mult i := by
    unfold F G
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_range.mpr hi'), ← mul_assoc, norm_mul, norm_pow]
  have hmax : ‖G 1‖ ≤ M / 4 ^ P.mult i := by
    refine Complex.norm_le_of_forall_mem_frontier_norm_le
      (isBounded_ball (x := (0:ℂ)) (r := 5 * R)) hg.diffContOnCl ?_ ?_
    · rw [frontier_ball _ (by positivity)]
      intro z hz
      have hz' : ‖z‖ = 5 * R := by simpa [mem_sphere] using hz
      have hd : ‖deriv f z - F z‖ < 1 := by simpa [dist_eq_norm] using hu z hz
      have hb : ‖deriv f z‖ ≤ M / 2 :=
        (cauchy (r := 6 * R) hf hR0 (by linarith)).trans
          (div_le_div_of_nonneg_left (by linarith : 0 ≤ M) two_pos hR)
      have hl : 4 ≤ ‖1 - z / P.root i‖ := by
        rw [norm_sub_rev]
        refine le_trans ?_ (norm_sub_norm_le _ _)
        rw [norm_div, hz', norm_one, mul_div_cancel_right₀ _ hR0.ne']
        norm_num
      apply (le_div_iff₀ (by positivity)).mpr
      refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hl _)
        (norm_nonneg _)).trans ?_
      rw [← he]
      rw [norm_sub_rev] at hd
      linarith [norm_sub_norm_le (F z) (deriv f z)]
    · rw [closure_ball _ (by positivity), mem_closedBall, dist_zero_right, norm_one]
      linarith
  have small : ‖1 - (1:ℂ) / P.root i‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, norm_div, norm_one]
    linarith [(div_le_one hR0).mpr (show 1 ≤ R by linarith)]
  change ‖F 1‖ * 2 ^ P.mult i ≤ M
  rw [he, mul_assoc, ← mul_pow]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith [small]) _)
    (norm_nonneg _)).trans ((le_div_iff₀ (by positivity)).mp hmax)

include P in
theorem order_eq (hf : Differentiable ℂ f) (h0 : f 0 = 0) (h1 : 1 ≤ ‖deriv f 1‖) :
    order f = ↑(1/4 : ℝ) := by
  have hu (a : ℝ) (ha : 1/4 < a) : ∀ᶠ r in atTop, log (log (maxModulus f r)) / log r ≤ a := by
    obtain ⟨τ, ht, ht'⟩ := exists_between (lt_min ha (by norm_num : (1:ℝ)/4 < 1))
    obtain ⟨hta, ht1⟩ := lt_min_iff.mp ht'
    obtain ⟨C, hC, hb⟩ := P.upper ht ht1 hf h0
    filter_upwards [eventually_ge_atTop (3:ℝ),
      (tendsto_log_atTop.const_div_atTop (log C)).eventually_le_const (sub_pos.mpr hta)]
      with r hr he
    have hr' : 1 < r := by linarith
    have hM : 1 < maxModulus f r := by linarith [grows hf h1 hr]
    have hlog := log_pos hr'
    apply (div_le_iff₀ hlog).mpr
    refine (log_le_log (log_pos hM) (hb r hr'.le hM)).trans ?_
    rw [log_mul hC.ne' (by positivity), log_rpow (by linarith : 0 < r)]
    linarith [(div_le_iff₀ hlog).mp he]
  unfold order
  refine le_antisymm ?_ (le_limsup_of_le (h := ?_))
  · by_contra! h
    obtain ⟨a, ha, haw⟩ := EReal.exists_between_coe_real h
    apply haw.not_ge
    refine limsup_le_of_le (h := ?_)
    exact (hu a (EReal.coe_lt_coe_iff.mp ha)).mono fun _ hr => EReal.coe_le_coe hr
  · intro z hz
    by_contra! hlower
    obtain ⟨a, hza, ha'⟩ := EReal.exists_between_coe_real hlower
    have h := EReal.coe_lt_coe_iff.mp ha'
    have ha : ∀ᶠ r in atTop, log (log (maxModulus f r)) / log r ≤ a :=
      hz.mono fun _ hr => EReal.coe_le_coe_iff.mp (hr.trans hza.le)
    let C := log (log 2 / 2) - (1/4) * log 6
    obtain ⟨B, hB⟩ := eventually_atTop.1 (ha.and
      ((tendsto_log_atTop.const_div_atTop (-C)).eventually_lt_const (sub_pos.mpr h)))
    obtain ⟨i, hi, hm, _⟩ := P.spike (max B 2)
    let R := ‖P.root i‖
    have hR : 2 ≤ R := (le_max_right _ _).trans hi
    have hR' : 0 < R := by linarith
    have hl := log_pos (show 1 < 6 * R by linarith)
    obtain ⟨ha', hsmall⟩ := hB (6 * R) (by linarith [(le_max_left _ _).trans hi])
    have h2 := log_pos (show (1:ℝ) < 2 by norm_num)
    have hM : (log 2 / 2) * R ^ (1/4 : ℝ) ≤ log (maxModulus f (6 * R)) := by
      refine le_trans ?_ (log_le_log (by positivity) (P.lower hf h1 i hR))
      rw [log_pow]
      linarith [mul_le_mul_of_nonneg_left hm h2.le]
    have hM' := log_le_log (by positivity) hM
    rw [log_mul (by positivity) (by positivity), log_rpow hR'] at hM'
    have heq : C + (1/4) * log (6 * R) = log (log 2 / 2) + (1/4) * log R := by
      unfold C
      rw [log_mul (by norm_num) hR'.ne']
      ring
    linarith only [heq, hM', (div_le_iff₀ hl).mp ha', (div_lt_iff₀ hl).mp hsmall]

end ProductData

/-- At arbitrarily large input radii the polynomial envelope gives
`log M(r) ≤ 2 (log r)²`, despite the spikes responsible for order 1/4. -/
theorem lowerOrder_zero {f : ℂ → ℂ} (hf : Differentiable ℂ f) (h1 : 1 ≤ ‖deriv f 1‖)
    (slow : ∀ B : ℝ, ∃ r ≥ B, ∃ d : ℕ, (d : ℝ) ≤ log r ∧ maxModulus f r ≤ r ^ (2*d)) :
    lowerOrder f = 0 := by
  unfold lowerOrder
  have hzero : ∀ᶠ r : ℝ in atTop, 0 ≤ log (log (maxModulus f r)) / log r := by
    filter_upwards [eventually_ge_atTop (exp 1 + 3)] with r hr
    have hr' : 3 ≤ r := by linarith [exp_pos 1]
    have hM := ProductData.grows hf h1 hr'
    refine div_nonneg (log_nonneg ?_) (log_nonneg (by linarith))
    exact (le_log_iff_exp_le (by linarith : 0 < maxModulus f r)).mpr (by linarith)
  rw [← EReal.coe_zero]
  refine le_antisymm (liminf_le_of_le (h := ?_))
    (le_liminf_of_le (h := hzero.mono fun _ hr => EReal.coe_le_coe hr))
  intro z hz
  by_contra! hpos
  obtain ⟨a, ha', haz⟩ := EReal.exists_between_coe_real hpos
  have hp := EReal.coe_lt_coe_iff.mp ha'
  have ha : ∀ᶠ r in atTop, a ≤ log (log (maxModulus f r)) / log r :=
    hz.mono fun _ hr => EReal.coe_le_coe_iff.mp (haz.le.trans hr)
  have hs := tendsto_log_atTop.eventually (isLittleO_log_id_atTop.bound
    (show 0 < a / 4 by positivity))
  obtain ⟨B, hB⟩ := eventually_atTop.1 (ha.and ((eventually_ge_atTop (3 : ℝ)).and
    ((tendsto_log_atTop.eventually (eventually_ge_atTop 2)).and hs)))
  obtain ⟨r, hr, d, hd, hM⟩ := slow B
  obtain ⟨ha', hr3, hl, hs'⟩ := hB r hr
  have hr' : 0 < log r := by linarith
  have hM' : 1 < maxModulus f r := by linarith [ProductData.grows hf h1 hr3]
  have hm : log (maxModulus f r) ≤ 2 * log r ^ 2 := by
    refine (log_le_log (by linarith : 0 < maxModulus f r) hM).trans ?_
    rw [log_pow]
    push_cast
    nlinarith
  have hlog := log_le_log (log_pos hM') hm
  rw [log_mul (by norm_num) (by positivity), log_pow] at hlog
  simp only [id_eq, Real.norm_eq_abs, abs_of_pos hr', abs_of_nonneg (log_nonneg
    (show 1 ≤ log r by linarith))] at hs'
  push_cast at hlog
  linarith only [log_le_log (by norm_num : (0 : ℝ) < 2) hl, hlog, hs',
    (le_div_iff₀ hr').mp ha', mul_pos hp hr']

end Baker.Web

#print axioms Baker.Web.ProductData.transcendental
#print axioms Baker.Web.ProductData.order_eq
#print axioms Baker.Web.lowerOrder_zero
