module

public import Audit.WebGrowth
public import Audit.WebStep
public import Audit.Tails
import Mathlib.Analysis.Complex.HasPrimitives

/-!
Use the finite extension assertion repeatedly. The same primitive has the
required order data and realizes every disk and path transfer in the table.
-/

noncomputable section

open Set Real Filter Topology

namespace Baker.Web

namespace Chain

variable (C : Chain)

private def pair (i : ℕ) (z : ℂ) := (C.step i).pack z
private def turn (i : ℕ) (_ : ℂ) := (C.step i).rot
private def b (i : ℕ) := tail C.turn i 0
private def c (i : ℕ) := C.b i * (C.x i).y

private theorem times : StrictMono (fun i => (C.x i).s) :=
  strictMono_nat_of_lt_succ fun i => (C.step i).step

private theorem large (i : ℕ) : (i : ℝ) + 1 < ‖(C.x i).y‖ / 2 :=
  lt_of_le_of_lt (add_le_add_left (Nat.cast_le.mpr (C.times.id_le i)) _) (C.legal i).large

private theorem radius (i : ℕ) : (i : ℝ) ≤ (C.x i).B := by
  linarith [C.large i, (C.legal i).base, Nat.cast_nonneg (α := ℝ) i]

private theorem pairs : SmallFactors (fun i => (C.x i).B) (fun i => (C.x i).δ) C.pair := by
  refine ⟨?_, C.radius, monotone_nat_of_le_succ (fun i => (C.step i).grow), ?_,
    fun i => (C.step i).nextPair, fun i => (C.step i).smallPair⟩
  · intro i; unfold pair Update.pack Factor.val; fun_prop
  · intro i; exact ⟨(exp_pos _).le, by linarith [(C.legal i).error]⟩

private theorem turns : SmallFactors (fun i => (C.x i).B) (fun i => (C.x i).σ) C.turn := by
  refine ⟨fun _ => differentiable_const _, C.radius, monotone_nat_of_le_succ (fun i => (C.step i).grow),
    ?_, fun i => (C.step i).nextRot, fun i _ _ => (C.step i).smallRot⟩
  intro i
  exact ⟨(exp_pos _).le, exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))⟩

private theorem unit (i : ℕ) : ‖C.b i‖ = 1 := by
  refine tendsto_nhds_unique (C.turns.point i 0).norm (tendsto_const_nhds.congr ?_)
  intro n
  simp [norm_prod, turn, Update.unit]

private theorem center (i : ℕ) : ‖C.c i‖ = ‖(C.x i).y‖ := by
  rw [c, norm_mul, C.unit, one_mul]

private def integrand (z : ℂ) :=
  C.b 0 * (C.x 0).d * z ^ ((C.x 0).d - 1) * tail C.pair 0 z

private theorem factorization (i : ℕ) (z : ℂ) :
    C.integrand z = C.b i * (C.x i).P' z * tail C.pair i z := by
  induction i with
  | zero => rw [x, C.base, integrand, x]; ring
  | succ i ih =>
    rw [ih]; unfold x; rw [(C.step i).derivative, C.pairs.shift i]
    unfold b
    rw [C.turns.shift i]
    unfold turn pair Update.pack
    ring

private theorem primitive : ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ f 0 = 0 ∧ deriv f = C.integrand := by
  have hg : Differentiable ℂ C.integrand := by
    exact (show Differentiable ℂ (fun z : ℂ => C.b 0 * (C.x 0).d * z ^ ((C.x 0).d - 1)) by
      fun_prop).mul (C.pairs.differentiable 0)
  obtain ⟨f, h0, hf⟩ := hg.isExactOn_univ.with_val_at 0 0
  exact ⟨f, fun z => (hf z (mem_univ _)).differentiableAt, h0,
    funext fun z => (hf z (mem_univ _)).deriv⟩

private theorem nonzero {f : ℂ → ℂ} (hf : deriv f = C.integrand) : 1 ≤ ‖deriv f 1‖ := by
  have hr : ‖(1:ℂ)‖ ≤ (C.x 0).B := by rw [norm_one]; linarith [C.large 0, (C.legal 0).base]
  have ht : 1/2 ≤ ‖tail C.pair 0 1‖ := by
    have he := C.pairs.close 0 1 hr
    rw [norm_sub_rev] at he
    have := norm_sub_norm_le (1:ℂ) (tail C.pair 0 1)
    rw [norm_one] at this
    linarith [(C.legal 0).error]
  rw [hf, integrand, one_pow, mul_one, norm_mul, norm_mul, C.unit, one_mul, Complex.norm_natCast]
  nlinarith [(C.legal 0).degree]

private theorem stages {f : ℂ → ℂ} (hf : Differentiable ℂ f) (h0 : f 0 = 0)
    (hd : deriv f = C.integrand) : lowerOrder f = 0 ∧ Nonempty (WebStages f) := by
  have fits (i : ℕ) : (C.x i).Fits f (C.b i) := by
    refine ⟨hf, h0, C.unit i, C.turns.close i 0 (by rw [norm_zero]; linarith [C.radius i]),
      fun z => tail C.pair i z - 1, (C.pairs.differentiable i).sub (differentiable_const _),
      C.pairs.close i, ?_⟩
    intro z
    rw [hd, C.factorization i, add_comm (1:ℂ), sub_add_cancel]
  constructor
  · apply lowerOrder_zero hf (C.nonzero hd)
    intro B
    obtain ⟨i, hi⟩ := exists_nat_gt B
    have hl := C.legal i
    refine ⟨‖(C.x i).y‖, by linarith [C.large i, Nat.cast_nonneg (α := ℝ) i],
      (C.x i).d, hl.lower, ?_⟩
    apply csSup_le ((NormedSpace.sphere_nonempty.mpr (norm_nonneg _)).image _)
    rintro _ ⟨z, hz, rfl⟩
    have hr : 1 ≤ ‖(C.x i).y‖ := by linarith [hl.scale, hl.degree]
    exact hl.bound (fits i) le_rfl (Real.self_le_rpow_of_one_le hr hl.target_lo.le) z
      (by simpa [Metric.mem_sphere] using hz.le)
  have tr (i : ℕ) :
      MapsTo (f^[(C.x (i+1)).s - (C.x i).s]) (disk (C.c i) (C.x i).d)
        (disk (C.c (i+1)) (C.x (i+1)).d) ∧
      (¬ (C.state i).ordinary → ∃ k : ℕ, ∀ z ∈ disk (C.c i) (C.x i).d, ‖f^[k] z‖ ≤ 3) ∧
      ((C.state i).ordinary → Transfer (C.x i) (C.x (i+1)) f (C.c i) (C.c (i+1))) := by
    have hb : C.b i = C.b (i+1) * (C.step i).rot := C.turns.shift i 0
    unfold c
    rw [hb]
    exact (C.step i).transfer _ _ (fits (i+1))
  refine ⟨⟨C.c, fun i => (C.x i).d, fun i => (C.x i).q, fun i => (C.x i).s, fun i => (C.x i).E,
    fun i => lt_trans (by norm_num) (C.legal i).big, ?_, C.start, C.times,
    fun i => (tr i).1, fun i => (C.state i).ordinary, fun i => (C.step i).advance,
    fun i => (C.step i).resume, fun i => (tr i).2.1, fun i => (C.step i).shrink, fun i => (C.step i).drop,
    fun i => (C.step i).restart, fun i hi => ((tr i).2.2 hi).pull, ?_⟩⟩
  · intro i; rw [C.center]; exact C.large i
  · intro i r; rw [C.center]; exact fun hr hr' => (C.legal i).bound (fits i) hr hr'

private def factor (n : ℕ) : Factor :=
  if n % 4 = 0 then (C.step (n/4)).h else if n % 4 = 1 then (C.step (n/4)).X else
  if n % 4 = 2 then (C.step (n/4)).u else (C.step (n/4)).v

private theorem f0 (i : ℕ) : C.factor (4*i) = (C.step i).h := by
  rw [factor, ite_eq_left (by omega), show 4*i/4 = i by omega]

private theorem f1 (i : ℕ) : C.factor (4*i+1) = (C.step i).X := by
  rw [factor, ite_eq_right (by omega), ite_eq_left (by omega), show (4*i+1)/4 = i by omega]

private theorem f2 (i : ℕ) : C.factor (4*i+2) = (C.step i).u := by
  rw [factor, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
    show (4*i+2)/4 = i by omega]

private theorem f3 (i : ℕ) : C.factor (4*i+3) = (C.step i).v := by
  rw [factor, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    show (4*i+3)/4 = i by omega]

private theorem blocks (n : ℕ) (z : ℂ) :
    ∏ i ∈ Finset.range (4*n), (C.factor i).val z = ∏ i ∈ Finset.range n, C.pair i z := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 4*(n+1) = 4*n + 3 + 1 by omega, Finset.prod_range_succ, Finset.prod_range_succ,
      Finset.prod_range_succ, Finset.prod_range_succ, ih, Finset.prod_range_succ, C.f0, C.f1, C.f2, C.f3]
    unfold pair Update.pack
    simp only [mul_assoc]

private theorem summable (u : ℕ → Factor) (hu : ∀ i, (u i).size (C.x i).s) {τ : ℝ} (ht : 1/4 < τ) :
    Summable (fun i => ((u i).mult : ℝ) / ‖(u i).point‖ ^ τ) := by
  have ht' : 1/4 - τ < 0 := sub_neg.mpr ht
  have hq := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1:ℝ) < 2) ht'
  refine Summable.of_nonneg_of_le (fun i => by positivity) ?_
    (summable_geometric_of_lt_one (by positivity) hq)
  intro i
  have hs : (2:ℝ)^i ≤ ‖(u i).point‖ :=
    (pow_le_pow_right₀ one_le_two (C.times.id_le i)).trans (hu i).1
  have hr : 0 < ‖(u i).point‖ := lt_of_lt_of_le (by positivity) hs
  refine (div_le_div_of_nonneg_right (hu i).2 (by positivity)).trans ?_
  rw [← Real.rpow_sub hr, ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
    mul_comm (1/4 - τ), Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)]
  exact Real.rpow_le_rpow_of_nonpos (by positivity) hs ht'.le

private theorem growth {f : ℂ → ℂ} (hd : deriv f = C.integrand) : Nonempty (ProductData f) := by
  refine ⟨⟨C.b 0 * (C.x 0).d, (C.x 0).d - 1, fun i => (C.factor i).point,
    fun i => (C.factor i).mult, ?_, ?_, ?_, ?_⟩⟩
  · intro i
    apply norm_pos_iff.mp
    have hs : (C.factor i).size (C.x (i/4)).s := by
      unfold factor; split
      · exact (C.step _).hsize
      split
      · exact (C.step _).Xsize
      split
      · exact (C.step _).usize
      · exact (C.step _).vsize
    exact lt_of_lt_of_le (by positivity) hs.1
  · rw [hd]
    let a := fun z : ℂ => C.b 0 * (C.x 0).d * z ^ ((C.x 0).d - 1)
    have ha : TendstoLocallyUniformly (fun _ : ℕ => a) a atTop :=
      (Metric.tendstoUniformly_iff.mpr fun ε he => .of_forall fun _ _ => by simpa).tendstoLocallyUniformly
    refine (ha.mul₀ (C.pairs.limit 0) (by unfold a; fun_prop)
      (C.pairs.differentiable 0).continuous).congr ?_
    intro n z
    exact congrArg (a z * ·) (C.blocks n z).symm
  · intro τ ht _
    apply Summable.even_add_odd
    · apply Summable.even_add_odd
      · simp only [show ∀ i : ℕ, 2*(2*i) = 4*i by intro; omega, C.f0]
        exact C.summable _ (fun i => (C.step i).hsize) ht
      · simp only [show ∀ i : ℕ, 2*(2*i+1) = 4*i+2 by intro; omega, C.f2]
        exact C.summable _ (fun i => (C.step i).usize) ht
    · apply Summable.even_add_odd
      · simp only [show ∀ i : ℕ, 2*(2*i) = 4*i by intro; omega, C.f1]
        exact C.summable _ (fun i => (C.step i).Xsize) ht
      · simp only [show ∀ i : ℕ, 2*(2*i+1)+1 = 4*i+3 by intro; omega, C.f3]
        exact C.summable _ (fun i => (C.step i).vsize) ht
  · intro B
    obtain ⟨i, hi⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).eventually
      (eventually_ge_atTop B)).exists
    refine ⟨4*i, ?_⟩
    rw [C.f0]
    exact ⟨hi.trans ((pow_le_pow_right₀ one_le_two (C.times.id_le i)).trans (C.step i).hsize.1),
      (C.step i).spike⟩

end Chain

public theorem construct (h : Returns) : ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ f 0 = 0 ∧
    1 ≤ ‖deriv f 1‖ ∧ Nonempty (ProductData f) ∧ lowerOrder f = 0 ∧ Nonempty (WebStages f) := by
  obtain ⟨C⟩ := Chain.make h
  obtain ⟨f, hf, h0, hd⟩ := C.primitive
  exact ⟨f, hf, h0, C.nonzero hd, C.growth hd, C.stages hf h0 hd⟩

end Baker.Web
end

#print axioms Baker.Web.construct
