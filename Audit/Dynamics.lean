module

public import Mathlib.Analysis.Complex.OpenMapping
public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
The dynamical implication in Section 2, given the disk chain and excursions.
`Stages` supplies the excursions from the one-step estimates.
-/

@[expose] public section

open Set Filter Topology

namespace Baker

/-- Chordal distance from a finite point. `none` denotes infinity. -/
noncomputable def chordal (z : ℂ) : Option ℂ → ℝ
  | none => 1 / Real.sqrt (1 + ‖z‖ ^ 2)
  | some w => ‖z - w‖ / (Real.sqrt (1 + ‖z‖ ^ 2) * Real.sqrt (1 + ‖w‖ ^ 2))

/-- On a neighborhood, every sequence of iterates admits a subsequence
converging spherically on compacta to a holomorphic function or to infinity. -/
def fatou (f : ℂ → ℂ) : Set ℂ :=
  {x | ∃ V : Set ℂ, IsOpen V ∧ x ∈ V ∧
    ∀ a : ℕ → ℕ, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ L : Option (ℂ → ℂ),
      (∀ g ∈ L, DifferentiableOn ℂ g V) ∧
      ∀ K ⊆ V, IsCompact K → ∀ ε : ℝ, 0 < ε →
        ∀ᶠ n in atTop, ∀ z ∈ K, chordal (f^[a (φ n)] z) (L.map (fun g => g z)) < ε}

/-- The set on which all sufficiently late iterates escape locally uniformly. -/
def uniformEscape (f : ℂ → ℂ) : Set ℂ :=
  {x | ∃ V : Set ℂ, IsOpen V ∧ x ∈ V ∧
    ∀ R : ℝ, ∃ N : ℕ, ∀ n ≥ N, ∀ v ∈ V, R < ‖f^[n] v‖}

theorem uniformEscape_subset_fatou {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    uniformEscape f ⊆ fatou f := by
  rintro x ⟨V, hV, hx, he⟩
  refine ⟨V, hV, hx, ?_⟩
  intro a
  by_cases h : ∃ k, ∃ᶠ n in atTop, a n = k
  · obtain ⟨k, hk⟩ := h
    obtain ⟨φ, hφ, hconst⟩ := extraction_of_frequently_atTop hk
    refine ⟨φ, hφ, some (f^[k]), ?_, ?_⟩
    · simpa using (hf.iterate k).differentiableOn (s := V)
    intro K _ _ ε hε
    filter_upwards with n z _
    simpa [chordal, hconst n] using hε
  refine ⟨id, strictMono_id, none, by simp, ?_⟩
  intro K hK _ ε hε
  obtain ⟨N, hN⟩ := he (1 / ε)
  have havoid : ∀ᶠ n in atTop, ∀ k ∈ Iio N, a n ≠ k :=
    (eventually_all_finite (finite_Iio N)).mpr fun k _ => not_frequently.mp fun hk => h ⟨k, hk⟩
  filter_upwards [havoid] with n hn z hz
  have hn' : N ≤ a n := not_lt.mp fun hl => hn (a n) hl rfl
  have hlarge := hN _ hn' z (hK hz)
  change 1 / Real.sqrt (1 + ‖f^[a n] z‖ ^ 2) < ε
  apply (div_lt_iff₀ (by positivity)).mpr
  rw [mul_comm]
  exact (div_lt_iff₀ hε).mp (hlarge.trans_le (Real.le_sqrt_of_sq_le (by linarith)))

theorem isOpen_uniformEscape (f : ℂ → ℂ) : IsOpen (uniformEscape f) := by
  apply isOpen_iff_forall_mem_open.mpr
  rintro x ⟨V, hv, hx, h⟩
  exact ⟨V, fun z hz => ⟨V, hv, hz, h⟩, hv, hx⟩

/-- Normality propagates escape from a neighborhood to its whole Fatou component.
This argument by itself makes no assertion about the size of the component. -/
theorem escape_component {f : ℂ → ℂ} (hf : Differentiable ℂ f) {x : ℂ}
    (hx : x ∈ uniformEscape f) : connectedComponentIn (fatou f) x ⊆ uniformEscape f := by
  apply isPreconnected_connectedComponentIn.subset_of_closure_inter_subset (isOpen_uniformEscape f)
    ⟨x, mem_connectedComponentIn (uniformEscape_subset_fatou hf hx), hx⟩
  rintro y ⟨hy, hy'⟩
  obtain ⟨V, hv, hyv, normal⟩ := connectedComponentIn_subset _ _ hy'
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hv.mem_nhds hyv)
  refine ⟨Metric.ball y r, Metric.isOpen_ball, Metric.mem_ball_self hr, ?_⟩
  intro R
  by_contra! h
  choose a ha w hw hsmall using h
  obtain ⟨φ, hφ, _ | g, _, hlim⟩ := normal a
  · obtain ⟨n, hn⟩ := (hlim _ hsub (isCompact_closedBall _ _) (1 / Real.sqrt (1 + R^2))
      (by positivity)).exists
    have he := hn (w (φ n)) (Metric.ball_subset_closedBall (hw (φ n)))
    apply he.not_ge
    apply one_div_le_one_div_of_le (by positivity)
    exact Real.sqrt_le_sqrt (add_le_add_right
      (pow_le_pow_left₀ (norm_nonneg _) (hsmall (φ n)) 2) _)
  · obtain ⟨u, huv, U, _, hu, hes⟩ := mem_closure_iff.mp hy _ hv hyv
    obtain ⟨N, hN⟩ := hes (2 * ‖g u‖ + 1)
    have hc := hlim {u} (singleton_subset_iff.mpr huv) isCompact_singleton
      (1 / (2 * Real.sqrt (1 + ‖g u‖^2))) (by positivity)
    obtain ⟨n, hn, hn'⟩ := (hc.and (eventually_ge_atTop N)).exists
    let z := f^[a (φ n)] u
    have hz : 2 * ‖g u‖ + 1 < ‖z‖ := hN _ (hn'.trans ((hφ.id_le n).trans (ha _))) u hu
    have hdist : 2 * ‖z - g u‖ ≥ Real.sqrt (1 + ‖z‖^2) := by
      have hb : Real.sqrt (1 + ‖z‖^2) ≤ 1 + ‖z‖ :=
        (Real.sqrt_le_left (by positivity)).mpr (by linarith [norm_nonneg z])
      linarith [norm_sub_norm_le z (g u)]
    have hbad : chordal z (some (g u)) < 1 / (2 * Real.sqrt (1 + ‖g u‖^2)) := hn u rfl
    rw [chordal, div_lt_div_iff₀ (by positivity) (by positivity)] at hbad
    linarith only [hbad, mul_le_mul_of_nonneg_right hdist (Real.sqrt_nonneg (1 + ‖g u‖^2))]

theorem uniformEscape_pullback {f : ℂ → ℂ} (hf : Continuous f) (n : ℕ) :
    (f^[n]) ⁻¹' uniformEscape f ⊆ uniformEscape f := by
  rintro x ⟨V, hv, hx, h⟩
  refine ⟨(f^[n]) ⁻¹' V, hv.preimage (hf.iterate n), hx, ?_⟩
  intro R
  obtain ⟨N, hN⟩ := h R
  refine ⟨N + n, ?_⟩
  intro k hk v hV
  have heq : f^[k] v = f^[k - n] (f^[n] v) := by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)]
  rw [heq]
  exact hN _ (by omega) _ hV

/-- A bounded input component must reach every point of a connected set of
escaping points touching its image. This works even without forward invariance. -/
theorem bounded_component_covers {f : ℂ → ℂ} (hf : Continuous f) (ho : IsOpenMap f)
    {x : ℂ} (hx : x ∈ uniformEscape f)
    (hb : Bornology.IsBounded (connectedComponentIn (uniformEscape f) x))
    {K : Set ℂ} (hK : IsPreconnected K) (hs : K ⊆ uniformEscape f)
    {n : ℕ} (hit : f^[n] x ∈ K) :
    K ⊆ f^[n] '' connectedComponentIn (uniformEscape f) x := by
  let U := connectedComponentIn (uniformEscape f) x
  have hu : IsOpen U := (isOpen_uniformEscape f).connectedComponentIn
  have hxu : x ∈ U := mem_connectedComponentIn hx
  have hr : closure U ∩ uniformEscape f ⊆ U := by
    have hi : U ⊆ closure U ∩ uniformEscape f :=
      subset_inter subset_closure (connectedComponentIn_subset _ _)
    have hc := isPreconnected_connectedComponentIn.subset_closure hi inter_subset_left
    exact hc.subset_connectedComponentIn (hi hxu) inter_subset_right
  have hop : ∀ j : ℕ, IsOpenMap (f^[j]) := by
    intro j
    induction j with
    | zero => exact IsOpenMap.id
    | succ j ih => exact ih.comp ho
  apply hK.subset_of_closure_inter_subset (hop n U hu) ⟨_, hit, x, hxu, rfl⟩
  have hc : closure (f^[n] '' U) ⊆ f^[n] '' closure U :=
    closure_minimal (image_mono subset_closure)
      (hb.isCompact_closure.image (hf.iterate n)).isClosed
  rintro z ⟨hz, hzk⟩
  obtain ⟨v, hv, rfl⟩ := hc hz
  exact ⟨v, hr ⟨hv, uniformEscape_pullback hf n (show f^[n] v ∈ uniformEscape f from hs hzk)⟩, rfl⟩

section Chain

variable {f : ℂ → ℂ} {B : ℕ → Set ℂ} {s : ℕ → ℕ}

private theorem enters (ht : StrictMono s)
    (hstep : ∀ j, MapsTo (f^[s (j+1) - s j]) (B j) (B (j+1)))
    {i j : ℕ} (hij : i ≤ j) : MapsTo (f^[s j - s i]) (B i) (B j) := by
  induction j, hij using Nat.le_induction with
  | base => simpa using (mapsTo_id (B i))
  | succ j hij ih =>
    intro v hv
    have h₁ := ht.monotone hij
    have h₂ : s j < s (j+1) := ht (Nat.lt_succ_self j)
    rw [show s (j+1) - s i = (s (j+1) - s j) + (s j - s i) by omega,
      Function.iterate_add_apply]
    exact hstep j (ih hv)

theorem disk_escape (ht : StrictMono s) (hopen : ∀ i, IsOpen (B i))
    (hstep : ∀ j, MapsTo (f^[s (j+1) - s j]) (B j) (B (j+1)))
    (hfar : ∀ j, ∀ k < s (j+1) - s j, ∀ z ∈ B j, (j : ℝ) < ‖f^[k] z‖)
    (i : ℕ) : B i ⊆ uniformEscape f := by
  intro x hx
  refine ⟨B i, hopen i, hx, ?_⟩
  intro R
  obtain ⟨a, ha⟩ := exists_nat_gt R
  refine ⟨s (max i a), ?_⟩
  intro n hn v hv
  have ex : ∃ j, n + s i < s (j+1) :=
    ⟨n + s i, lt_of_lt_of_le (Nat.lt_succ_self _) (ht.id_le _)⟩
  let j := Nat.find ex
  have up : n + s i < s (j+1) := Nat.find_spec ex
  have lo : s j ≤ n + s i := by
    by_cases hj : j = 0
    · rw [hj]; exact le_trans (ht.monotone i.zero_le) (Nat.le_add_left _ _)
    · have h : ¬ n + s i < s (j - 1 + 1) := Nat.find_min ex (show j - 1 < j by omega)
      rw [Nat.sub_add_cancel (by omega)] at h
      exact not_lt.mp h
  have hij : max i a < j + 1 := ht.lt_iff_lt.mp (by omega)
  have hi : i ≤ j := by omega
  have hs := ht.monotone hi
  have hk : n + s i - s j < s (j+1) - s j := by omega
  have h := hfar j _ hk _ (enters ht hstep hi hv)
  rw [← Function.iterate_add_apply, show n + s i - s j + (s j - s i) = n by omega] at h
  exact lt_trans (lt_of_lt_of_le ha (Nat.cast_le.mpr (by omega))) h

/-- Conditional dynamical criterion. The last premise requires a connected
excursion unreachable from *every* proposed starting radius, at a time that
may depend on the radius. Escape of just one orbit would not suffice. -/
theorem unbounded_escape_component
    (hf : AnalyticOnNhd ℂ f univ) (hnc : ¬ ∃ w, ∀ z, f z = w)
    (ht : StrictMono s) (hs : s 0 = 0)
    (hopen : ∀ i, IsOpen (B i)) (hconn : ∀ i, IsPreconnected (B i))
    (hstep : ∀ j, MapsTo (f^[s (j+1) - s j]) (B j) (B (j+1)))
    (hfar : ∀ j, ∀ k < s (j+1) - s j, ∀ z ∈ B j, (j : ℝ) < ‖f^[k] z‖)
    (hexc : ∀ H : Set ℂ, f ⁻¹' H ⊆ H → (∀ i, B i ⊆ H) →
      ∀ R : ℝ, ∃ (i : ℕ) (K : Set ℂ) (w : ℂ), IsPreconnected K ∧ K ⊆ H ∧
        (K ∩ B i).Nonempty ∧ w ∈ K ∧ ∀ z : ℂ, ‖z‖ ≤ R → ‖f^[s i] z‖ < ‖w‖)
    {x : ℂ} (hx : x ∈ B 0) :
    x ∈ uniformEscape f ∧ ¬ Bornology.IsBounded (connectedComponentIn (uniformEscape f) x) := by
  have hf' := continuousOn_univ.mp hf.continuousOn
  have ho := hf.is_constant_or_isOpenMap.resolve_left hnc
  have hB := disk_escape ht hopen hstep hfar
  have hx' := hB 0 hx
  refine ⟨hx', ?_⟩
  intro hb
  obtain ⟨R, hR⟩ := hb.exists_norm_le
  obtain ⟨i, K, w, hK, hKH, ⟨v, hKv, hv⟩, hw, hmiss⟩ :=
    hexc (uniformEscape f) (uniformEscape_pullback hf' 1) hB R
  have hi : f^[s i] x ∈ B i := by
    simpa [hs] using enters ht hstep (Nat.zero_le i) hx
  have hUK := hK.union v hKv hv (hconn i)
  have himg := bounded_component_covers hf' ho hx' hb hUK (union_subset hKH (hB i))
    (mem_union_right K hi)
  obtain ⟨z, hz, rfl⟩ := himg (mem_union_left _ hw)
  exact (lt_irrefl _) (hmiss z (hR z hz))

end Chain
end Baker

#print axioms Baker.unbounded_escape_component
