module

public import Audit.Statement
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.Topology.UniformSpace.OfCompactT2

/-!
From `StandardWitness` to Baker's question, without importing the construction,
its growth definitions or its chordal-distance test.
-/

@[expose] public section

open Filter Set Topology
open scoped OnePoint

namespace Baker

/-- Every sequence of iterates has a subsequence converging on compacta
in the Riemann sphere. Use the unique uniformity of the compact Hausdorff
space `OnePoint ℂ`. No restriction on the poles of the limit is imposed. -/
def SphericalNormalOn (f : ℂ → ℂ) (U : Set ℂ) : Prop :=
  letI : UniformSpace (OnePoint ℂ) := uniformSpaceOfCompactR1
  ∀ a : ℕ → ℕ, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : ℂ → OnePoint ℂ, ContinuousOn g U ∧
    ∀ K ⊆ U, IsCompact K →
      TendstoUniformlyOn (fun n z => (f^[a (φ n)] z : OnePoint ℂ)) g atTop K

def sphericalFatou (f : ℂ → ℂ) : Set ℂ :=
  {x | ∃ U, IsOpen U ∧ x ∈ U ∧ SphericalNormalOn f U}

theorem isOpen_sphericalFatou (f : ℂ → ℂ) : IsOpen (sphericalFatou f) := by
  apply isOpen_iff_forall_mem_open.mpr
  rintro x ⟨U, ho, hx, hn⟩
  exact ⟨U, fun _ hy => ⟨U, ho, hy, hn⟩, ho, hx⟩

/-- One subsequence works on the entire open set, even when the escape
thresholds depend on the neighborhood. The indices `a` need not be increasing. -/
theorem normalOn_of_escape {f : ℂ → ℂ} (hf : Continuous f) {U : Set ℂ} (ho : IsOpen U)
    (he : ∀ x ∈ U, ∃ V ∈ 𝓝 x, ∀ A : ℝ, ∃ N : ℕ,
      ∀ n ≥ N, ∀ z ∈ V, A < ‖f^[n] z‖) : SphericalNormalOn f U := by
  let : UniformSpace (OnePoint ℂ) := uniformSpaceOfCompactR1
  intro a
  by_cases h : ∃ k, ∃ᶠ n in atTop, a n = k
  · obtain ⟨k, hk⟩ := h
    obtain ⟨φ, hφ, hconst⟩ := extraction_of_frequently_atTop hk
    refine ⟨φ, hφ, fun z => ↑(f^[k] z),
      (OnePoint.continuous_coe.comp (hf.iterate k)).continuousOn, ?_⟩
    intro K _ _ s hs
    filter_upwards with n z _
    rw [hconst n]
    exact refl_mem_uniformity hs
  have ha : Tendsto a atTop atTop := by
    refine tendsto_atTop.mpr fun N => ?_
    have hav : ∀ᶠ n in atTop, ∀ k ∈ Iio N, a n ≠ k :=
      (eventually_all_finite (finite_Iio N)).mpr fun k _ => not_frequently.mp fun hk => h ⟨k, hk⟩
    exact hav.mono fun n hn => not_lt.mp fun hl => hn (a n) hl rfl
  refine ⟨id, strictMono_id, fun _ => ∞, continuousOn_const,
    (tendstoLocallyUniformlyOn_iff_forall_isCompact ho).mp ?_⟩
  intro s hs x hx
  obtain ⟨V, hv, hV⟩ := he x hx
  have hinf : ∀ᶠ z : ℂ in coclosedCompact ℂ, (∞, (z : OnePoint ℂ)) ∈ s :=
    Uniform.tendsto_nhds_right.mp OnePoint.tendsto_coe_infty hs
  obtain ⟨K, ⟨_, hc⟩, hK⟩ := hasBasis_coclosedCompact.eventually_iff.mp hinf
  obtain ⟨A, hA⟩ := hc.isBounded.exists_norm_le
  obtain ⟨N, hN⟩ := hV A
  refine ⟨V, mem_nhdsWithin_of_mem_nhds hv, ?_⟩
  filter_upwards [ha.eventually_ge_atTop N] with n hn z hz
  exact hK (fun hk => (hN _ hn z hz).not_ge (hA _ hk))

/-- Place all of `U` in one component before choosing a radius. This step
uses spatial unboundedness of `U`, with no hypothesis on any orbit. -/
theorem unbounded_component_of_normalOn {f : ℂ → ℂ} {U : Set ℂ} (ho : IsOpen U)
    (hc : IsConnected U) (hu : ∀ R : ℝ, ∃ z ∈ U, R < ‖z‖) (hn : SphericalNormalOn f U) :
    ∃ x ∈ U, x ∈ sphericalFatou f ∧ U ⊆ connectedComponentIn (sphericalFatou f) x ∧
      IsOpen (connectedComponentIn (sphericalFatou f) x) ∧
      IsConnected (connectedComponentIn (sphericalFatou f) x) ∧
      ∀ R : ℝ, ∃ z ∈ connectedComponentIn (sphericalFatou f) x, R < ‖z‖ := by
  obtain ⟨x, hx⟩ := hc.nonempty
  have hU : U ⊆ sphericalFatou f := fun _ hy => ⟨U, ho, hy, hn⟩
  have hsub := hc.isPreconnected.subset_connectedComponentIn hx hU
  refine ⟨x, hx, hU hx, hsub, (isOpen_sphericalFatou f).connectedComponentIn,
    isConnected_connectedComponentIn_iff.mpr (hU hx), fun R => ?_⟩
  obtain ⟨z, hz, hR⟩ := hu R
  exact ⟨z, hsub hz, hR⟩

end Baker

open Baker

/-- Only the limsup enters the strict conjecture. Replace the witness's
circle maximum by the supremum for every positive radius. -/
theorem StandardWitness.unbounded_component (h : StandardWitness) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ (¬ ∃ p : Polynomial ℂ, ∀ z, f z = p.eval z) ∧
      (let M := fun r : ℝ => sSup ((fun z => ‖f z‖) '' {z | ‖z‖ = r})
       limsup (fun r => (↑(Real.log (Real.log (M r)) / Real.log r) : EReal)) atTop < ↑(1/2 : ℝ)) ∧
      ∃ x ∈ sphericalFatou f, ∀ R : ℝ, ∃ z ∈ connectedComponentIn (sphericalFatou f) x, R < ‖z‖ := by
  obtain ⟨f, M, U, hf, ht, hm, _, hρ, ho, hc, hu, he⟩ := h
  have hn : SphericalNormalOn f U := by
    refine normalOn_of_escape hf.continuous ho fun x hx => ?_
    obtain ⟨δ, hd, hδ⟩ := he x hx
    exact ⟨Metric.ball x δ, Metric.ball_mem_nhds x hd, by simpa [Metric.mem_ball, dist_eq_norm]⟩
  obtain ⟨x, _, hx, _, _, _, hfar⟩ := unbounded_component_of_normalOn ho hc hu hn
  refine ⟨f, hf, ht, ?_, x, hx, hfar⟩
  refine lt_of_eq_of_lt (limsup_congr ?_) (hρ.trans_lt (EReal.coe_lt_coe (by norm_num)))
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  rw [(hm r hr).csSup_eq]
