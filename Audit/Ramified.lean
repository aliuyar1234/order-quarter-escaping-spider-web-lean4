module

public import Audit.Barrier
public import Mathlib.Analysis.Complex.OpenMapping
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Tactic.Linarith

/-!
Section 6. Apply the abstract covering argument to the component of the
preimage of a sector. The input is an entire map and bounds on the two
circles, the critical points and the incoming path, not a lift of that path.
-/

@[expose] public section

open Set Metric Topology Filter
open scoped unitInterval

namespace Baker

private theorem punctured_ball (a : ℂ) {r : ℝ} (hr : 0 < r) :
    IsPreconnected (ball a r \ {a}) := by
  let e : OpenPartialHomeomorph ℂ ℂ := OpenPartialHomeomorph.univBall a r
  have src (z : ℂ) : z ∈ e.source := by simp [e]
  have tgt : e.target = ball a r := OpenPartialHomeomorph.univBall_target a hr
  have eq : e '' {0}ᶜ = ball a r \ {a} := by
    rw [← tgt]
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      refine ⟨e.map_source (src w), fun he => hw ?_⟩
      apply e.injOn (src w) (src 0)
      simpa [e] using (show e w = a from he)
    · rintro ⟨hz, ha⟩
      refine ⟨e.symm z, fun h => ha ?_, e.right_inv hz⟩
      change e.symm z = 0 at h
      simpa [h, e] using (e.right_inv hz).symm
  rw [← eq, ← Complex.range_exp]
  exact (isPreconnected_range Complex.continuous_exp).image _
    (OpenPartialHomeomorph.continuous_univBall a r).continuousOn

private theorem delete_point {U : Set ℂ} (ho : IsOpen U) (hc : IsPreconnected U) (a : ℂ) :
    IsPreconnected (U \ {a}) := by
  by_cases ha : a ∈ U
  · obtain ⟨r, hr, sub⟩ := Metric.isOpen_iff.mp ho a ha
    rintro u v hu hv cover ⟨x, hx, xu⟩ ⟨y, hy, yv⟩
    by_contra miss
    have hits (s t : Set ℂ) (hs : IsOpen s) (ht : IsOpen t) (xs : (U \ {a} ∩ s).Nonempty)
        (yt : (U \ {a} ∩ t).Nonempty) (cov : U \ {a} ⊆ s ∪ t)
        (dis : ¬ (U \ {a} ∩ (s ∩ t)).Nonempty) : (ball a r \ {a} ∩ s).Nonempty := by
      have hcov : U ⊆ s \ {a} ∪ (t ∪ ball a r) := by
        intro z hz
        by_cases h : z = a
        · exact Or.inr (Or.inr (h.symm ▸ mem_ball_self hr))
        exact (cov ⟨hz, h⟩).imp (fun hzs => ⟨hzs, h⟩) Or.inl
      obtain ⟨i, hi, hsi⟩ := xs
      obtain ⟨j, hj, htj⟩ := yt
      obtain ⟨z, hz, ⟨hzs, hza⟩, hzt | hzb⟩ := hc _ _ (hs.sdiff isClosed_singleton)
        (ht.union isOpen_ball) hcov ⟨i, hi.1, hsi, hi.2⟩ ⟨j, hj.1, Or.inl htj⟩
      · exact (dis ⟨z, ⟨hz, hza⟩, hzs, hzt⟩).elim
      exact ⟨z, ⟨hzb, hza⟩, hzs⟩
    have hitu := hits u v hu hv ⟨x, hx, xu⟩ ⟨y, hy, yv⟩ cover miss
    have hitv := hits v u hv hu ⟨y, hy, yv⟩ ⟨x, hx, xu⟩ (by rwa [union_comm])
      (by rwa [inter_comm v u])
    obtain ⟨z, hz, hzuv⟩ := punctured_ball a hr u v hu hv
      (fun _ h => cover ⟨sub h.1, h.2⟩) hitu hitv
    exact miss ⟨z, ⟨sub hz.1, hz.2⟩, hzuv⟩
  · have eq : U \ {a} = U := by
      ext x
      exact ⟨fun h => h.1, fun h => ⟨h, fun (he : x = a) => ha (he ▸ h)⟩⟩
    rwa [eq]

private theorem delete_finite {U : Set ℂ} (ho : IsOpen U) (hc : IsPreconnected U)
    {F : Set U} (fin : F.Finite) : Dense Fᶜ ∧ IsPreconnected Fᶜ := by
  refine ⟨dense_iff_inter_open.mpr ?_, IsInducing.subtypeVal.isPreconnected_image.mp ?_⟩
  · rintro W hw ⟨x, hx⟩
    have hi := infinite_of_mem_nhds (x : ℂ) ((ho.isOpenMap_subtypeVal W hw).mem_nhds
      (mem_image_of_mem _ hx))
    obtain ⟨_, ⟨y, hy, rfl⟩, h⟩ := hi.exists_notMem_finite (fin.image Subtype.val)
    exact ⟨y, hy, fun h' => h (mem_image_of_mem _ h')⟩
  · have hd (s : Set ℂ) (hs : s.Finite) : IsPreconnected (U \ s) := by
      induction s, hs using Set.Finite.induction_on with
      | empty => simpa
      | @insert a s _ hf ih =>
        rw [show U \ insert a s = (U \ s) \ {a} by ext; simp; tauto]
        exact delete_point (ho.sdiff hf.isClosed) ih a
    rw [show Subtype.val '' Fᶜ = U \ Subtype.val '' F by
      ext z
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x.property, fun ⟨y, hy, he⟩ => hx (Subtype.ext he ▸ hy)⟩
      · rintro ⟨hz, hf⟩
        exact ⟨⟨z, hz⟩, fun h => hf ⟨_, h, rfl⟩, rfl⟩]
    exact hd _ (fin.image _)

/-- `R` is the outer cutoff (the paper uses `4R` here). The condition on
the logarithm fixes the branch in the target sector. -/
structure Sheet (g : ℂ → ℂ) (h : ℂ) (R : ℝ) (S : Set ℂ) : Prop where
  entire : Differentiable ℂ g
  inside : ‖h‖ < R
  value : g h ∈ S
  target : IsOpen S
  slit : ∀ w ∈ S, w / g h ∈ Complex.slitPlane
  convex : Convex ℝ ((fun w => Complex.log (w / g h)) '' S)
  boundary : ∀ z : ℂ, ‖z‖ = R → g z ∉ S
  regular : ∀ z : ℂ, ‖z‖ < R → g z ∈ S → z ≠ h → deriv g z ≠ 0

namespace Sheet

noncomputable def domain (g : ℂ → ℂ) (h : ℂ) (R : ℝ) (S : Set ℂ) :=
  connectedComponentIn (ball 0 R ∩ g ⁻¹' S) h

variable {g : ℂ → ℂ} {h : ℂ} {R : ℝ} {S : Set ℂ} (A : Sheet g h R S)

local notation "Ω" => domain g h R S
local notation "J" => ((fun w => Complex.log (w / g h)) '' S)

private theorem in_base {z : ℂ} (hz : z ∈ Ω) : z ∈ ball 0 R ∩ g ⁻¹' S :=
  connectedComponentIn_subset _ _ hz

private noncomputable def Φ (z : Ω) : J := ⟨_, g z, (in_base z.property).2, rfl⟩
private noncomputable def invLog (y : J) := Complex.exp y * g h

include A

private theorem open_domain : IsOpen Ω :=
  (isOpen_ball.inter (A.target.preimage A.entire.continuous)).connectedComponentIn

private theorem center : h ∈ Ω := mem_connectedComponentIn ⟨by simpa using A.inside, A.value⟩

private theorem nz : g h ≠ 0 := by
  intro he
  exact Complex.slitPlane_ne_zero (A.slit _ A.value) (by simp [he])

private theorem restore {w : ℂ} (hw : w ∈ S) : Complex.exp (Complex.log (w / g h)) * g h = w := by
  rw [Complex.exp_log (Complex.slitPlane_ne_zero (A.slit _ hw)), div_mul_cancel₀ _ A.nz]

private theorem target_zero : 0 ∈ J := ⟨g h, A.value, by simp [A.nz]⟩

private theorem undo (z : Ω) : invLog (Φ z) = g z := A.restore (in_base z.property).2

private theorem log_eq {z : Ω} {y : J} : Φ z = y ↔ g z = invLog y := by
  constructor
  · rintro rfl; exact (A.undo z).symm
  · obtain ⟨y, w, hw, rfl⟩ := y
    intro he
    change g z = Complex.exp (Complex.log (w / g h)) * g h at he
    rw [A.restore hw] at he
    apply Subtype.ext
    change Complex.log (g z / g h) = _
    rw [he]

omit A in
private theorem continuous_inv : Continuous (invLog (g := g) (h := h) (S := S)) :=
  (Complex.continuous_exp.comp continuous_subtypeVal).mul continuous_const

private theorem inv_mem (y : J) : invLog y ∈ S := by
  obtain ⟨y, w, hw, rfl⟩ := y
  change Complex.exp (Complex.log (w / g h)) * g h ∈ S
  rwa [A.restore hw]

private theorem cont : Continuous (Φ (g := g) (h := h) (S := S) (R := R)) :=
  (((A.entire.continuous.comp continuous_subtypeVal).div_const (g h)).clog
    (fun z => A.slit _ (in_base z.property).2)).subtype_mk _

private theorem proper : IsProperMap (Φ (g := g) (h := h) (S := S) (R := R)) := by
  refine isProperMap_iff_isCompact_preimage.mpr ⟨A.cont, ?_⟩
  intro K hk
  have hb : Bornology.IsBounded Ω := isBounded_ball.subset fun _ hz => (in_base hz).1
  have sub : Ω ⊆ closure Ω ∩ (ball 0 R ∩ g ⁻¹' S) :=
    subset_inter subset_closure (fun _ hz => in_base hz)
  have rel : closure Ω ∩ (ball 0 R ∩ g ⁻¹' S) ⊆ Ω :=
    (isPreconnected_connectedComponentIn.subset_closure sub inter_subset_left).subset_connectedComponentIn
      (sub A.center) inter_subset_right
  have eq : Subtype.val '' ((Φ (R := R)) ⁻¹' K) = closure Ω ∩ g ⁻¹' (invLog '' K) := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨subset_closure x.property, Φ x, hx, A.undo x⟩
    · rintro ⟨hc, y, hy, he⟩
      change invLog y = g z at he
      have hle : ‖z‖ ≤ R := by
        have hh : z ∈ closedBall 0 R := closure_minimal
          (fun _ hz => ball_subset_closedBall (in_base hz).1) isClosed_closedBall hc
        simpa using hh
      have hv : g z ∈ S := he ▸ A.inv_mem y
      have hi : ‖z‖ < R := lt_of_le_of_ne hle fun hz => A.boundary _ hz hv
      have hu := rel (show z ∈ _ from ⟨hc, by simpa using hi, hv⟩)
      exact ⟨⟨z, hu⟩, (show Φ (⟨z, hu⟩ : Ω) ∈ K by rwa [(A.log_eq).mpr he.symm]), rfl⟩
  apply IsInducing.subtypeVal.isCompact_iff.mpr
  rw [eq]
  exact hb.isCompact_closure.inter_right ((hk.image continuous_inv).isClosed.preimage
    A.entire.continuous)

private theorem nonconstant : ¬ ∃ w, ∀ z, g z = w := by
  rintro ⟨w, hw⟩
  have hr := (norm_nonneg h).trans A.inside.le
  apply A.boundary (R : ℂ) (by rw [Complex.norm_real, Real.norm_of_nonneg hr])
  rw [hw, ← hw h]
  exact A.value

private theorem analytic : AnalyticOnNhd ℂ g univ := fun z _ => A.entire.analyticAt z

private theorem finite (y : J) : ((Φ (R := R)) ⁻¹' {y}).Finite := by
  apply Set.Finite.of_finite_image (f := Subtype.val) _ Subtype.val_injective.injOn
  have hk := (A.proper.isCompact_preimage (isCompact_singleton (x := y))).image
    continuous_subtypeVal
  by_contra hi
  obtain ⟨z, _, hz⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hi hk Subset.rfl
  have hf : ∃ᶠ x in 𝓝[≠] z, g x = invLog y := by
    apply frequently_nhdsWithin_iff.mpr
    refine (accPt_iff_frequently.mp hz).mono ?_
    rintro _ ⟨hne, x, hx, rfl⟩
    exact ⟨A.log_eq.mp hx, hne⟩
  have he := A.analytic.eq_of_frequently_eq (g := fun _ => invLog y)
    (fun _ _ => analyticAt_const) hf
  exact A.nonconstant ⟨_, congrFun he⟩

private theorem open_log : IsOpenMap (Φ (g := g) (h := h) (S := S) (R := R)) := by
  intro W hw
  have hg := A.analytic.is_constant_or_isOpenMap.resolve_left A.nonconstant
  have he : Φ '' W = invLog ⁻¹' (g '' (Subtype.val '' W)) := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, mem_image_of_mem _ hz, (A.undo z).symm⟩
    · rintro ⟨_, ⟨z, hz, rfl⟩, he⟩
      exact ⟨z, hz, A.log_eq.mpr he⟩
  rw [he]
  exact (hg _ (A.open_domain.isOpenMap_subtypeVal _ hw)).preimage continuous_inv

private theorem local_log : IsLocalHomeomorphOn (Φ (R := R)) (Φ ⁻¹' punctured J) := by
  apply (isLocalHomeomorphOn_iff_isOpenEmbedding_restrict _).mpr
  intro x hx
  have hn : (x : ℂ) ≠ h := by
    intro he
    apply hx
    change Complex.log (g x / g h) = 0
    simp [he, A.nz]
  have hb := in_base x.property
  have hd := A.regular x (by simpa using hb.1) hb.2 hn
  have hleft := (A.entire.analyticAt x).hasStrictDerivAt.eventually_left_inverse hd
  obtain ⟨W, sub, ho, hw⟩ := _root_.mem_nhds_iff.mp
    ((continuous_subtypeVal.tendsto x).eventually hleft)
  refine ⟨W, ho.mem_nhds hw, isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
    ⟨A.cont.comp continuous_subtypeVal, ?_, A.open_log.comp ho.isOpenMap_subtypeVal⟩⟩
  intro u v he
  have hv : g u.val = g v.val := (A.log_eq.mp he).trans (A.undo v.val)
  exact Subtype.ext (Subtype.ext ((sub u.property).symm.trans
    ((congrArg _ hv).trans (sub v.property))))

private theorem punctures : Dense ((Φ (R := R)) ⁻¹' punctured J) ∧
    IsPreconnected ((Φ (R := R)) ⁻¹' punctured J) := by
  have he : (Φ (R := R)) ⁻¹' punctured J = ((Φ (R := R)) ⁻¹' {⟨0, A.target_zero⟩})ᶜ := by
    ext x
    simp [punctured, Subtype.ext_iff]
  rw [he]
  exact delete_finite A.open_domain isPreconnected_connectedComponentIn (A.finite _)

private theorem zero : (Φ (⟨h, A.center⟩ : Ω) : ℂ) = 0 := by
  change Complex.log (g h / g h) = 0
  simp [A.nz]

/-- No other point over the critical value lies on this sheet. -/
theorem unique {z : ℂ} (hz : z ∈ Ω) (he : g z = g h) : z = h := by
  have hf : (Φ (⟨z, hz⟩ : Ω) : ℂ) = 0 := by
    change Complex.log (g z / g h) = 0
    simp [he, A.nz]
  exact congrArg Subtype.val (sheet_unique A.convex A.target_zero A.proper A.finite A.local_log
    A.punctures.1 A.punctures.2 A.zero _ hf)

/-- Used to exclude the opposite ray, where the inverse in Section 4 is regular. -/
theorem avoids {q : S → ℂ} (hc : Continuous q) (hi : ∀ w, ‖q w‖ < R)
    (hq : ∀ w, g (q w) = w) (hne : q ⟨g h, A.value⟩ ≠ h) : Disjoint (range q) Ω := by
  have hs : range (invLog (g := g) (h := h) (S := S)) = S := by
    ext w
    exact ⟨fun ⟨y, hy⟩ => hy ▸ A.inv_mem y, fun hw => ⟨⟨_, w, hw, rfl⟩, A.restore hw⟩⟩
  have hJ := isPreconnected_iff_preconnectedSpace.mp A.convex.isPreconnected
  have hS : IsPreconnected S := hs ▸ isPreconnected_range continuous_inv
  have hT := isPreconnected_iff_preconnectedSpace.mp hS
  refine disjoint_left.mpr ?_
  intro x hx hz
  have hall : Ω ∪ range q ⊆ ball 0 R ∩ g ⁻¹' S := by
    rintro z (h | ⟨w, rfl⟩)
    · exact in_base h
    · exact ⟨by simpa using hi w, by simp [hq]⟩
  have hh := (isPreconnected_connectedComponentIn.union x hz hx
    (isPreconnected_range hc)).subset_connectedComponentIn (Or.inl A.center) hall
  exact hne (A.unique (hh (Or.inr (mem_range_self _))) (hq _))

private theorem confined {δ r : ℝ} (hd : 0 < δ) (hs : δ ≤ 1/3) (hr : 0 < r)
    (bar : ∀ z ∈ Ω, ‖z - h‖ = r → 6 * δ ≤ ‖g z / g h - 1‖)
    (x : Ω) (hx : ‖(Φ x : ℂ)‖ < 3 * δ) : ‖h‖ - r < ‖(x : ℂ)‖ := by
  have sep (z : Ω) (hz : ‖(z : ℂ) - h‖ = r) : 3 * δ ≤ ‖(Φ z : ℂ)‖ := by
    by_contra! lt
    have he := Complex.norm_exp_sub_one_le (show ‖(Φ z : ℂ)‖ ≤ 1 by linarith)
    rw [show Complex.exp (Φ z) = g z / g h from
      Complex.exp_log (Complex.slitPlane_ne_zero (A.slit _ (in_base z.property).2))] at he
    linarith [bar z z.property hz]
  have hc := sheet_barrier A.convex A.target_zero A.proper A.finite A.local_log A.punctures.1
    A.punctures.2 (continuous_subtypeVal.sub continuous_const).norm (by linarith : 0 < 3 * δ)
    sep A.zero (by simpa) x hx
  change ‖(x : ℂ) - h‖ < r at hc
  have hn := norm_sub_norm_le h (x : ℂ)
  rw [norm_sub_rev] at hn
  linarith

/-- An incoming path ending near the critical value lifts from the prescribed
point as far as the requested radius. Only an initial segment is needed,
so this also applies when the endpoint is exactly the critical value. -/
theorem lift {δ r s : ℝ} (hd : 0 < δ) (hs : δ ≤ 1/3) (hr : 0 < r)
    (bar : ∀ z ∈ Ω, ‖z - h‖ = r → 6 * δ ≤ ‖g z / g h - 1‖)
    {a : ℂ} (ha : a ∈ Ω) (lo : ‖a‖ < s) (hi : s ≤ ‖h‖ - r)
    {H : Set ℂ} (back : g ⁻¹' H ⊆ H) {γ : I → ℂ} (hc : Continuous γ)
    (hstart : γ 0 = g a) (stay : ∀ t, γ t ∈ S ∩ H) (miss : ∀ t < 1, γ t ≠ g h)
    (close : ‖γ 1 / g h - 1‖ ≤ δ) :
    ∃ (μ : I → ℂ) (b : I), b < 1 ∧ Continuous μ ∧ μ 0 = a ∧ ‖μ 1‖ = s ∧
      ∀ t, μ t ∈ Ω ∩ H ∧ g (μ t) = γ (t * b) := by
  let ψ (t : I) : J := ⟨_, γ t, (stay t).1, rfl⟩
  have cp : Continuous ψ := ((hc.div_const (g h)).clog
    (fun t => A.slit _ (stay t).1)).subtype_mk _
  have hn (t : I) (ht : t < 1) : ψ t ∈ punctured J := by
    intro hz
    change Complex.log (γ t / g h) = 0 at hz
    have he := A.restore (stay t).1
    rw [hz, Complex.exp_zero, one_mul] at he
    exact miss t ht he.symm
  have hend : ‖(ψ 1 : ℂ)‖ < 3 * δ := by
    have hlog := Complex.norm_log_one_add_half_le_self (close.trans (by linarith : δ ≤ 1 / 2))
    rw [add_comm, sub_add_cancel] at hlog
    change ‖Complex.log (γ 1 / g h)‖ < 3 * δ
    linarith
  obtain ⟨τ, ht, ht'⟩ := (dense_compl_singleton (1 : I)).exists_mem_open
    (isOpen_lt (continuous_subtypeVal.comp cp).norm continuous_const) ⟨1, hend⟩
  have ht1 : τ < 1 := unitInterval.lt_one_iff_ne_one.mpr ht
  let γ' : C(I, punctured J) :=
    ⟨fun t => ⟨ψ (t*τ), hn _ (unitInterval.mul_le_right.trans_lt ht1)⟩,
      (cp.comp (continuous_id.mul continuous_const)).subtype_mk _⟩
  have ha0 : ψ 0 = Φ (⟨a, ha⟩ : Ω) := by
    apply Subtype.ext
    change Complex.log (γ 0 / g h) = Complex.log (g a / g h)
    rw [hstart]
  let a' : ((Φ (R := R)) ⁻¹' punctured J) :=
    ⟨⟨a, ha⟩, mem_preimage.mpr (ha0 ▸ hn 0 zero_lt_one)⟩
  let p := (punctured J).restrictPreimage (Φ (R := R))
  have cov : IsCoveringMap p := (A.proper.isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn
    (fun y _ => A.finite y) A.local_log).isCoveringMap_restrictPreimage
  have h0 : γ' 0 = p a' := by
    apply Subtype.ext
    change ψ (0 * τ) = Φ (⟨a, ha⟩ : Ω)
    rwa [zero_mul]
  let L := cov.liftPath γ' a' h0
  let z (t : I) : Ω := (L t).val
  have hz : Continuous z := continuous_subtypeVal.comp L.continuous
  have hz0 : (z 0 : ℂ) = a := congrArg (fun x => (x.val : ℂ))
    (cov.liftPath_zero γ' a' h0)
  have hz' (t : I) : Φ (z t) = ψ (t * τ) :=
    congrArg Subtype.val (congrFun (cov.liftPath_lifts γ' a' h0) t)
  have hz1 : s < ‖(z 1 : ℂ)‖ := hi.trans_lt (A.confined hd hs hr bar _ (by rwa [hz', one_mul]))
  obtain ⟨v, hv⟩ := intermediate_value_univ 0 1 (continuous_subtypeVal.comp hz).norm
    (show s ∈ Icc ‖(z 0 : ℂ)‖ ‖(z 1 : ℂ)‖ from ⟨by rw [hz0]; exact lo.le, hz1.le⟩)
  refine ⟨fun t => z (t * v), v * τ, unitInterval.mul_le_right.trans_lt ht1,
    (continuous_subtypeVal.comp hz).comp (continuous_id.mul continuous_const), ?_, ?_, ?_⟩
  · simpa using hz0
  · simpa using hv
  intro t
  have he : g (z (t * v)) = γ (t * (v * τ)) := by
    rw [← A.undo, hz', mul_assoc]
    exact A.restore (stay _).1
  have hmem : g (z (t * v)) ∈ H := he.symm ▸ (stay _).2
  exact ⟨⟨(z _).property, back hmem⟩, he⟩

/-- A lift below the critical level stays on the same inverse even upon
re-entering a small disk. Contract its image in the left half of the log
rectangle. The lifted chord need not lie in the backward-invariant set. -/
theorem chord {μ : I → ℂ} (hc : Continuous μ) (hm : ∀ t, μ t ∈ Ω)
    (hn : ∀ t, (Complex.log (g (μ t) / g h)).re < 0) (t : I) :
    ∃ ξ : I → ℂ, Continuous ξ ∧ ξ 0 = μ t ∧ ξ 1 = μ 0 ∧ ∀ s : I, ξ s ∈ Ω ∧
      Complex.log (g (ξ s) / g h) = (1 - (s:ℝ)) • Complex.log (g (μ t) / g h) +
        (s:ℝ) • Complex.log (g (μ 0) / g h) := by
  let F := fun t => Complex.log (g (μ t) / g h)
  have hf : Continuous F := ((A.entire.continuous.comp hc).div_const _).clog
    (fun s => A.slit _ (in_base (hm s)).2)
  have hJ (s) : F s ∈ J := mem_image_of_mem _ (show g (μ s) ∈ S from (in_base (hm s)).2)
  let K := fun u : I × I => (1 - (u.1:ℝ)) • F u.2 + (u.1:ℝ) • F 0
  have hk (u : I × I) : K u ∈ J := A.convex (hJ u.2) (hJ 0)
    (sub_nonneg.mpr u.1.property.2) u.1.property.1 (sub_add_cancel _ _)
  have hk' (u : I × I) : K u ≠ 0 := by
    have hn' (s) : (F s).re < 0 := hn s
    have hr : (K u).re < 0 := by
      simp only [K, Complex.add_re, Complex.smul_re, smul_eq_mul]
      rcases u.1.property.1.eq_or_lt with he | he
      · simpa [← he] using hn' u.2
      exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr u.1.property.2)
        (hn' _).le) (mul_neg_of_pos_of_neg he (hn' 0))
    exact fun e => hr.ne (by rw [e, Complex.zero_re])
  let H : C(I × I, punctured J) := ⟨fun u => ⟨⟨K u, hk u⟩, hk' u⟩,
    (show Continuous K by unfold K; fun_prop).subtype_mk _ |>.subtype_mk _⟩
  let p := (punctured J).restrictPreimage (Φ (R := R))
  have cov : IsCoveringMap p := (A.proper.isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn
    (fun y _ => A.finite y) A.local_log).isCoveringMap_restrictPreimage
  let f : C(I, (Φ (R := R)) ⁻¹' punctured J) := ⟨fun s => ⟨⟨μ s, hm s⟩,
    show F s ≠ 0 from fun e => (hn s).ne (by change (F s).re = _; rw [e, Complex.zero_re])⟩,
    (hc.subtype_mk _).subtype_mk _⟩
  have h0 (s) : H (0, s) = p (f s) := by
    apply Subtype.ext; apply Subtype.ext; change K (0, s) = F s; simp [K]
  let L := cov.liftHomotopy H f h0
  have l0 (s) : L (0, s) = f s := cov.liftHomotopy_zero H f h0 s
  have lk (s v : I) : p (L (s, v)) = H (s, v) := congrFun (cov.liftHomotopy_lifts H f h0) (s, v)
  have lv : (fun s => L (s, 0)) = fun _ => f 0 := by
    refine cov.eq_of_comp_eq (L.continuous.comp (continuous_id.prodMk continuous_const))
      continuous_const ?_ 0 (l0 0)
    funext s; simp only [Function.comp_apply, lk]
    apply Subtype.ext; apply Subtype.ext; change K (s, 0) = F 0
    simp only [K, ← add_smul, sub_add_cancel, one_smul]
  have lt : (fun v => L (1, v)) = fun _ => f 0 := by
    refine cov.eq_of_comp_eq (L.continuous.comp (continuous_const.prodMk continuous_id))
      continuous_const ?_ 0 (congrFun lv 1)
    funext v; simp only [Function.comp_apply, lk]
    apply Subtype.ext; apply Subtype.ext; change K (1, v) = F 0; simp [K]
  refine ⟨fun s => (L (s, t)).val, continuous_subtypeVal.comp (continuous_subtypeVal.comp
    (L.continuous.comp (continuous_id.prodMk continuous_const))), ?_, ?_, fun s => ⟨(L _).val.property, ?_⟩⟩
  · exact congrArg (fun y => (y.val : ℂ)) (l0 t)
  · exact congrArg (fun y => (y.val : ℂ)) (congrFun lt t)
  exact congrArg (fun y => (y.val : ℂ)) (lk s t)

end Sheet
end Baker

#print axioms Baker.Sheet.unique
#print axioms Baker.Sheet.avoids
#print axioms Baker.Sheet.lift
#print axioms Baker.Sheet.chord
