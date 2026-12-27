module

public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
Topological part of the ramified-sheet argument. Take the logarithm relative
to the critical value, so the base is a convex rectangle about zero. A lift
of a contraction of the punctured base compares points on *all* sheets.
-/

public section

open Set
open scoped unitInterval

namespace Baker

@[expose] def punctured (V : Set ℂ) : Set V := {z | (z : ℂ) ≠ 0}

private theorem same_side {A : Type*} [TopologicalSpace A] [PreconnectedSpace A]
    {d : A → ℝ} {r : ℝ} (hd : Continuous d) (avoid : ∀ a, d a ≠ r)
    (a b : A) (ha : d a < r) : d b < r := by
  by_contra! hb
  obtain ⟨x, hx⟩ := intermediate_value_univ a b hd ⟨ha.le, hb⟩
  exact avoid x hx

private theorem cover_barrier {V : Set ℂ} (hc : Convex ℝ V) (hz : 0 ∈ V)
    {E : Type*} [TopologicalSpace E] [PreconnectedSpace E] {p : E → punctured V}
    (cov : IsCoveringMap p) {d : E → ℝ} (hd : Continuous d) {r ρ : ℝ} (hρ : 0 < ρ)
    (bar : ∀ x, ‖((p x).val : ℂ)‖ < ρ → d x ≠ r)
    (a b : E) (ha : ‖((p a).val : ℂ)‖ < ρ) (hb : ‖((p b).val : ℂ)‖ < ρ)
    (ha' : d a < r) : d b < r := by
  let F := fun x => ((p x).val : ℂ)
  have hF : Continuous F := continuous_subtypeVal.comp (continuous_subtypeVal.comp cov.continuous)
  let s := fun tx : I × E => ρ / (ρ + (tx.1 : ℝ) * ‖F tx.2‖)
  have den (tx : I × E) : ρ ≤ ρ + (tx.1 : ℝ) * ‖F tx.2‖ :=
    le_add_of_nonneg_right (mul_nonneg tx.1.property.1 (norm_nonneg _))
  have pos (tx) : 0 < s tx := div_pos hρ (hρ.trans_le (den tx))
  have upper (tx) : s tx ≤ 1 := (div_le_one (hρ.trans_le (den tx))).mpr (den tx)
  have hs : Continuous s := continuous_const.div
    (continuous_const.add ((continuous_subtypeVal.comp continuous_fst).mul
      (hF.norm.comp continuous_snd))) fun tx => (hρ.trans_le (den tx)).ne'
  let H : C(I × E, punctured V) :=
    ⟨fun tx => ⟨⟨s tx • F tx.2, hc.smul_mem_of_zero_mem hz (p tx.2).val.property
      ⟨(pos tx).le, upper tx⟩⟩, smul_ne_zero (pos tx).ne' (p tx.2).property⟩,
      ((hs.smul (hF.comp continuous_snd)).subtype_mk _).subtype_mk _⟩
  have h0 (x : E) : H (0, x) = p (ContinuousMap.id E x) := by
    apply Subtype.ext; apply Subtype.ext
    change s (0, x) • F x = F x
    simp [s, hρ.ne']
  let L := cov.liftHomotopy H (ContinuousMap.id E) h0
  have l0 (x : E) : L (0, x) = x := cov.liftHomotopy_zero H _ h0 x
  have ln (t : I) (x : E) : ‖F (L (t, x))‖ = s (t, x) * ‖F x‖ := by
    have he : p (L (t, x)) = H (t, x) := congrFun (cov.liftHomotopy_lifts H _ h0) (t, x)
    change ‖((p (L (t, x))).val : ℂ)‖ = _
    rw [he]
    change ‖s (t, x) • F x‖ = _
    rw [norm_smul, Real.norm_of_nonneg (pos _).le]
  have vert (x) (hx : ‖F x‖ < ρ) (t) : d (L (t, x)) ≠ r := by
    apply bar
    change ‖F (L (t, x))‖ < ρ
    rw [ln]
    exact (mul_le_of_le_one_left (norm_nonneg _) (upper _)).trans_lt hx
  have horiz (x) : d (L (1, x)) ≠ r := by
    apply bar
    change ‖F (L (1, x))‖ < ρ
    rw [ln, show s (1, x) = ρ / (ρ + ‖F x‖) by simp [s], div_mul_eq_mul_div]
    apply (div_lt_iff₀ (by positivity)).mpr
    nlinarith [sq_pos_of_pos hρ]
  have line (x) : Continuous (fun t : I => d (L (t, x))) :=
    hd.comp (L.continuous.comp (continuous_id.prodMk continuous_const))
  have top : Continuous (fun x => d (L (1, x))) :=
    hd.comp (L.continuous.comp (continuous_const.prodMk continuous_id))
  have ha1 := same_side (line a) (vert a ha) 0 1 (by simpa [l0] using ha')
  have hb1 := same_side top horiz a b ha1
  simpa [l0] using same_side (line b) (vert b hb) 1 0 hb1

/-- A barrier for the whole connected sheet, including the deleted fiber.
In the application `X = Ω`, `p = log(g / g(h))` and `d x = |x - h|`.
The proper-map and punctured-domain hypotheses are checked on paper. -/
theorem sheet_barrier {X : Type*} [TopologicalSpace X] [T2Space X]
    {V : Set ℂ} (hc : Convex ℝ V) (hz : 0 ∈ V) {p : X → V}
    (hp : IsProperMap p) (fin : ∀ y, (p ⁻¹' {y}).Finite)
    (loc : IsLocalHomeomorphOn p (p ⁻¹' punctured V)) (dense : Dense (p ⁻¹' punctured V))
    (conn : IsPreconnected (p ⁻¹' punctured V)) {d : X → ℝ} (hd : Continuous d)
    {r ρ : ℝ} (hρ : 0 < ρ) (bar : ∀ x, d x = r → ρ ≤ ‖(p x : ℂ)‖)
    {h : X} (hzero : (p h : ℂ) = 0) (hin : d h < r) :
    ∀ x, ‖(p x : ℂ)‖ < ρ → d x < r := by
  intro x hx
  by_contra! hge
  have hout : r < d x := lt_of_le_of_ne hge (fun he => (bar x he.symm).not_gt hx)
  have hopen : IsOpen {y | ‖(p y : ℂ)‖ < ρ} :=
    isOpen_lt (continuous_subtypeVal.comp hp.continuous).norm continuous_const
  obtain ⟨a, ha, ha₁, ha₂⟩ := dense.exists_mem_open (hopen.inter (isOpen_lt hd continuous_const))
    ⟨h, (show ‖(p h : ℂ)‖ < ρ by rw [hzero, norm_zero]; exact hρ), hin⟩
  obtain ⟨b, hb, hb₁, hb₂⟩ := dense.exists_mem_open (hopen.inter (isOpen_lt continuous_const hd))
    ⟨x, hx, hout⟩
  let _ := isPreconnected_iff_preconnectedSpace.mp conn
  have cov := (hp.isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn
    (fun y _ => fin y) loc).isCoveringMap_restrictPreimage
  exact (not_lt_of_ge hb₂.le) (cover_barrier hc hz cov (hd.comp continuous_subtypeVal) hρ
    (fun z hz he => (bar z he).not_gt hz) ⟨a, ha⟩ ⟨b, hb⟩ ha₁ hb₁ ha₂)

/-- A second point over zero would give a separating sphere avoiding the
finite fiber. Its image is closed, so the barrier lemma rules this out. -/
theorem sheet_unique {X : Type*} [MetricSpace X]
    {V : Set ℂ} (hc : Convex ℝ V) (hz : 0 ∈ V) {p : X → V}
    (hp : IsProperMap p) (fin : ∀ y, (p ⁻¹' {y}).Finite)
    (loc : IsLocalHomeomorphOn p (p ⁻¹' punctured V)) (dense : Dense (p ⁻¹' punctured V))
    (conn : IsPreconnected (p ⁻¹' punctured V)) {h : X} (hzero : (p h : ℂ) = 0) :
    ∀ x, (p x : ℂ) = 0 → x = h := by
  intro x hx
  by_contra ne
  obtain ⟨r, hr, miss⟩ := (Ioo_infinite (dist_pos.mpr ne)).exists_notMem_finite
    ((fin (p h)).image fun y => dist y h)
  have out : p h ∈ (p '' Metric.sphere h r)ᶜ := by
    rintro ⟨z, hz, he⟩
    exact miss ⟨z, he, Metric.mem_sphere.mp hz⟩
  obtain ⟨ρ, hρ, hsub⟩ := Metric.mem_nhds_iff.mp
    ((hp.isClosedMap _ Metric.isClosed_sphere).isOpen_compl.mem_nhds out)
  have bar (z : X) (he : dist z h = r) : ρ ≤ ‖(p z : ℂ)‖ := by
    by_contra! hlt
    have hin : p z ∈ Metric.ball (p h) ρ := by
      rw [Metric.mem_ball, Subtype.dist_eq, hzero, dist_zero_right]; exact hlt
    exact hsub hin ⟨z, Metric.mem_sphere.mpr he, rfl⟩
  exact hr.2.not_ge (sheet_barrier hc hz hp fin loc dense conn (continuous_id.dist continuous_const)
    hρ bar hzero (by simpa using hr.1) x (by rwa [hx, norm_zero])).le

end Baker

#print axioms Baker.sheet_barrier
#print axioms Baker.sheet_unique
