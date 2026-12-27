module

public import Audit.Entry
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Maps.Proper.Basic

/-! Invert a holomorphic map on a rectangle by two real intermediate
value arguments. Projecting the complex chord onto an arbitrary line
keeps the derivative estimates, even for very short chords. -/

@[expose] public noncomputable section

open Real Set Filter Topology

namespace Baker

def rect (l r b : ℝ) := {z : ℂ | z.re ∈ Icc l r ∧ |z.im| ≤ b}

theorem convex_rect (l r b : ℝ) : Convex ℝ (rect l r b) := by
  simp only [rect, mem_Icc, abs_le, ofPred_and]
  exact ((convex_halfSpace_re_ge l).inter (convex_halfSpace_re_le r)).inter
    ((convex_halfSpace_im_ge _).inter (convex_halfSpace_im_le _))

variable {F : ℂ → ℂ} {S : Set ℂ} {l r b A : ℝ} {w z : ℂ}

theorem chord_projection (hc : Convex ℝ S) (hf : ∀ v ∈ S, DifferentiableAt ℂ F v)
    (hw : w ∈ S) (hz : z ∈ S) (hn : z ≠ w) (a : ℂ) :
    ∃ v ∈ S, ((F z - F w) / (z-w) * a).re = (deriv F v * a).re := by
  let e := fun t : ℂ => w + t * (z-w)
  let u := fun t : ℝ => (F (e t) / (z-w) * a).re
  have mem (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : e t ∈ S := hc.add_smul_sub_mem hw hz ht
  have hd (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt u (deriv F (e t)*a).re t := by
    have he : HasDerivAt e (z-w) t := by
      simpa only [one_mul] using ((hasDerivAt_id' (t:ℂ)).mul_const (z-w)).const_add w
    have hh := ((((hf _ (mem t ht)).hasDerivAt.comp _ he).div_const (z-w)).mul_const a).real_of_complex
    rw [mul_div_cancel_right₀ _ (sub_ne_zero.mpr hn)] at hh; exact hh
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope u _ zero_lt_one
    (fun t h => (hd t h).continuousAt.continuousWithinAt) (fun t h => hd t (Ioo_subset_Icc_self h))
  refine ⟨e t, mem t (Ioo_subset_Icc_self ht), ?_⟩
  simpa [u, e, sub_div, sub_mul] using he.symm

structure Expands (F : ℂ → ℂ) (S : Set ℂ) (A : ℝ) : Prop where
  cv : Convex ℝ S
  pos : 0 < A
  diff : ∀ v ∈ S, DifferentiableAt ℂ F v
  lower : ∀ v ∈ S, A ≤ (deriv F v).re

namespace Expands

variable (h : Expands F S A)

include h

theorem chord (hw : w ∈ S) (hz : z ∈ S) (hn : z ≠ w) :
    A ≤ ((F z - F w) / (z-w)).re := by
  obtain ⟨v, hv, he⟩ := chord_projection h.cv h.diff hw hz hn 1
  simp only [mul_one] at he
  exact (h.lower v hv).trans_eq he.symm

theorem bound (hw : w ∈ S) (hz : z ∈ S) : A * ‖z-w‖ ≤ ‖F z - F w‖ := by
  by_cases hn : z = w
  · simp [hn]
  have hh := (h.chord hw hz hn).trans (Complex.re_le_norm _)
  rwa [norm_div, le_div_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hn))] at hh

theorem inj (hw : w ∈ S) (hz : z ∈ S) (he : F z = F w) : z = w := by
  by_contra hn
  have hh := h.bound hw hz
  rw [he, sub_self, norm_zero] at hh
  exact (mul_pos h.pos (norm_pos_iff.mpr (sub_ne_zero.mpr hn))).not_ge hh

theorem cone {c : ℝ} (ha : ∀ v ∈ S, |(deriv F v).im| ≤ c * (deriv F v).re)
    (hw : w ∈ S) (hz : z ∈ S) :
    |((F z - F w) / (z-w)).im| ≤ c * ((F z - F w) / (z-w)).re := by
  by_cases hn : z = w
  · simp [hn]
  obtain ⟨v, hv, he⟩ := chord_projection h.cv h.diff hw hz hn (c+Complex.I)
  obtain ⟨u, hu, hg⟩ := chord_projection h.cv h.diff hw hz hn (c-Complex.I)
  simp [Complex.mul_re] at he hg
  rw [abs_le]; constructor <;> linarith [(abs_le.mp (ha v hv)).2, (abs_le.mp (ha u hu)).1]

theorem vertical (hw : w ∈ S) (hz : z ∈ S) (hr : w.re = z.re) (hi : w.im ≤ z.im) :
    A * (z.im - w.im) ≤ (F z).im - (F w).im := by
  rcases hi.eq_or_lt with he | ht
  · rw [Complex.ext hr he, sub_self, sub_self, mul_zero]
  have hn : z ≠ w := fun he => ht.ne (congrArg Complex.im he.symm)
  have hh := mul_le_mul_of_nonneg_right (h.chord hw hz hn) (sub_nonneg.mpr ht.le)
  apply hh.trans_eq
  have he := congrArg Complex.im (div_mul_cancel₀ (F z - F w) (sub_ne_zero.mpr hn))
  rwa [Complex.mul_im, Complex.sub_re, hr, sub_self, mul_zero, add_zero, Complex.sub_im,
    Complex.sub_im] at he

end Expands

theorem solve_rect (h : Expands F (rect l r b) A) (hlr : l ≤ r) (hb : 0 ≤ b)
    (left : ∀ v ∈ rect l r b, v.re = l → (F v).re ≤ w.re)
    (right : ∀ v ∈ rect l r b, v.re = r → w.re ≤ (F v).re)
    (middle : ∀ t ∈ Icc l r, ∃ M : ℝ, |(F t).im - w.im| ≤ M*b ∧ 0 < M ∧
      ∀ v ∈ rect l r b, v.re = t → M ≤ (deriv F v).re) :
    ∃ z ∈ rect l r b, F z = w := by
  let _ := isPreconnected_iff_preconnectedSpace.mp (isPreconnected_Icc (a := l) (b := r))
  let _ := isPreconnected_iff_preconnectedSpace.mp (isPreconnected_Icc (a := -b) (b := b))
  let P := fun (t s : ℝ) => (t:ℂ) + s * Complex.I
  have hP (t s : ℝ) : (P t s).re = t ∧ (P t s).im = s := by simp [P]
  have mem (t : Icc l r) (s : Icc (-b) b) : P t s ∈ rect l r b := by
    rw [rect, mem_ofPred, (hP _ _).1, (hP _ _).2, abs_le]; exact ⟨t.property, s.property⟩
  have cv (t : Icc l r) : Expands F {v ∈ rect l r b | v.re = t} (middle t t.property).choose := by
    have ha := (middle t t.property).choose_spec
    refine ⟨?_, ha.2.1, fun v hv => h.diff _ hv.1, fun v hv => ha.2.2 v hv.1 hv.2⟩
    rintro z ⟨hz, he⟩ v ⟨hv, hg⟩ a d ha hd had
    refine ⟨h.cv hz hv ha hd had, ?_⟩
    rw [Complex.add_re, Complex.smul_re, Complex.smul_re, he, hg, ← add_smul, had, one_smul]
  have hF : Continuous (fun p : (Icc l r) × (Icc (-b) b) => F (P p.1 p.2)) :=
    continuous_iff_continuousAt.mpr fun p => (h.diff _ (mem p.1 p.2)).continuousAt.comp
      (f := fun p : (Icc l r) × (Icc (-b) b) => P p.1 p.2)
      (show Continuous (fun p : (Icc l r) × (Icc (-b) b) => P p.1 p.2) by unfold P; fun_prop).continuousAt
  have ex (t : Icc l r) : ∃ s : Icc (-b) b, (F (P t s)).im = w.im := by
    have hh := abs_le.mp (middle t t.property).choose_spec.1
    let u : Icc (-b) b := ⟨-b, left_mem_Icc.mpr (by linarith)⟩
    let v : Icc (-b) b := ⟨b, right_mem_Icc.mpr (by linarith)⟩
    have ht : (t.val:ℂ) ∈ {a ∈ rect l r b | a.re = t} := ⟨⟨t.property, by simpa⟩, rfl⟩
    have h1 := (cv t).vertical (w := P t u) ⟨mem _ _, (hP _ _).1⟩ ht (hP _ _).1
      (by simp [P, u, hb])
    have h2 := (cv t).vertical ht (z := P t v) ⟨mem _ _, (hP _ _).1⟩ (hP _ _).1.symm
      (by simp [P, v, hb])
    rw [Complex.ofReal_im, (hP _ _).2, zero_sub, show u.val = -b by rfl, neg_neg] at h1
    rw [Complex.ofReal_im, (hP _ _).2, sub_zero, show v.val = b by rfl] at h2
    exact intermediate_value_univ u v (Complex.continuous_im.comp (hF.comp
      ((continuous_const (y := t)).prodMk continuous_id))) ⟨show (F (P t u)).im ≤ _ by linarith,
        show _ ≤ (F (P t v)).im by linarith⟩
  choose s hs using ex
  have cs : Continuous s := by
    apply continuous_of_isClosed_graph
    have he : Function.graph s = {p | (F (P p.1 p.2)).im = w.im} := by
      ext ⟨t, u⟩
      change s t = u ↔ (F (P t u)).im = w.im
      refine ⟨fun e => e ▸ hs t, fun hu => ?_⟩
      have le (a d : Icc (-b) b) (ha : (F (P t a)).im = w.im) (hd : (F (P t d)).im = w.im) : a ≤ d := by
        by_contra! ht
        have hh := h.vertical (mem t d) (mem t a) ((hP _ _).1.trans (hP _ _).1.symm)
          (by rw [(hP _ _).2, (hP _ _).2]; exact ht.le)
        rw [(hP _ _).2, (hP _ _).2, ha, hd, sub_self] at hh
        exact (mul_pos h.pos (sub_pos.mpr ht)).not_ge hh
      exact le_antisymm (le _ _ (hs t) hu) (le _ _ hu (hs t))
    rw [he]; exact isClosed_eq (Complex.continuous_im.comp hF) continuous_const
  let a : Icc l r := ⟨l, left_mem_Icc.mpr hlr⟩
  let d : Icc l r := ⟨r, right_mem_Icc.mpr hlr⟩
  obtain ⟨t, ht⟩ := intermediate_value_univ a d
    (Complex.continuous_re.comp (hF.comp (continuous_id.prodMk cs)))
    (show w.re ∈ _ from ⟨left _ (mem a (s a)) (hP _ _).1, right _ (mem d (s d)) (hP _ _).1⟩)
  exact ⟨_, mem t (s t), Complex.ext ht (hs t)⟩

end Baker
