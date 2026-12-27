module

public import Audit.Travel

/-! The projections of the nonpositive and nonnegative crossings are
closed and cover the parameter interval. Their intersection supplies the
angle of h. This does not require uniqueness of the crossing time. -/

@[expose] public noncomputable section

open Real Set
open scoped unitInterval

namespace Baker

theorem bracket {W : I × I → ℂ} (hw : Continuous W)
    (hl : ∀ s, (W (s,0)).re < 0) (hr : ∀ s, 0 < (W (s,1)).re)
    (hu : ∀ t, 0 ≤ (W (0,t)).im) (hd : ∀ t, (W (1,t)).im ≤ 0) :
    ∃ s : I, ∀ y : ℝ, ∃ t : I, (W (s,t)).re = 0 ∧ |y| ≤ |y-(W (s,t)).im| := by
  let A := {p | (W p).re = 0}
  let B := A ∩ {p | (W p).im ≤ 0}
  let C := A ∩ {p | 0 ≤ (W p).im}
  have ha : IsClosed A := isClosed_eq (Complex.continuous_re.comp hw) continuous_const
  have hb : IsClosed B := ha.inter (isClosed_le (Complex.continuous_im.comp hw) continuous_const)
  have hc : IsClosed C := ha.inter (isClosed_le continuous_const (Complex.continuous_im.comp hw))
  have hit (s : I) : ∃ t : I, (s,t) ∈ A :=
    intermediate_value_univ 0 1 (Complex.continuous_re.comp
      (hw.comp (continuous_const.prodMk continuous_id))) ⟨(hl s).le, (hr s).le⟩
  have cover : (univ : Set I) ⊆ Prod.fst '' B ∪ Prod.fst '' C := by
    intro s _
    obtain ⟨t, ht⟩ := hit s
    rcases le_total (W (s,t)).im 0 with h | h
    · exact Or.inl ⟨_, ⟨ht,h⟩, rfl⟩
    exact Or.inr ⟨_, ⟨ht,h⟩, rfl⟩
  obtain ⟨u, h₁⟩ := hit 1
  obtain ⟨v, h₀⟩ := hit 0
  obtain ⟨s, _, ⟨⟨s₁,t₁⟩, ⟨he,hi⟩, rfl⟩, ⟨⟨s₂,t₂⟩, ⟨he',hi'⟩, heq⟩⟩ :=
    isPreconnected_closed_iff.mp isPreconnected_univ _ _
      (hb.isCompact.image continuous_fst).isClosed (hc.isCompact.image continuous_fst).isClosed cover
      ⟨1, mem_univ _, _, ⟨h₁, hd u⟩, rfl⟩ ⟨0, mem_univ _, _, ⟨h₀, hu v⟩, rfl⟩
  change s₂ = s₁ at heq; subst s₂
  refine ⟨s₁, fun y => ?_⟩
  rcases le_total 0 y with hy | hy
  · change (W (s₁,t₁)).im ≤ 0 at hi
    exact ⟨t₁, he, (abs_of_nonneg hy).le.trans (le_trans (by linarith) (le_abs_self _))⟩
  exact ⟨t₂, he', (abs_of_nonpos hy).le.trans ((neg_le_neg (sub_le_self _ hi')).trans (neg_le_abs _))⟩

def Trial.Bracket (C : Trial) (x : Input) := ∀ y : ℝ, ∃ v Z : ℂ,
  C.Trail x (C.Q x) v x.q Z ∧ (Complex.log v).im = 0 ∧ (Z-C.rise x (C.Q x)).re = 0 ∧
    |y| ≤ |y-(Z-C.rise x (C.Q x)).im|

theorem Family.bracket {x : Input} {N : ℕ} (hx : x.Legal N) (hd : Large x.d) (F : Family x)
    (hD : ∀ s, Large ((F.trial s).D x)) : ∃ s, (F.trial s).Bracket x := by
  let C := F.trial
  let r := fun p : I × I => (p.2:ℝ) * (C p.1).roof x
  have hp (s) : (C s).Perturb x ((C s).Q x) 1 := (F.placed hx hd s).fits 0 0
  have cr : Continuous r := (continuous_subtypeVal.comp continuous_snd).mul ((F.croof hx hd).comp continuous_fst)
  have hr (p) : 0 ≤ r p := mul_nonneg p.2.property.1 (F.output hx hd p.1).pos.le
  have hl (p) (hn : (r p:ℂ) ≠ 0) : (r p:ℂ) ∈ Complex.slitPlane :=
    Complex.ofReal_mem_slitPlane.mpr (lt_of_le_of_ne (hr p) (Complex.ofReal_ne_zero.mp hn).symm)
  have hb (p) : ‖(r p:ℂ)‖ ≤ (C p.1).roof x := by
    rw [Complex.norm_real, norm_of_nonneg (hr p)]
    exact mul_le_of_le_one_left (F.output hx hd p.1).pos.le p.2.property.2
  obtain ⟨Z, hz, ht⟩ := F.travel hx hd continuous_fst (fun p : I × I => hp p.1)
    (F.cQ hx hd continuous_fst) (v := fun p => r p) cr.ofReal hl hb le_rfl
  let W := fun p : I × I => Z p - (C p.1).rise x ((C p.1).Q x)
  have hw : Continuous W := hz.sub ((F.crise hx hd).comp continuous_fst)
  have left (s) : (W (s,0)).re < 0 := by
    have hh := ht (s,0)
    rw [show r (s,0) = 0 by simp [r], Complex.ofReal_zero] at hh
    exact F.bottom_left hx hd s (hp s) hh
  have right (s) : 0 < (W (s,1)).re := by
    apply F.bottom_right hx hd s (hp s) (ht (s,1))
    have ho := F.output hx hd s
    apply ((F.placed hx hd s).endlog_span hd hx ho F.active (hD s)).2.trans
    apply log_le_log ho.pos
    change (C s).roof x ≤ ‖(C s).Y x + (C s).Y x * (r (s,1):ℂ)‖
    rw [show r (s,1) = (C s).roof x by simp [r], ← mul_one_add, norm_mul,
      ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real, norm_of_nonneg (by linarith [ho.pos])]
    exact (le_add_of_nonneg_left zero_le_one).trans (le_mul_of_one_le_left (by linarith [ho.pos]) ho.Y_large.le)
  have angle (s t) : |(W (s,t)).im + (0.6*(s:ℝ)-0.3)| ≤ 0.03 := by
    rw [show W (s,t) = _ from rfl, Complex.sub_im, abs_le]
    constructor <;> linarith [abs_le.mp (F.bottom_angle hx hd s (ht (s,t))),
      abs_le.mp (F.bottom_rise hx hd s (hp s)).2]
  obtain ⟨s, hs⟩ := Baker.bracket hw left right
    (fun t => by have hh := angle 0 t; norm_num at hh; linarith [abs_le.mp hh])
    (fun t => by have hh := angle 1 t; norm_num at hh; linarith [abs_le.mp hh])
  refine ⟨s, fun y => ?_⟩
  obtain ⟨t, he, hi⟩ := hs y
  exact ⟨_, _, ht (s,t), by rw [← Complex.ofReal_log (hr _), Complex.ofReal_im], he, hi⟩

end Baker

#print axioms Baker.Family.bracket
