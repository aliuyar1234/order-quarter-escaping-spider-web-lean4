module

public import Audit.Budgets

/-! Section 8. The analytic assertion has no time or target at the output,
no product convergence hypothesis, and no hypotheses on future stages. -/

@[expose] public section

open Real Set Filter

namespace Baker

namespace Trial

variable (C : Trial) (x : Input)

noncomputable def entrance (b : ℂ) := b * C.rot * x.y
noncomputable def exit (b : ℂ) := b * C.Y x

/-- The two zero arguments of `out` are ignored by `Fits`. -/
def Perturb (g : ℂ → ℂ) (b : ℂ) := (C.out x 0 0).Fits g b

def demand (b : ℂ) (H : Set ℂ) : Prop :=
  if 1.22 < x.E then request (C.exit x b) (C.D x) x.q (0.88 * x.E) H
  else if 0 < x.q then request (C.exit x b) (C.D x) (x.q - 1) (0.001 * C.D x) H
  else disk (C.exit x b) (C.D x) ⊆ H

structure Works (g : ℂ → ℂ) (b : ℂ) : Prop where
  enter : MapsTo (g^[x.k + x.q + 2]) (disk (C.entrance x b) x.d) (disk (C.exit x b) (C.D x))
  far : ∀ i ≤ x.k + x.q + 2, ∀ z ∈ disk (C.entrance x b) x.d, ‖x.y‖/2 ≤ ‖g^[i] z‖
  pull : ∀ H, g ⁻¹' H ⊆ H → C.demand x b H → request (C.entrance x b) x.d x.q x.E H

variable {C x} {q : ℕ} {E : ℝ} {g : ℂ → ℂ} {b : ℂ}

theorem Works.transfer (hw : C.Works x g b) (hl : Label x (C.D x) q E) :
    Transfer x (C.out x q E) g (C.entrance x b) (C.exit x b) := by
  have ht : (C.out x q E).s - x.s = x.k + x.q + 2 := Nat.add_sub_cancel_left _ _
  constructor
  · rw [ht]; exact hw.enter
  · rw [ht]; exact fun i hi => hw.far i hi.le
  intro H hH hD hP
  apply hw.pull H hH
  unfold demand
  split
  next he =>
    obtain ⟨hq, hE⟩ := hl.shrink he
    subst q E; exact hP (.inl he)
  next he =>
    split
    next hz =>
      obtain ⟨hq, hE⟩ := hl.drop (not_lt.mp he) hz
      have heq : q = x.q - 1 := by omega
      subst E q; exact hP (.inr hz)
    next => exact hD

theorem Placed.extend {N : ℕ} (h : C.Placed x) (hx : x.Legal N) (hd : Large x.d)
    (hD : Large (C.D x)) (ho : C.Output x) (hw : ∀ g b, C.Perturb x g b → C.Works x g b) :
    ∃ y : Input, y.Legal N ∧ Nonempty (Extension x y) := by
  have ht := (hx.time_bound hd).trans (h.sq_le hd)
  obtain ⟨q, E, hl⟩ := next_label hx hD (C.increases x) ht
  have hd0 : 0 < x.d := lt_trans (by norm_num) hx.big
  have hev : Even (C.D x) := by
    rw [C.degree x hd0]; exact (hx.even.add (even_two_mul _)).add (even_two_mul _)
  refine ⟨C.out x q E, ⟨hx.threshold.trans (C.increases x), hx.big.trans_le (C.increases x),
    hev, h.lead_ne hx, ho.lower, ho.upper, ho.lead, ?_, ht, hl.lo, hl.hi, hl.mantissa⟩, ?_⟩
  · apply C.all_roots x _ (h.distant.trans ho.outer) ho.outer
    intro i
    exact (hx.old i).trans (exp_le_exp.mpr
      (div_le_div_of_nonneg_right (h.log_grows hd hx ho) (by norm_num)))
  have hs := h.sizes hd hx
  have hn := h.next hd hx q E
  have hB := (h.oldB hd hx).trans (rpow_le_rpow_of_exponent_le h.one.le
    (by norm_num : (1:ℝ)/4 ≤ 0.74))
  refine ⟨⟨C.left, C.right, C.rot, ?_, h.grow hd hx ho q E, C.unit, hs.1, hs.2, h.spike hd,
    h.derivative q E, h.smallRot hd, fun z hz => h.smallPair_inner hd z (hz.trans hB),
    hn.1, hn.2, hl.shrink, hl.drop, hl.restart, ?_⟩⟩
  · change x.s < x.time; unfold Input.time; omega
  intro f b hf
  exact (hw f b ⟨hf.entire, hf.zero, hf.unit, hf.rot, hf.err⟩).transfer hl

end Trial

/-- The part of Proposition 2 needed for the construction. Only the lower
bound on log R from (3.2) is used, and the analytic tail need only be
tested against entire errors. The choices precede both g and H. -/
def Proposition2 : Prop := ∀ᶠ d : ℕ in atTop, ∀ x : Input, x.d = d → x.Legal 0 →
  ∃ C : Trial, C.Placed x ∧ C.Output x ∧ ∀ g b, C.Perturb x g b → C.Works x g b

theorem oneStep_of_proposition2 (hp : Proposition2) : OneStep := by
  obtain ⟨N, hn⟩ := eventually_atTop.mp (Large.eventually.and hp)
  refine ⟨N, fun x hx => ?_⟩
  obtain ⟨hd, hw⟩ := hn _ hx.threshold
  obtain ⟨C, hc, ho, hg⟩ := hw x rfl (hx.weaken (Nat.zero_le _))
  exact hc.extend hx hd (hn _ (hx.threshold.trans (C.increases x))).1 ho hg

end Baker

#print axioms Baker.oneStep_of_proposition2
