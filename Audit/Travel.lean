module

public import Audit.Stable

/-! Simultaneous path lifting. The parameter space will be a square for
the polynomials Q and an interval for any one admissible perturbation. -/

@[expose] public noncomputable section

open Real Set Filter Topology
open scoped unitInterval

namespace Baker.Family

variable {x : Input} {N j : ℕ} {b : ℂ} {T : Type*} [TopologicalSpace T]
  {s : T → I} {g : T → ℂ → ℂ} {v : T → ℂ} (hx : x.Legal N) (hd : Large x.d)
  (F : Family x) (hs : Continuous s) (hp : ∀ t, (F.trial (s t)).Perturb x (g t) b)
  (hg : ∀ f : T → ℂ, Continuous f → Continuous fun t => g t (f t))

include hx hd hs hp hg

theorem cwest (hq : 0 < x.q) {a : T} {Z : ℂ} (hz : Z ∈ (F.trial (s a)).strip x) :
    ContinuousAt (fun t => (F.trial (s t)).regular x (g t) Z) a := by
  have h := F.placed hx hd (s a)
  have hC := F.long hx hd (s a) hq
  have hw : Continuous (fun t => (F.trial (s t)).west Z) := (F.ch.comp hs).neg.mul_const _
  have hL := (continuous_const.sub (hw.div (F.cX.comp hs)
    (fun t => (F.placed hx hd (s t)).nz.2))).continuousAt.clog (hC.sep Z hz).2
  have hP : ContinuousAt (fun t => (F.trial (s t)).westPhase x Z) a := by
    simp only [Trial.westPhase, Trial.m, Trial.p, F.radius]
    exact continuousAt_const.add (continuousAt_const.mul hL)
  exact hP.add ((((hg _ hw).continuousAt.div (F.cbasis.comp hs).continuousAt (h.basis_ne hd hx)).div
    hP.cexp (Complex.exp_ne_zero _)).clog (hC.info h hd hx (hp a) hz).res.slit)

theorem travel (hv : Continuous v) (hl : ∀ t, v t ≠ 0 → v t ∈ Complex.slitPlane)
    (hb : ∀ t, ‖v t‖ ≤ (F.trial (s t)).roof x) (hj : j ≤ x.q) :
    ∃ Z : T → ℂ, Continuous Z ∧ ∀ t, (F.trial (s t)).Trail x (g t) (v t) j (Z t) := by
  let C := fun t => F.trial (s t)
  have h (t) := F.placed hx hd (s t)
  have ho (t) := F.output hx hd (s t)
  induction j with
  | zero =>
    choose u hu using fun t => (hp t).pick (h t) hd hx (ho t) (hb t)
    have hc := F.cpick hx hd hs hp hg hv hu hl hb
    exact ⟨fun t => (C t).loc (C t).X + Complex.log (1+u t), ((F.cloc hx hd).comp hs).add
      ((continuous_const.add hc).clog (fun t => (hu t).cone.1)), fun t => ⟨_, hu t, rfl⟩⟩
  | succ j ih =>
    have hq : 0 < x.q := by omega
    have hc (t) := F.long hx hd (s t) hq
    obtain ⟨W, hw, hh⟩ := ih (by omega)
    have ha (t) := F.trail_admissible hx hd (s t) (hp t) (by omega) (hh t)
    choose Z hz using fun t => (hc t).rung (h t) hd hx (ho t) (hp t) (F.pole_angle hx hd (s t)).2 (ha t)
    refine ⟨Z, continuous_iff_continuousAt.mpr (fun a => ?_), fun t => ⟨_, hz t, hh t⟩⟩
    refine Expands.cont (F := fun t => (C t).regular x (g t)) (S := fun t => (C t).strip x)
      (fun t => (hc t).expands (h t) hd hx (hp t)) (fun t => (hz t).1) (fun t => (hz t).2)
      ((((F.cpole hx hd).comp hs).add hw).continuousAt) ?_ (F.cwest hx hd hs hp hg hq (hz a).1)
    have h₁ := (hz a).below (h a) hd hx (ho a) (hp a) (hc a) (ha a)
    have h₂ := ((F.croof hx hd).comp hs).log (fun t => (ho t).pos.ne')
    filter_upwards [continuousAt_const.eventually_lt h₂.continuousAt h₁] with t ht
    have he : (C t).alt (Z a) = (C a).alt (Z a) := by simp only [C, Trial.alt, F.logR]
    rw [Trial.strip_iff, he]
    exact ⟨(Trial.strip_iff.mp (hz a).1).1, ht.le, (hz a).1.2⟩

end Baker.Family

#print axioms Baker.Family.travel
