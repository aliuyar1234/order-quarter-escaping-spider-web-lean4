module

public import Audit.Reach

/-! Dependence of the normalizing factors on the angle parameter. In
particular the integer multiplicities do not change with the angle. -/

@[expose] public noncomputable section

open Real Set
open scoped unitInterval

namespace Baker.Family

variable {x : Input} {N : ℕ} (hx : x.Legal N) (hd : Large x.d) (F : Family x)

theorem radius (s : I) : (F.trial s).R = exp F.r := x.trial_norm F.unit _ _ _

theorem ch : Continuous (fun s => (F.trial s).h) := by
  simp only [trial, Input.trial, cis]; have := x.β_cont; fun_prop

theorem ct : Continuous (fun s => (F.trial s).t) :=
  (x.continuous_turn F.r F.v).comp x.β_cont

theorem cX : Continuous (fun s => (F.trial s).X) := F.continuous

theorem cbasis : Continuous (fun s => (F.trial s).basis x) := by
  have := F.ch; have := F.ct; unfold Trial.basis Trial.rot; fun_prop

include hx hd

theorem cQ {T : Type*} [TopologicalSpace T] {s : T → I} (hs : Continuous s)
    (f : T → ℂ) (hf : Continuous f) : Continuous (fun t => (F.trial (s t)).Q x (f t)) :=
  Trial.continuous_Q x (fun t => F.trial (s t)) (fun t => F.radius (s t)) (F.ch.comp hs)
    (F.ct.comp hs) (F.cX.comp hs) (fun t => (F.placed hx hd (s t)).nz.1)
    (fun t => (F.placed hx hd (s t)).nz.2) hf

theorem cY : Continuous (fun s => (F.trial s).Y x) := F.cQ hx hd continuous_id _ F.cX

theorem croof : Continuous (fun s => (F.trial s).roof x) := by
  simp only [Trial.roof, Input.B, Trial.out, Trial.D, Trial.m, Trial.p, F.radius]
  exact (F.cY hx hd).norm.rpow_const (fun _ => Or.inr (exp_pos _).le)

theorem ccap : Continuous (fun s => (F.trial s).cap x) :=
  ((F.croof hx hd).log (fun s => (F.output hx hd s).pos.ne')).div_const _

theorem cK : Continuous (fun s => (F.trial s).K x) := by
  have hu : Continuous (fun s => -1 / (F.trial s).h) :=
    continuous_const.div F.ch (fun s => (F.placed hx hd s).nz.1)
  have := F.cX; have := F.ct
  simp only [Trial.K, Trial.rot, Trial.count, Trial.p, F.radius]; fun_prop

theorem cbase : Continuous (fun s => (F.trial s).baseLog x) := by
  exact ((F.cY hx hd).div (F.cK hx hd) (fun s => (F.placed hx hd s).K_ne hd hx)).clog
    (fun s => ((F.placed hx hd s).base_bounds hd hx).1)

theorem cloc : Continuous (fun s => (F.trial s).loc (F.trial s).X) := by
  refine (F.cX.div F.ch.neg (fun s => neg_ne_zero.mpr (F.placed hx hd s).nz.1)).clog fun s => ?_
  have h := (F.placed hx hd s).nz
  apply slit_of_angle (div_ne_zero h.2 (neg_ne_zero.mpr h.1))
  have hf : |x.φ| ≤ 1 := by unfold Input.φ; split <;> norm_num
  change |((F.trial s).loc (F.trial s).X).im| ≤ 3
  rw [abs_le]; constructor <;> linarith [abs_le.mp hf, abs_le.mp (F.X_angle hx hd s)]

theorem cpole : Continuous (fun s => (F.trial s).pole x) := by
  refine (F.ch.neg.div F.cbasis (fun s => (F.placed hx hd s).basis_ne hd hx)).clog fun s => ?_
  have h := F.placed hx hd s
  exact slit_of_angle (div_ne_zero (neg_ne_zero.mpr h.nz.1) (h.basis_ne hd hx))
    ((F.pole_angle hx hd s).2.trans (by norm_num))

theorem crise : Continuous (fun s => (F.trial s).rise x ((F.trial s).Q x)) := by
  refine Continuous.sub (Continuous.clog ((F.cQ hx hd continuous_id _ F.ch).div F.cbasis
    (fun s => (F.placed hx hd s).basis_ne hd hx)) ?_) (F.cpole hx hd)
  intro s
  have h := F.placed hx hd s
  have ho := F.output hx hd s
  have hp : (F.trial s).Perturb x ((F.trial s).Q x) 1 := h.fits 0 0
  exact slit_of_angle (div_ne_zero (hp.critical_log h hd hx ho).1 (h.basis_ne hd hx))
    ((hp.summit h hd hx ho).1.trans (by norm_num))

end Baker.Family
