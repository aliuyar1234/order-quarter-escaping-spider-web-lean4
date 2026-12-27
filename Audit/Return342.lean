module

public import Audit.Join342
public import Audit.Reduction342
import Mathlib.Analysis.Complex.HasPrimitives

/-! No assumption on a pre-existing non-escaping set or orbit.
The complete additional step uses just the finite input data. -/

@[expose] public noncomputable section

open Set Real Filter

namespace Baker.Web

theorem Ready.finish {N : ℕ} {x : Input} {C : Trial} {v u t w : ℂ} {P : ℂ → ℂ} {j : ℕ}
    (A : Ready N x C v u t) (ht : Trip x t w j P)
    (eq : C = craft x w) (hD : Large (C.D (lifted x v u))) :
    ∃ y : Input, y.Legal N ∧ Nonempty (Reset x y) := by
  let l := lifted x v u
  let D := C.D l
  let s := x.s + duration x j
  let T := (((2*D)^(s+2) : ℕ):ℝ)
  have he : l.d = x.d + 2 := degree A.legal _ _
  have hx := A.legal
  have hd := A.hd
  have hi : x.d ≤ D := A.increase
  have hb : 100 < D := hx.big.trans_le hi
  have hl : Large D := hD
  have ht0 : 1 < T := by
    unfold T; push_cast
    exact one_lt_pow₀ (by linarith [hl.big]) (by omega)
  obtain ⟨q,E,hlo,hhi,heq⟩ := split_target (by linarith [hl.big] : 1 < (D:ℝ)) ht0
  let y := {C.out l q E with s := s}
  have hh : y.T = T := heq
  have hs : (s:ℝ) ≤ (D:ℝ) ^ (0.1:ℝ) := A.time ht
  have hle : C.D x ≤ D := by unfold D Trial.D; omega
  have hlarge : log ‖x.y‖ ≤ log ‖C.Y l‖ :=
    hx.upper.trans ((pow_le_pow_right₀ hd.one (by norm_num : (2:ℕ) ≤ 20)).trans
      ((A.hc.growth hd).trans ((Nat.cast_le.mpr hle).trans A.ho.lower)))
  have hy : y.Legal N := by
    refine ⟨hx.threshold.trans hi,hb,?_,?_,A.ho.lower,A.ho.upper,A.ho.lead,?_,hs,
      ht0.trans_eq hh.symm,?_,hlo,hhi⟩
    · change Even (C.D l)
      rw [C.degree l (by omega),he]
      exact ((hx.even.add (by decide : Even 2)).add (even_two_mul _)).add (even_two_mul _)
    · have hp := A.hc'.nz
      have ha : l.a ≠ 0 := A.adj.wide.nz
      have hld : (l.d:ℂ) ≠ 0 := by exact_mod_cast (show l.d ≠ 0 by omega)
      have hd' : (C.D l:ℂ) ≠ 0 := by exact_mod_cast (show D ≠ 0 by omega)
      change C.lead l ≠ 0
      unfold Trial.lead
      have hc : C.rot ≠ 0 := by rw [A.turn]; norm_num
      exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hc hld) ha)
        (mul_ne_zero (pow_ne_zero _ (div_ne_zero (by norm_num) hp.1))
          (pow_ne_zero _ (div_ne_zero (by norm_num) hp.2)))) hd'
    · exact C.all_roots l (fun i => (A.adj.wide.old i).trans
        (A.hc.distant.trans A.ho.outer)) (A.hc.distant.trans A.ho.outer) A.ho.outer
    rw [hh]; unfold T; push_cast
    exact hl.restart hs
  have hnext := A.hc.next hd hx q E
  have hB : x.B ≤ y.B := by
    have h1 : 1 ≤ ‖x.y‖ := by linarith [hx.degree,hx.scale]
    have h2 : 1 < ‖C.Y l‖ := A.ho.Y_large
    have h3 := (log_le_log_iff (zero_lt_one.trans_le h1) (zero_lt_one.trans h2)).mp hlarge
    apply (rpow_le_rpow (norm_nonneg _) h3 (exp_pos (2*(x.d:ℝ)^(1/4:ℝ))).le).trans
    exact rpow_le_rpow_of_exponent_le h2.le (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity) (Nat.cast_le.mpr hi) (by norm_num)) (by norm_num)))
  obtain ⟨hv,hu⟩ := A.sizes
  obtain ⟨hh',hx'⟩ := A.hc.sizes hd hx
  have hn : y.s - x.s = duration x j := Nat.add_sub_cancel_left _ _
  refine ⟨y,hy,⟨⟨⟨C.left,C.right,⟨v,1⟩,⟨-v,1⟩,C.rot,?_,hB,C.unit,hh',hx',hv,hu,
    A.hc.spike hd,?_,A.hc.smallRot hd,?_,?_,?_⟩,hh,?_⟩⟩⟩
  · change x.s < x.s + duration x j
    unfold duration; omega
  · intro z
    change (C.out l q E).P' z = _
    rw [A.hc'.derivative, A.deriv_model,A.turn,one_mul]
    simp only [pack,Factor.val,pow_one,mul_assoc]
  · intro z hz
    simpa only [Factor.val,pow_one,pack] using A.small z hz
  · refine le_trans ?_ hnext.1
    exact exp_le_exp.mpr (neg_le_neg (rpow_le_rpow (by positivity)
      (Nat.cast_le.mpr hle) (by norm_num)))
  · refine le_trans ?_ hnext.2
    exact exp_le_exp.mpr (neg_le_neg (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr hle) _))
  intro g b hg
  rw [hn]
  exact A.join ht eq ⟨hg.entire,hg.zero,hg.unit,hg.rot,hg.err⟩

theorem returns : Returns := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp Large.eventually
  refine ⟨N,fun x hx hn => ?_⟩
  have hd := hN _ hx.threshold
  have hdiff : Differentiable ℂ x.P' := by unfold Input.P'; fun_prop
  obtain ⟨P,h0,hP⟩ := hdiff.isExactOn_univ.with_val_at 0 0
  have hf : Differentiable ℂ P := fun z => (hP z (mem_univ _)).differentiableAt
  have he : deriv P = x.P' := funext fun z => (hP z (mem_univ _)).deriv
  obtain ⟨j,t,hj,ht,hb,hw⟩ := crossing hx hn hf h0 he
  let w := P^[j] t
  have tr : Trip x t w j P := ⟨hf,h0,he,hj,hb,rfl,hw⟩
  let C := craft x w
  obtain ⟨hc,hc',hX⟩ := position hx hd tr.size
  have hd' := hN _ (shifted_legal hx hd).threshold
  obtain ⟨v,u,ha⟩ := adjust hx hc hd hc' hd' hX ht
  have hc'' : C.Placed (lifted x v u) := ⟨hc'.scale,hc'.remote,hc'.turn⟩
  have ho : C.Output (lifted x v u) := by
    apply hc''.wide_output hd' ha.wide
    rw [lifted,degree hx]; push_cast
    change log ‖C.X‖ ≤ 20000 * x.d * log C.R at hX
    linarith [show 1000000 ≤ log C.R from hc.r_large hd]
  have hready : Ready N x C v u t :=
    ⟨hx,hd,hc,by simp [C,craft,Trial.rot],ht,ha,hd',hc'',ho⟩
  exact hready.finish tr rfl (hN _ (hx.threshold.trans hready.increase))



end Baker.Web
#print axioms Baker.Web.returns

