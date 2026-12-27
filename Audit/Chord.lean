module

public import Audit.Pencil

/-! Application to the derivative factors on an arbitrary chord [a,z].
No choice of a logarithm of the primitive is required. -/

@[expose] public noncomputable section

open Real Set Metric

namespace Baker.Trial

variable (C : Trial) (x : Input)

def pencil (a z : ℂ) (i : Fin (C.D x - 1)) := (z-a)/(z-C.roots x i)

def chord (g : ℂ → ℂ) (b a z t : ℂ) :=
  (g (a+t*(z-a)) - g a) / (b*C.Q' x z*(z-a))

theorem sum_roots {E : Type*} [AddCommMonoid E] (φ : ℂ → E) :
    ∑ i, φ (C.roots x i) = ∑ i, φ (x.roots i) + C.p • φ C.h + C.m • φ C.X := by
  change ∑ i, φ (Fin.append (Fin.append x.roots (fun _ : Fin C.p => C.h))
    (fun _ : Fin C.m => C.X) i) = _
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, Fin.sum_const]
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, Fin.sum_const]

theorem chord_zero (g : ℂ → ℂ) (b a z : ℂ) : C.chord x g b a z 0 = 0 := by simp [chord]

theorem chord_one (g : ℂ → ℂ) (b a z : ℂ) : C.chord x g b a z 1 =
    (g z - g a)/(b*C.Q' x z*(z-a)) := by simp [chord]

theorem chord_diff {g : ℂ → ℂ} (hg : Differentiable ℂ g) (b a z : ℂ) :
    Differentiable ℂ (C.chord x g b a z) := by unfold chord; fun_prop

theorem chord_deriv {g : ℂ → ℂ} (hg : Differentiable ℂ g) (b a z t : ℂ) :
    deriv (C.chord x g b a z) t = deriv g (a+t*(z-a)) * (z-a) / (b*C.Q' x z*(z-a)) := by
  have h := ((((hg _).hasDerivAt.comp t (((hasDerivAt_id' t).mul_const (z-a)).const_add a)).sub_const
    (g a)).div_const (b*C.Q' x z*(z-a))).deriv
  rw [one_mul] at h; exact h

variable {C x} {g : ℂ → ℂ} {b a z : ℂ} {M : ℝ} (h : C.Placed x)
  (hp : C.Perturb x g b) (hh : Pencil.Good (C.pencil x a z) M) (hn : C.Q' x z ≠ 0)

include h hn in
theorem Placed.chord_ratio (a : ℂ) (t : ℝ) : C.Q' x (a+t*(z-a)) =
    C.Q' x z * Pencil.value (C.pencil x a z) t := by
  have hr : ∏ i, (z-C.roots x i) ≠ 0 := by
    intro he
    rw [← h.derivative 0 0, Input.P'] at hn
    exact hn (by change _ * (∏ i, (z-C.roots x i)) = 0; rw [he, mul_zero])
  rw [← h.derivative 0 0, ← h.derivative 0 0, Input.P', Input.P', mul_assoc _ (∏ _, _)]
  congr 1
  change ∏ i, (a+t*(z-a)-C.roots x i) = (∏ i, (z-C.roots x i)) * Pencil.value (C.pencil x a z) t
  rw [Pencil.value, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i hi => ?_
  have hz := Finset.prod_ne_zero_iff.mp hr i hi
  change _ - C.roots x i = (z-C.roots x i)*(1 + ↑(t-1)*((z-a)/(z-C.roots x i)))
  push_cast; field_simp; ring

include h hp hh hn

theorem Perturb.chord_estimate (haz : z ≠ a) (ha : ‖a‖ ≤ (C.out x 0 0).B)
    (hz : ‖z‖ ≤ (C.out x 0 0).B) :
    ‖C.chord x g b a z 1 * Pencil.tilt (C.pencil x a z) - 1‖ ≤ 300000/M ∧
    ‖(C.chord x g b a z 1 - C.chord x (C.Q x) 1 a z 1) * Pencil.tilt (C.pencil x a z)‖ ≤
      10 * (C.out x 0 0).δ := by
  have hn' : b ≠ 0 := norm_ne_zero_iff.mp (hp.unit.symm ▸ one_ne_zero)
  have hnz := sub_ne_zero.mpr haz
  obtain ⟨e, _, he, eq⟩ := hp.err
  have hb (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ‖a+t*(z-a)‖ ≤ (C.out x 0 0).B := by
    have hi := (convex_closedBall (0:ℂ) (C.out x 0 0).B).add_smul_sub_mem
      (x := a) (y := z) (by simpa) (by simpa) ht
    simpa only [mem_closedBall, dist_zero_right, Complex.real_smul] using hi
  have hv (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ∃ E : ℂ, ‖E‖ ≤ (C.out x 0 0).δ ∧
      deriv (C.chord x g b a z) t = Pencil.value (C.pencil x a z) t * (1+E) := by
    refine ⟨_, he _ (hb t ht), ?_⟩
    rw [C.chord_deriv x hp.entire, eq, h.derivative, h.chord_ratio hn]
    field_simp
  have hc : (C.out x 0 0).δ * M ≤ 1 := by
    have hM : M ≤ C.D x := by
      apply hh.low.trans
      apply le_trans (Finset.sum_le_sum (fun i _ => sub_le_self (1:ℝ)
        (norm_nonneg (1-C.pencil x a z i))))
      simp
    have hD : 1 ≤ (C.D x:ℝ) := by exact_mod_cast (show 1 ≤ C.D x by unfold D; omega)
    change exp (-((C.D x:ℝ)^4))*M ≤ 1
    rw [exp_neg, inv_mul_le_iff₀ (exp_pos _), mul_one]
    linarith [le_self_pow₀ hD (by norm_num : (4:ℕ) ≠ 0), add_one_le_exp ((C.D x:ℝ)^4)]
  have hf := C.chord_diff x hp.entire b a z
  have h0 := C.chord_zero x g b a z
  have hd : 0 ≤ (C.out x 0 0).δ := (exp_pos _).le
  refine ⟨hh.estimate hf h0 hd hv hc, hh.compare hf h0 hd hv (C.chord_diff x (C.polynomial x).1 1 a z)
    (C.chord_zero _ _ _ _ _) (fun t _ => ?_)⟩
  rw [C.chord_deriv x (C.polynomial x).1, (C.polynomial x).2.2, h.chord_ratio hn]
  field_simp

end Baker.Trial

#print axioms Baker.Trial.Perturb.chord_estimate
