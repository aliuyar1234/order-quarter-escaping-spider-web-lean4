module

public import Audit.Impact
import Mathlib.Analysis.Complex.HasPrimitives

/-! Dependence of the actual primitive and its iterates on the two
parameters. The binomial expansion involves only fixed primitives; the
multiplicities do not vary with the angle or the candidate X. -/

@[expose] public noncomputable section

open Set Real

namespace Baker.Trial

private def weight (a : ℂ) (p i : ℕ) := (-1 / a)^i * (p.choose i : ℂ)

private theorem expansion (a z : ℂ) (p : ℕ) : (1-z/a)^p =
    ∑ i ∈ Finset.range (p+1), weight a p i * z^i := by
  rw [show 1-z/a = (-1/a)*z + 1 by ring, add_pow]
  apply Finset.sum_congr rfl
  intro i _
  rw [one_pow, mul_pow, weight]; ring

private theorem family (x : Input) : ∃ A : ℕ → ℕ → ℂ → ℂ,
    (∀ i j, Differentiable ℂ (A i j)) ∧ ∀ (C : Trial) (z : ℂ),
      C.Q x z = C.rot * ∑ i ∈ Finset.range (C.p+1), ∑ j ∈ Finset.range (C.m+1),
        weight C.h C.p i * weight C.X C.m j * A i j z := by
  have ex (i j : ℕ) : ∃ F : ℂ → ℂ, F 0 = 0 ∧ ∀ z, HasDerivAt F (x.P' z * (z^i*z^j)) z := by
    have hf : Differentiable ℂ (fun z => x.P' z * (z^i*z^j)) := by unfold Input.P'; fun_prop
    obtain ⟨F, hF, hd⟩ := hf.isExactOn_univ.with_val_at 0 0
    exact ⟨F, hF, fun z => hd z (mem_univ _)⟩
  choose A h0 hA using ex
  refine ⟨A, fun i j z => (hA i j z).differentiableAt, fun C z => ?_⟩
  let F := fun w => C.rot * ∑ i ∈ Finset.range (C.p+1), ∑ j ∈ Finset.range (C.m+1),
    weight C.h C.p i * weight C.X C.m j * A i j w
  have hd (w : ℂ) : HasDerivAt F (C.Q' x w) w := by
    have hh := (HasDerivAt.fun_sum (u := Finset.range (C.p+1)) fun i _ =>
      HasDerivAt.fun_sum (u := Finset.range (C.m+1)) fun j _ =>
       (hA i j w).const_mul (weight C.h C.p i * weight C.X C.m j)).const_mul C.rot
    convert hh using 1
    rw [Q', left, right, Factor.val, Factor.val, expansion, expansion, Finset.sum_mul]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  obtain ⟨hg, hg0, hgd⟩ := C.polynomial x
  exact isOpen_univ.eqOn_of_deriv_eq isPreconnected_univ hg.differentiableOn
    (fun w _ => (hd w).differentiableAt.differentiableWithinAt)
    (fun w _ => by rw [hgd, (hd w).deriv]) (mem_univ 0)
    (by simp [hg0, F, h0]) (mem_univ z)

theorem continuous_Q {T : Type*} [TopologicalSpace T] (x : Input) (C : T → Trial)
    {R : ℝ} (hr : ∀ u, (C u).R = R) (hh : Continuous fun u => (C u).h)
    (ht : Continuous fun u => (C u).t) (hX : Continuous fun u => (C u).X)
    (hn : ∀ u, (C u).h ≠ 0) (hn' : ∀ u, (C u).X ≠ 0)
    {f : T → ℂ} (hf : Continuous f) : Continuous fun u => (C u).Q x (f u) := by
  obtain ⟨A, hA, he⟩ := family x
  simp only [he, weight, m, p, hr, rot]
  refine Continuous.mul (by fun_prop) (continuous_finsetSum _ fun i _ =>
    continuous_finsetSum _ fun j _ => Continuous.mul ?_ ((hA i j).continuous.comp hf))
  have h1 : Continuous (fun u => -1/(C u).h) := continuous_const.div hh hn
  have h2 : Continuous (fun u => -1/(C u).X) := continuous_const.div hX hn'
  exact ((h1.pow i).mul_const _).mul ((h2.pow j).mul_const _)

theorem analytic_Q (x : Input) (h : ℂ) (t : ℝ) {f X : ℂ → ℂ} {w : ℂ}
    (hf : DifferentiableAt ℂ f w) (hX : DifferentiableAt ℂ X w) (hn : X w ≠ 0) :
    DifferentiableAt ℂ (fun s => (Trial.mk h (X s) t).Q x (f s)) w := by
  obtain ⟨A, hA, he⟩ := family x
  simp only [he, weight, m, p, R, rot]
  have hc (i j) : DifferentiableAt ℂ (fun u => A i j (f u)) w := (hA i j _).comp w hf
  fun_prop (disch := assumption)

theorem continuous_iter {T : Type*} [TopologicalSpace T] (x : Input) (C : T → Trial)
    {R : ℝ} (hr : ∀ u, (C u).R = R) (hh : Continuous fun u => (C u).h)
    (ht : Continuous fun u => (C u).t) (hX : Continuous fun u => (C u).X)
    (hn : ∀ u, (C u).h ≠ 0) (hn' : ∀ u, (C u).X ≠ 0) (i : ℕ) :
    Continuous fun u => ((C u).Q x)^[i] ((C u).entrance x 1) := by
  induction i with
  | zero => simp only [Function.iterate_zero_apply, entrance, rot]; fun_prop
  | succ i ih =>
    simp only [Function.iterate_succ_apply']
    exact continuous_Q x C hr hh ht hX hn hn' ih

theorem analytic_iter (x : Input) (h : ℂ) (t : ℝ) {X : ℂ → ℂ} {w : ℂ}
    (hX : DifferentiableAt ℂ X w) (hn : X w ≠ 0) (i : ℕ) :
    DifferentiableAt ℂ (fun s => ((Trial.mk h (X s) t).Q x)^[i]
      ((Trial.mk h (X s) t).entrance x 1)) w := by
  induction i with
  | zero => exact differentiableAt_const ((Trial.mk h (X w) t).entrance x 1)
  | succ i ih =>
    simp only [Function.iterate_succ_apply']
    exact analytic_Q x h t ih hX hn

end Baker.Trial
