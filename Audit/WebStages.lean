module

public import Audit.Stages

/-! Block transfers with bounded visits. The visit need only occur during
one designated step per block. No path is requested across that step. -/

@[expose] public section

open Set Metric Filter Topology
open scoped unitInterval

namespace Baker

noncomputable def visiting (f : ℂ → ℂ) : Set ℂ :=
  interior {x | ∀ N : ℕ, ∃ n ≥ N, ‖f^[n] x‖ ≤ 3}

theorem isOpen_visiting (f : ℂ → ℂ) : IsOpen (visiting f) := isOpen_interior

theorem visiting_pullback {f : ℂ → ℂ} (hf : Continuous f) (n : ℕ) :
    (f^[n]) ⁻¹' visiting f ⊆ visiting f := by
  apply interior_maximal _ ((isOpen_visiting f).preimage (hf.iterate n))
  intro z hz N
  obtain ⟨k, hk, h⟩ := (show ∀ m : ℕ, ∃ j ≥ m, ‖f^[j] (f^[n] z)‖ ≤ 3 from
    interior_subset (show f^[n] z ∈ visiting f from hz)) N
  exact ⟨k+n, by omega, by rwa [Function.iterate_add_apply]⟩

theorem return_covers {f : ℂ → ℂ} (hf : Continuous f) (ho : IsOpenMap f)
    {x : ℂ} (hx : x ∈ visiting f)
    (hb : Bornology.IsBounded (connectedComponentIn (visiting f) x))
    {K : Set ℂ} (hK : IsPreconnected K) (hs : K ⊆ visiting f)
    {n : ℕ} (hit : f^[n] x ∈ K) :
    K ⊆ f^[n] '' connectedComponentIn (visiting f) x := by
  let U := connectedComponentIn (visiting f) x
  have hu : IsOpen U := (isOpen_visiting f).connectedComponentIn
  have hxu : x ∈ U := mem_connectedComponentIn hx
  have hr : closure U ∩ visiting f ⊆ U := by
    have hi : U ⊆ closure U ∩ visiting f :=
      subset_inter subset_closure (connectedComponentIn_subset _ _)
    have hc := isPreconnected_connectedComponentIn.subset_closure hi inter_subset_left
    exact hc.subset_connectedComponentIn (hi hxu) inter_subset_right
  have hop : ∀ j : ℕ, IsOpenMap (f^[j]) := by
    intro j
    induction j with
    | zero => exact IsOpenMap.id
    | succ j ih => exact ih.comp ho
  apply hK.subset_of_closure_inter_subset (hop n U hu) ⟨_, hit, x, hxu, rfl⟩
  have hc : closure (f^[n] '' U) ⊆ f^[n] '' closure U :=
    closure_minimal (image_mono subset_closure)
      (hb.isCompact_closure.image (hf.iterate n)).isClosed
  rintro z ⟨hz, hzk⟩
  obtain ⟨v, hv, rfl⟩ := hc hz
  exact ⟨v, hr ⟨hv, visiting_pullback hf n (show f^[n] v ∈ visiting f from hs hzk)⟩, rfl⟩

section Chain

variable {f : ℂ → ℂ} {B : ℕ → Set ℂ} {s : ℕ → ℕ}

private theorem enters (ht : StrictMono s)
    (hstep : ∀ j, MapsTo (f^[s (j+1) - s j]) (B j) (B (j+1)))
    {i j : ℕ} (hij : i ≤ j) : MapsTo (f^[s j - s i]) (B i) (B j) := by
  induction j, hij using Nat.le_induction with
  | base => simpa using (mapsTo_id (B i))
  | succ j hij ih =>
    intro v hv
    have h₁ := ht.monotone hij
    have h₂ : s j < s (j+1) := ht (Nat.lt_succ_self j)
    rw [show s (j+1) - s i = (s (j+1) - s j) + (s j - s i) by omega,
      Function.iterate_add_apply]
    exact hstep j (ih hv)

end Chain

structure WebStages (f : ℂ → ℂ) where
  c : ℕ → ℂ
  d : ℕ → ℕ
  q : ℕ → ℕ
  s : ℕ → ℕ
  E : ℕ → ℝ
  positive : ∀ i, 0 < d i
  large : ∀ i : ℕ, (i : ℝ) + 1 < ‖c i‖ / 2
  start : s 0 = 0
  times : StrictMono s
  enter : ∀ i, MapsTo (f^[s (i+1) - s i]) (disk (c i) (d i)) (disk (c (i+1)) (d (i+1)))
  ordinary : ℕ → Prop
  advance : ∀ i, ordinary i → (ordinary (i+1) ↔ 1.22 < E i ∨ 0 < q i)
  resume : ∀ i, ¬ ordinary i → ordinary (i+1)
  visit : ∀ i, ¬ ordinary i → ∃ k : ℕ, ∀ z ∈ disk (c i) (d i), ‖f^[k] z‖ ≤ 3
  shrink : ∀ i, ordinary i → 1.22 < E i → q (i+1) = q i ∧ E (i+1) = 0.88 * E i
  drop : ∀ i, ordinary i → E i ≤ 1.22 → 0 < q i → q (i+1) + 1 = q i ∧ E (i+1) = 0.001 * d (i+1)
  restart : ∀ i, ¬ ordinary i →
    target (d (i+1)) (q (i+1)) (E (i+1)) = (((2 * d (i+1)) ^ (s (i+1) + 2) : ℕ) : ℝ)
  pull : ∀ i, ordinary i → ∀ H, f ⁻¹' H ⊆ H → disk (c (i+1)) (d (i+1)) ⊆ H →
    ((1.22 < E i ∨ 0 < q i) → request (c (i+1)) (d (i+1)) (q (i+1)) (E (i+1)) H) →
    request (c i) (d i) (q i) (E i) H
  bound : ∀ i r, ‖c i‖ ≤ r → r ≤ ‖c i‖ ^ target (d i) (q i) (E i) →
    ∀ z : ℂ, ‖z‖ ≤ r → ‖f z‖ ≤ r ^ (2 * d i)

namespace WebStages

variable {f : ℂ → ℂ} (A : WebStages f)

private theorem center (i : ℕ) : A.c i ∈ disk (A.c i) (A.d i) := by
  have hp : 0 < ‖A.c i‖ := by linarith [A.large i, Nat.cast_nonneg (α := ℝ) i]
  exact mem_ball_self (mul_pos hp (Real.exp_pos _))

private theorem smaller {e : ℝ} (he : 1.22 < e) : ⌈10 * (0.88 * e)⌉₊ < ⌈10 * e⌉₊ := by
  have h : 0 ≤ 10 * (0.88 * e) := by linarith
  have h' : (⌈10 * (0.88 * e)⌉₊ : ℝ) < ⌈10 * e⌉₊ := by
    linarith [Nat.ceil_lt_add_one h, Nat.le_ceil (10 * e)]
  exact_mod_cast h'

/-- Well-founded descent even though a drop can increase `E` without bound.
The next restart is strictly later than the index supplied. -/
theorem paths {H : Set ℂ} (hH : f ⁻¹' H ⊆ H) (hD : ∀ j, disk (A.c j) (A.d j) ⊆ H)
    (i : ℕ) (hi : A.ordinary i) : request (A.c i) (A.d i) (A.q i) (A.E i) H ∧
      ∃ j > i, ¬ A.ordinary j := by
  by_cases h : 1.22 < A.E i ∨ 0 < A.q i
  · obtain ⟨hr, j, hj, ht⟩ := paths hH hD (i + 1) ((A.advance i hi).mpr h)
    exact ⟨A.pull i hi H hH (hD _) (fun _ => hr), j, by omega, ht⟩
  · push Not at h
    exact ⟨A.pull i hi H hH (hD _) (by simp [not_lt.mpr h.1, Nat.eq_zero_of_le_zero h.2]),
      i + 1, Nat.lt_succ_self i, fun ht => ((A.advance i hi).mp ht).elim (not_lt.mpr h.1) (not_lt.mpr h.2)⟩
termination_by (A.q i, ⌈10 * A.E i⌉₊)
decreasing_by
  rcases lt_or_ge 1.22 (A.E i) with heq | heq
  · obtain ⟨hq, he⟩ := A.shrink i hi heq
    rw [hq, he]
    exact Prod.Lex.right _ (smaller heq)
  · obtain ⟨hq, _⟩ := A.drop i hi heq (h.resolve_left (not_lt.mpr heq))
    exact Prod.Lex.left _ _ (show A.q (i + 1) < A.q i by omega)

private theorem unreachable (i : ℕ)
    (ht : target (A.d i) (A.q i) (A.E i) = (((2 * A.d i) ^ (A.s i + 2) : ℕ) : ℝ))
    (z : ℂ) (hz : ‖z‖ ≤ ‖A.c i‖) : ‖f^[A.s i] z‖ < ‖A.c i‖ ^ target (A.d i) (A.q i) (A.E i) := by
  have hc : 1 < ‖A.c i‖ := by linarith [A.large i, Nat.cast_nonneg (α := ℝ) i]
  have hd : 1 < 2 * A.d i := by have := A.positive i; omega
  have hs (k : ℕ) (hk : k ≤ A.s i) :
      ‖A.c i‖ ^ ((2 * A.d i) ^ k) < ‖A.c i‖ ^ target (A.d i) (A.q i) (A.E i) := by
    rw [ht, Real.rpow_natCast]
    exact pow_lt_pow_right₀ hc (pow_lt_pow_right₀ hd (by omega))
  have hind (k : ℕ) (hk : k ≤ A.s i) : ‖f^[k] z‖ ≤ ‖A.c i‖ ^ ((2 * A.d i) ^ k) := by
    induction k with
    | zero => simpa using hz
    | succ k ih =>
      have h := Nat.le_of_succ_le hk
      rw [Function.iterate_succ_apply', pow_succ (2 * A.d i), pow_mul]
      exact A.bound i _ (le_self_pow₀ hc.le (by positivity)) (hs k h).le _ (ih h)
  exact lt_of_le_of_lt (hind _ le_rfl) (hs _ le_rfl)


private theorem later_visit (i : ℕ) : ∃ j ≥ i, ¬ A.ordinary j := by
  by_cases h : A.ordinary i
  · obtain ⟨j, hj, hj'⟩ := (A.paths (H := univ) (subset_univ _) (fun _ => subset_univ _) i h).2
    exact ⟨j, hj.le, hj'⟩
  exact ⟨i, le_rfl, h⟩

theorem disks (i : ℕ) : disk (A.c i) (A.d i) ⊆ visiting f := by
  apply interior_maximal _ isOpen_ball
  intro z hz n
  obtain ⟨j,hj,hret⟩ := A.later_visit (n + A.s i)
  obtain ⟨k,hk⟩ := A.visit j hret
  have hi : i ≤ j := (A.times.id_le i).trans ((Nat.le_add_left _ _).trans hj)
  have h := hk _ (enters A.times A.enter hi hz)
  refine ⟨k + (A.s j - A.s i), ?_, by rwa [Function.iterate_add_apply]⟩
  have hsj : n + A.s i ≤ A.s j := hj.trans (A.times.id_le j)
  omega

theorem unbounded (hf : AnalyticOnNhd ℂ f univ) (hnc : ¬ ∃ w, ∀ z, f z = w) :
    A.c 0 ∈ visiting f ∧
    ¬ Bornology.IsBounded (connectedComponentIn (visiting f) (A.c 0)) := by
  have hf' := continuousOn_univ.mp hf.continuousOn
  have ho := hf.is_constant_or_isOpenMap.resolve_left hnc
  have hx := A.disks 0 (A.center 0)
  refine ⟨hx, ?_⟩
  intro hb
  obtain ⟨R, hR⟩ := hb.exists_norm_le
  obtain ⟨i,hi⟩ := exists_nat_gt R
  obtain ⟨j,hj,hret⟩ := A.later_visit i
  obtain ⟨_, γ, _, hγ, _, h0, _, hsub, h1, _⟩ :=
    (A.paths (visiting_pullback hf' 1) A.disks (j+1) (A.resume j hret)).1
  have hK : IsPreconnected (range γ ∪ disk (A.c (j+1)) (A.d (j+1))) := (isPreconnected_range hγ).union (A.c (j+1))
    ⟨0,h0⟩ (A.center (j+1)) (convex_ball _ _).isPreconnected
  have hin : f^[A.s (j+1)] (A.c 0) ∈ disk (A.c (j+1)) (A.d (j+1)) := by
    simpa [A.start] using enters A.times A.enter (Nat.zero_le (j+1)) (A.center 0)
  have hc := return_covers hf' ho hx hb hK (union_subset hsub (A.disks _)) (mem_union_right _ hin)
  obtain ⟨z,hz,he⟩ := hc (mem_union_left _ (mem_range_self 1))
  have hz' : ‖z‖ ≤ ‖A.c (j+1)‖ := by
    linarith [hR z hz, A.large (j+1), (Nat.cast_le (α := ℝ)).mpr (show i ≤ j+1 by omega)]
  have he' := A.unreachable (j+1) (A.restart j hret) z hz'
  rw [he,h1] at he'
  exact (lt_irrefl _) he'

end WebStages

theorem blocks_frontier {f : ℂ → ℂ} {U V : Set ℂ} (hc : IsPreconnected U)
    (hu : ¬ Bornology.IsBounded U) (hv : Bornology.IsBounded V) (hit : (U ∩ V).Nonempty)
    (hopen : IsOpen V) (hret : U ⊆ visiting f)
    (he : ∀ z ∈ frontier V, Tendsto (fun n : ℕ => ‖f^[n] z‖) atTop atTop) : False := by
  apply hu
  apply hv.subset
  apply hc.subset_of_closure_inter_subset hopen hit
  rintro z ⟨hz,hzu⟩
  by_contra hn
  have hfr : z ∈ frontier V := ⟨hz, by rwa [hopen.interior_eq]⟩
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((he z hfr).eventually (eventually_gt_atTop 3))
  obtain ⟨n,hn',hn''⟩ := (show ∀ N : ℕ, ∃ n ≥ N, ‖f^[n] z‖ ≤ 3 from
    interior_subset (hret hzu)) N
  exact (hN n hn').not_ge hn''

end Baker

#print axioms Baker.WebStages.unbounded
#print axioms Baker.blocks_frontier
