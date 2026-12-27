module

public import Audit.WebChain

/-! Conditional reduction of the web question to the finite return step.
The only premise is the local polynomial assertion in WebStep. -/

public section

open Set Filter Topology

namespace Baker.Web

theorem reduction (h : Returns) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
    (¬ ∃ p : Polynomial ℂ, ∀ z, f z = p.eval z) ∧
    (∀ r : ℝ, 3 ≤ r → 1 < sSup ((fun z => ‖f z‖) '' Metric.sphere (0:ℂ) r)) ∧
    limsup (fun r : ℝ => (↑(Real.log (Real.log
        (sSup ((fun z => ‖f z‖) '' Metric.sphere (0:ℂ) r))) / Real.log r) : EReal)) atTop =
      ↑(1/4 : ℝ) ∧
    (∃ U : Set ℂ, IsOpen U ∧ IsConnected U ∧ ¬ Bornology.IsBounded U ∧
      ∀ z ∈ U, ∀ N : ℕ, ∃ n ≥ N, ‖f^[n] z‖ ≤ 3) ∧
    ¬ ∃ G : ℕ → Set ℂ, (∀ i, IsOpen (G i)) ∧ (∀ i, Bornology.IsBounded (G i)) ∧
      (∀ z, ∃ i, z ∈ G i) ∧ (∀ i, ∀ z ∈ frontier (G i),
        Tendsto (fun n : ℕ => ‖f^[n] z‖) atTop atTop) := by
  obtain ⟨f,hf,h0,h1,⟨P⟩,_,⟨A⟩⟩ := construct h
  have hnc : ¬ ∃ w, ∀ z, f z = w := by
    rintro ⟨w, hw⟩
    norm_num [funext hw] at h1
  obtain ⟨hx,hu⟩ := A.unbounded (fun z _ => hf.analyticAt z) hnc
  have hc := isConnected_connectedComponentIn_iff.mpr hx
  refine ⟨f,hf,P.transcendental h1,fun r hr => ?_,P.order_eq hf h0 h1,
    ⟨_,(isOpen_visiting f).connectedComponentIn,hc,hu,fun _ hz =>
      interior_subset (connectedComponentIn_subset _ _ hz)⟩,?_⟩
  · change 1 < maxModulus f r
    linarith [ProductData.grows hf h1 hr]
  rintro ⟨G,ho,hb,hex,he⟩
  obtain ⟨i,hi⟩ := hex (A.c 0)
  exact blocks_frontier hc.isPreconnected hu (hb i) ⟨_, mem_connectedComponentIn hx, hi⟩
    (ho i) (connectedComponentIn_subset _ _) (he i)

end Baker.Web
#print axioms Baker.Web.reduction
