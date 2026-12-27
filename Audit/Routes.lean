module

public import Audit.Align

/-! The trial is selected before the perturbation and the backward
invariant set. This closes the finite step in all three rows. -/

public section

open Filter

namespace Baker

theorem routes : Routes := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp Large.eventually
  filter_upwards [eventually_ge_atTop N] with d hd x he hx F
  subst d
  have h := hN _ hd
  have hD (s) := hN _ (hd.trans ((F.trial s).increases x))
  obtain ⟨s, hs⟩ := F.bracket hx h hD
  refine ⟨s, fun g b hp H hH hreq => ?_⟩
  have hc := F.placed hx h s
  have ho := F.output hx h s
  obtain ⟨v, hv⟩ := hp.path hc h hx ho (hD s) F.active hreq
  obtain ⟨a, W, ha, hw, he⟩ := F.corridor_path hx h s hp (hD s) hs hH hv
  exact hp.passage hc h hx ho (F.scaled s) F.active hH (hp.clear hc h hx ho) ha hw he

theorem proposition2 : Proposition2 := proposition2_of_routes routes

theorem oneStep : OneStep := oneStep_of_proposition2 proposition2

end Baker

#print axioms Baker.routes
#print axioms Baker.oneStep
