module

public import Audit.Placement

/-! All the forward conclusions, including in the two nonterminal rows,
are unconditional. It remains to construct a route through the ramified
sheet for one angle of the family. -/

@[expose] public section

open Set Real Filter
open scoped unitInterval

namespace Baker

variable {x : Input} {N : ℕ} (hx : x.Legal N) (hd : Large x.d)

theorem Family.scaled (F : Family x) (s : I) : x.Scale (log (F.trial s).R) := by
  rw [F.logR s]; exact F.scale

include hx hd in
theorem forward : ∃ C : Trial, C.Placed x ∧ C.Output x ∧ ∀ g b, C.Perturb x g b →
    MapsTo (g^[x.n+2]) (disk (C.entrance x b) x.d) (disk (C.exit x b) (C.D x)) ∧
      ∀ i ≤ x.n+2, ∀ z ∈ disk (C.entrance x b) x.d, ‖x.y‖/2 ≤ ‖g^[i] z‖ := by
  by_cases hk : x.active
  · obtain ⟨F⟩ := placement hx hd hk
    refine ⟨F.trial 0, F.placed hx hd 0, F.output hx hd 0, fun g b hp => ?_⟩
    have hi {z : ℂ} (hz : z ∈ disk ((F.trial 0).entrance x b) x.d) :=
      hp.flight (F.placed hx hd 0) hd hx (F.scaled 0) (F.output hx hd 0) (F.landing hx hd 0 hp) hz
    exact ⟨fun _ hz => (hi hz).1, fun i h _ hz => (hi hz).2 i h⟩
  obtain ⟨he, hq⟩ := not_or.mp hk
  obtain ⟨C, hc, ho, hw⟩ := terminal hd hx (not_lt.mp he) (Nat.eq_zero_of_not_pos hq)
  exact ⟨C, hc, ho, fun g b hp => ⟨(hw g b hp).enter, (hw g b hp).far⟩⟩

def Trial.Returns (C : Trial) (x : Input) : Prop := ∀ g b, C.Perturb x g b →
  ∀ H, g ⁻¹' H ⊆ H → C.demand x b H → C.Route x H

def Routes : Prop := ∀ᶠ d : ℕ in atTop, ∀ x : Input, x.d = d → x.Legal 0 →
  ∀ F : Family x, ∃ s : I, (F.trial s).Returns x

theorem proposition2_of_routes (h : Routes) : Proposition2 := by
  filter_upwards [Large.eventually, h] with d hd hr x he hx
  subst d
  by_cases hk : x.active
  · obtain ⟨F⟩ := placement hx hd hk
    obtain ⟨s, hs⟩ := hr x rfl hx F
    have hc := F.placed hx hd s
    have ho := F.output hx hd s
    exact ⟨_, hc, ho, fun g b hp => hp.works hc hd hx (F.scaled s) ho
      (F.landing hx hd s hp) (hs g b hp)⟩
  obtain ⟨he, hq⟩ := not_or.mp hk
  exact terminal hd hx (not_lt.mp he) (Nat.eq_zero_of_not_pos hq)

end Baker

#print axioms Baker.forward
#print axioms Baker.proposition2_of_routes
