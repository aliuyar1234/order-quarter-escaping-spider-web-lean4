module

public import Audit.Routes
public import Audit.WebStages

/-! The additional step follows the last step of an ordinary block.
The two extra factors are padded with multiplicity zero in ordinary steps. -/

@[expose] public noncomputable section

open Set Real

namespace Baker.Web

def Normalized (x : Input) : Prop :=
  ∃ (l : ℕ) (u : ℂ → ℂ), 2 ≤ l ∧ Differentiable ℂ u ∧ ‖u 0‖ = 1 ∧
    ∀ z, x.P' z = l * z^(l-1) * u z

structure Update (x y : Input) where
  h : Factor
  X : Factor
  u : Factor
  v : Factor
  rot : ℂ
  step : x.s < y.s
  grow : x.B ≤ y.B
  unit : ‖rot‖ = 1
  hsize : h.size x.s
  Xsize : X.size x.s
  usize : u.size x.s
  vsize : v.size x.s
  spike : ‖h.point‖ ^ (1/4 : ℝ) ≤ 2 * (h.mult : ℝ)
  derivative : ∀ z, y.P' z = rot * x.P' z * (h.val z * X.val z * (u.val z * v.val z))
  smallRot : ‖rot - 1‖ ≤ x.σ / 4
  smallPair : ∀ z, ‖z‖ ≤ x.B → ‖h.val z * X.val z * (u.val z * v.val z) - 1‖ ≤ x.δ / 4
  nextRot : y.σ ≤ x.σ / 2
  nextPair : y.δ ≤ x.δ / 2

def Update.pack {x y : Input} (A : Update x y) (z : ℂ) :=
  A.h.val z * A.X.val z * (A.u.val z * A.v.val z)

theorem Update.keep {x y : Input} (A : Update x y) (hx : Normalized x) : Normalized y := by
  obtain ⟨l,u,hl,hu,hunit,hP⟩ := hx
  refine ⟨l,fun z => A.rot * u z * A.pack z,hl,?_,?_,?_⟩
  · unfold pack Factor.val; fun_prop
  · simp [pack, Factor.val, A.unit, hunit]
  intro z
  rw [A.derivative,hP]; unfold pack; ring

def ofOrdinary {x y : Input} (A : Extension x y) : Update x y :=
  ⟨A.h,A.X,⟨A.h.point,0⟩,⟨A.X.point,0⟩,A.rot,A.step,A.grow,A.unit,A.hsize,A.Xsize,
    ⟨A.hsize.1,by simp; positivity⟩,⟨A.Xsize.1,by simp; positivity⟩,A.spike,
    by simpa [Factor.val] using A.derivative, A.smallRot, by simpa [Factor.val] using A.smallPair,
    A.nextRot,A.nextPair⟩

def Active (x : Input) := 1.22 < x.E ∨ 0 < x.q

def Restart (y : Input) : Prop := y.T = (((2 * y.d) ^ (y.s + 2) : ℕ) : ℝ)

structure Reset (x y : Input) extends Update x y where
  restart : Restart y
  transfer : ∀ f b, y.Fits f b →
    MapsTo (f^[y.s - x.s]) (disk (b * rot * x.y) x.d) (disk (b * y.y) y.d) ∧
    ∃ k : ℕ, ∀ z ∈ disk (b * rot * x.y) x.d, ‖f^[k] z‖ ≤ 3

def Returns : Prop := ∃ N, ∀ x : Input, x.Legal N → Normalized x →
  ∃ y : Input, y.Legal N ∧ Nonempty (Reset x y)

structure State (N : ℕ) where
  x : Input
  legal : x.Legal N
  norm : Normalized x
  ordinary : Prop

structure Link {N : ℕ} (a b : State N) extends Update a.x b.x where
  advance : a.ordinary → (b.ordinary ↔ Active a.x)
  resume : ¬ a.ordinary → b.ordinary
  restart : ¬ a.ordinary → Restart b.x
  shrink : a.ordinary → 1.22 < a.x.E → b.x.q = a.x.q ∧ b.x.E = 0.88 * a.x.E
  drop : a.ordinary → a.x.E ≤ 1.22 → 0 < a.x.q → b.x.q + 1 = a.x.q ∧ b.x.E = 0.001 * b.x.d
  transfer : ∀ f w, b.x.Fits f w →
    let c := w * rot * a.x.y
    let d := w * b.x.y
    MapsTo (f^[b.x.s - a.x.s]) (disk c a.x.d) (disk d b.x.d) ∧
    (¬ a.ordinary → ∃ k : ℕ, ∀ z ∈ disk c a.x.d, ‖f^[k] z‖ ≤ 3) ∧
    (a.ordinary → Transfer a.x b.x f c d)

-- A larger common threshold is harmless because the new degree never decreases.
theorem Update.increase {x y : Input} (A : Update x y) : x.d ≤ y.d := by
  by_contra! h
  have hd : (y.d:ℝ) ≤ x.d := Nat.cast_le.mpr h.le
  have hl : x.δ ≤ y.δ := exp_le_exp.mpr (neg_le_neg (pow_le_pow_left₀ (by positivity) hd _))
  have hp : 0 < x.δ := exp_pos _
  linarith [A.nextPair]

structure Chain where
  N : ℕ
  state : ℕ → State N
  start : (state 0).x.s = 0
  base : ∀ z, (state 0).x.P' z = ((state 0).x.d : ℂ) * z ^ ((state 0).x.d - 1)
  step : ∀ i, Link (state i) (state (i+1))

namespace Chain

def x (C : Chain) (i : ℕ) := (C.state i).x
theorem legal (C : Chain) (i : ℕ) : (C.x i).Legal C.N := (C.state i).legal

theorem make (h : Returns) : Nonempty Chain := by
  obtain ⟨N,hN⟩ := h
  obtain ⟨M,hM⟩ := oneStep
  let L := max N M
  obtain ⟨x,hx,hs,hp⟩ := Input.start L
  have hn : Normalized x := by
    refine ⟨x.d, fun _ => 1, by have := hx.big; omega, differentiable_const _,norm_one,?_⟩
    simpa using hp
  let a : State L := ⟨x,hx,hn,True⟩
  have next (u : State L) : ∃ v : State L, Nonempty (Link u v) := by
    by_cases ho : u.ordinary
    · obtain ⟨y,hy,⟨A⟩⟩ := hM _ (u.legal.weaken (le_max_right _ _))
      have hl : y.Legal L := {hy with threshold := u.legal.threshold.trans (ofOrdinary A).increase}
      let v : State L := ⟨y,hl,(ofOrdinary A).keep u.norm,Active u.x⟩
      refine ⟨v,⟨⟨ofOrdinary A,fun _ => Iff.rfl,fun hn => (hn ho).elim,fun hn => (hn ho).elim,
        fun _ => A.shrink, fun _ => A.drop, ?_⟩⟩⟩
      intro f w hf
      have htr := A.transfer f w hf
      exact ⟨htr.enter,fun hn => (hn ho).elim,fun _ => htr⟩
    obtain ⟨y,hy,⟨A⟩⟩ := hN _ (u.legal.weaken (le_max_left _ _)) u.norm
    have hl : y.Legal L := {hy with threshold := u.legal.threshold.trans A.increase}
    let v : State L := ⟨y,hl,A.keep u.norm,True⟩
    refine ⟨v,⟨⟨A.toUpdate,fun h => (ho h).elim, fun _ => trivial,fun _ => A.restart,
      fun h => (ho h).elim, fun h => (ho h).elim, ?_⟩⟩⟩
    intro f w hf
    have htr := A.transfer f w hf
    exact ⟨htr.1,fun _ => htr.2,fun h => (ho h).elim⟩
  let seq : ℕ → State L := Nat.rec (motive := fun _ => State L) a (fun _ x => (next x).choose)
  exact ⟨⟨L, seq, hs, hp, fun i => Classical.choice (next (seq i)).choose_spec⟩⟩

end Chain
end Baker.Web

#print axioms Baker.Web.Chain.make
