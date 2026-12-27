module

public import Audit.Boundary342
public import Audit.NRS342

/-!
Bergweiler–Rempe, Question 7.42 (b) and (c).
All public statements use only core and Mathlib. The Fatou set uses normality
for locally uniform spherical convergence. A single function of exact order 1/4
witnesses both failures. No claim is made for connectedness alone.
-/

public section
open Set Filter Topology

theorem orderQuarterObstruction :
    letI : UniformSpace (OnePoint ℂ) := uniformSpaceOfCompactR1
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
      (¬ ∃ p : Polynomial ℂ, ∀ z, f z = p.eval z) ∧
      (let M := fun r : ℝ => sSup ((fun z => ‖f z‖) '' {z : ℂ | ‖z‖ = r})
       (∀ r : ℝ, 3 ≤ r → 1 < M r) ∧
       limsup (fun r => (↑(Real.log (Real.log (M r)) / Real.log r) : EReal)) atTop = ↑(1/4 : ℝ)) ∧
      (∃ U : Set ℂ, IsOpen U ∧ IsConnected U ∧ ¬ Bornology.IsBounded U ∧
        ∀ z ∈ U, ∀ N : ℕ, ∃ n ≥ N, ‖f^[n] z‖ ≤ 3) ∧
      (¬ ∃ G : ℕ → Set ℂ, (∀ i, IsOpen (G i)) ∧ (∀ i, Bornology.IsBounded (G i)) ∧
        (∀ z, ∃ i, z ∈ G i) ∧ (∀ i, ∀ z ∈ frontier (G i),
          Tendsto (fun n : ℕ => ‖f^[n] z‖) atTop atTop)) ∧
      (∀ V : Set ℂ, IsOpen V → Bornology.IsBounded V →
        (∀ R : ℝ, ∃ N : ℕ, ∀ n ≥ N, ∀ z ∈ frontier V, R < ‖f^[n] z‖) →
        ∀ a : ℕ → ℕ, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : ℂ → OnePoint ℂ, ContinuousOn g V ∧
          ∀ K ⊆ V, IsCompact K →
            TendstoUniformlyOn (fun n z => (f^[a (φ n)] z : OnePoint ℂ)) g atTop K) := by
  obtain ⟨f,hf,ht,hm,ho,⟨U,hU,hc,hu,hr⟩,hweb⟩ := Baker.Web.reduction Baker.Web.returns
  have he (r : ℝ) : {z : ℂ | ‖z‖ = r} = Metric.sphere (0:ℂ) r := by ext; simp
  refine ⟨f,hf,ht,?_,⟨U,hU,hc,hu,hr⟩,hweb,?_⟩
  · simp only [he]
    exact ⟨hm,ho⟩
  have hnc : ¬ ∃ w, ∀ z, f z = w := by
    rintro ⟨w,hw⟩
    exact ht ⟨Polynomial.C w, by simpa using hw⟩
  exact fun _ hV hb hs => Baker.Web.interior_normal hf hnc hc hu hr hV hb hs

theorem q742b :
    ¬ (∀ f : ℂ → ℂ, Differentiable ℂ f → (¬ ∃ p : Polynomial ℂ, ∀ z, f z = p.eval z) →
      (let M := fun r : ℝ => sSup ((fun z => ‖f z‖) '' {z : ℂ | ‖z‖ = r})
       limsup (fun r => (↑(Real.log (Real.log (M r)) / Real.log r) : EReal)) atTop < ↑(1/2 : ℝ)) →
      let I := {z : ℂ | Tendsto (fun n : ℕ => ‖f^[n] z‖) atTop atTop}
      IsConnected I ∧ ∃ G : ℕ → Set ℂ, Monotone G ∧ (∀ i, IsOpen (G i)) ∧
        (∀ i, IsSimplyConnected (G i)) ∧ (∀ i, Bornology.IsBounded (G i)) ∧
        (⋃ i, G i) = univ ∧ ∀ i, frontier (G i) ⊆ I) := by
  intro h
  obtain ⟨f,hf,ht,⟨_,ho⟩,_,hn,_⟩ := orderQuarterObstruction
  obtain ⟨_,G,_,hop,_,hb,hex,he⟩ := h f hf ht (ho.trans_lt (EReal.coe_lt_coe (by norm_num)))
  exact hn ⟨G,hop,hb,fun z => mem_iUnion.mp (hex.symm ▸ mem_univ z),fun i _ hz => he i hz⟩

theorem q742c :
    letI : UniformSpace (OnePoint ℂ) := uniformSpaceOfCompactR1
    ¬ (∀ f : ℂ → ℂ, Differentiable ℂ f → (¬ ∃ p : Polynomial ℂ, ∀ z, f z = p.eval z) →
      (let M := fun r : ℝ => sSup ((fun z => ‖f z‖) '' {z : ℂ | ‖z‖ = r})
       limsup (fun r => (↑(Real.log (Real.log (M r)) / Real.log r) : EReal)) atTop < ↑(1/2 : ℝ)) →
      let F := {x : ℂ | ∃ V, IsOpen V ∧ x ∈ V ∧
        ∀ a : ℕ → ℕ, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : ℂ → OnePoint ℂ, ContinuousOn g V ∧
          ∀ K ⊆ V, IsCompact K →
            TendstoUniformlyOn (fun n z => (f^[a (φ n)] z : OnePoint ℂ)) g atTop K}
      ∃ U : Set ℂ, IsOpen U ∧ IsSimplyConnected U ∧ Bornology.IsBounded U ∧
        (U ∩ Fᶜ).Nonempty ∧ ∀ R : ℝ, ∃ N : ℕ, ∀ n ≥ N, ∀ z ∈ frontier U, R < ‖f^[n] z‖) := by
  intro h
  obtain ⟨f,hf,ht,⟨_,ho⟩,_,_,hn⟩ := orderQuarterObstruction
  obtain ⟨U,hU,_,hb,⟨x,hx,hx'⟩,he⟩ := h f hf ht (ho.trans_lt (EReal.coe_lt_coe (by norm_num)))
  exact hx' ⟨U,hU,hx,hn U hU hb he⟩

#print axioms orderQuarterObstruction
#print axioms q742b
#print axioms q742c

/-- Nicks, Rippon and Stallard, Conjecture 3.3, using the union over
0 < ε < 1 and all admissible positive starting radii. -/
theorem nrs33 :
    ¬ (∀ f : ℂ → ℂ, Differentiable ℂ f → (¬ ∃ p : Polynomial ℂ, ∀ z, f z = p.eval z) →
      let M := fun r : ℝ => sSup ((fun z => ‖f z‖) '' {z : ℂ | ‖z‖ = r})
      limsup (fun r => (↑(Real.log (Real.log (M r)) / Real.log r) : EReal)) atTop < ↑(1/2 : ℝ) →
      let Q := {z : ℂ | ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
        let μ := fun r : ℝ => (M r) ^ ε
        ∃ R : ℝ, 0 < R ∧ (∀ r ≥ R, r < μ r) ∧
          ∃ L : ℕ, ∀ n : ℕ, μ^[n] R ≤ ‖f^[n+L] z‖}
      ∃ W : Set ℂ, W ⊆ Q ∧ IsConnected W ∧
        ∃ G : ℕ → Set ℂ, Monotone G ∧ (∀ i, IsOpen (G i)) ∧
          (∀ i, IsSimplyConnected (G i)) ∧ (∀ i, Bornology.IsBounded (G i)) ∧
          (⋃ i, G i) = univ ∧ ∀ i, frontier (G i) ⊆ W) := by
  intro h
  obtain ⟨f,hf,ht,⟨_,ho⟩,_,hn,_⟩ := orderQuarterObstruction
  obtain ⟨_,hq,_,G,_,hop,_,hb,hex,he⟩ := h f hf ht (ho.trans_lt (EReal.coe_lt_coe (by norm_num)))
  exact hn ⟨G,hop,hb,fun z => mem_iUnion.mp (hex.symm ▸ mem_univ z),
    fun i _ hz => Baker.Web.quite_escapes hf.continuous (hq (he i hz))⟩

#print axioms nrs33
