/-
  Theorem D(i): a graph without a nontrivial lumpable partition into connected classes carries an
  Einstein metric. The transport map has an eigenvector among the geodesic weightings of total length
  one. If some edges had length zero, they would define such a partition.

  The paper derives this from the convergence dichotomy of the flow, and shows in addition that the
  edges within the classes collapse. The proof here does not use the flow.
-/
module

public import LLYFlow.Eigenvector
public import LLYFlow.Einstein
public import LLYFlow.Lumpable

@[expose] public section

set_option linter.unusedSectionVars false

open Filter Topology

namespace LLYFlow

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {p : V → V → ℝ}

/-- The edges, with both orientations. -/
abbrev Edge (G : SimpleGraph V) := {e : V × V // G.Adj e.1 e.2}

open Classical in
/-- A function on the edges as a function of two vertices, with the value `0` off the edges. -/
noncomputable def wt (u : Edge G → ℝ) (x y : V) : ℝ :=
  if h : G.Adj x y then u ⟨(x, y), h⟩ else 0

theorem wt_adj (u : Edge G → ℝ) {x y : V} (h : G.Adj x y) : wt u x y = u ⟨(x, y), h⟩ := by
  unfold wt
  simp [h]

theorem wt_not_adj (u : Edge G → ℝ) {x y : V} (h : ¬G.Adj x y) : wt u x y = 0 := by
  unfold wt
  simp [h]

theorem wt_nonneg {u : Edge G → ℝ} (hu : ∀ e, 0 ≤ u e) (x y : V) (h : G.Adj x y) :
    0 ≤ wt u x y := by
  rw [wt_adj u h]
  exact hu _

theorem tendsto_wt {u : ℕ → Edge G → ℝ} {v : Edge G → ℝ} (h : Tendsto u atTop (𝓝 v)) (x y : V) :
    Tendsto (fun n => wt (u n) x y) atTop (𝓝 (wt v x y)) := by
  by_cases hxy : G.Adj x y
  · have h1 : (fun n => wt (u n) x y) = fun n => u n ⟨(x, y), hxy⟩ :=
      funext fun n => wt_adj (u n) hxy
    rw [h1, wt_adj v hxy]
    exact tendsto_pi_nhds.1 h _
  · have h1 : (fun n => wt (u n) x y) = fun _ => 0 := funext fun n => wt_not_adj (u n) hxy
    rw [h1, wt_not_adj v hxy]
    exact tendsto_const_nhds

/-- The transport map on functions on the edges. -/
theorem isSuperlinear_transMap (hp : IsKernel p) (hconn : G.Preconnected) :
    IsSuperlinear fun (u : Edge G → ℝ) (e : Edge G) => transMap G p (wt u) e.1.1 e.1.2 where
  mono u v hu huv e :=
    transMap_mono hp hconn (wt_nonneg hu) (fun a b h => by
      rw [wt_adj u h, wt_adj v h]
      exact huv _) e.1.1 e.1.2
  superadd u v hu hv e := by
    have h1 := transMap_add hp hconn (wt_nonneg hu) (wt_nonneg hv) e.1.1 e.1.2
    have h2 := transMap_congr (G := G) (p := p) (w := fun a b => wt u a b + wt v a b)
      (w' := wt fun j => u j + v j) (fun a b h => by
        show wt u a b + wt v a b = wt (fun j => u j + v j) a b
        rw [wt_adj u h, wt_adj v h, wt_adj _ h]) e.1.1 e.1.2
    rw [h2] at h1
    exact h1
  smul c u hc hu e := by
    have h1 := transMap_smul hp hconn (wt_nonneg hu) hc e.1.1 e.1.2
    have h2 := transMap_congr (G := G) (p := p) (w := fun a b => c * wt u a b)
      (w' := wt fun j => c * u j) (fun a b h => by
        show c * wt u a b = wt (fun j => c * u j) a b
        rw [wt_adj u h, wt_adj _ h]) e.1.1 e.1.2
    rw [h2] at h1
    exact h1
  usc _ _ _ _ _ hu hlim hc h :=
    transMap_usc hp hconn (fun n => wt_nonneg (hu n)) (fun a b _ => tendsto_wt hlim a b) hc h

/-- A walk of zero edges has length zero. -/
theorem exists_zero_walk {u : V → V → ℝ} {hs : ∀ x y, u x y = u y x} {x y : V}
    (q : (zeroGraph G u hs).Walk x y) : ∃ q' : G.Walk x y, len u q' = 0 := by
  induction q with
  | nil => exact ⟨SimpleGraph.Walk.nil, len_nil _ _⟩
  | cons e q ih =>
    obtain ⟨q', hq'⟩ := ih
    have h := zeroGraph_adj.1 e
    exact ⟨SimpleGraph.Walk.cons h.1 q', by rw [len_cons, h.2, hq', add_zero]⟩

/-- **Theorem D(i)** for a general random walk. -/
theorem exists_isEinstein (hp : IsKernel p) (hconn : G.Preconnected) (hE : ∃ x y, G.Adj x y)
    (hno : ¬∃ s : Setoid V, IsNontrivialLumpable G p s) :
    ∃ (w : V → V → ℝ) (κ : ℝ), IsEinstein G p w κ := by
  classical
  obtain ⟨x₀, y₀, e₀⟩ := hE
  have : Nonempty (Edge G) := ⟨⟨(x₀, y₀), e₀⟩⟩
  -- the symmetric geodesic weightings
  obtain ⟨C, hCdef⟩ : ∃ C : (Edge G → ℝ) → Prop, ∀ v, C v ↔ (∀ x y, wt v x y = wt v y x) ∧
      ∀ x y, G.Adj x y → ∀ q : G.Walk x y, wt v x y ≤ len (wt v) q := ⟨_, fun _ => Iff.rfl⟩
  -- they contain `a T(u) + b` for all `a, b ≥ 0` ...
  have hC : ∀ u : Edge G → ℝ, (∀ e, 0 ≤ u e) → ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      C fun e => a * transMap G p (wt u) e.1.1 e.1.2 + b := by
    intro u hu a b ha hb
    have hw0 := wt_nonneg hu
    obtain ⟨w, hw⟩ : ∃ w : V → V → ℝ,
        w = wt fun e : Edge G => a * transMap G p (wt u) e.1.1 e.1.2 + b := ⟨_, rfl⟩
    have hadj : ∀ x y, G.Adj x y → w x y = a * transMap G p (wt u) x y + b := fun x y e => by
      rw [hw]
      exact wt_adj _ e
    have hnot : ∀ x y, ¬G.Adj x y → w x y = 0 := fun x y h => by
      rw [hw]
      exact wt_not_adj _ h
    have hle : ∀ x y (q : G.Walk x y), a * transMap G p (wt u) x y ≤ len w q := by
      intro x y q
      induction q with
      | nil => rw [len_nil, transMap_self hp hconn hw0, mul_zero]
      | @cons x z y e q ih =>
        rw [len_cons, hadj x z e]
        have h1 := mul_le_mul_of_nonneg_left (transMap_triangle hp hconn hw0 x z y) ha
        linarith
    have h1 : ∀ x y, w x y = w y x := fun x y => by
      by_cases h : G.Adj x y
      · rw [hadj x y h, hadj y x h.symm, transMap_comm hp hconn hw0 x y]
      · rw [hnot x y h, hnot y x fun h' => h h'.symm]
    have h2 : ∀ x y, G.Adj x y → ∀ q : G.Walk x y, w x y ≤ len w q := fun x y e q => by
      cases q with
      | nil => exact absurd rfl e.ne
      | @cons _ z _ e' q =>
        rw [hadj x y e, len_cons, hadj x z e']
        have h3 := mul_le_mul_of_nonneg_left (transMap_triangle hp hconn hw0 x z y) ha
        have h4 := hle z y q
        linarith
    subst hw
    exact (hCdef _).2 ⟨h1, h2⟩
  -- ... and are closed under limits
  have hClim : ∀ (u : ℕ → Edge G → ℝ) (v : Edge G → ℝ), (∀ n, C (u n)) →
      Tendsto u atTop (𝓝 v) → C v := by
    intro u v h hlim
    refine (hCdef v).2 ⟨fun x y => ?_, fun x y e q => ?_⟩
    · exact tendsto_nhds_unique (tendsto_wt hlim x y)
        ((tendsto_wt hlim y x).congr fun n => ((hCdef (u n)).1 (h n)).1 y x)
    · exact le_of_tendsto_of_tendsto' (tendsto_wt hlim x y)
        (tendsto_len (fun a b _ => tendsto_wt hlim a b) q)
        fun n => ((hCdef (u n)).1 (h n)).2 x y e q
  obtain ⟨u, ρ, hu0, hu1, hCu, hT⟩ :=
    exists_eigenvector (isSuperlinear_transMap hp hconn) hC hClim
  obtain ⟨hs, hgeo⟩ := (hCdef u).1 hCu
  have hw0 := wt_nonneg hu0
  have hT' : ∀ x y, G.Adj x y → transMap G p (wt u) x y = ρ * wt u x y := fun x y e => by
    have h := hT ⟨(x, y), e⟩
    rw [wt_adj u e]
    exact h
  -- no edge has length zero
  have hpos : ∀ x y, G.Adj x y → 0 < wt u x y := fun x y e => by
    rcases (hw0 x y e).eq_or_lt with h0 | h0
    · exfalso
      refine hno ⟨(zeroGraph G (wt u) hs).reachableSetoid,
        isNontrivialLumpable_zeroGraph hp hconn hs hw0 (fun a b h h1 => ?_) ⟨x, y, e, h0.symm⟩ ?_⟩
      · rw [hT' a b h, h1, mul_zero]
      · by_contra hall
        have hz : ∀ e : Edge G, u e = 0 := fun e => by
          have h1 : (zeroGraph G (wt u) hs).Reachable e.1.1 e.1.2 := by
            by_contra h2
            exact hall ⟨_, _, h2⟩
          obtain ⟨q⟩ := h1
          obtain ⟨q', hq'⟩ := exists_zero_walk q
          have h3 := hgeo e.1.1 e.1.2 e.2 q'
          rw [hq', wt_adj u e.2] at h3
          exact le_antisymm h3 (hu0 e)
        have h4 : ∑ e, u e = 0 := Finset.sum_eq_zero fun e _ => hz e
        rw [hu1] at h4
        exact one_ne_zero h4
    · exact h0
  exact ⟨wt u, 2 * (1 - ρ), isEinstein_of_transMap hp hconn hs hpos hgeo hT'⟩

/-- **Theorem D(i)**, existence. A connected graph with at least one edge whose simple random walk has
no nontrivial lumpable partition into connected classes carries a geodesic Einstein metric. -/
theorem einstein_exists_paper [DecidableRel G.Adj] (hG : G.Connected) (hE : ∃ x y, G.Adj x y)
    (hno : ¬∃ s : Setoid V, IsNontrivialLumpable G (simpleWalk G) s) :
    ∃ (w : V → V → ℝ) (κ : ℝ), IsEinstein G (simpleWalk G) w κ :=
  exists_isEinstein (isKernel_of_connected hG hE) hG.preconnected hE hno

end LLYFlow
