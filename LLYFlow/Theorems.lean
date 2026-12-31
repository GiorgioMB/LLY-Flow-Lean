/-
  Theorems A to D, Corollary E and Theorem F of the paper (Section 1.3), with one Lean statement for
  each, and two for Theorem A: its last sentence, on the other flows, is `theoremA_general`. The
  proofs combine the theorems of the other files.

  How to compare the statements with the paper:

  * Lengths are functions on all pairs of vertices, and only their values on the edges matter. So
    "unique" and "multiple of" mean equality on the edges.
  * "Every trajectory" is every solution `w` of the flow on `[0, ∞)`, and `w₀` is `w 0`.
  * `hE` says that `G` has at least one edge, as Section 2.1 assumes.
  * "Converges projectively to `q` at the rate `γ`" is `d_H(w(t), q) = O(e^{-γ t})`, where `d_H` is
    Hilbert's projective metric `hilbertDist`.
  * `lly` is defined by formula (2.4). By `lly_tendsto_paper` (`Duality.lean`) it is the limit that
    defines the Lin–Lu–Yau curvature.

  A reader has to check the following definitions. The file is given in brackets.

  * lengths and distance: `IsLength` [FlowGlobal], `len` [Distance], `pathDist` [PathDist],
    `Edge` [Existence], `onEdges`, `edgeSum` [FlowNormalized]
  * random walks: `IsKernel`, `simpleWalk`, `lazyMeasure` [LimitFree], `EdgeBox` [FlowGlobal],
    `IsLipWalk` [FlowExistence]
  * curvature: `Lip`, `lap`, `Admissible`, `IsCurv` [LimitFree], `lly` [Flow], `IsCoupling`, `cost`,
    `W1` [Transport], `curvature` [Discrete]
  * the flow: `IsFlow` [Flow], `IsSolution` [Order], `normRate` [FlowNormalized]
  * the geodesic cone and Einstein metrics: `IsGeodesic` [TreeFormula], `EdgeEinstein` [PathDist],
    `IsEinstein` [Einstein], `IsEinsteinMetric` [UnicyclicExistence]
  * metrics on the lengths: `maxRatio`, `hilbertDist`, `thompsonDist` [Order]
  * partitions of the vertices: `IsNontrivialLumpable` [Lumpable], `IsLumpable` [Quotient]
  * the quotient by a partition, and its random walk: `quotGraph`, `quotWalk` [Quotient]
  * the Ricci matrix `R_G`: `starLen`, `treeRate` [TreeFormula], `IsEigen`, `IsTopPair` [Spectrum]
  * unicyclic graphs: `OnCycle`, `IsUnicyclic`, `decorated` [Unicyclic], `symLen`, `cycleEdges`,
    `cycleLen` [Balanced], `IsStrictlyBalanced` [Rates]
-/
module

public import LLYFlow.Complete
public import LLYFlow.Quotient
public import LLYFlow.SmallGraphs
public import LLYFlow.Spectrum

@[expose] public section

set_option linter.unusedSectionVars false

open Filter Topology

namespace LLYFlow

/-- **Theorem A** (no surgery). Let `G` be a finite connected simple graph, `p` a random walk and
`w₀` initial lengths. The flow (1.1) has a unique solution `w` on `[0, ∞)` with `w 0 = w₀`. For
every edge `x y` the ratio `w(x, y) / d_w(x, y)` is at least one and does not increase. So an edge
that is geodesic at some time remains geodesic, and `w` stays in the geodesic cone if it starts
there. Moreover `w(t) ≥ e^{-2t} w(0)` and `κ ≤ 2` on every edge.

The last sentence of Theorem A in the paper, on the other flows, is `theoremA_general`. -/
theorem theoremA {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : G.Connected)
    {p : V → V → ℝ} (hp : IsKernel p) {w₀ : V → V → ℝ} (h₀ : IsLength G w₀) :
    ∃ w : ℝ → V → V → ℝ, w 0 = w₀ ∧ IsSolution G p w ∧
      -- every solution with the same initial lengths agrees with `w` on the edges
      (∀ v : ℝ → V → V → ℝ, IsSolution G p v → (∀ x y, G.Adj x y → v 0 x y = w₀ x y) →
        ∀ t : ℝ, 0 ≤ t → ∀ x y, G.Adj x y → v t x y = w t x y) ∧
      -- the ratios are at least one and do not increase; a geodesic edge remains geodesic
      (∀ x y, G.Adj x y →
        (∀ t : ℝ, 0 ≤ t → 1 ≤ w t x y / pathDist G (w t) x y) ∧
        AntitoneOn (fun t => w t x y / pathDist G (w t) x y) (Set.Ici 0) ∧
        ∀ s t : ℝ, 0 ≤ s → s ≤ t → w s x y = pathDist G (w s) x y →
          w t x y = pathDist G (w t) x y) ∧
      -- the geodesic cone is invariant
      (IsGeodesic G w₀ → ∀ t : ℝ, 0 ≤ t → IsGeodesic G (w t)) ∧
      -- the lower bound for the lengths, and the upper bound for the curvature
      ∀ t : ℝ, 0 ≤ t → ∀ x y, G.Adj x y →
        Real.exp (-2 * t) * w 0 x y ≤ w t x y ∧ lly G p (w t) x y ≤ 2 := by
  have hI : (Set.Ici (0 : ℝ)).OrdConnected := Set.ordConnected_Ici
  obtain ⟨w, hw0, hw, huniq⟩ := flow_exists_unique_paper (p := fun _ => p) hG hp.isLipWalk h₀
  refine ⟨w, hw0, hw, huniq, fun x y e => ⟨fun t ht => ?_,
    no_surgery_paper (p := fun _ => p) hG hI hw e, fun s t hs hst =>
      no_surgery_geodesic_paper (p := fun _ => p) hG hI hw e hs (hs.trans hst) hst⟩,
    fun h t ht => IsSolution.geodesic hG hw (by rw [hw0]; exact h) ht,
    fun t ht x y e => ⟨?_, lly_le_two_paper hG hp (hw.symm t ht) (hw.pos t ht) e.ne⟩⟩
  · have hpos := hw.pos t ht
    rw [one_le_div ((isDist_pathDist hG.preconnected hpos).pos hpos e.ne)]
    exact pathDist_le_edge hpos e
  · have h1 := no_surgery_lower_paper (p := fun _ => p) hG hI (fun _ _ => hp) hw e
      Set.self_mem_Ici ht ht
    rw [sub_zero] at h1
    exact h1

/-- **Theorem A**, the last sentence, on the other flows (Theorem 3.4). The random walk `P w` may
depend on the lengths `w` and is locally Lipschitz in them. A fixed random walk is a constant `P`
(`IsKernel.isLipWalk`). An example that is not constant has transition probabilities proportional
to `γ(w_xy)` (`isLipWalk_gammaWalk_paper`). For the Lin–Lu–Yau curvature and for Ollivier's
curvature at any idleness `α`, the flow, and also the normalized flow started at total length one,
has a unique solution on `[0, ∞)`, and its ratios do not increase. -/
theorem theoremA_general {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hG : G.Connected) {P : (V → V → ℝ) → V → V → ℝ} (hP : IsLipWalk G P) {w₀ : V → V → ℝ}
    (h₀ : IsLength G w₀) {κ ρ : (V → V → ℝ) → V → V → ℝ}
    -- `κ` is the Lin–Lu–Yau curvature, or Ollivier's curvature at the idleness `α`
    (hκ : (κ = fun w => lly G (P w) w) ∨ ∃ α : ℝ, 0 ≤ α ∧ α ≤ 1 ∧
      κ = fun w => curvature (pathDist G w) (lazyMeasure (P w) (1 - α)))
    -- `ρ` is the rate of the flow, or of the normalized flow started at total length one
    (hρ : ρ = κ ∨ (ρ = normRate G κ ∧ edgeSum G w₀ = 1)) :
    ∃ w : ℝ → V → V → ℝ, w 0 = w₀ ∧ IsFlow G (fun t => ρ (w t)) w (Set.Ici 0) ∧
      -- every solution with the same initial lengths agrees with `w` on the edges
      (∀ v : ℝ → V → V → ℝ, IsFlow G (fun t => ρ (v t)) v (Set.Ici 0) →
        (∀ x y, G.Adj x y → v 0 x y = w₀ x y) →
        ∀ t : ℝ, 0 ≤ t → ∀ x y, G.Adj x y → v t x y = w t x y) ∧
      -- the ratios do not increase
      ∀ x y, G.Adj x y → AntitoneOn (fun t => w t x y / pathDist G (w t) x y) (Set.Ici 0) := by
  have hI : (Set.Ici (0 : ℝ)).OrdConnected := Set.ordConnected_Ici
  rcases hκ with rfl | ⟨α, h0, h1, rfl⟩
  · rcases hρ with rfl | ⟨rfl, hs⟩
    · obtain ⟨w, hw0, hw, huniq⟩ := flow_exists_unique_paper hG hP h₀
      exact ⟨w, hw0, hw, huniq, fun x y e =>
        no_surgery_paper (p := fun t => P (w t)) hG hI hw e⟩
    · obtain ⟨w, hw0, hw, huniq⟩ := normalized_exists_unique_paper hG hP h₀ hs
      exact ⟨w, hw0, hw, huniq, fun x y e =>
        no_surgery_normalized_paper (p := fun t => P (w t))
          (c := fun t => edgeSum G fun a b => lly G (P (w t)) (w t) a b * w t a b) hG hI hw e⟩
  · -- the measures of idleness `α`
    have hν : IsLipWalk G fun w => lazyMeasure (P w) (1 - α) :=
      hP.lazy (sub_nonneg.2 h1) (sub_le_self 1 h0)
    have hprob : ∀ u, IsLength G u → ∀ x, IsProb (lazyMeasure (P u) (1 - α) x) := fun u hu x =>
      ⟨(hν.kernel u hu).nonneg x, (hν.kernel u hu).sum_eq_one x⟩
    rcases hρ with rfl | ⟨rfl, hs⟩
    · obtain ⟨w, hw0, hw, huniq⟩ := flow_exists_unique_ollivier_paper hG hν h₀
      exact ⟨w, hw0, hw, huniq, fun x y e =>
        no_surgery_ollivier_paper (ν := fun t => lazyMeasure (P (w t)) (1 - α))
          (c := fun _ => 0) hG hI (fun t ht => hprob _ (hw.isLength ht))
          (by simpa only [sub_zero] using hw) e⟩
    · obtain ⟨w, hw0, hw, huniq⟩ := normalized_exists_unique_ollivier_paper hG hν h₀ hs
      exact ⟨w, hw0, hw, huniq, fun x y e =>
        no_surgery_ollivier_paper (ν := fun t => lazyMeasure (P (w t)) (1 - α))
          (c := fun t => edgeSum G fun a b =>
            curvature (pathDist G (w t)) (lazyMeasure (P (w t)) (1 - α)) a b * w t a b)
          hG hI (fun t ht => hprob _ (hw.isLength ht)) hw e⟩

/-- **Theorem B** (order structure). Let `p` be a random walk. The time-`t` map `Φ_t` of the flow on
the geodesic cone is positively homogeneous, preserves the order, strictly in each coordinate, and
does not increase Hilbert's projective metric or Thompson's metric. All geodesic Einstein metrics
have the same constant, and the distance of a geodesic solution to one of them, in Hilbert's metric,
does not increase.

`Φ_t` is not a separate definition: by Theorem A, `u t = Φ_t (u 0)` for a solution `u` that starts
in the cone. -/
theorem theoremB {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : G.Connected)
    (hE : ∃ x y, G.Adj x y) {p : V → V → ℝ} (hp : IsKernel p) :
    (∀ u v : ℝ → V → V → ℝ, IsSolution G p u → IsSolution G p v → IsGeodesic G (u 0) →
      IsGeodesic G (v 0) →
      -- `Φ_t (c u) = c Φ_t (u)`
      (∀ c : ℝ, 0 < c → (∀ x y, G.Adj x y → v 0 x y = c * u 0 x y) →
        ∀ t : ℝ, 0 ≤ t → ∀ x y, G.Adj x y → v t x y = c * u t x y) ∧
      -- `u ≤ v` implies `Φ_t (u) ≤ Φ_t (v)`, with `<` on every edge where `u < v`
      ((∀ x y, G.Adj x y → u 0 x y ≤ v 0 x y) → ∀ t : ℝ, 0 ≤ t → ∀ x y, G.Adj x y →
        u t x y ≤ v t x y ∧ (u 0 x y < v 0 x y → u t x y < v t x y)) ∧
      -- the two metrics
      ∀ t : ℝ, 0 ≤ t →
        hilbertDist G (u t) (v t) ≤ hilbertDist G (u 0) (v 0) ∧
        thompsonDist G (u t) (v t) ≤ thompsonDist G (u 0) (v 0)) ∧
    -- one Einstein constant
    (∀ (u v : V → V → ℝ) (κ₁ κ₂ : ℝ), IsEinstein G p u κ₁ → IsEinstein G p v κ₂ → κ₁ = κ₂) ∧
    -- the distance to an Einstein metric `q`
    ∀ (q : V → V → ℝ) (κ : ℝ), IsEinstein G p q κ → ∀ w : ℝ → V → V → ℝ, IsSolution G p w →
      IsGeodesic G (w 0) → AntitoneOn (fun t => hilbertDist G (w t) q) (Set.Ici 0) := by
  refine ⟨fun u v hu hv hu0 hv0 => ⟨fun c hc h t ht x y e => ?_, fun h t ht x y e =>
      ⟨?_, fun hlt => ?_⟩, fun t ht => ⟨?_, ?_⟩⟩,
    fun u v κ₁ κ₂ hu hv => einstein_constant_paper hG hp hE hu hv,
    fun q κ hq w hw hw0 => hilbert_einstein_paper hG hp hE hw hw0 hq⟩
  · -- `v` and `c u` have the same initial lengths
    obtain ⟨z, -, -, huniq⟩ := flow_exists_unique_paper (p := fun _ => p) hG hp.isLipWalk
      ((hu.isLength Set.self_mem_Ici).smul hc)
    have h1 := huniq v hv h t ht x y e
    have h2 := huniq _ (flow_homogeneous_paper hG hp hu hc) (fun _ _ _ => rfl) t ht x y e
    exact h1.trans h2.symm
  · have h1 := flow_order_paper hG hp hu hv hu0 hv0 le_rfl ht (b := 1) (fun a b e' => by
      rw [one_mul]
      exact h a b e') e
    rw [one_mul] at h1
    exact h1
  · have h1 := flow_strict_paper hG hp hu hv hu0 hv0 le_rfl ht h e
    exact sub_pos.1 ((mul_pos (Real.exp_pos _) (sub_pos.2 hlt)).trans_le h1)
  · exact hilbert_antitone_paper hG hp hE hu hv hu0 hv0 Set.self_mem_Ici ht ht
  · exact thompson_antitone_paper hG hp hE hu hv hu0 hv0 Set.self_mem_Ici ht ht

/-- **Theorem C** (convergence dichotomy). Let `w` be a solution of the flow (1.1), for any initial
lengths.

(i) If there is an Einstein metric, geodesic or not, with the constant `κ`, then `e^{κ t} w(t)`
converges to an Einstein metric `q`, which is geodesic if `w 0` is. The curvature of every edge
converges to `κ`.

(ii) If there is no Einstein metric, the smallest normalized length tends to zero. -/
theorem theoremC {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : G.Connected)
    (hE : ∃ x y, G.Adj x y) {p : V → V → ℝ} (hp : IsKernel p) {w : ℝ → V → V → ℝ}
    (hw : IsSolution G p w) :
    -- (i)
    (∀ (u : V → V → ℝ) (κ : ℝ), IsEinsteinMetric G p u κ →
      ∃ q : V → V → ℝ, IsEinsteinMetric G p q κ ∧
        (∀ x y, G.Adj x y → Tendsto (fun t => Real.exp (κ * t) * w t x y) atTop (𝓝 (q x y))) ∧
        (IsGeodesic G (w 0) → IsGeodesic G q) ∧
        ∀ x y, G.Adj x y → Tendsto (fun t => lly G p (w t) x y) atTop (𝓝 κ)) ∧
    -- (ii)
    ((¬∃ (u : V → V → ℝ) (κ : ℝ), IsEinsteinMetric G p u κ) →
      Tendsto (fun t => ⨅ e : Edge G, w t e.1.1 e.1.2 / edgeSum G (w t)) atTop (𝓝 0)) := by
  refine ⟨fun u κ hu => ?_, fun hno => tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩⟩
  · obtain ⟨q, hq, hlim, hcurv⟩ := flow_converges_paper hG hp hE hw hu
    refine ⟨q, hq, hlim, fun h0 => ⟨hq.symm, hq.pos, fun x y e => ?_⟩, hcurv⟩
    -- the limit in the geodesic cone is the same one
    obtain ⟨q', hq', hlim'⟩ := geodesic_converges hG hp hE hw h0 (hu.closure hG.preconnected)
    have heq : ∀ x y, G.Adj x y → q x y = q' x y := fun x y e =>
      tendsto_nhds_unique (hlim x y e) (hlim' x y e)
    rw [pathDist_congr heq, heq x y e]
    exact (hq'.edge x y e).1
  · -- the smallest normalized length is nonnegative
    have hne : Nonempty (Edge G) := by
      obtain ⟨x, y, e⟩ := hE
      exact ⟨⟨(x, y), e⟩⟩
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact ha.trans_le (le_ciInf fun e => (div_pos (hw.pos t ht e.1.1 e.1.2 e.2)
      (edgeSum_pos hE (hw.pos t ht))).le)
  · obtain ⟨T, hT, h⟩ := flow_degenerates_paper hG hp hE hw hno ha
    filter_upwards [eventually_ge_atTop T] with t ht
    obtain ⟨x, y, e, hlt⟩ := h t ht
    have h1 : (⨅ j : Edge G, w t j.1.1 j.1.2 / edgeSum G (w t)) ≤ w t x y / edgeSum G (w t) :=
      Finite.ciInf_le (fun j : Edge G => w t j.1.1 j.1.2 / edgeSum G (w t)) ⟨(x, y), e⟩
    exact h1.trans_lt ((div_lt_iff₀ (edgeSum_pos hE (hw.pos t (hT.trans ht)))).2 hlt)

/-- **Theorem D** (existence, uniqueness and global attraction). Let `p` be a random walk.

(i) If there is no Einstein metric, there is a nontrivial connected lumpable partition. More
precisely, for every solution there are such a partition `s` and times `t k → ∞` along which the
normalized length of an edge tends to zero if and only if its ends lie in the same class.

(ii) If there is no such partition, and `G` does not contain two edge-disjoint spanning trees, for
instance because `|E| ≤ 2 |V| - 3`, then all geodesic Einstein metrics are positive multiples of
each other.

(iii) Suppose that all geodesic Einstein metrics are positive multiples of one of them, `q`, and
that `q` lies in the interior of the geodesic cone: every path that competes with an edge is longer
than the edge. Then `q` is, up to scaling, the only Einstein metric, geodesic or not. Every solution
is geodesic from some time on and converges projectively to `q`, exponentially: its distance to `q`
in Hilbert's projective metric is `O(e^{-γ t})`, with one `γ > 0` for all solutions. -/
theorem theoremD {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : G.Connected)
    (hE : ∃ x y, G.Adj x y) {p : V → V → ℝ} (hp : IsKernel p) :
    -- (i)
    ((¬∃ (u : V → V → ℝ) (κ : ℝ), IsEinsteinMetric G p u κ) →
      (∃ s : Setoid V, IsNontrivialLumpable G p s) ∧
      ∀ w : ℝ → V → V → ℝ, IsSolution G p w →
        ∃ (s : Setoid V) (t : ℕ → ℝ), IsNontrivialLumpable G p s ∧ (∀ k, 0 ≤ t k) ∧
          Tendsto t atTop atTop ∧ ∀ x y, G.Adj x y →
            (Tendsto (fun k => w (t k) x y / edgeSum G (w (t k))) atTop (𝓝 0) ↔ s x y)) ∧
    -- (ii)
    ((¬∃ s : Setoid V, IsNontrivialLumpable G p s) →
      ((¬∃ T₁ T₂ : SimpleGraph V, T₁ ≤ G ∧ T₂ ≤ G ∧ T₁.IsTree ∧ T₂.IsTree ∧
          ∀ x y, T₁.Adj x y → ¬T₂.Adj x y) ∨
        Nat.card G.edgeSet + 3 ≤ 2 * Fintype.card V) →
      ∀ (u v : V → V → ℝ) (κ₁ κ₂ : ℝ), IsEinstein G p u κ₁ → IsEinstein G p v κ₂ →
        ∃ c : ℝ, 0 < c ∧ ∀ x y, G.Adj x y → v x y = c * u x y) ∧
    -- (iii)
    ∀ (q : V → V → ℝ) (κ : ℝ), IsEinstein G p q κ →
      (∀ (v : V → V → ℝ) (κ' : ℝ), IsEinstein G p v κ' →
        ∃ c : ℝ, 0 < c ∧ ∀ x y, G.Adj x y → v x y = c * q x y) →
      -- `q` lies in the interior of the geodesic cone
      (∀ x y, G.Adj x y → ∀ P : G.Walk x y, P.IsPath → P.length ≠ 1 → q x y < len q P) →
      (∀ (v : V → V → ℝ) (κ' : ℝ), IsEinsteinMetric G p v κ' →
        ∃ c : ℝ, 0 < c ∧ ∀ x y, G.Adj x y → v x y = c * q x y) ∧
      ∃ γ : ℝ, 0 < γ ∧ ∀ w : ℝ → V → V → ℝ, IsSolution G p w →
        (∃ T : ℝ, 0 ≤ T ∧ ∀ t : ℝ, T ≤ t → IsGeodesic G (w t)) ∧
        (fun t => hilbertDist G (w t) q) =O[atTop] fun t => Real.exp (-γ * t) := by
  have hconn := hG.preconnected
  refine ⟨fun hno => ?_, fun hno hcard u v κ₁ κ₂ hu hv => ?_, fun q κ hq huniq hint => ?_⟩
  · have key : ∀ w : ℝ → V → V → ℝ, IsSolution G p w →
        ∃ (s : Setoid V) (t : ℕ → ℝ), IsNontrivialLumpable G p s ∧ (∀ k, 0 ≤ t k) ∧
          Tendsto t atTop atTop ∧ ∀ x y, G.Adj x y →
            (Tendsto (fun k => w (t k) x y / edgeSum G (w (t k))) atTop (𝓝 0) ↔ s x y) :=
      fun w hw => by
        obtain ⟨s, hs, t, ht, hlim, h⟩ := collapse_paper hG hp hE hw hno
        exact ⟨s, t, hs, ht, hlim, h⟩
    obtain ⟨w, -, hw⟩ := exists_solution hG hp (w₀ := fun _ _ => 1)
      ⟨fun _ _ => rfl, fun _ _ _ => one_pos⟩
    obtain ⟨s, -, hs, -⟩ := key w hw
    exact ⟨⟨s, hs⟩, key⟩
  · refine (isEinstein_unique hp hconn hE hno ?_ hv hu).2
    rcases hcard with h | h
    · exact h
    · classical
      refine not_two_trees ?_
      rw [SimpleGraph.edgeFinset_card, ← Nat.card_eq_fintype_card]
      exact h
  · obtain ⟨γ, hγ, hrate⟩ := attraction_rate_paper hG hp hE hq huniq hint
    refine ⟨fun v κ' hv => (einstein_multiple_paper hG huniq hint hv).2, γ, hγ, fun w hw =>
      ⟨(attraction_paper hG hp hE hq huniq hint hw).1, ?_⟩⟩
    obtain ⟨c, T, C, hc, -, h⟩ := hrate w hw
    exact hilbertDist_isBigO hE (fun t ht => hw.pos t ht) hq.pos hγ hc h

/-- **Corollary E** (explicit dynamics), for the simple random walk.

(a) On a tree with at least two edges, every solution converges projectively to the Perron vector
`u` of `R_G`, the positive eigenvector, at the rate `μ₁ - μ₂`. Here `μ₁ > μ₂` are the two largest
eigenvalues of `R_G`.

(b) On a unicyclic graph let the Perron vector `u` of `R_G` be strictly balanced: any three
consecutive edges of the cycle are together shorter than half of the cycle. Then the girth is at
least seven, and every solution converges projectively to `u` at the rate `μ₁ - μ₂`.

(c) The cycle `C_g` is described as in Theorem F, as a unicyclic graph of girth `g` in which no
vertex of the cycle has degree three or more (`decorated G = 0`). On `C₃` every length function is
an Einstein metric, and the normalized lengths are constant. On `C₄`, with the vertices `a b c d` in
cyclic order, let `s₁` and `s₂` be the sums of the initial lengths of the two pairs of opposite
edges. The normalized lengths of a geodesic solution converge to `(s₁, s₂, s₁, s₂) / (2 (s₁ + s₂))`.
On `C_g` with `g ≥ 5` every solution converges projectively to the uniform metric. The rate is
`1 - cos (2π / g)` if `g ≠ 6`, and for `g = 6` the distance is `O(t e^{-3t/2})`.

(d) On the triangle `a b c` with a leaf `l` at `a`, let `ρ = (√33 - 1) / 4` and
`γ = (3 + √33) / 12`. The normalized lengths of a geodesic solution on the edges `b c`, `a b`,
`a c`, `a l` converge to `0`, `1 / (2 + ρ)`, `1 / (2 + ρ)`, `ρ / (2 + ρ)`, with errors
`O(e^{-γ t})`.

In (a), (b) and (c), convergence at the rate `γ` means `d_H(w(t), u) = O(e^{-γ t})` for Hilbert's
projective metric. -/
theorem corollaryE {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] :
    -- (a) trees
    (G.IsTree → 2 ≤ Nat.card G.edgeSet →
      ∃ (u : V → V → ℝ) (μ₁ μ₂ : ℝ), IsTopPair G μ₁ μ₂ ∧ IsEigen G μ₁ u ∧
        (∀ x y, G.Adj x y → 0 < u x y) ∧
        ∀ w : ℝ → V → V → ℝ, IsSolution G (simpleWalk G) w →
          (fun t => hilbertDist G (w t) u) =O[atTop] fun t => Real.exp (-(μ₁ - μ₂) * t)) ∧
    -- (b) balanced unicyclic graphs
    (IsUnicyclic G → ∀ (u : V → V → ℝ) (μ₁ : ℝ), IsEigen G μ₁ u →
      (∀ x y, G.Adj x y → 0 < u x y) → IsStrictlyBalanced G u →
      7 ≤ G.girth ∧ ∃ μ₂ : ℝ, IsTopPair G μ₁ μ₂ ∧
        ∀ w : ℝ → V → V → ℝ, IsSolution G (simpleWalk G) w →
          (fun t => hilbertDist G (w t) u) =O[atTop] fun t => Real.exp (-(μ₁ - μ₂) * t)) ∧
    -- (c) the cycle `C₃`
    (IsUnicyclic G → decorated G = 0 → G.girth = 3 →
      (∀ w₀ : V → V → ℝ, IsLength G w₀ → IsEinsteinMetric G (simpleWalk G) w₀ (3 / 2)) ∧
      ∀ w : ℝ → V → V → ℝ, IsSolution G (simpleWalk G) w → ∀ t : ℝ, 0 ≤ t →
        ∀ x y, G.Adj x y → w t x y / edgeSum G (w t) = w 0 x y / edgeSum G (w 0)) ∧
    -- (c) the cycle `C₄`
    (IsUnicyclic G → decorated G = 0 → ∀ a b c d : V, G.Adj a b → G.Adj b c → G.Adj c d →
      G.Adj d a → a ≠ c → b ≠ d →
      ∀ w : ℝ → V → V → ℝ, IsSolution G (simpleWalk G) w → IsGeodesic G (w 0) →
        ∀ s₁ s₂ : ℝ, s₁ = w 0 a b + w 0 c d → s₂ = w 0 b c + w 0 d a →
          Tendsto (fun t => w t a b / edgeSum G (w t)) atTop (𝓝 (s₁ / (2 * (s₁ + s₂)))) ∧
          Tendsto (fun t => w t b c / edgeSum G (w t)) atTop (𝓝 (s₂ / (2 * (s₁ + s₂)))) ∧
          Tendsto (fun t => w t c d / edgeSum G (w t)) atTop (𝓝 (s₁ / (2 * (s₁ + s₂)))) ∧
          Tendsto (fun t => w t d a / edgeSum G (w t)) atTop (𝓝 (s₂ / (2 * (s₁ + s₂))))) ∧
    -- (c) the cycles `C_g` with `g ≥ 5`
    (IsUnicyclic G → decorated G = 0 → 5 ≤ G.girth →
      ∀ w : ℝ → V → V → ℝ, IsSolution G (simpleWalk G) w →
        (∀ x y, G.Adj x y → Tendsto (fun t => w t x y / edgeSum G (w t)) atTop
          (𝓝 (1 / (Nat.card G.edgeSet : ℝ)))) ∧
        (G.girth ≠ 6 → (fun t => hilbertDist G (w t) fun _ _ => 1) =O[atTop]
          fun t => Real.exp (-(1 - Real.cos (2 * Real.pi / G.girth)) * t)) ∧
        (G.girth = 6 → (fun t => hilbertDist G (w t) fun _ _ => 1) =O[atTop]
          fun t => t * Real.exp (-(3 / 2) * t))) ∧
    -- (d) the triangle `a b c` with a leaf `l` at `a`
    (G.Connected → ∀ a b c l : V, (∀ v, G.Adj a v ↔ v = b ∨ v = c ∨ v = l) →
      (∀ v, G.Adj b v ↔ v = a ∨ v = c) → (∀ v, G.Adj c v ↔ v = a ∨ v = b) →
      (∀ v, G.Adj l v ↔ v = a) → b ≠ l → c ≠ l →
      ∀ w : ℝ → V → V → ℝ, IsSolution G (simpleWalk G) w → IsGeodesic G (w 0) →
        ∀ ρ γ : ℝ, ρ = (Real.sqrt 33 - 1) / 4 → γ = (3 + Real.sqrt 33) / 12 →
          ((fun t => w t b c / edgeSum G (w t)) =O[atTop] fun t => Real.exp (-γ * t)) ∧
          ((fun t => w t a b / edgeSum G (w t) - 1 / (2 + ρ)) =O[atTop]
            fun t => Real.exp (-γ * t)) ∧
          ((fun t => w t a c / edgeSum G (w t) - 1 / (2 + ρ)) =O[atTop]
            fun t => Real.exp (-γ * t)) ∧
          (fun t => w t a l / edgeSum G (w t) - ρ / (2 + ρ)) =O[atTop]
            fun t => Real.exp (-γ * t)) := by
  refine ⟨fun hT h2 => ?_, fun hG u μ₁ hu hpos hb => ?_, fun hG h0 h3 => ?_,
    fun hG h0 a b c d hab hbc hcd hda hac hbd w hw hw0 s₁ s₂ h₁ h₂ => ?_,
    fun hG h0 h5 w hw => ⟨fun x y e => ?_, cycle_rate_paper hG h0 h5 hw⟩,
    fun hG a b c l ha hb hc hl hbl hcl w hw hw0 ρ γ hρ hγ =>
      triangle_leaf_normalized hG ha hb hc hl hbl hcl hw hw0 hρ hγ⟩
  · -- (a): two different edges
    have hne : Nontrivial G.edgeSet := Finite.one_lt_card_iff_nontrivial.1 (by omega)
    obtain ⟨⟨e₁, h₁⟩, ⟨e₂, h₂⟩, h12⟩ := exists_pair_ne G.edgeSet
    induction e₁ using Sym2.ind with
    | h a b =>
      induction e₂ using Sym2.ind with
      | h c d =>
        have hab : G.Adj a b := G.mem_edgeSet.1 h₁
        obtain ⟨u, μ₁, μ₂, hu, htop, hrate⟩ := tree_rate_eigenvalue_paper hT hab
          (G.mem_edgeSet.1 h₂) fun h => h12 (Subtype.ext h)
        refine ⟨u, μ₁, μ₂, htop, ⟨hu.symm, ⟨a, b, hab, (hu.pos a b hab).ne'⟩, fun x y e => ?_⟩,
          hu.pos, fun w hw => ?_⟩
        · rw [← tree_formula hT ⟨hu.symm, hu.pos⟩ e,
            (hu.isEinsteinMetric hT.connected.preconnected).curv x y e]
        · obtain ⟨k, C, hk, h⟩ := hrate w hw
          exact hilbertDist_isBigO ⟨a, b, hab⟩ (fun t ht => hw.pos t ht) hu.pos
            (sub_pos.2 htop.lt) hk h
  · -- (b)
    obtain ⟨hg, -, μ₂, htop, hrate⟩ := balanced_rate_eigenvalue_paper hG hu.symm hpos hu.eigen hb
    refine ⟨hg, μ₂, htop, fun w hw => ?_⟩
    obtain ⟨k, T, C, hk, -, h⟩ := hrate w hw
    exact hilbertDist_isBigO hG.exists_adj (fun t ht => hw.pos t ht) hpos (sub_pos.2 htop.lt) hk h
  · -- (c), the cycle `C₃`
    obtain ⟨hcomp, hcard⟩ := cycle_three hG h0 h3
    refine ⟨fun w₀ hw₀ => (triangle_flow_paper hcomp hcard hw₀).1, fun w hw t ht x y e => ?_⟩
    have h1 := (triangle_flow_paper hcomp hcard (hw.isLength Set.self_mem_Ici)).2.2 w hw
      (fun _ _ _ => rfl) t ht
    rw [edgeSum_congr h1, edgeSum_smul, h1 x y e, mul_div_mul_left _ _ (Real.exp_pos _).ne']
  · -- (c), the cycle `C₄`
    have hdeg := (cycle_structure hG h0).1
    have ha := adj_iff_of_degree_two (hdeg a) hab hda.symm hbd
    have hb := adj_iff_of_degree_two (hdeg b) hab.symm hbc hac
    have hc := adj_iff_of_degree_two (hdeg c) hbc.symm hcd hbd
    have hd := adj_iff_of_degree_two (hdeg d) hda hcd.symm hac
    have ha' := fun v => (ha v).trans or_comm
    have hb' := fun v => (hb v).trans or_comm
    have hc' := fun v => (hc v).trans or_comm
    have hd' := fun v => (hd v).trans or_comm
    have h₁' := h₁.trans (add_comm _ _)
    have h₂' := h₂.trans (add_comm _ _)
    have k1 := square_normalized hG hac hbd ha hb hc hd hw hw0 h₁ h₂
    have k2 := square_normalized hG hbd hac.symm hb' hc hd' ha hw hw0 h₂ h₁'
    have k3 := square_normalized hG hac.symm hbd.symm hc' hd' ha' hb' hw hw0 h₁' h₂'
    have k4 := square_normalized hG hbd.symm hac hd ha' hb hc' hw hw0 h₂' h₁
    rw [add_comm s₂ s₁] at k2 k4
    exact ⟨k1, k2, k3, k4⟩
  · -- (c), the cycles `C_g` with `g ≥ 5`
    obtain ⟨κ, -, hflow⟩ := cycle_flow_paper hG h0 (by omega) (by omega)
    obtain ⟨m, hm, hlim⟩ := hflow w hw
    have h1 : edgeSum G (fun _ _ => m) = m * (Nat.card G.edgeSet : ℝ) := by
      calc edgeSum G (fun _ _ => m) = edgeSum G (fun _ _ => m * 1) :=
            edgeSum_congr fun _ _ _ => (mul_one m).symm
        _ = m * edgeSum G (fun _ _ => 1) := edgeSum_smul m fun _ _ => 1
        _ = m * (Nat.card G.edgeSet : ℝ) := by
            rw [edgeSum_one (cycle_structure hG h0).1, hG.card, Nat.card_eq_fintype_card]
    have h2 : m / edgeSum G (fun _ _ => m) = 1 / (Nat.card G.edgeSet : ℝ) := by
      rw [h1, ← mul_div_mul_left 1 (Nat.card G.edgeSet : ℝ) hm.ne', mul_one]
    rw [← h2]
    exact tendsto_normalized (q := fun _ _ => m) (edgeSum_pos hG.exists_adj fun _ _ _ => hm).ne'
      hlim e

/-- **Theorem F** (unicyclic graphs), for the simple random walk on a unicyclic graph `G` of girth
`g = G.girth`. Let `k = decorated G` be the number of vertices of the cycle of degree at least
three.

(i) There is an Einstein metric if and only if `(g, k) ≠ (3, 1)`.

(ii) If moreover `G` is not `C₃` or `C₄`, that is, `(g, k)` is not `(3, 0)` or `(4, 0)`, then all
geodesic Einstein metrics are positive multiples of a single one, `q`.

(iii) If moreover `(g, k) ≠ (3, 2)`, then `q` lies in the interior of the geodesic cone, and the
conclusions of Theorem D (iii) hold. If `(g, k) = (3, 2)`, let `x`, `y` be the vertices of the
triangle of degree at least three and `z` the third one: then `q(x, y) = q(x, z) + q(z, y)`. -/
theorem theoremF {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsUnicyclic G) :
    -- (i)
    ((∃ (u : V → V → ℝ) (κ : ℝ), IsEinsteinMetric G (simpleWalk G) u κ) ↔
      ¬(G.girth = 3 ∧ decorated G = 1)) ∧
    -- (ii)
    (¬(G.girth = 3 ∧ decorated G = 1) → ¬(G.girth = 3 ∧ decorated G = 0) →
      ¬(G.girth = 4 ∧ decorated G = 0) →
      ∃ (q : V → V → ℝ) (κ : ℝ), IsEinstein G (simpleWalk G) q κ ∧
        (∀ (v : V → V → ℝ) (κ' : ℝ), IsEinstein G (simpleWalk G) v κ' →
          ∃ c : ℝ, 0 < c ∧ ∀ x y, G.Adj x y → v x y = c * q x y) ∧
        -- (iii), if `(g, k) ≠ (3, 2)`
        (¬(G.girth = 3 ∧ decorated G = 2) →
          (∀ x y, G.Adj x y → ∀ P : G.Walk x y, P.IsPath → P.length ≠ 1 → q x y < len q P) ∧
          (∀ (v : V → V → ℝ) (κ' : ℝ), IsEinsteinMetric G (simpleWalk G) v κ' →
            ∃ c : ℝ, 0 < c ∧ ∀ x y, G.Adj x y → v x y = c * q x y) ∧
          ∃ γ : ℝ, 0 < γ ∧ ∀ w : ℝ → V → V → ℝ, IsSolution G (simpleWalk G) w →
            (∃ T : ℝ, 0 ≤ T ∧ ∀ t : ℝ, T ≤ t → IsGeodesic G (w t)) ∧
            (fun t => hilbertDist G (w t) q) =O[atTop] fun t => Real.exp (-γ * t)) ∧
        -- (iii), if `(g, k) = (3, 2)`
        (G.girth = 3 ∧ decorated G = 2 →
          ∃ x y z, G.Adj x y ∧ G.Adj x z ∧ G.Adj z y ∧ 3 ≤ G.degree x ∧ 3 ≤ G.degree y ∧
            G.degree z = 2 ∧ q x y = q x z + q z y)) := by
  have hE := hG.exists_adj
  have hp := isKernel_of_connected hG.connected hE
  refine ⟨unicyclic_exists_iff_paper hG, fun h1 h0 h4 => ?_⟩
  have h01 : ¬(G.girth = 3 ∧ decorated G ≤ 1) := fun h => by
    rcases (show decorated G = 0 ∨ decorated G = 1 by omega) with hk | hk
    · exact h0 ⟨h.1, hk⟩
    · exact h1 ⟨h.1, hk⟩
  obtain ⟨q, κ, hq, huniq⟩ := unicyclic_unique_paper hG h01 h4
  refine ⟨q, κ, hq, fun v κ' hv => (huniq v κ' hv).2, fun h2 => ?_, fun h2 =>
    unicyclic_tie_paper hG h2.1 h2.2 hq⟩
  have h02 : ¬(G.girth = 3 ∧ decorated G ≤ 2) := fun h => by
    rcases (show decorated G ≤ 1 ∨ decorated G = 2 by omega) with hk | hk
    · exact h01 ⟨h.1, hk⟩
    · exact h2 ⟨h.1, hk⟩
  have hint : ∀ x y, G.Adj x y → ∀ P : G.Walk x y, P.IsPath → P.length ≠ 1 → q x y < len q P :=
    fun x y e P hP hP1 => unicyclic_interior_paper hG h02 hq e P hP hP1
  exact ⟨hint, (theoremD hG.connected hE hp).2.2 q κ hq (fun v κ' hv => (huniq v κ' hv).2) hint⟩

open Classical in
/-- **Theorem G** (convergence to a quotient). Let `p` be a random walk. There are a partition `s` of
the vertices into connected classes that is lumpable for `p` and has at least two classes, a number
`κ` and an integer `m ≥ 0`, which depend only on `G` and `p`, with the following properties.

Let `w` be a solution of the flow (1.1), for any initial lengths. On every edge
`t^{-m} e^{κ t} w(t)` converges to a limit `q ≥ 0`, and `q` is zero exactly on the edges whose ends
lie in the same class. The distances of `q` are those of a geodesic Einstein metric `u` with the
constant `κ` on the quotient `quotGraph G s`, for the projected random walk `quotWalk p s`.

`G` carries an Einstein metric, geodesic or not, if and only if all classes are single vertices, and
then `m = 0`. -/
theorem theoremG {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : G.Connected)
    (hE : ∃ x y, G.Adj x y) {p : V → V → ℝ} (hp : IsKernel p) :
    ∃ (s : Setoid V) (κ : ℝ) (m : ℕ), IsLumpable G p s ∧
      -- every solution converges after rescaling; `u` is an Einstein metric on the quotient
      (∀ w : ℝ → V → V → ℝ, IsSolution G p w →
        ∃ (q : V → V → ℝ) (u : Quotient s → Quotient s → ℝ),
          (∀ x y, G.Adj x y →
            Tendsto (fun t : ℝ => Real.exp (κ * t) * w t x y / t ^ m) atTop (𝓝 (q x y)) ∧
            0 ≤ q x y ∧ (q x y = 0 ↔ s x y)) ∧
          IsEinstein (quotGraph G s) (quotWalk p s) u κ ∧
          ∀ x y, pathDist G q x y =
            pathDist (quotGraph G s) u (Quotient.mk s x) (Quotient.mk s y)) ∧
      -- `G` itself carries an Einstein metric iff the classes are single vertices
      ((∃ (u : V → V → ℝ) (κ' : ℝ), IsEinsteinMetric G p u κ') ↔ ∀ x y, s x y → x = y) ∧
      ((∀ x y, s x y → x = y) → m = 0) := by
  obtain ⟨s, κ, m, hs, hlim, -, hiff, hm⟩ := quotient_paper hG hE hp
  refine ⟨s, κ, m, hs, fun w hw => ?_, hiff, hm⟩
  obtain ⟨q, u, hq, hu, hd, -⟩ := hlim w hw
  exact ⟨q, u, hq, hu, hd⟩

end LLYFlow
