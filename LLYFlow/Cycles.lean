/-
  The flow on cycles `C_g`, `g ≥ 5` (Theorem 7.11 (c)): every trajectory converges projectively to
  the uniform metric. The cycles are the unicyclic graphs with `k = 0`, i.e. without a vertex of
  degree at least three on the cycle.

  All vertices of such a graph lie on the cycle and have degree two. For lengths equal to one the
  curvature formula gives the same value for all edges, so these lengths are an Einstein metric. The
  flow converges to a multiple of an Einstein metric `u` for all initial lengths; for the solution
  `e^{-κ t}` this shows that `u` is constant.

  The second theorem is the exponential rate on unicyclic graphs (Theorems F (iii) and D (iii)).
  The last one says that `C₃` is the complete graph with three vertices.
-/
module

public import LLYFlow.Exponential
public import LLYFlow.FlowExamples
public import LLYFlow.Sun

@[expose] public section

set_option linter.unusedSectionVars false

open Filter Topology

namespace LLYFlow

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A unicyclic graph has an edge on a cycle. -/
theorem IsUnicyclic.exists_onCycle (hG : IsUnicyclic G) : ∃ x y, OnCycle G x y := by
  by_contra hcon
  have h1 : G.IsAcyclic := SimpleGraph.isAcyclic_iff_forall_adj_isBridge.2 fun x y e =>
    SimpleGraph.isBridge_iff.2 fun hr => hcon ⟨x, y, e, hr⟩
  have h2 := (SimpleGraph.isTree_iff_connected_and_card.1 ⟨hG.connected, h1⟩).2
  have h3 := hG.card
  omega

/-- The second edge of the cycle at a vertex. -/
theorem OnCycle.exists_next {x y : V} (h : OnCycle G x y) : ∃ z, OnCycle G x z ∧ z ≠ y := by
  obtain ⟨x', y', q, h1, h2, -, -, -⟩ :=
    h.exists_arc (w := fun _ _ => 1) (fun _ _ => rfl) fun _ _ _ => one_pos
  exact ⟨x', h1, h2⟩

/-- In a cycle all vertices have degree two, and all edges lie on the cycle. -/
theorem cycle_structure (hG : IsUnicyclic G) (h0 : decorated G = 0) :
    (∀ x, G.degree x = 2) ∧ ∀ x y, G.Adj x y → OnCycle G x y := by
  -- at a vertex of the cycle
  have key : ∀ x, (∃ y, OnCycle G x y) → G.degree x = 2 ∧ ∀ z, G.Adj x z → OnCycle G x z :=
    fun x ⟨y, h1⟩ => by
      obtain ⟨z, h2, hzy⟩ := h1.exists_next
      have h3 : 2 ≤ G.degree x := two_le_degree h1.1 h2.1 hzy.symm
      have h4 : ¬3 ≤ G.degree x := fun h => by
        have hmem : x ∈ {v | (∃ c : G.Walk v v, c.IsCycle) ∧ 3 ≤ G.degree v} :=
          ⟨(exists_isCycle_iff x).2 ⟨y, h1⟩, h⟩
        have hpos := (Set.ncard_pos (Set.toFinite _)).2 ⟨x, hmem⟩
        have h5 : {v | (∃ c : G.Walk v v, c.IsCycle) ∧ 3 ≤ G.degree v}.ncard = 0 := h0
        omega
      have h5 : G.degree x = 2 := by omega
      refine ⟨h5, fun v e => ?_⟩
      rcases (adj_iff_of_degree_two h5 h1.1 h2.1 hzy.symm v).1 e with rfl | rfl
      · exact h1
      · exact h2
  obtain ⟨x₀, y₀, h1⟩ := hG.exists_onCycle
  have hall : ∀ x, ∃ y, OnCycle G x y := forall_of_closed (S := fun x => ∃ y, OnCycle G x y)
    hG.connected ⟨y₀, h1⟩ fun a b ha e => ⟨a, ((key a ha).2 b e).symm⟩
  exact ⟨fun x => (key x (hall x)).1, fun x y e => (key x (hall x)).2 y e⟩

theorem one_le_len_one {x y : V} (hxy : x ≠ y) (q : G.Walk x y) :
    1 ≤ len (fun _ _ => (1 : ℝ)) q := by
  cases q with
  | nil => exact absurd rfl hxy
  | cons e q =>
    rw [len_cons]
    have h := len_nonneg (w := fun _ _ => (1 : ℝ)) (fun _ _ _ => one_pos) q
    show (1 : ℝ) ≤ 1 + len (fun _ _ => (1 : ℝ)) q
    linarith

/-- Constant lengths are geodesic. -/
theorem isGeodesic_one (hconn : G.Preconnected) : IsGeodesic G fun _ _ => 1 := by
  have hpos : ∀ x y, G.Adj x y → (0 : ℝ) < (fun _ _ => 1 : V → V → ℝ) x y := fun _ _ _ => one_pos
  refine ⟨fun _ _ => rfl, hpos, fun x y e => le_antisymm (pathDist_le_edge hpos e) ?_⟩
  obtain ⟨q, hq⟩ := (isDist_pathDist hconn hpos).exists_path hpos x y
  rw [← hq]
  exact one_le_len_one e.ne q.1

/-- The uniform metric on a cycle is an Einstein metric. -/
theorem cycle_uniform (hG : IsUnicyclic G) (h0 : decorated G = 0) :
    ∃ κ : ℝ, IsEinstein G (simpleWalk G) (fun _ _ => 1) κ := by
  obtain ⟨hdeg, hcyc⟩ := cycle_structure hG h0
  have hg := isGeodesic_one hG.connected.preconnected
  have hstar : ∀ x, starLen G (fun _ _ => 1) x = 2 := fun x => by
    unfold starLen
    rw [Finset.sum_const, G.card_neighborFinset_eq_degree, hdeg x, nsmul_eq_mul, mul_one]
    norm_num
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = (3 - min (1 + 1 + 1)
      (cycleLen G (fun _ _ => 1) - (1 + 1 + 1))) / 2 := ⟨_, rfl⟩
  refine ⟨κ, hg.symm, hg.pos, fun x y e => ⟨hg.edge x y e, ?_⟩⟩
  -- the edge `x y` of the cycle and its neighbours
  have h2 := hcyc x y e
  obtain ⟨x', y', q, h1, hx', h3, hy', -⟩ :=
    h2.exists_arc (w := fun _ _ => 1) (fun _ _ => rfl) fun _ _ _ => one_pos
  have h4 : lly G (simpleWalk G) (fun _ _ => 1) x y * 1 =
      (3 * 1 - pathDist G (fun _ _ => 1) x' y' - (starLen G (fun _ _ => 1) x - 1 - 1) -
        (starLen G (fun _ _ => 1) y - 1 - 1)) / G.degree x :=
    cycle_curvature_paper hG hg h1.symm h2 h3 hx' hy'.symm ((hdeg x).trans (hdeg y).symm)
  have h5 : pathDist G (fun _ _ => 1) x' y' = min (1 + 1 + 1)
      (cycleLen G (fun _ _ => 1) - (1 + 1 + 1)) :=
    OnCycle.dist_eq h1.symm hG.connected hG.card.le hg h2 h3 hx' hy'.symm
  have h6 : lly G (simpleWalk G) (fun _ _ => 1) x y * 1 = κ * 1 := by
    rw [h5, hstar x, hstar y, hdeg x] at h4
    rw [h4, hκ]
    push_cast
    ring
  have h7 : IsCurv (pathDist G fun _ _ => 1) (simpleWalk G) x y
      (lly G (simpleWalk G) (fun _ _ => 1) x y * 1) :=
    hg.isCurv hG.connected.preconnected (simpleWalk G) e
  rw [h6] at h7
  exact h7

/-- **Theorem 7.11 (c)** (Corollary E (c)). On the cycle `C_g`, `g ≥ 5`, the uniform metric is an
Einstein metric, with the constant `κ`, and for all initial lengths `e^{κ t} w(t)` converges to a
constant function `c > 0`. The cycle is described as a unicyclic graph with `k = 0`. -/
theorem cycle_flow_paper (hG : IsUnicyclic G) (h0 : decorated G = 0) (h3 : G.girth ≠ 3)
    (h4 : G.girth ≠ 4) :
    ∃ κ : ℝ, IsEinstein G (simpleWalk G) (fun _ _ => 1) κ ∧
      ∀ w : ℝ → V → V → ℝ, IsSolution G (simpleWalk G) w → ∃ c : ℝ, 0 < c ∧
        ∀ x y, G.Adj x y → Tendsto (fun t => Real.exp (κ * t) * w t x y) atTop (𝓝 c) := by
  have hE := hG.exists_adj
  have hp := isKernel_of_connected hG.connected hE
  obtain ⟨κ, h1⟩ := cycle_uniform hG h0
  obtain ⟨u, κ', hu, hflow⟩ := unicyclic_flow_paper hG (fun h => h3 h.1) fun h => h4 h.1
  have hκ : κ = κ' := einstein_constant_paper hG.connected hp hE h1 hu
  -- the solution `e^{-κ t}` shows that `u` is constant
  obtain ⟨-, c₁, hc₁, hlim₁⟩ := hflow _ (h1.isSolution hG.connected hp)
  have hconst : ∀ x y, G.Adj x y → c₁ * u x y = 1 := fun x y e => by
    refine tendsto_nhds_unique (hlim₁ x y e) (tendsto_const_nhds.congr fun t => ?_)
    show 1 = Real.exp (κ' * t) * (Real.exp (-κ * t) * 1)
    have h2 : κ' * t + -κ * t = 0 := by
      rw [hκ]
      ring
    rw [mul_one, ← Real.exp_add, h2, Real.exp_zero]
  refine ⟨κ, h1, fun w hw => ?_⟩
  obtain ⟨-, c, hc, hlim⟩ := hflow w hw
  refine ⟨c * c₁⁻¹, mul_pos hc (inv_pos.2 hc₁), fun x y e => ?_⟩
  have h2 : c * c₁⁻¹ = c * u x y := by
    have h5 : u x y = c₁⁻¹ := eq_inv_of_mul_eq_one_right (hconst x y e)
    rw [h5]
  rw [h2, hκ]
  exact hlim x y e

/-- **Theorem F (iii)** with Theorem D (iii), including the rate. On a unicyclic graph that is
neither a triangle with trees attached at no more than two vertices nor the four-cycle, there are a
geodesic Einstein metric `u` and a rate `γ > 0` such that `e^{κ t} w(t) = c u + O(e^{-γ t})` for all
initial lengths. -/
theorem unicyclic_rate_paper (hG : IsUnicyclic G) (h3 : ¬(G.girth = 3 ∧ decorated G ≤ 2))
    (h4 : ¬(G.girth = 4 ∧ decorated G = 0)) :
    ∃ (u : V → V → ℝ) (κ γ : ℝ), IsEinstein G (simpleWalk G) u κ ∧ 0 < γ ∧
      ∀ w : ℝ → V → V → ℝ, IsSolution G (simpleWalk G) w →
        ∃ c T C : ℝ, 0 < c ∧ 0 ≤ T ∧ ∀ t : ℝ, T ≤ t → ∀ x y, G.Adj x y →
          |Real.exp (κ * t) * w t x y - c * u x y| ≤ C * Real.exp (-γ * t) := by
  have h3' : ¬(G.girth = 3 ∧ decorated G ≤ 1) := fun h => h3 ⟨h.1, h.2.trans one_le_two⟩
  obtain ⟨u, κ, hu, huniq⟩ := unicyclic_unique_paper hG h3' h4
  have hE := hG.exists_adj
  obtain ⟨γ, hγ, hrate⟩ := attraction_rate_paper hG.connected
    (isKernel_of_connected hG.connected hE) hE hu (fun v κ' hv => (huniq v κ' hv).2)
    fun x y e q hq hq1 => unicyclic_interior_paper hG h3 hu e q hq hq1
  exact ⟨u, κ, γ, hu, hγ, hrate⟩

/-- The cycle `C₃` is the complete graph with three vertices. -/
theorem cycle_three (hG : IsUnicyclic G) (h0 : decorated G = 0) (h3 : G.girth = 3) :
    (∀ a b, a ≠ b → G.Adj a b) ∧ Fintype.card V = 3 := by
  classical
  obtain ⟨hdeg, -⟩ := cycle_structure hG h0
  obtain ⟨x, y, z, hxy, hxz, hzy⟩ := exists_triangle_of_girth h3
  have hx := adj_iff_of_degree_two (hdeg x) hxy hxz hzy.ne'
  have hy := adj_iff_of_degree_two (hdeg y) hxy.symm hzy.symm hxz.ne
  have hz := adj_iff_of_degree_two (hdeg z) hxz.symm hzy hxy.ne
  -- there are no other vertices
  have hall : ∀ v, v = x ∨ v = y ∨ v = z :=
    forall_of_closed (S := fun v => v = x ∨ v = y ∨ v = z) hG.connected (Or.inl rfl)
      fun a b ha e => by
        rcases ha with h | h | h
        · rw [h] at e
          exact Or.inr ((hx b).1 e)
        · rw [h] at e
          exact ((hy b).1 e).imp_right Or.inr
        · rw [h] at e
          exact ((hz b).1 e).imp_right Or.inl
  refine ⟨fun a b hab => ?_, ?_⟩
  · rcases hall a with h | h | h
    · rw [h] at hab ⊢
      exact (hx b).2 ((hall b).resolve_left hab.symm)
    · rw [h] at hab ⊢
      exact (hy b).2 ((hall b).imp_right fun h' => h'.resolve_left hab.symm)
    · rw [h] at hab ⊢
      exact (hz b).2 ((hall b).imp_right fun h' => h'.resolve_right hab.symm)
  · rw [← Finset.card_univ]
    refine Finset.card_eq_three.2 ⟨x, y, z, hxy.ne, hxz.ne, hzy.ne', Finset.ext fun v => ?_⟩
    rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun _ => hall v, fun _ => Finset.mem_univ v⟩

end LLYFlow
