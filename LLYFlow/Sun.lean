/-
  The curvature of suns on the geodesic cone (Lemma 7.10), for a larger class of graphs. Let `S_v`
  be the total length of the edges at `v`.

  At a leaf `l` with the neighbour `v` of degree `d`, the curvature times the length of the edge is
  `(1 + 2 / d) w(v, l) - S_v / d`. This holds on every connected graph.

  Let `x' x`, `x y` and `y y'` be consecutive edges of the cycle of a unicyclic graph, and suppose
  that `x` and `y` have the same degree `d`. Then the curvature times the length of `x y` is
  `(3 w(x, y) - d(x', y') - B_x - B_y) / d`, where `B_x` is the total length of the edges at `x` off
  the cycle. By `OnCycle.dist_eq`, `d(x', y')` is the smaller one of the two ways around the cycle.

  On the sun `S_{g,d}` all vertices of the cycle have the degree `d`, and the edges off the cycle
  are the edges at the leaves. Here trees may be attached instead of leaves.
-/
module

public import LLYFlow.Balanced

@[expose] public section

set_option linter.unusedSectionVars false

namespace LLYFlow

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w : V → V → ℝ} {x y x' y' : V}

section leaf

/-- The edge at a leaf `l` is a bridge. -/
theorem not_reachable_of_leaf {l : V} (hl : ∀ u, G.Adj l u → u = x) (hne : x ≠ l) :
    ¬(G.deleteEdges {s(x, l)}).Reachable x l := fun hr => by
  obtain ⟨q⟩ := hr.symm
  cases q with
  | nil => exact hne rfl
  | @cons _ t _ e q =>
    have h1 := SimpleGraph.deleteEdges_adj.1 e
    have h2 : t = x := hl t h1.1
    have h3 : s(l, t) ≠ s(x, l) := h1.2
    exact h3 (by rw [h2]; exact Sym2.eq_swap)

variable [DecidableRel G.Adj]

/-- **Lemma 7.10**, the edge at a leaf `l` with the neighbour `v`. On a sun, the total length of the
edges at `v = v_j` is `a_j + a_{j+1} + B_v`. -/
theorem leaf_curvature_paper (hconn : G.Preconnected) (h : IsGeodesic G w) {v l : V}
    (e : G.Adj v l) (hl : G.degree l = 1) :
    lly G (simpleWalk G) w v l * w v l =
      (1 + 2 / (G.degree v : ℝ)) * w v l - starLen G w v / G.degree v := by
  classical
  -- `v` is the only neighbour of `l`
  obtain ⟨u, hu⟩ := Finset.card_eq_one.1 ((G.card_neighborFinset_eq_degree l).trans hl)
  have hlu : ∀ t, G.Adj l t → t = u := fun t ht => by
    have h1 := (G.mem_neighborFinset l t).2 ht
    rw [hu, Finset.mem_singleton] at h1
    exact h1
  have hvu : v = u := hlu v e.symm
  have hS : starLen G w l = w v l := by
    unfold starLen
    rw [hu, Finset.sum_singleton, ← hvu, h.symm l v]
  rw [tree_formula_bridge_paper hconn h e
    (not_reachable_of_leaf (fun t ht => (hlu t ht).trans hvu.symm) e.ne)]
  unfold treeRate
  rw [hS, hl, Nat.cast_one]
  ring

end leaf

section cycle

variable [DecidableRel G.Adj]

/-- The difference of the Laplacians at two vertices `x` and `y` of the same degree. -/
theorem lap_sub_eq_of_degree {f : V → ℝ} (hx : f x = 0) (hy : f y = w x y)
    (hdeg : G.degree x = G.degree y) :
    lap (simpleWalk G) f x - lap (simpleWalk G) f y =
      (∑ v ∈ G.neighborFinset x, (f v + w x v) + ∑ v ∈ G.neighborFinset y, (w x y + w y v - f v) -
        starLen G w x - starLen G w y) / G.degree x := by
  rw [lap_sub_eq (f := f) hx hy]
  unfold treeRate
  rw [← hdeg]
  ring

/-- **Lemma 7.10**, an edge `x y` of the cycle whose ends have the same degree. The edges `x' x`,
`x y` and `y y'` are consecutive, and `starLen G w x - w x' x - w x y` is the total length `B_x` of
the edges at `x` off the cycle. On a sun, `x' = v_{j-2}` and `y' = v_{j+1}`, so
`d(x', y') = D_j`. -/
theorem cycle_curvature_paper (hG : IsUnicyclic G) (h : IsGeodesic G w) (h1 : OnCycle G x' x)
    (h2 : OnCycle G x y) (h3 : OnCycle G y y') (h12 : x' ≠ y) (h23 : x ≠ y')
    (hdeg : G.degree x = G.degree y) :
    lly G (simpleWalk G) w x y * w x y =
      (3 * w x y - pathDist G w x' y' - (starLen G w x - w x' x - w x y) -
        (starLen G w y - w x y - w y y')) / G.degree x := by
  have hconn := hG.connected.preconnected
  have hd : (0 : ℝ) < G.degree x :=
    Nat.cast_pos.2 ((G.degree_pos_iff_exists_adj x).2 ⟨y, h2.1⟩)
  have sx := h.symm x x'
  have sy := h.symm y x
  have mx : y ∈ G.neighborFinset x := (G.mem_neighborFinset x y).2 h2.1
  have mx' : x' ∈ G.neighborFinset x := (G.mem_neighborFinset x x').2 h1.1.symm
  have my : x ∈ G.neighborFinset y := (G.mem_neighborFinset y x).2 h2.1.symm
  have my' : y' ∈ G.neighborFinset y := (G.mem_neighborFinset y y').2 h3.1
  refine le_antisymm ?_ ?_
  · -- the upper bound: a potential with the values `u` at `x'` and `u + D` at `y'`
    have t1 := pathDist_triangle hconn h.pos x' x y'
    have t2 := pathDist_triangle hconn h.pos x y y'
    have t3 := pathDist_triangle hconn h.pos x x' y
    have t4 := pathDist_triangle hconn h.pos x' y' y
    have b1 := h.edge x' x h1.1
    have b2 := h.edge x y h2.1
    have b3 := h.edge y y' h3.1
    have b4 := h.edge x x' h1.1.symm
    have b5 := h.edge y' y h3.1.symm
    have b6 := h.symm y' y
    have p1 := h.pos x' x h1.1
    have p3 := h.pos y y' h3.1
    obtain ⟨D, hD⟩ : ∃ D : ℝ, D = pathDist G w x' y' := ⟨_, rfl⟩
    have hD0 : 0 ≤ D := by
      rw [hD]
      exact (isDist_pathDist hconn h.pos).nonneg h.pos x' y'
    obtain ⟨u, hu⟩ : ∃ u : ℝ, u = max (-w x' x) (w x y - w y y' - D) := ⟨_, rfl⟩
    have u1 : -w x' x ≤ u := by
      rw [hu]
      exact le_max_left _ _
    have u2 : w x y - w y y' - D ≤ u := by
      rw [hu]
      exact le_max_right _ _
    have u3 : u ≤ w x' x := by
      rw [hu]
      exact max_le (by linarith) (by linarith)
    have u4 : u ≤ w x y + w y y' - D := by
      rw [hu]
      exact max_le (by linarith) (by linarith)
    obtain ⟨F, hF, hFx, hFy, hFx', hFy', hF1, hF2⟩ :=
      exists_cycle_potential hG.connected hG.card.le h h1 h2 h3 h12 h23 (u := u) (R := D) hD0
        hD.le (abs_le.2 ⟨u1, u3⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
    have hk := h.le_lap hconn (simpleWalk G) h2.1 (hF.lip hconn) hFx hFy
    have hA : ∑ v ∈ G.neighborFinset x, (F v + w x v) = F y + w x y + (F x' + w x x') :=
      sum_eq_add_of_zero (g := fun v => F v + w x v) mx mx' h12 fun v hv n1 n2 => by
        show F v + w x v = 0
        rw [hF1 v ((G.mem_neighborFinset x v).1 hv) n1 n2]
        ring
    have hB : ∑ v ∈ G.neighborFinset y, (w x y + w y v - F v) =
        w x y + w y x - F x + (w x y + w y y' - F y') :=
      sum_eq_add_of_zero (g := fun v => w x y + w y v - F v) my my' h23.symm
        fun v hv n1 n2 => by
          show w x y + w y v - F v = 0
          rw [hF2 v ((G.mem_neighborFinset y v).1 hv) n1 n2]
          ring
    have hE : ∑ v ∈ G.neighborFinset x, (F v + w x v) +
        ∑ v ∈ G.neighborFinset y, (w x y + w y v - F v) - starLen G w x - starLen G w y =
        3 * w x y - pathDist G w x' y' - (starLen G w x - w x' x - w x y) -
          (starLen G w y - w x y - w y y') := by
      rw [hA, hB]
      linarith
    rw [lap_sub_eq_of_degree (f := F) hFx hFy hdeg, hE] at hk
    exact hk
  · -- the lower bound: every potential respects the distance of `x'` and `y'`
    obtain ⟨f, hf, hfx, hfy, hk⟩ := h.exists_potential hconn (simpleWalk G) h2.1
    have hA : f y + w x y + (f x' + w x x') ≤ ∑ v ∈ G.neighborFinset x, (f v + w x v) :=
      add_le_sum (g := fun v => f v + w x v) (h.sum_left h2.1 hf hfx hfy).1 mx mx' h12
    have hB : w x y + w y x - f x + (w x y + w y y' - f y') ≤
        ∑ v ∈ G.neighborFinset y, (w x y + w y v - f v) :=
      add_le_sum (g := fun v => w x y + w y v - f v) (h.sum_right h2.1 hf hfx hfy).1 my my'
        h23.symm
    have hC := hf.le' x' y'
    rw [← hk, lap_sub_eq_of_degree (f := f) hfx hfy hdeg]
    refine div_le_div_of_nonneg_right ?_ hd.le
    linarith

end cycle

end LLYFlow
