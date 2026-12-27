/-
  The balanced regime of a unicyclic graph (Corollary 7.5). Let `L` be the length of the cycle, and
  let `T = w(x', x) + w(x, y) + w(y, y')` be the total length of three consecutive edges of the
  cycle. On the geodesic cone the tree formula holds at every edge off the cycle, and at the edge
  `x y` if `T ≤ L / 2`. If `T > L / 2`, the curvature at `x y` is larger than in the tree formula.

  Two facts are used. First, `d(x', y')` is the smaller one of `T` and `L - T`: a walk from `x'` to
  `y'` that misses one of the three edges uses every other edge of the cycle, because two edges of
  the cycle together separate the ends of each of them. Second, there are potentials with the
  extreme values on the trees at `x` and at `y`, and with prescribed values at `x'` and `y'`, as long
  as these respect the distance `d(x', y')`.
-/
module

public import LLYFlow.TreeFormula

@[expose] public section

set_option linter.unusedSectionVars false

namespace LLYFlow

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w : V → V → ℝ} {x y x' y' : V}

section sums

/-- The length of an edge as a function of the unordered pair of its ends. -/
noncomputable def symLen (w : V → V → ℝ) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun a b => (w a b + w b a) / 2, fun a b => by
    show (w a b + w b a) / 2 = (w b a + w a b) / 2
    rw [add_comm (w a b) (w b a)]⟩

theorem symLen_mk (hs : ∀ x y, w x y = w y x) (a b : V) : symLen w s(a, b) = w a b := by
  have h : symLen w s(a, b) = (w a b + w b a) / 2 := Sym2.lift_mk _ a b
  rw [h, hs b a]
  ring

/-- The edges that lie on a cycle. -/
noncomputable def cycleEdges (G : SimpleGraph V) : Finset (Sym2 V) :=
  (Set.toFinite {e : Sym2 V | ∃ a b, e = s(a, b) ∧ OnCycle G a b}).toFinset

/-- The total length of the edges on cycles. In a unicyclic graph it is the length `L(w)` of the
cycle. -/
noncomputable def cycleLen (G : SimpleGraph V) (w : V → V → ℝ) : ℝ :=
  ∑ e ∈ cycleEdges G, symLen w e

theorem exists_of_mem_cycleEdges {e : Sym2 V} (he : e ∈ cycleEdges G) :
    ∃ a b, e = s(a, b) ∧ OnCycle G a b := by
  unfold cycleEdges at he
  have h1 := (Set.Finite.mem_toFinset _).1 he
  exact h1

theorem mem_cycleEdges {a b : V} (h : OnCycle G a b) : s(a, b) ∈ cycleEdges G := by
  have h1 : s(a, b) ∈ {e : Sym2 V | ∃ a b, e = s(a, b) ∧ OnCycle G a b} := ⟨a, b, rfl, h⟩
  unfold cycleEdges
  exact (Set.Finite.mem_toFinset _).2 h1

theorem symLen_pos (hs : ∀ x y, w x y = w y x) (hw : ∀ x y, G.Adj x y → 0 < w x y) {e : Sym2 V}
    (he : e ∈ cycleEdges G) : 0 < symLen w e := by
  obtain ⟨a, b, h1, h2⟩ := exists_of_mem_cycleEdges he
  rw [h1, symLen_mk hs]
  exact hw a b h2.1

/-- Different edges that a walk uses are together at most as long as the walk. -/
theorem sum_le_len (hs : ∀ x y, w x y = w y x) (hw : ∀ x y, G.Adj x y → 0 < w x y) {a b : V}
    (q : G.Walk a b) : ∀ U : Finset (Sym2 V), (∀ e ∈ U, e ∈ q.edges) →
      ∑ e ∈ U, symLen w e ≤ len w q := by
  classical
  induction q with
  | nil =>
    intro U hU
    have h1 : U = ∅ := Finset.eq_empty_of_forall_notMem fun e he => by
      have h2 := hU e he
      simp at h2
    rw [h1, Finset.sum_empty, len_nil]
  | @cons a c b e q ih =>
    intro U hU
    have h1 : ∀ e' ∈ U.erase s(a, c), e' ∈ q.edges := fun e' he => by
      obtain ⟨h2, h3⟩ := Finset.mem_erase.1 he
      have h4 := hU e' h3
      rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at h4
      exact h4.resolve_left h2
    have h2 := ih (U.erase s(a, c)) h1
    have h3 := hw a c e
    rw [len_cons]
    by_cases h4 : s(a, c) ∈ U
    · have h5 := Finset.add_sum_erase U (symLen w) h4
      rw [symLen_mk hs a c] at h5
      linarith
    · rw [Finset.erase_eq_of_notMem h4] at h2
      linarith

/-- A walk that uses no edge twice is at most as long as its edges together. -/
theorem len_le_sum (hs : ∀ x y, w x y = w y x) {a b : V} (q : G.Walk a b) :
    q.IsTrail → ∀ U : Finset (Sym2 V), (∀ e, e ∈ q.edges → e ∈ U) → (∀ e ∈ U, 0 ≤ symLen w e) →
      len w q ≤ ∑ e ∈ U, symLen w e := by
  classical
  induction q with
  | nil =>
    intro _ U _ h0
    rw [len_nil]
    exact Finset.sum_nonneg h0
  | @cons a c b e q ih =>
    intro hq U hU h0
    obtain ⟨h1, h2⟩ := (SimpleGraph.Walk.isTrail_cons e q).1 hq
    have h3 : s(a, c) ∈ U := hU _ (by
      rw [SimpleGraph.Walk.edges_cons]
      exact List.mem_cons_self)
    have h4 := ih h1 (U.erase s(a, c))
      (fun e' he => Finset.mem_erase.2 ⟨fun h5 => h2 (by rw [← h5]; exact he), hU e' (by
        rw [SimpleGraph.Walk.edges_cons]
        exact List.mem_cons_of_mem _ he)⟩)
      fun e' he => h0 e' (Finset.mem_of_mem_erase he)
    have h5 := Finset.add_sum_erase U (symLen w) h3
    rw [symLen_mk hs a c] at h5
    rw [len_cons]
    linarith

end sums

section cycle

/-- A walk that avoids two edges survives their removal. -/
theorem reachable_of_avoid {e₁ e₂ : Sym2 V} {a b : V} (q : G.Walk a b) :
    e₁ ∉ q.edges → e₂ ∉ q.edges → (G.deleteEdges {e₁, e₂}).Reachable a b := by
  induction q with
  | nil => exact fun _ _ => SimpleGraph.Reachable.refl _
  | @cons a c b e q ih =>
    intro h1 h2
    rw [SimpleGraph.Walk.edges_cons, List.mem_cons, not_or] at h1 h2
    have h3 : (G.deleteEdges {e₁, e₂}).Adj a c :=
      del₂_adj e (fun h => h1.1 h.symm) fun h => h2.1 h.symm
    exact h3.reachable.trans (ih h1.2 h2.2)

/-- Let `x' x`, `x y` and `y y'` be edges of the cycle. A walk from `x'` to `y'` that misses one of
them uses every other edge of the cycle. -/
theorem OnCycle.mem_edges (h1 : OnCycle G x' x) (hG : G.Connected)
    (hcard : Nat.card G.edgeSet ≤ Nat.card V) (h2 : OnCycle G x y) (h3 : OnCycle G y y')
    (h12 : x' ≠ y) (h23 : x ≠ y') (q : G.Walk x' y')
    (hmiss : s(x', x) ∉ q.edges ∨ s(x, y) ∉ q.edges ∨ s(y, y') ∉ q.edges) {u v : V}
    (h : OnCycle G u v) (n1 : s(u, v) ≠ s(x', x)) (n2 : s(u, v) ≠ s(x, y))
    (n3 : s(u, v) ≠ s(y, y')) : s(u, v) ∈ q.edges := by
  by_contra hq
  have m1 : s(x, x') ≠ s(u, v) := fun h4 => n1 (h4.symm.trans Sym2.eq_swap)
  have m2 : s(y, x) ≠ s(u, v) := fun h4 => n2 (h4.symm.trans Sym2.eq_swap)
  have m3 : s(y', y) ≠ s(u, v) := fun h4 => n3 (h4.symm.trans Sym2.eq_swap)
  rcases hmiss with m | m | m
  · refine h1.not_reachable hG hcard h n1 ?_
    have a1 : (G.deleteEdges {s(x', x), s(u, v)}).Adj y' y :=
      del₂_adj h3.1.symm (mk_ne_right h12.symm h2.1.ne') m3
    have a2 : (G.deleteEdges {s(x', x), s(u, v)}).Adj y x :=
      del₂_adj h2.1.symm (mk_ne_left h12.symm h2.1.ne') m2
    exact ((reachable_of_avoid q m hq).trans a1.reachable).trans a2.reachable
  · refine h2.not_reachable hG hcard h n2 ?_
    have a1 : (G.deleteEdges {s(x, y), s(u, v)}).Adj x x' :=
      del₂_adj h1.1.symm (mk_ne_right h1.1.ne h12) m1
    have a2 : (G.deleteEdges {s(x, y), s(u, v)}).Adj y' y :=
      del₂_adj h3.1.symm (mk_ne_left h23.symm h3.1.ne') m3
    exact (a1.reachable.trans (reachable_of_avoid q m hq)).trans a2.reachable
  · refine h3.not_reachable hG hcard h n3 ?_
    have a1 : (G.deleteEdges {s(y, y'), s(u, v)}).Adj y x :=
      del₂_adj h2.1.symm (mk_ne_right h2.1.ne h23) m2
    have a2 : (G.deleteEdges {s(y, y'), s(u, v)}).Adj x x' :=
      del₂_adj h1.1.symm (mk_ne_left h2.1.ne h23) m1
    exact (a1.reachable.trans a2.reachable).trans (reachable_of_avoid q m hq)

/-- A walk from `x'` to `y'` is at least as long as the three edges together, or as the rest of the
cycle. -/
theorem OnCycle.le_len (h1 : OnCycle G x' x) (hG : G.Connected)
    (hcard : Nat.card G.edgeSet ≤ Nat.card V) (hs : ∀ x y, w x y = w y x)
    (hw : ∀ x y, G.Adj x y → 0 < w x y) (h2 : OnCycle G x y) (h3 : OnCycle G y y')
    (h12 : x' ≠ y) (h23 : x ≠ y') (q : G.Walk x' y') :
    w x' x + w x y + w y y' ≤ len w q ∨
      cycleLen G w - (w x' x + w x y + w y y') ≤ len w q := by
  classical
  obtain ⟨A, hA⟩ : ∃ A : Finset (Sym2 V), A = {s(x', x), s(x, y), s(y, y')} := ⟨_, rfl⟩
  have hmem : ∀ e, e ∈ A ↔ e = s(x', x) ∨ e = s(x, y) ∨ e = s(y, y') := fun e => by
    rw [hA, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
  have hsum : ∑ e ∈ A, symLen w e = w x' x + w x y + w y y' := by
    have n1 : s(x', x) ∉ ({s(x, y), s(y, y')} : Finset (Sym2 V)) := fun h => by
      rw [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with h | h
      · exact mk_ne_left h1.1.ne h12 h
      · exact mk_ne_right h2.1.ne h23 h
    have n2 : s(x, y) ∉ ({s(y, y')} : Finset (Sym2 V)) := fun h => by
      rw [Finset.mem_singleton] at h
      exact mk_ne_left h2.1.ne h23 h
    rw [hA, Finset.sum_insert n1, Finset.sum_insert n2, Finset.sum_singleton,
      symLen_mk hs x' x, symLen_mk hs x y, symLen_mk hs y y']
    ring
  have hsub : A ⊆ cycleEdges G := fun e he => by
    rcases (hmem e).1 he with h | h | h
    · rw [h]
      exact mem_cycleEdges h1
    · rw [h]
      exact mem_cycleEdges h2
    · rw [h]
      exact mem_cycleEdges h3
  have hrest : ∑ e ∈ cycleEdges G \ A, symLen w e =
      cycleLen G w - (w x' x + w x y + w y y') := by
    have h4 := Finset.sum_sdiff (f := symLen w) hsub
    rw [hsum] at h4
    unfold cycleLen
    linarith
  -- a walk that misses one of the three edges uses the rest of the cycle
  have key : (s(x', x) ∉ q.edges ∨ s(x, y) ∉ q.edges ∨ s(y, y') ∉ q.edges) →
      cycleLen G w - (w x' x + w x y + w y y') ≤ len w q := fun hmiss => by
    rw [← hrest]
    refine sum_le_len hs hw q _ fun e he => ?_
    obtain ⟨h4, h5⟩ := Finset.mem_sdiff.1 he
    obtain ⟨u, v, h6, h7⟩ := exists_of_mem_cycleEdges h4
    rw [h6]
    rw [h6, hmem, not_or, not_or] at h5
    exact h1.mem_edges hG hcard h2 h3 h12 h23 q hmiss h7 h5.1 h5.2.1 h5.2.2
  by_cases m1 : s(x', x) ∈ q.edges
  · by_cases m2 : s(x, y) ∈ q.edges
    · by_cases m3 : s(y, y') ∈ q.edges
      · refine Or.inl ?_
        rw [← hsum]
        refine sum_le_len hs hw q A fun e he => ?_
        rcases (hmem e).1 he with h | h | h
        · rw [h]
          exact m1
        · rw [h]
          exact m2
        · rw [h]
          exact m3
      · exact Or.inr (key (Or.inr (Or.inr m3)))
    · exact Or.inr (key (Or.inr (Or.inl m2)))
  · exact Or.inr (key (Or.inl m1))

/-- An edge `x y` of the cycle continues on both sides, and the outer ends `x'` and `y'` of the next
edges are joined by the rest of the cycle. -/
theorem OnCycle.exists_arc (h : OnCycle G x y) (hs : ∀ x y, w x y = w y x)
    (hw : ∀ x y, G.Adj x y → 0 < w x y) :
    ∃ (x' y' : V) (q : G.Walk y' x'), OnCycle G x x' ∧ x' ≠ y ∧ OnCycle G y y' ∧ y' ≠ x ∧
      w x x' + w x y + w y y' + len w q ≤ cycleLen G w := by
  classical
  have hne : x ≠ y := h.1.ne
  obtain ⟨p, hp⟩ := SimpleGraph.reachable_deleteEdges_iff_exists_walk.1 h.2
  obtain ⟨P, hP, hPxy⟩ : ∃ P : G.Walk x y, P.IsPath ∧ s(x, y) ∉ P.edges :=
    ⟨p.bypass, p.bypass_isPath, fun h1 => hp (p.edges_bypass_subset_edges h1)⟩
  -- with the edge `x y`, the path `P` is a cycle
  have hcyc : ∀ u v, s(u, v) ∈ P.edges → OnCycle G u v := fun u v h1 => by
    have h2 : (SimpleGraph.Walk.cons h.1.symm P).IsCycle :=
      (SimpleGraph.Walk.cons_isCycle_iff P h.1.symm).2 ⟨hP, fun h3 => hPxy (by
        rw [Sym2.eq_swap]
        exact h3)⟩
    refine SimpleGraph.adj_and_reachable_delete_edges_iff_exists_cycle.2 ⟨y, _, h2, ?_⟩
    rw [SimpleGraph.Walk.edges_cons]
    exact List.mem_cons_of_mem _ h1
  have hle : w x y + len w P ≤ cycleLen G w := by
    have h1 := Finset.add_sum_erase (cycleEdges G) (symLen w) (mem_cycleEdges h)
    have h2 : len w P ≤ ∑ e ∈ (cycleEdges G).erase s(x, y), symLen w e := by
      refine len_le_sum hs P hP.isTrail _ (fun e he => ?_) fun e he =>
        (symLen_pos hs hw (Finset.mem_of_mem_erase he)).le
      obtain ⟨u, v, h3⟩ : ∃ u v, e = s(u, v) :=
        Sym2.ind (f := fun e => ∃ u v, e = s(u, v)) (fun u v => ⟨u, v, rfl⟩) e
      refine Finset.mem_erase.2 ⟨fun h4 => hPxy (by rw [← h4]; exact he), ?_⟩
      rw [h3] at he ⊢
      exact mem_cycleEdges (hcyc u v he)
    rw [symLen_mk hs x y] at h1
    unfold cycleLen
    linarith
  -- the first and the last edge of `P`
  cases P with
  | nil => exact absurd rfl hne
  | @cons _ t _ e1 P1 =>
    have c1 : OnCycle G x t := hcyc x t (by
      rw [SimpleGraph.Walk.edges_cons]
      exact List.mem_cons_self)
    have hty : t ≠ y := fun h1 => hPxy (by
      rw [SimpleGraph.Walk.edges_cons]
      exact List.mem_cons.2 (Or.inl (by rw [h1])))
    obtain ⟨Q, hQ1, hQ2⟩ : ∃ Q : G.Walk y t, len w Q = len w P1 ∧
        ∀ e, e ∈ Q.edges → e ∈ (SimpleGraph.Walk.cons e1 P1).edges := by
      refine ⟨P1.reverse, len_reverse hs P1, fun e he => ?_⟩
      rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse] at he
      rw [SimpleGraph.Walk.edges_cons]
      exact List.mem_cons_of_mem _ he
    rw [len_cons] at hle
    cases Q with
    | nil => exact absurd rfl hty
    | @cons _ t' _ e2 P2 =>
      have h5 : s(y, t') ∈ (SimpleGraph.Walk.cons e1 P1).edges := hQ2 _ (by
        rw [SimpleGraph.Walk.edges_cons]
        exact List.mem_cons_self)
      have htx : t' ≠ x := fun h1 => hPxy (by
        rw [h1, Sym2.eq_swap] at h5
        exact h5)
      rw [len_cons] at hQ1
      exact ⟨t, t', P2, c1, hty, hcyc y t' h5, htx, by linarith⟩

/-- The rest of the cycle joins `x'` and `y'`. -/
theorem OnCycle.dist_le (h1 : OnCycle G x' x) (hG : G.Connected)
    (hcard : Nat.card G.edgeSet ≤ Nat.card V) (hs : ∀ x y, w x y = w y x)
    (hw : ∀ x y, G.Adj x y → 0 < w x y) (h2 : OnCycle G x y) (h3 : OnCycle G y y')
    (h12 : x' ≠ y) (h23 : x ≠ y') :
    pathDist G w x' y' ≤ cycleLen G w - (w x' x + w x y + w y y') := by
  obtain ⟨t, t', q, c1, hty, c2, htx, hq⟩ := h2.exists_arc hs hw
  have e1 : t = x' := h2.eq_of_ne hG hcard c1 h1.symm hty h12
  have e2 : t' = y' := h2.symm.eq_of_ne hG hcard c2 h3 htx h23.symm
  have h4 := pathDist_le hw q
  have h5 := pathDist_comm hG.preconnected hs hw t' t
  have h6 := hs x t
  rw [← e1, ← e2]
  linarith

theorem OnCycle.le_dist (h1 : OnCycle G x' x) (hG : G.Connected)
    (hcard : Nat.card G.edgeSet ≤ Nat.card V) (hs : ∀ x y, w x y = w y x)
    (hw : ∀ x y, G.Adj x y → 0 < w x y) (h2 : OnCycle G x y) (h3 : OnCycle G y y')
    (h12 : x' ≠ y) (h23 : x ≠ y') {R : ℝ} (hR1 : R ≤ w x' x + w x y + w y y')
    (hR2 : R ≤ cycleLen G w - (w x' x + w x y + w y y')) : R ≤ pathDist G w x' y' := by
  have hne : Nonempty (G.Walk x' y') := hG.preconnected x' y'
  show R ≤ ⨅ q : G.Walk x' y', len w q
  refine le_ciInf fun q => ?_
  rcases h1.le_len hG hcard hs hw h2 h3 h12 h23 q with h | h
  · exact hR1.trans h
  · exact hR2.trans h

/-- The distance of the outer ends of three consecutive edges of the cycle is the smaller one of the
two ways around the cycle. -/
theorem OnCycle.dist_eq (h1 : OnCycle G x' x) (hG : G.Connected)
    (hcard : Nat.card G.edgeSet ≤ Nat.card V) (h : IsGeodesic G w) (h2 : OnCycle G x y)
    (h3 : OnCycle G y y') (h12 : x' ≠ y) (h23 : x ≠ y') :
    pathDist G w x' y' = min (w x' x + w x y + w y y')
      (cycleLen G w - (w x' x + w x y + w y y')) := by
  refine le_antisymm (le_min ?_ ?_) ?_
  · have a1 := pathDist_triangle hG.preconnected h.pos x' x y'
    have a2 := pathDist_triangle hG.preconnected h.pos x y y'
    have a3 := h.edge x' x h1.1
    have a4 := h.edge x y h2.1
    have a5 := h.edge y y' h3.1
    linarith
  · exact h1.dist_le hG hcard h.symm h.pos h2 h3 h12 h23
  · exact h1.le_dist hG hcard h.symm h.pos h2 h3 h12 h23 (min_le_left _ _) (min_le_right _ _)

end cycle

section potential

/-- Potentials for an edge `x y` of the cycle, whose neighbours on the cycle are `x'` and `y'`. They
have the extreme values on the trees at `x` and at `y`. The values `u` at `x'` and `u + R` at `y'`
are free, as long as they respect the lengths of `x' x` and `y y'` and the distance of `x'` and
`y'`. -/
theorem exists_cycle_potential (hG : G.Connected) (hcard : Nat.card G.edgeSet ≤ Nat.card V)
    (h : IsGeodesic G w) (h1 : OnCycle G x' x) (h2 : OnCycle G x y) (h3 : OnCycle G y y')
    (h12 : x' ≠ y) (h23 : x ≠ y') {u R : ℝ} (hR0 : 0 ≤ R) (hR : R ≤ pathDist G w x' y')
    (hu : |u| ≤ w x' x) (hu' : |u + R - w x y| ≤ w y y') :
    ∃ F : V → ℝ, EdgeLip G w F ∧ F x = 0 ∧ F y = w x y ∧ F x' = u ∧ F y' = u + R ∧
      (∀ z, G.Adj x z → z ≠ y → z ≠ x' → F z = -w x z) ∧
      ∀ z, G.Adj y z → z ≠ x → z ≠ y' → F z = w x y + w y z := by
  classical
  have hconn := hG.preconnected
  have hself : ∀ a, pathDist G w a a = 0 := pathDist_self h.pos
  have hcomm := pathDist_comm hconn h.symm h.pos
  have hxy := h.pos x y h2.1
  have hd0 := (isDist_pathDist hconn h.pos).nonneg h.pos x' y'
  -- the trees at `x` and at `y`
  obtain ⟨X, hXx, hXy, hXx', hX⟩ := exists_branch₂ hG hcard h2 h1.symm h12.symm
  obtain ⟨Y, hYy, hYx, hYy', hY⟩ := exists_branch₂ hG hcard h2.symm h3 h23
  have hYx' : ¬Y x' := fun h4 => h12 (hY x' x h1.1 h4 hYx).1
  have hXy' : ¬X y' := fun h4 => h23 (hX y' y h3.1.symm h4 hXy).1.symm
  -- the potential on the rest of the graph
  obtain ⟨M, hM⟩ : ∃ M : V → ℝ, ∀ v,
      M v = max (u - pathDist G w x' v) (u + R - pathDist G w y' v) := ⟨_, fun _ => rfl⟩
  have hML : ∀ s t, G.Adj s t → |M s - M t| ≤ w s t := fun s t e => by
    have a1 := h.abs_dist_sub_le hconn x' e
    have a2 := h.abs_dist_sub_le hconn y' e
    have a3 : u - pathDist G w x' s - (u - pathDist G w x' t) =
        -(pathDist G w x' s - pathDist G w x' t) := by ring
    have a4 : u + R - pathDist G w y' s - (u + R - pathDist G w y' t) =
        -(pathDist G w y' s - pathDist G w y' t) := by ring
    rw [hM s, hM t]
    refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
    · rw [a3, abs_neg]
      exact a1
    · rw [a4, abs_neg]
      exact a2
  obtain ⟨F, hF1, hF2, hF3⟩ : ∃ F : V → ℝ, (∀ v, X v → F v = -pathDist G w x v) ∧
      (∀ v, ¬X v → Y v → F v = w x y + pathDist G w y v) ∧ ∀ v, ¬X v → ¬Y v → F v = M v :=
    ⟨fun v => if X v then -pathDist G w x v else if Y v then w x y + pathDist G w y v else M v,
      fun v hv => by simp [hv], fun v hv hv' => by simp [hv, hv'],
      fun v hv hv' => by simp [hv, hv']⟩
  have hFx : F x = 0 := by rw [hF1 x hXx, hself x, neg_zero]
  have hFy : F y = w x y := by rw [hF2 y hXy hYy, hself y, add_zero]
  have hFx' : F x' = u := by
    have a1 := hcomm y' x'
    rw [hF3 x' hXx' hYx', hM x', hself x', sub_zero]
    exact max_eq_left (by linarith)
  have hFy' : F y' = u + R := by
    rw [hF3 y' hXy' hYy', hM y', hself y', sub_zero]
    exact max_eq_right (by linarith)
  -- it changes by at most the length of the edge along the edges between the parts
  have cX : ∀ s t, G.Adj s t → X s → ¬X t → |F s - F t| ≤ w s t := fun s t e hs ht => by
    obtain ⟨a1, a2 | a2⟩ := hX s t e hs ht
    · rw [a1, a2, hFx, hFy, zero_sub, abs_neg, abs_of_pos hxy]
    · rw [a1, a2, hFx, hFx', zero_sub, abs_neg, h.symm x x']
      exact hu
  have cY : ∀ s t, G.Adj s t → Y s → ¬X t → ¬Y t → |F s - F t| ≤ w s t :=
    fun s t e hs ht ht' => by
      obtain ⟨a1, a2 | a2⟩ := hY s t e hs ht'
      · exact absurd (by rw [a2]; exact hXx) ht
      · rw [a1, a2, hFy, hFy', abs_sub_comm]
        exact hu'
  have hFL : EdgeLip G w F := fun s t e => by
    by_cases hs : X s <;> by_cases ht : X t
    · have a1 : -pathDist G w x s - -pathDist G w x t =
          -(pathDist G w x s - pathDist G w x t) := by ring
      rw [hF1 s hs, hF1 t ht, a1, abs_neg]
      exact h.abs_dist_sub_le hconn x e
    · exact cX s t e hs ht
    · rw [abs_sub_comm, h.symm s t]
      exact cX t s e.symm ht hs
    · by_cases hs' : Y s <;> by_cases ht' : Y t
      · have a1 : w x y + pathDist G w y s - (w x y + pathDist G w y t) =
            pathDist G w y s - pathDist G w y t := by ring
        rw [hF2 s hs hs', hF2 t ht ht', a1]
        exact h.abs_dist_sub_le hconn y e
      · exact cY s t e hs' ht ht'
      · rw [abs_sub_comm, h.symm s t]
        exact cY t s e.symm ht' hs hs'
      · rw [hF3 s hs hs', hF3 t ht ht']
        exact hML s t e
  refine ⟨F, hFL, hFx, hFy, hFx', hFy', fun z e h4 h5 => ?_, fun z e h4 h5 => ?_⟩
  · have hz : X z := by
      by_contra h6
      exact (hX x z e hXx h6).2.elim h4 h5
    rw [hF1 z hz, h.edge x z e]
  · have hz : Y z := by
      by_contra h6
      exact (hY y z e hYy h6).2.elim h4 h5
    have hz' : ¬X z := fun h6 => h4 (hX z y e.symm h6 hXy).1
    rw [hF2 z hz' hz, h.edge y z e]

end potential

section regime

variable [DecidableRel G.Adj]

/-- **Corollary 7.5**, the edges off the cycle: on the geodesic cone the tree formula holds. This is
true for every connected graph. -/
theorem balanced_off_cycle_paper (hconn : G.Preconnected) (h : IsGeodesic G w) (e : G.Adj x y)
    (hno : ¬OnCycle G x y) : lly G (simpleWalk G) w x y * w x y = treeRate G w x y :=
  tree_formula_bridge_paper hconn h e fun h1 => hno ⟨e, h1⟩

/-- **Corollary 7.5**, the edges `x y` of the cycle with `T ≤ L / 2`: the tree formula holds. Here
`x' x`, `x y` and `y y'` are consecutive edges of the cycle, `T` is their total length, and `L` is
the length of the cycle. -/
theorem balanced_cycle_paper (hG : IsUnicyclic G) (h : IsGeodesic G w) (h1 : OnCycle G x' x)
    (h2 : OnCycle G x y) (h3 : OnCycle G y y') (h12 : x' ≠ y) (h23 : x ≠ y')
    (hT : w x' x + w x y + w y y' ≤ cycleLen G w / 2) :
    lly G (simpleWalk G) w x y * w x y = treeRate G w x y := by
  have a1 := h.pos x' x h1.1
  have a2 := h.pos x y h2.1
  have a3 := h.pos y y' h3.1
  have hd : w x' x + w x y + w y y' ≤ pathDist G w x' y' :=
    h1.le_dist hG.connected hG.card.le h.symm h.pos h2 h3 h12 h23 le_rfl (by linarith)
  have a4 : -w x' x + (w x' x + w x y + w y y') - w x y = w y y' := by ring
  obtain ⟨F, hF, hFx, hFy, hFx', hFy', hF1, hF2⟩ :=
    exists_cycle_potential hG.connected hG.card.le h h1 h2 h3 h12 h23 (u := -w x' x)
      (R := w x' x + w x y + w y y') (by linarith) hd (by rw [abs_neg, abs_of_pos a1])
      (by rw [a4, abs_of_pos a3])
  refine tree_formula_of_potential hG.connected.preconnected h h2.1
    (hF.lip hG.connected.preconnected) hFx hFy (fun z e hne => ?_) fun z e hne => ?_
  · by_cases hz : z = x'
    · rw [hz, hFx', h.symm x x']
    · exact hF1 z e hne hz
  · by_cases hz : z = y'
    · rw [hz, hFy']
      ring
    · exact hF2 z e hne hz

/-- **Corollary 7.5**, the edges `x y` of the cycle with `T > L / 2`: the curvature is larger than
in the tree formula. -/
theorem unbalanced_cycle_paper (hG : IsUnicyclic G) (h : IsGeodesic G w) (h1 : OnCycle G x' x)
    (h2 : OnCycle G x y) (h3 : OnCycle G y y') (h12 : x' ≠ y) (h23 : x ≠ y')
    (hT : cycleLen G w / 2 < w x' x + w x y + w y y') :
    treeRate G w x y < lly G (simpleWalk G) w x y * w x y := by
  have hconn := hG.connected.preconnected
  refine lt_of_le_of_ne (tree_formula_le_paper hconn h h2.1) fun heq => ?_
  obtain ⟨f, hf, f1, f2⟩ := h.exists_extreme hconn h2.1 heq.symm
  have a1 := f1 x' h1.1.symm h12
  have a2 := f2 y' h3.1 h23.symm
  have a3 := hf.le' x' y'
  have a4 := h1.dist_le hG.connected hG.card.le h.symm h.pos h2 h3 h12 h23
  have a5 := h.symm x x'
  linarith

/-- `w` is balanced: any three consecutive edges of the cycle are together at most half as long as
the cycle. -/
def IsBalanced (G : SimpleGraph V) (w : V → V → ℝ) : Prop :=
  ∀ a b c d, OnCycle G a b → OnCycle G b c → OnCycle G c d → a ≠ c → b ≠ d →
    w a b + w b c + w c d ≤ cycleLen G w / 2

/-- **Corollary 7.5**, the last assertion: `K(w) = -R_G w` for balanced `w`. The inequality
`K(w) ≥ -R_G w` on the geodesic cone is `tree_formula_le_paper`. -/
theorem balanced_regime_paper (hG : IsUnicyclic G) (h : IsGeodesic G w) (hb : IsBalanced G w)
    (e : G.Adj x y) : lly G (simpleWalk G) w x y * w x y = treeRate G w x y := by
  by_cases hc : OnCycle G x y
  · obtain ⟨x', y', q, h1, h12, h3, h23, -⟩ := hc.exists_arc h.symm h.pos
    exact balanced_cycle_paper hG h h1.symm hc h3 h12 h23.symm
      (hb x' x y y' h1.symm hc h3 h12 h23.symm)
  · exact balanced_off_cycle_paper hG.connected.preconnected h e hc

end regime

end LLYFlow
