/-
  Theorem F (iii) (Theorem 7.3 (iii)): the position of the Einstein metric of a unicyclic graph in
  the geodesic cone. Unless `g = 3` and `k ≤ 2`, it is an interior point: every path that competes
  with an edge is longer than the edge. For `(g, k) = (3, 2)`, the edge between the two vertices of
  larger degree is as long as the path through the third vertex of the triangle.

  Suppose that a path `x, b, c, …, y` is as long as the edge `x y`. An optimal potential for `x y`
  is optimal for every edge of the path. If a tree were attached at `b`, its value there would have
  to be as large as possible for the edge `x b`, and as small as possible for `b c`. If `c ≠ y`, the
  value at `y` could be lowered in the problem for `x b`. So `c = y`, and `b` has degree two.
-/
module

public import LLYFlow.UnicyclicExistence

@[expose] public section

set_option linter.unusedSectionVars false

namespace LLYFlow

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {x y z : V}

section laplacian

variable {p : V → V → ℝ} {f g : V → ℝ} {a r : V}

/-- If `g` agrees with `f` at `a` and at its neighbours except `r`, then the Laplacian at `a`
changes by `p(a, r) (g(r) - f(r))`. -/
theorem lap_change (ha : g a = f a) (h : ∀ v, v ≠ r → p a v ≠ 0 → g v = f v) :
    lap p g a = lap p f a + p a r * (g r - f r) := by
  have h1 : lap p g a - lap p f a = ∑ v, p a v * (g v - f v) := by
    unfold lap
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ => by
      rw [ha]
      ring
  have h2 : ∑ v, p a v * (g v - f v) = p a r * (g r - f r) := by
    refine Finset.sum_eq_single r (fun v _ hv => ?_) fun hr => absurd (Finset.mem_univ r) hr
    by_cases h3 : p a v = 0
    · rw [h3, zero_mul]
    · rw [h v hv h3, sub_self, mul_zero]
  linarith

theorem lap_congr_of (ha : g a = f a) (h : ∀ v, p a v ≠ 0 → g v = f v) :
    lap p g a = lap p f a := by
  have h1 := lap_change (p := p) (r := a) ha fun v _ hv => h v hv
  rw [ha, sub_self, mul_zero, add_zero] at h1
  exact h1

end laplacian

section branches

variable {w : V → V → ℝ} {f g : V → ℝ}

/-- The part of the graph behind a bridge `b r`. Only the bridge leads out of it. -/
theorem exists_branch {b r : V} (hbr : ¬(G.deleteEdges {s(b, r)}).Reachable b r) :
    ∃ B : V → Prop, ¬B b ∧ B r ∧ ∀ u v, G.Adj u v → B u → ¬B v → u = r ∧ v = b := by
  refine ⟨fun v => (G.deleteEdges {s(b, r)}).Reachable r v, fun h => hbr h.symm,
    SimpleGraph.Reachable.refl _, fun u v e hu hv => ?_⟩
  have hu' : (G.deleteEdges {s(b, r)}).Reachable r u := hu
  have hv' : ¬(G.deleteEdges {s(b, r)}).Reachable r v := hv
  by_contra hcon
  have h1 : s(u, v) ≠ s(b, r) := fun h => by
    rcases Sym2.eq_iff.1 h with ⟨h2, -⟩ | ⟨h2, h3⟩
    · rw [h2] at hu'
      exact hbr hu'.symm
    · exact hcon ⟨h2, h3⟩
  exact hv' (hu'.trans (del_adj e h1).reachable)

/-- The part of the graph at `x` if the two edges `x y` and `x z` of the cycle are removed. -/
theorem exists_branch₂ (hG : G.Connected) (hcard : Nat.card G.edgeSet ≤ Nat.card V)
    (hy : OnCycle G x y) (hz : OnCycle G x z) (hyz : y ≠ z) :
    ∃ X : V → Prop, X x ∧ ¬X y ∧ ¬X z ∧
      ∀ u v, G.Adj u v → X u → ¬X v → u = x ∧ (v = y ∨ v = z) := by
  have hXy : ¬(G.deleteEdges {s(x, y), s(x, z)}).Reachable x y :=
    hy.not_reachable hG hcard hz (mk_ne_right hz.1.ne' hyz.symm)
  have hXz : ¬(G.deleteEdges {s(x, y), s(x, z)}).Reachable x z := by
    rw [Set.pair_comm]
    exact hz.not_reachable hG hcard hy (mk_ne_right hy.1.ne' hyz)
  refine ⟨fun v => (G.deleteEdges {s(x, y), s(x, z)}).Reachable x v,
    SimpleGraph.Reachable.refl _, hXy, hXz, fun u v e hu hv => ?_⟩
  have hu' : (G.deleteEdges {s(x, y), s(x, z)}).Reachable x u := hu
  have hv' : ¬(G.deleteEdges {s(x, y), s(x, z)}).Reachable x v := hv
  by_cases h1 : s(u, v) = s(x, y)
  · rcases Sym2.eq_iff.1 h1 with ⟨h2, h3⟩ | ⟨h2, -⟩
    · exact ⟨h2, Or.inl h3⟩
    · rw [h2] at hu'
      exact absurd hu' hXy
  · by_cases h2 : s(u, v) = s(x, z)
    · rcases Sym2.eq_iff.1 h2 with ⟨h3, h4⟩ | ⟨h3, -⟩
      · exact ⟨h3, Or.inr h4⟩
      · rw [h3] at hu'
        exact absurd hu' hXz
    · exact absurd (hu'.trans (del₂_adj e h1 h2).reachable) hv'

/-- A potential can be shifted by `ε` behind a bridge `b r`, as long as the bridge allows it. -/
theorem EdgeLip.shift {B : V → Prop} (hf : EdgeLip G w f) (hs : ∀ x y, w x y = w y x) {b r : V}
    (hB : ∀ u v, G.Adj u v → B u → ¬B v → u = r ∧ v = b) {ε : ℝ} (hε : |f r + ε - f b| ≤ w b r)
    (hg1 : ∀ v, B v → g v = f v + ε) (hg2 : ∀ v, ¬B v → g v = f v) : EdgeLip G w g :=
  fun u v e => by
    by_cases hu : B u <;> by_cases hv : B v
    · have h1 : f u + ε - (f v + ε) = f u - f v := by ring
      rw [hg1 u hu, hg1 v hv, h1]
      exact hf u v e
    · obtain ⟨h1, h2⟩ := hB u v e hu hv
      rw [hg1 u hu, hg2 v hv, h1, h2, hs r b]
      exact hε
    · obtain ⟨h1, h2⟩ := hB v u e.symm hv hu
      rw [hg2 u hu, hg1 v hv, h1, h2, abs_sub_comm]
      exact hε
    · rw [hg2 u hu, hg2 v hv]
      exact hf u v e

/-- If `x v` is a bridge, then every other neighbour `y` of `x` is at least as far from `v`. -/
theorem le_dist_of_bridge (hconn : G.Preconnected) (hs : ∀ x y, w x y = w y x)
    (hw : ∀ x y, G.Adj x y → 0 < w x y) {v : V} (exv : G.Adj x v)
    (hbr : ¬(G.deleteEdges {s(x, v)}).Reachable x v) (exy : G.Adj x y) (hyv : y ≠ v) :
    w x v ≤ pathDist G w y v := by
  classical
  obtain ⟨B, hBx, hBv, hB⟩ := exists_branch hbr
  have hBy : ¬B y := fun h1 => hyv (hB y x exy.symm h1 hBx).1
  have hpos := hw x v exv
  obtain ⟨F, hF1, hF2⟩ : ∃ F : V → ℝ, (∀ u, B u → F u = w x v) ∧ ∀ u, ¬B u → F u = 0 :=
    ⟨fun u => if B u then w x v else 0, fun u hu => by simp [hu], fun u hu => by simp [hu]⟩
  have hFL : EdgeLip G w F := fun u t e => by
    by_cases hu : B u <;> by_cases ht : B t
    · rw [hF1 u hu, hF1 t ht, sub_self, abs_zero]
      exact (hw u t e).le
    · obtain ⟨h1, h2⟩ := hB u t e hu ht
      rw [hF1 u hu, hF2 t ht, sub_zero, abs_of_pos hpos, h1, h2, hs v x]
    · obtain ⟨h1, h2⟩ := hB t u e.symm ht hu
      rw [hF2 u hu, hF1 t ht, zero_sub, abs_neg, abs_of_pos hpos, h1, h2]
    · rw [hF2 u hu, hF2 t ht, sub_self, abs_zero]
      exact (hw u t e).le
  have h1 := hFL.lip hconn y v
  rw [hF2 y hBy, hF1 v hBv, zero_sub, abs_neg, abs_of_pos hpos] at h1
  exact h1

end branches

section optimal

variable {p w : V → V → ℝ} {κ : ℝ} {f : V → ℝ}

/-- The bound of `le_lap`, for a walk along which the potential increases by the lengths. -/
theorem IsEinstein.le_lap_walk (h : IsEinstein G p w κ) (hf : Lip (pathDist G w) f) {a b : V}
    (q : G.Walk a b) : f b - f a = len w q → κ * len w q ≤ lap p f a - lap p f b := by
  have hfe : EdgeLip G w f := fun u v e => Lip.edge h.pos hf e
  induction q with
  | nil =>
    intro _
    rw [len_nil, mul_zero, sub_self]
  | @cons a c b e q ih =>
    intro hq
    rw [len_cons] at hq ⊢
    have h1 := (abs_le.1 (hfe a c e)).1
    have h2 := (abs_le.1 (hfe.le_len q)).1
    have h3 := h.le_lap e hf (by linarith)
    have h4 := ih (by linarith)
    rw [mul_add]
    linarith

/-- The distance from a vertex changes by at most the length of the edge along every edge. -/
theorem IsEinstein.abs_dist_sub_le (h : IsEinstein G p w κ) (hconn : G.Preconnected) (o : V)
    {u v : V} (e : G.Adj u v) : |pathDist G w o u - pathDist G w o v| ≤ w u v := by
  have h1 := pathDist_triangle hconn h.pos o v u
  have h2 := pathDist_triangle hconn h.pos o u v
  rw [(h.edge v u e.symm).1, h.symm v u] at h1
  rw [(h.edge u v e).1] at h2
  exact abs_le.2 ⟨by linarith, by linarith⟩

variable [DecidableRel G.Adj]

theorem adj_of_simpleWalk {a b : V} (h : simpleWalk G a b ≠ 0) : G.Adj a b := by
  by_contra h1
  exact h (simpleWalk_eq_zero h1)

/-- Let the potential `f` be optimal for the edges `a b` and `b c`. Then every other edge at `b`
lies on a cycle. Behind a bridge the value of `f` would have to be both the largest and the
smallest possible one. -/
theorem IsEinstein.onCycle_of_optimal (h : IsEinstein G (simpleWalk G) w κ)
    (hconn : G.Preconnected) (hf : Lip (pathDist G w) f) {a b c r : V} (eab : G.Adj a b)
    (ebc : G.Adj b c) (hab : f b - f a = w a b) (hbc : f c - f b = w b c)
    (h1 : lap (simpleWalk G) f a - lap (simpleWalk G) f b = κ * w a b)
    (h2 : lap (simpleWalk G) f b - lap (simpleWalk G) f c = κ * w b c)
    (ebr : G.Adj b r) (har : a ≠ r) (hcr : c ≠ r) : OnCycle G b r := by
  classical
  by_contra hno
  have hbr : ¬(G.deleteEdges {s(b, r)}).Reachable b r := fun h3 => hno ⟨ebr, h3⟩
  obtain ⟨B, hBb, hBr, hB⟩ := exists_branch hbr
  have hfe : EdgeLip G w f := fun u v e => Lip.edge h.pos hf e
  have hpr : 0 < simpleWalk G b r := simpleWalk_pos ebr
  have hwr : 0 < w b r := h.pos b r ebr
  -- the other neighbours of `b`, and their neighbours, are not behind the bridge
  have hout : ∀ a, G.Adj a b → a ≠ r → ¬B a ∧ ∀ v, G.Adj a v → ¬B v := fun a e hne => by
    have h3 : ¬B a := fun h4 => hne (hB a b e h4 hBb).1
    exact ⟨h3, fun v e' hv => e.ne (hB v a e'.symm hv h3).2⟩
  -- a shift by `ε` behind the bridge changes only the Laplacian at `b`
  have hshift : ∀ ε : ℝ, |f r + ε - f b| ≤ w b r → ∃ g : V → ℝ, EdgeLip G w g ∧ g b = f b ∧
      lap (simpleWalk G) g b = lap (simpleWalk G) f b + simpleWalk G b r * ε ∧
      ∀ a, G.Adj a b → a ≠ r →
        g a = f a ∧ lap (simpleWalk G) g a = lap (simpleWalk G) f a := fun ε hε => by
    obtain ⟨g, hg1, hg2⟩ : ∃ g : V → ℝ, (∀ v, B v → g v = f v + ε) ∧ ∀ v, ¬B v → g v = f v :=
      ⟨fun v => if B v then f v + ε else f v, fun v hv => by simp [hv], fun v hv => by simp [hv]⟩
    refine ⟨g, hfe.shift h.symm hB hε hg1 hg2, hg2 b hBb, ?_, fun a e hne => ?_⟩
    · have h3 := lap_change (p := simpleWalk G) (r := r) (hg2 b hBb) fun v hv h4 =>
        hg2 v fun h5 => hv (hB v b (adj_of_simpleWalk h4).symm h5 hBb).1
      rw [hg1 r hBr, add_sub_cancel_left] at h3
      exact h3
    · obtain ⟨h3, h4⟩ := hout a e hne
      exact ⟨hg2 a h3, lap_congr_of (hg2 a h3) fun v h5 => hg2 v (h4 v (adj_of_simpleWalk h5))⟩
  -- the value at `r` is the largest possible, because `f` is optimal for `a b`
  have h3 : f r - f b = w b r := by
    obtain ⟨g, hg, hgb, hg1, hg2⟩ := hshift (w b r - (f r - f b)) (by
      have h4 : f r + (w b r - (f r - f b)) - f b = w b r := by ring
      rw [h4, abs_of_pos hwr])
    obtain ⟨hga, hg3⟩ := hg2 a eab har
    have h4 := h.le_lap eab (hg.lip hconn) (by rw [hgb, hga, hab])
    rw [hg1, hg3, ← h1] at h4
    have h5 := (abs_le.1 (hfe b r ebr)).1
    have h6 : simpleWalk G b r * (w b r - (f r - f b)) ≤ 0 := by linarith
    have h7 : w b r - (f r - f b) ≤ 0 := by
      by_contra h8
      exact absurd (mul_pos hpr (not_le.1 h8)) (not_lt.2 h6)
    linarith
  -- and the smallest possible, because `f` is optimal for `b c`
  have h4 : f r - f b = -w b r := by
    obtain ⟨g, hg, hgb, hg1, hg2⟩ := hshift (-w b r - (f r - f b)) (by
      have h5 : f r + (-w b r - (f r - f b)) - f b = -w b r := by ring
      rw [h5, abs_neg, abs_of_pos hwr])
    obtain ⟨hgc, hg3⟩ := hg2 c ebc.symm hcr
    have h5 := h.le_lap ebc (hg.lip hconn) (by rw [hgb, hgc, hbc])
    rw [hg1, hg3, ← h2] at h5
    have h6 := (abs_le.1 (hfe b r ebr)).2
    have h7 : 0 ≤ simpleWalk G b r * (-w b r - (f r - f b)) := by linarith
    have h8 : 0 ≤ -w b r - (f r - f b) := by
      by_contra h9
      exact absurd (mul_neg_of_pos_of_neg hpr (not_le.1 h9)) (not_lt.2 h7)
    linarith
  linarith

/-- Let `y` be a neighbour of `a` but not of `b`. If the value of `f` at `y` can be lowered without
violating a constraint at `a`, `b` and their neighbours, then `f` is not optimal for the edge
`a b`. -/
theorem IsEinstein.lt_of_slack (h : IsEinstein G (simpleWalk G) w κ) (hconn : G.Preconnected)
    (hf : Lip (pathDist G w) f) {a b : V} (eab : G.Adj a b) (eay : G.Adj a y) (hby : ¬G.Adj b y)
    (hne : b ≠ y) (hab : f b - f a = w a b)
    (hslack : ∀ v, v ≠ y → (v = a ∨ v = b ∨ G.Adj a v ∨ G.Adj b v) →
      f v - f y < pathDist G w y v) :
    κ * w a b < lap (simpleWalk G) f a - lap (simpleWalk G) f b := by
  have hdist := isDist_pathDist hconn h.pos
  have hcomm := pathDist_comm hconn h.symm h.pos
  -- the slack has a positive minimum `ε`
  obtain ⟨ε, hε, hεle⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ v, v ≠ y →
      (v = a ∨ v = b ∨ G.Adj a v ∨ G.Adj b v) → ε ≤ pathDist G w y v - (f v - f y) := by
    have h1 : Nonempty {v : V // v ≠ y ∧ (v = a ∨ v = b ∨ G.Adj a v ∨ G.Adj b v)} :=
      ⟨⟨a, eay.ne, Or.inl rfl⟩⟩
    obtain ⟨⟨u, hu1, hu2⟩, hmin⟩ := Finite.exists_min
      fun v : {v : V // v ≠ y ∧ (v = a ∨ v = b ∨ G.Adj a v ∨ G.Adj b v)} =>
        pathDist G w y v.1 - (f v.1 - f y)
    exact ⟨pathDist G w y u - (f u - f y), sub_pos.2 (hslack u hu1 hu2),
      fun v h2 h3 => hmin ⟨v, h2, h3⟩⟩
  -- lower the value at `y` by `ε`
  obtain ⟨g, hg⟩ : ∃ g : V → ℝ, ∀ v, g v = min (f v) (f y - ε + pathDist G w y v) :=
    ⟨_, fun _ => rfl⟩
  have hgL : Lip (pathDist G w) g := fun u v => by
    have h1 := pathDist_triangle hconn h.pos y u v
    have h2 := pathDist_triangle hconn h.pos y v u
    rw [hcomm v u] at h2
    rw [hg u, hg v]
    exact (abs_min_sub_min_le_max _ _ _ _).trans
      (max_le (hf u v) (abs_le.2 ⟨by linarith, by linarith⟩))
  have hgy : g y = f y - ε := by
    rw [hg y, hdist.self h.pos, add_zero]
    exact min_eq_right (by linarith)
  have hgv : ∀ v, v ≠ y → (v = a ∨ v = b ∨ G.Adj a v ∨ G.Adj b v) → g v = f v :=
    fun v h1 h2 => by
      have h3 := hεle v h1 h2
      rw [hg v]
      exact min_eq_left (by linarith)
  have hga : g a = f a := hgv a eay.ne (Or.inl rfl)
  have hgb : g b = f b := hgv b hne (Or.inr (Or.inl rfl))
  have h1 : lap (simpleWalk G) g b = lap (simpleWalk G) f b := lap_congr_of hgb fun v h2 => by
    have e := adj_of_simpleWalk h2
    exact hgv v (fun h3 => hby (by rw [← h3]; exact e)) (Or.inr (Or.inr (Or.inr e)))
  have h2 := lap_change (p := simpleWalk G) (r := y) hga fun v hv h3 =>
    hgv v hv (Or.inr (Or.inr (Or.inl (adj_of_simpleWalk h3))))
  have h3 := h.le_lap eab hgL (by rw [hgb, hga, hab])
  rw [hgy] at h2
  rw [h1, h2] at h3
  have h4 := mul_pos (simpleWalk_pos eay) hε
  linarith

end optimal

section interior

variable [DecidableRel G.Adj] {w : V → V → ℝ} {κ : ℝ}

/-- If a path that competes with the edge `x y` is not longer than the edge, then some vertex has
exactly the neighbours `x` and `y`. -/
theorem exists_of_tie (hG : G.Connected) (hcard : Nat.card G.edgeSet ≤ Nat.card V)
    (h : IsEinstein G (simpleWalk G) w κ) (e : G.Adj x y) (q : G.Walk x y) (hq : q.IsPath)
    (hq1 : q.length ≠ 1) (hle : len w q ≤ w x y) : ∃ b, ∀ v, G.Adj b v ↔ v = x ∨ v = y := by
  have hconn := hG.preconnected
  have hdist := isDist_pathDist hconn h.pos
  cases q with
  | nil => exact absurd rfl e.ne
  | @cons _ b _ exb q₁ =>
    cases q₁ with
    | nil => exact absurd rfl hq1
    | @cons _ c _ ebc q₂ =>
      obtain ⟨hq', hx⟩ := (SimpleGraph.Walk.cons_isPath_iff _ _).1 hq
      obtain ⟨-, hb⟩ := (SimpleGraph.Walk.cons_isPath_iff _ _).1 hq'
      have hx' := hx
      rw [SimpleGraph.Walk.support_cons, List.mem_cons, not_or] at hx'
      have hxc : x ≠ c := fun h1 => hx'.2 (by
        rw [h1]
        exact q₂.start_mem_support)
      have hby : b ≠ y := fun h1 => hb (by
        rw [h1]
        exact q₂.end_mem_support)
      -- the edges `x y`, `x b` and `b c` lie on the cycle
      have cxy : OnCycle G x y := ⟨e, (del_adj exb (mk_ne_right exb.ne' hby)).reachable.trans
        (reachable_of_notMem (fun c' d' e' h1 h2 =>
          del_adj e' (mk_ne_left h1.symm h2.symm).symm) (SimpleGraph.Walk.cons ebc q₂) hx)⟩
      have cxb : OnCycle G x b := ⟨exb, (del_adj e (mk_ne_right e.ne' hby.symm)).reachable.trans
        (reachable_of_notMem (fun c' d' e' h1 h2 =>
          del_adj e' (mk_ne_left h1.symm h2.symm).symm) (SimpleGraph.Walk.cons ebc q₂) hx).symm⟩
      have cbc : OnCycle G b c := ⟨ebc, ((del_adj exb.symm (mk_ne_right exb.ne hxc)).reachable.trans
        (del_adj e (mk_ne_left exb.ne hxc)).reachable).trans
        (reachable_of_notMem (fun c' d' e' h1 h2 =>
          del_adj e' (mk_ne_left h1.symm h2.symm).symm) q₂ hb).symm⟩
      -- an optimal potential for `x y` increases by the length of every edge of the path ...
      obtain ⟨f, hf, hfx, hfy, hfk⟩ := h.exists_potential e
      have hfe : EdgeLip G w f := fun u v e => Lip.edge h.pos hf e
      rw [len_cons, len_cons] at hle
      have l1 := (abs_le.1 (hfe x b exb)).1
      have l2 := (abs_le.1 (hfe b c ebc)).1
      have l3 := (abs_le.1 (hfe.le_len q₂)).1
      have l4 := len_nonneg h.pos q₂
      have f1 : f b - f x = w x b := by linarith
      have f2 : f c - f b = w b c := by linarith
      have f3 : f y - f c = len w q₂ := by linarith
      -- ... and is optimal for every edge of the path
      have k1 := h.le_lap exb hf f1
      have k2 := h.le_lap ebc hf f2
      have k3 := h.le_lap_walk hf q₂ f3
      have k4 : κ * w x y = κ * w x b + κ * w b c + κ * len w q₂ := by
        have h1 : w x y = w x b + w b c + len w q₂ := by linarith
        rw [h1]
        ring
      have o1 : lap (simpleWalk G) f x - lap (simpleWalk G) f b = κ * w x b := by linarith
      have o2 : lap (simpleWalk G) f b - lap (simpleWalk G) f c = κ * w b c := by linarith
      -- so no tree is attached at `b`
      have hNb : ∀ v, G.Adj b v → v = x ∨ v = c := fun v ebv => by
        by_contra hcon
        rw [not_or] at hcon
        have h1 := h.onCycle_of_optimal hconn hf exb ebc f1 f2 o1 o2 ebv
          (fun h2 => hcon.1 h2.symm) fun h2 => hcon.2 h2.symm
        exact hcon.2 (cxb.symm.eq_of_ne hG hcard cbc h1 hxc.symm hcon.1).symm
      by_cases hcy : c = y
      · refine ⟨b, fun v => ⟨fun e' => ?_, ?_⟩⟩
        · rw [← hcy]
          exact hNb v e'
        · rintro (h1 | h1)
          · rw [h1]
            exact exb.symm
          · rw [h1, ← hcy]
            exact ebc
      · -- otherwise the value of `f` at `y` can be lowered in the problem for `x b`
        exfalso
        have hnby : ¬G.Adj b y := fun h1 => by
          rcases hNb y h1 with h2 | h2
          · exact e.ne h2.symm
          · exact hcy h2.symm
        have hwbc := h.pos b c ebc
        have hwxy := h.pos x y e
        have hd0 : ∀ v, 0 ≤ pathDist G w y v := hdist.nonneg h.pos y
        have sx : f x - f y < pathDist G w y x := by linarith [hd0 x]
        have sb : f b - f y < pathDist G w y b := by linarith [hd0 b]
        have sc : f c - f y < pathDist G w y c := by
          have h1 : 0 < pathDist G w y c := hdist.pos h.pos fun h2 => hcy h2.symm
          linarith
        refine absurd (h.lt_of_slack hconn hf exb e hnby hby f1 fun v hvy hv => ?_)
          (not_lt.2 o1.le)
        rcases hv with hv | hv | hv | hv
        · rw [hv]
          exact sx
        · rw [hv]
          exact sb
        · by_cases hvb : v = b
          · rw [hvb]
            exact sb
          · -- the edge `x v` is a bridge
            have h1 : ¬(G.deleteEdges {s(x, v)}).Reachable x v := fun h2 =>
              hvb (cxy.eq_of_ne hG hcard cxb ⟨hv, h2⟩ hby hvy).symm
            have h2 := le_dist_of_bridge hconn h.symm h.pos hv h1 e fun h3 => hvy h3.symm
            have h3 := (abs_le.1 (hfe x v hv)).1
            linarith
        · rcases hNb v hv with h1 | h1
          · rw [h1]
            exact sx
          · rw [h1]
            exact sc

/-- **Theorem F (iii)** (Theorem 7.3 (iii)), the first part. Let `w` be a geodesic Einstein metric
on a unicyclic graph, and suppose that `g ≠ 3` or `k ≥ 3`. Then `w` lies in the interior of the
geodesic cone: every path `q` that competes with an edge `x y` is longer than the edge. -/
theorem unicyclic_interior_paper (hG : IsUnicyclic G) (h3 : ¬(G.girth = 3 ∧ decorated G ≤ 2))
    (h : IsEinstein G (simpleWalk G) w κ) (e : G.Adj x y) (q : G.Walk x y) (hq : q.IsPath)
    (hq1 : q.length ≠ 1) : w x y < len w q := by
  by_contra hcon
  obtain ⟨b, hb⟩ := exists_of_tie hG.connected hG.card.le h e q hq hq1 (not_lt.1 hcon)
  have hbx : G.Adj b x := (hb x).2 (Or.inl rfl)
  have hby : G.Adj b y := (hb y).2 (Or.inr rfl)
  exact h3 ⟨girth_of_triangle e hbx.symm hby, decorated_le_two hG.connected hG.card.le e hb⟩

end interior

section tie

variable [DecidableRel G.Adj] {w : V → V → ℝ} {κ : ℝ}

/-- A lower bound for the curvature of the edge `x z` of a triangle `x y z` in which `z` has degree
two. Here `t` is one over the degree of `x`, and `R` is the set of its other neighbours. -/
theorem le_curv_of_apex (h : IsEinstein G (simpleWalk G) w κ) (hxy : G.Adj x y)
    (hz : ∀ v, G.Adj z v ↔ v = x ∨ v = y) {R : Finset V}
    (hR : ∀ v, v ∈ R ↔ G.Adj x v ∧ v ≠ y ∧ v ≠ z)
    (hlap : ∀ f : V → ℝ, lap (simpleWalk G) f x =
      ((f y - f x) + (f z - f x) + ∑ r ∈ R, (f r - f x)) / G.degree x)
    {t : ℝ} (ht : t = (G.degree x : ℝ)⁻¹) (ht0 : 0 ≤ t) (ht2 : t ≤ 1 / 2) :
    (w x y + w x z - ∑ r ∈ R, w x r) * t - w x y / 2 + w x z ≤ κ * w x z := by
  classical
  have hzx : G.Adj z x := (hz x).2 (Or.inl rfl)
  obtain ⟨f, hf, hfx, hfz, hk⟩ := h.exists_potential hzx.symm
  have hfe : EdgeLip G w f := fun u v e => Lip.edge h.pos hf e
  rw [hlap f, lap_two f hz hxy.ne, hfx, hfz, div_eq_mul_inv, ← ht] at hk
  have h1 : -∑ r ∈ R, w x r ≤ ∑ r ∈ R, (f r - 0) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun r hr => ?_
    have h2 := (abs_le.1 (hfe x r ((hR r).1 hr).1)).2
    linarith
  have h2 : f y ≤ w x y := by
    have h3 := (abs_le.1 (hfe x y hxy)).1
    linarith
  have h3 := mul_le_mul_of_nonneg_right h1 ht0
  have h4 := mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 ht2)
  linarith

/-- Let `x y z` be a triangle in which `z` has degree two and `x` has degree at least three. Then
the edge `x y` of a geodesic Einstein metric is as long as the path through `z`. -/
theorem eq_of_apex (hG : G.Connected) (hcard : Nat.card G.edgeSet ≤ Nat.card V)
    (h : IsEinstein G (simpleWalk G) w κ) (hxy : G.Adj x y)
    (hz : ∀ v, G.Adj z v ↔ v = x ∨ v = y) (hdx : 3 ≤ G.degree x) (hdy : 2 ≤ G.degree y) :
    w x y = w x z + w z y := by
  classical
  have hconn := hG.preconnected
  have hdist := isDist_pathDist hconn h.pos
  have hself := hdist.self h.pos
  have hd : ∀ a b, G.Adj a b → pathDist G w a b = w a b := fun a b e => (h.edge a b e).1
  have hzx : G.Adj z x := (hz x).2 (Or.inl rfl)
  have hzy : G.Adj z y := (hz y).2 (Or.inr rfl)
  have ha := h.pos x z hzx.symm
  have hb := h.pos y z hzy.symm
  have hc := h.pos x y hxy
  -- the triangle is geodesic
  have ht1 : w x y ≤ w x z + w y z := by
    have h1 := pathDist_triangle hconn h.pos x z y
    rw [hd x y hxy, hd x z hzx.symm, hd z y hzy, h.symm z y] at h1
    exact h1
  have ht2 : w y z ≤ w x y + w x z := by
    have h1 := pathDist_triangle hconn h.pos y x z
    rw [hd y z hzy.symm, hd y x hxy.symm, hd x z hzx.symm, h.symm y x] at h1
    exact h1
  -- the part `X` of the graph at `x`
  obtain ⟨X, hXx, hXy, hXz, hX⟩ := exists_branch₂ hG hcard
    (onCycle_of_triangle hxy hzx.symm hzy) (onCycle_of_triangle hzx.symm hxy hzy.symm) hzy.ne'
  obtain ⟨R, hR, hlapx⟩ := lap_split hxy hzx.symm hzy.ne'
  obtain ⟨R', hR', hlapy⟩ := lap_split hxy.symm hzy.symm hzx.ne'
  have hRX : ∀ r ∈ R, X r := fun r hr => by
    obtain ⟨h1, h2, h3⟩ := (hR r).1 hr
    by_contra h4
    rcases (hX x r h1 hXx h4).2 with h5 | h5
    · exact h2 h5
    · exact h3 h5
  have hRX' : ∀ r ∈ R', ¬X r := fun r hr h4 => by
    obtain ⟨h1, h2, -⟩ := (hR' r).1 hr
    exact h2 (hX r y h1.symm h4 hXy).1
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (G.degree x : ℝ)⁻¹ := ⟨_, rfl⟩
  obtain ⟨t', ht'⟩ : ∃ t' : ℝ, t' = (G.degree y : ℝ)⁻¹ := ⟨_, rfl⟩
  have hA : (3 : ℝ) ≤ G.degree x := by exact_mod_cast hdx
  have hA' : (2 : ℝ) ≤ G.degree y := by exact_mod_cast hdy
  have ht0 : 0 ≤ t := by
    rw [ht]
    exact inv_nonneg.2 (Nat.cast_nonneg _)
  have ht0' : 0 ≤ t' := by
    rw [ht']
    exact inv_nonneg.2 (Nat.cast_nonneg _)
  have ht3 : t ≤ 1 / 3 := by
    rw [ht, one_div]
    exact inv_anti₀ (by norm_num) hA
  have ht2' : t' ≤ 1 / 2 := by
    rw [ht', one_div]
    exact inv_anti₀ (by norm_num) hA'
  -- lower bounds for the edges at `z`
  have l1 := le_curv_of_apex h hxy hz hR hlapx ht ht0 (by linarith)
  have l2 := le_curv_of_apex h hxy.symm (fun v => (hz v).trans or_comm) hR' hlapy ht' ht0' ht2'
  rw [h.symm y x] at l2
  -- an upper bound for the edge `x y`
  have u1 : κ * w x y ≤ (2 * w x y - w y z - ∑ r ∈ R, w x r) * t +
      (w x y + w y z - ∑ r ∈ R', w y r) * t' := by
    obtain ⟨F, hF1, hFz, hF2⟩ : ∃ F : V → ℝ, (∀ v, X v → F v = -pathDist G w x v) ∧
        F z = w x y - w y z ∧ ∀ v, ¬X v → v ≠ z → F v = w x y + pathDist G w y v :=
      ⟨fun v => if X v then -pathDist G w x v else if v = z then w x y - w y z else
        w x y + pathDist G w y v, fun v hv => by simp [hv], by simp [hXz],
        fun v h1 h2 => by simp [h1, h2]⟩
    have hFx : F x = 0 := by rw [hF1 x hXx, hself, neg_zero]
    have hFy : F y = w x y := by rw [hF2 y hXy hzy.ne', hself, add_zero]
    have hcross : ∀ u v, G.Adj u v → X u → ¬X v → |F u - F v| ≤ w u v := fun u v e hu hv => by
      obtain ⟨h1, h2 | h2⟩ := hX u v e hu hv
      · rw [h1, h2, hFx, hFy, zero_sub, abs_neg, abs_of_pos hc]
      · rw [h1, h2, hFx, hFz]
        exact abs_le.2 ⟨by linarith, by linarith⟩
    have hatz : ∀ v, G.Adj z v → ¬X v → |F z - F v| ≤ w z v := fun v e hv => by
      rcases (hz v).1 e with h1 | h1
      · exact absurd (by rw [h1]; exact hXx) hv
      · have h2 : w x y - w y z - w x y = -w y z := by ring
        rw [h1, hFz, hFy, h2, abs_neg, abs_of_pos hb, h.symm z y]
    have hFL : EdgeLip G w F := fun u v e => by
      by_cases hu : X u <;> by_cases hv : X v
      · have h1 : -pathDist G w x u - -pathDist G w x v =
            -(pathDist G w x u - pathDist G w x v) := by ring
        rw [hF1 u hu, hF1 v hv, h1, abs_neg]
        exact h.abs_dist_sub_le hconn x e
      · exact hcross u v e hu hv
      · rw [abs_sub_comm, h.symm u v]
        exact hcross v u e.symm hv hu
      · by_cases huz : u = z
        · rw [huz] at e ⊢
          exact hatz v e hv
        · by_cases hvz : v = z
          · rw [hvz] at e ⊢
            rw [abs_sub_comm, h.symm u z]
            exact hatz u e.symm hu
          · have h1 : w x y + pathDist G w y u - (w x y + pathDist G w y v) =
                pathDist G w y u - pathDist G w y v := by ring
            rw [hF2 u hu huz, hF2 v hv hvz, h1]
            exact h.abs_dist_sub_le hconn y e
    have h1 := h.le_lap hxy (hFL.lip hconn) (by rw [hFy, hFx, sub_zero])
    have h2 : ∑ r ∈ R, (F r - 0) = -∑ r ∈ R, w x r := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun r hr => by
        rw [hF1 r (hRX r hr), hd x r ((hR r).1 hr).1, sub_zero]
    have h3 : ∑ r ∈ R', (F r - w x y) = ∑ r ∈ R', w y r := Finset.sum_congr rfl fun r hr => by
      obtain ⟨h4, -, h5⟩ := (hR' r).1 hr
      rw [hF2 r (hRX' r hr) h5, hd y r h4, add_sub_cancel_left]
    rw [hlapx F, hlapy F, hFx, hFy, hFz, h2, h3, div_eq_mul_inv, div_eq_mul_inv, ← ht, ← ht'] at h1
    linarith
  -- an upper bound for the edge `x z`
  have u2 : κ * w x z ≤ (w x y + w x z) * t - w x y / 2 + w x z := by
    obtain ⟨F, hF1, hF2⟩ : ∃ F : V → ℝ, (∀ v, X v → F v = 0) ∧ ∀ v, ¬X v → F v = pathDist G w x v :=
      ⟨fun v => if X v then 0 else pathDist G w x v, fun v hv => by simp [hv],
        fun v hv => by simp [hv]⟩
    have hFx : F x = 0 := hF1 x hXx
    have hFy : F y = w x y := by rw [hF2 y hXy, hd x y hxy]
    have hFz : F z = w x z := by rw [hF2 z hXz, hd x z hzx.symm]
    have hcross : ∀ u v, G.Adj u v → X u → ¬X v → |F u - F v| ≤ w u v := fun u v e hu hv => by
      obtain ⟨h1, h2 | h2⟩ := hX u v e hu hv
      · rw [h1, h2, hFx, hFy, zero_sub, abs_neg, abs_of_pos hc]
      · rw [h1, h2, hFx, hFz, zero_sub, abs_neg, abs_of_pos ha]
    have hFL : EdgeLip G w F := fun u v e => by
      by_cases hu : X u <;> by_cases hv : X v
      · rw [hF1 u hu, hF1 v hv, sub_self, abs_zero]
        exact (h.pos u v e).le
      · exact hcross u v e hu hv
      · rw [abs_sub_comm, h.symm u v]
        exact hcross v u e.symm hv hu
      · rw [hF2 u hu, hF2 v hv]
        exact h.abs_dist_sub_le hconn x e
    have h1 := h.le_lap hzx.symm (hFL.lip hconn) (by rw [hFz, hFx, sub_zero])
    have h2 : ∑ r ∈ R, (F r - 0) = 0 := Finset.sum_eq_zero fun r hr => by
      rw [hF1 r (hRX r hr), sub_zero]
    rw [hlapx F, lap_two F hz hxy.ne, hFx, hFy, hFz, h2, div_eq_mul_inv, ← ht] at h1
    linarith
  -- together: `(1 + t) s ≤ κ s` for `s = w x z + w z y - w x y`, but `κ < 1 + t`
  have e1 : (1 + t) * (w x z + w y z - w x y) ≤ κ * (w x z + w y z - w x y) := by linarith
  have e2 : 0 < w x y * (1 / 2 - t) := mul_pos hc (by linarith)
  have e3 : κ < 1 + t := by
    by_contra h1
    have h2 := mul_le_mul_of_nonneg_right (not_lt.1 h1) ha.le
    linarith
  rw [h.symm z y]
  by_contra hne
  have h1 : 0 < w x z + w y z - w x y := by
    rcases ht1.eq_or_lt with h2 | h2
    · exact absurd h2 hne
    · linarith
  have h2 := mul_lt_mul_of_pos_right e3 h1
  linarith

/-- **Theorem F (iii)** (Theorem 7.3 (iii)), the second part. On a unicyclic graph with
`(g, k) = (3, 2)` the edge between the two cycle vertices `x`, `y` of degree at least three is as
long as the path through the third vertex `z`, for every geodesic Einstein metric. -/
theorem unicyclic_tie_paper (hG : IsUnicyclic G) (hg : G.girth = 3) (hk : decorated G = 2)
    (h : IsEinstein G (simpleWalk G) w κ) :
    ∃ x y z, G.Adj x y ∧ G.Adj x z ∧ G.Adj z y ∧ 3 ≤ G.degree x ∧ 3 ≤ G.degree y ∧
      G.degree z = 2 ∧ w x y = w x z + w z y := by
  obtain ⟨x, y, z, hxy, hz, hx, hy⟩ := exists_of_three_two hG hg hk
  exact ⟨x, y, z, hxy, ((hz x).2 (Or.inl rfl)).symm, (hz y).2 (Or.inr rfl), hx, hy,
    degree_eq_two hz hxy.ne, eq_of_apex hG.connected hG.card.le h hxy hz hx (by omega)⟩

end tie

end LLYFlow
