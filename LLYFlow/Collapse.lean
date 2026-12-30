/-
  The collapse on a triangle with trees attached at exactly one vertex (Theorem 7.3, the case
  `(g, k) = (3, 1)`).

  Let `x` and `y` be the vertices of the triangle of degree two, and `z` the third one. In the
  geodesic cone the edge `x y` has the curvature `3/2`, so its length is `e^{-3t/2}` times the
  initial one. The potential `± d(z, ·)`, with the sign `+` at `x` and `y`, shows that the sum of
  the lengths of `z x` and `z y` decays at most like `e^{-7t/6}`. So the edge `x y` collapses.

  The second part shows that all other normalized lengths converge to positive limits: these lengths
  solve the equation of the flow on the tree without the edge `x y`, for the same random walk.
-/
module

public import LLYFlow.Exponential
public import LLYFlow.SmallGraphs
public import LLYFlow.UnicyclicExistence

@[expose] public section

set_option linter.unusedSectionVars false

open Filter Topology

namespace LLYFlow

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {x y z : V}

/-- An upper bound for the curvature of the edge `z x`. -/
theorem triangle_side_le (hconn : G.Preconnected) {w : V → V → ℝ} (h : IsGeodesic G w)
    (hx : ∀ v, G.Adj x v ↔ v = y ∨ v = z) (hy : ∀ v, G.Adj y v ↔ v = x ∨ v = z) :
    lly G (simpleWalk G) w z x * w z x ≤
      w z x - w z y / 2 + (w z x + w z y) / (G.degree z : ℝ) := by
  classical
  have hxy : G.Adj x y := (hx y).2 (Or.inl rfl)
  have hxz : G.Adj x z := (hx z).2 (Or.inr rfl)
  have hyz : G.Adj y z := (hy z).2 (Or.inr rfl)
  have hself := pathDist_self h.pos z
  obtain ⟨f, hf⟩ : ∃ f : V → ℝ, ∀ s, f s =
      if s = x ∨ s = y then pathDist G w z s else -pathDist G w z s := ⟨_, fun _ => rfl⟩
  have fin : ∀ s, s = x ∨ s = y → f s = pathDist G w z s := fun s hs => by
    rw [hf s, ite_eq_left hs]
  have fout : ∀ s, ¬(s = x ∨ s = y) → f s = -pathDist G w z s := fun s hs => by
    rw [hf s, ite_eq_right hs]
  have hznot : ¬(z = x ∨ z = y) := fun hz => by
    rcases hz with hz | hz
    · exact hxz.ne hz.symm
    · exact hyz.ne hz.symm
  have fz : f z = 0 := by rw [fout z hznot, hself, neg_zero]
  have fx : f x = w z x := by rw [fin x (Or.inl rfl), h.edge z x hxz.symm]
  have fy : f y = w z y := by rw [fin y (Or.inr rfl), h.edge z y hyz.symm]
  -- the only edges between the two parts end at `z`
  have hcross : ∀ a b, G.Adj a b → (a = x ∨ a = y) → ¬(b = x ∨ b = y) → b = z :=
    fun a b e ha hb => by
      rcases ha with ha | ha
      · rw [ha] at e
        exact ((hx b).1 e).resolve_left fun hby => hb (Or.inr hby)
      · rw [ha] at e
        exact ((hy b).1 e).resolve_left fun hbx => hb (Or.inl hbx)
  have hLip : Lip (pathDist G w) f := by
    refine EdgeLip.lip hconn fun a b e => ?_
    by_cases ha : a = x ∨ a = y
    · by_cases hb : b = x ∨ b = y
      · rw [fin a ha, fin b hb]
        exact h.abs_dist_sub_le hconn z e
      · have hbz := hcross a b e ha hb
        rw [hbz] at e ⊢
        rw [fin a ha, fz, sub_zero, h.edge z a e.symm, h.symm a z]
        exact (abs_of_pos (h.pos z a e.symm)).le
    · by_cases hb : b = x ∨ b = y
      · have haz := hcross b a e.symm hb ha
        rw [haz] at e ⊢
        rw [fin b hb, fz, zero_sub, abs_neg, h.edge z b e]
        exact (abs_of_pos (h.pos z b e)).le
      · have h1 := h.abs_dist_sub_le hconn z e
        have h2 : -pathDist G w z a - -pathDist G w z b =
            -(pathDist G w z a - pathDist G w z b) := by ring
        rw [fout a ha, fout b hb, h2, abs_neg]
        exact h1
  have h1 := h.le_lap hconn (simpleWalk G) hxz.symm hLip fz fx
  obtain ⟨R, hR, hlap⟩ := lap_split hxz.symm hyz.symm hxy.ne
  rw [hlap f, lap_two f hx hyz.ne, fx, fy, fz] at h1
  -- the other neighbours of `z` only lower the bound
  have h2 : ∑ r ∈ R, (f r - 0) ≤ 0 := Finset.sum_nonpos fun r hr => by
    obtain ⟨-, h3, h4⟩ := (hR r).1 hr
    have h5 := (isDist_pathDist hconn h.pos).nonneg h.pos z r
    rw [fout r fun h6 => h6.elim h3 h4]
    linarith
  have h3 : (w z x - 0 + (w z y - 0) + ∑ r ∈ R, (f r - 0)) / (G.degree z : ℝ) ≤
      (w z x + w z y) / (G.degree z : ℝ) :=
    div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  linarith

/-- **Theorem 7.3**, the collapse for `(g, k) = (3, 1)`. Let `x y z` be a triangle in which `x` and
`y` have degree two and `z` has degree at least three, and let the initial lengths lie in the
geodesic cone. Then the length of `x y` is `e^{-3t/2}` times the initial one, and the lengths of the
other two edges decay together at most like `e^{-7t/6}`. So the normalized length of `x y` tends to
zero. -/
theorem triangle_collapse_paper (hG : G.Connected) (hx : ∀ v, G.Adj x v ↔ v = y ∨ v = z)
    (hy : ∀ v, G.Adj y v ↔ v = x ∨ v = z) (hz : 3 ≤ G.degree z) {w : ℝ → V → V → ℝ}
    (hw : IsSolution G (simpleWalk G) w) (h0 : IsGeodesic G (w 0)) :
    (∀ t : ℝ, 0 ≤ t → w t x y = Real.exp (-(3 / 2) * t) * w 0 x y ∧
      Real.exp (-(7 / 6) * t) * (w 0 z x + w 0 z y) ≤ w t z x + w t z y) ∧
      Tendsto (fun t => w t x y / (w t z x + w t z y)) atTop (𝓝 0) := by
  have hconn := hG.preconnected
  have hxy : G.Adj x y := (hx y).2 (Or.inl rfl)
  have hzx : G.Adj z x := ((hx z).2 (Or.inr rfl)).symm
  have hzy : G.Adj z y := ((hy z).2 (Or.inr rfl)).symm
  have e0 : ∀ C t : ℝ, C * (t - 0) = C * t := fun C t => by rw [sub_zero]
  have key : ∀ t : ℝ, 0 ≤ t → w t x y = Real.exp (-(3 / 2) * t) * w 0 x y ∧
      Real.exp (-(7 / 6) * t) * (w 0 z x + w 0 z y) ≤ w t z x + w t z y := fun t ht => by
    refine ⟨?_, ?_⟩
    · have h1 := eq_exp_of_deriv (x := fun s => w s x y) (C := -(3 / 2)) ht fun r hr => by
        have hg := hw.geodesic hG h0 hr.1
        have h2 := hw.deriv_Icc hr hxy
        rw [leaf_triangle_base hconn (fun v => (hx v).trans or_comm)
          (fun v => (hy v).trans or_comm) hg] at h2
        have h3 : -(3 / 2 * w r x y) = -(3 / 2) * w r x y := by ring
        rw [h3] at h2
        exact h2
      rw [e0] at h1
      exact h1
    · have h1 := exp_mul_le (x := fun s => w s z x + w s z y)
        (x' := fun r => -(lly G (simpleWalk G) (w r) z x * w r z x) +
          -(lly G (simpleWalk G) (w r) z y * w r z y)) (C := -(7 / 6)) ht
        (fun r hr => (hw.deriv_Icc hr hzx).fun_add (hw.deriv_Icc hr hzy)) fun r hr => by
          have hg := hw.geodesic hG h0 hr.1
          have h2 := triangle_side_le hconn hg hx hy
          have h3 := triangle_side_le hconn hg hy hx
          have p1 := hg.pos z x hzx
          have p2 := hg.pos z y hzy
          have hD : (3 : ℝ) ≤ G.degree z := by exact_mod_cast hz
          have h4 : (w r z x + w r z y) / (G.degree z : ℝ) ≤ (w r z x + w r z y) / 3 :=
            div_le_div_of_nonneg_left (add_pos p1 p2).le (by norm_num) hD
          rw [add_comm (w r z y) (w r z x)] at h3
          show -(7 / 6) * (w r z x + w r z y) ≤ -(lly G (simpleWalk G) (w r) z x * w r z x) +
            -(lly G (simpleWalk G) (w r) z y * w r z y)
          linarith
      rw [e0] at h1
      exact h1
  refine ⟨key, ?_⟩
  -- the quotient is at most a multiple of `e^{-t/3}`
  have p0 := add_pos (h0.pos z x hzx) (h0.pos z y hzy)
  have q0 := h0.pos x y hxy
  have hlim : Tendsto (fun t : ℝ => w 0 x y / (w 0 z x + w 0 z y) * Real.exp (-(1 / 3 * t))) atTop
      (𝓝 0) := by
    have h1 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop (show (0 : ℝ) < 1 / 3 by norm_num))).const_mul
        (w 0 x y / (w 0 z x + w 0 z y))
    rw [mul_zero] at h1
    exact h1
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have hm := Set.mem_Ici.2 ht
    exact (div_pos (hw.pos t hm x y hxy) (add_pos (hw.pos t hm z x hzx) (hw.pos t hm z y hzy))).le
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    obtain ⟨h1, h2⟩ := key t ht
    have hm := Set.mem_Ici.2 ht
    have hs := add_pos (hw.pos t hm z x hzx) (hw.pos t hm z y hzy)
    rw [div_le_iff₀ hs, h1]
    have h3 : Real.exp (-(3 / 2) * t) =
        Real.exp (-(1 / 3 * t)) * Real.exp (-(7 / 6) * t) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have h4 : 0 ≤ w 0 x y / (w 0 z x + w 0 z y) * Real.exp (-(1 / 3 * t)) :=
      mul_nonneg (div_pos q0 p0).le (Real.exp_pos _).le
    calc Real.exp (-(3 / 2) * t) * w 0 x y
        = w 0 x y / (w 0 z x + w 0 z y) * (w 0 z x + w 0 z y) *
            (Real.exp (-(1 / 3 * t)) * Real.exp (-(7 / 6) * t)) := by
          rw [h3, div_mul_cancel₀ _ p0.ne', mul_comm]
      _ = w 0 x y / (w 0 z x + w 0 z y) * Real.exp (-(1 / 3 * t)) *
            (Real.exp (-(7 / 6) * t) * (w 0 z x + w 0 z y)) := by ring
      _ ≤ w 0 x y / (w 0 z x + w 0 z y) * Real.exp (-(1 / 3 * t)) * (w t z x + w t z y) :=
          mul_le_mul_of_nonneg_left h2 h4

/-! ### The other edges

In the geodesic cone of `G`, the lengths of the edges other than `x y` solve the equation of the
flow on the tree `G - x y`, if the random walk of `G` is kept. This walk may step from `x` to `y`,
although they are no longer adjacent. No nontrivial partition of the tree into connected classes is
lumpable, so there is an Einstein metric, and Theorem C applies. -/

/-- If a potential `f` is changed to `g`, but not at `a` and `b`, and if each change has the right
sign, then the difference of the Laplacians at `a` and `b` does not increase. -/
theorem lap_sub_le_of_sign {p : V → V → ℝ} {f g : V → ℝ} {a b : V} (ha : g a = f a)
    (hb : g b = f b) (h : ∀ v, (p a v - p b v) * (g v - f v) ≤ 0) :
    lap p g a - lap p g b ≤ lap p f a - lap p f b := by
  have h1 : lap p g a - lap p g b - (lap p f a - lap p f b) =
      ∑ v, (p a v - p b v) * (g v - f v) := by
    unfold lap
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [ha, hb]
    ring
  have h2 : ∑ v, (p a v - p b v) * (g v - f v) ≤ 0 := Finset.sum_nonpos fun v _ => h v
  linarith

/-- The probability of a step to `x` from `a` is at least that from `b`, if `b` is not adjacent to
`x`, or if `a = y` and `b = z`. -/
theorem simpleWalk_le (hx : ∀ v, G.Adj x v ↔ v = y ∨ v = z) (hy : ∀ v, G.Adj y v ↔ v = x ∨ v = z)
    (hz : 2 ≤ G.degree z) {a b : V} (hby : b ≠ y) (hbz : b = z → a = x ∨ a = y)
    (hax : a ≠ x) : simpleWalk G b x ≤ simpleWalk G a x := by
  have hyx : G.Adj y x := (hy x).2 (Or.inl rfl)
  have hxz : G.Adj x z := (hx z).2 (Or.inr rfl)
  by_cases h : b = z
  · -- `y` has degree two
    have ha : a = y := (hbz h).resolve_left hax
    have h1 : simpleWalk G y x = (G.degree y : ℝ)⁻¹ := by
      unfold simpleWalk
      exact ite_eq_left hyx
    have h2 : simpleWalk G z x = (G.degree z : ℝ)⁻¹ := by
      unfold simpleWalk
      exact ite_eq_left hxz.symm
    have h3 : G.degree y = 2 := degree_eq_two hy hxz.ne
    have h4 : (2 : ℝ) ≤ (G.degree z : ℝ) := by exact_mod_cast hz
    rw [h, ha, h1, h2, h3, Nat.cast_ofNat]
    exact inv_anti₀ two_pos h4
  · have h1 : ¬G.Adj b x := fun e => by
      rcases (hx b).1 e.symm with h2 | h2
      · exact hby h2
      · exact h h2
    rw [simpleWalk_eq_zero h1]
    by_cases h2 : G.Adj a x
    · exact (simpleWalk_pos h2).le
    · exact (simpleWalk_eq_zero h2).ge

/-- The tree `G - x y`. -/
theorem isTree_of_triangle (hG : IsUnicyclic G) (hx : ∀ v, G.Adj x v ↔ v = y ∨ v = z)
    (hy : ∀ v, G.Adj y v ↔ v = x ∨ v = z) : (G.deleteEdges {s(x, y)}).IsTree :=
  isTree_deleteEdges hG.connected hG.card.le (onCycle_of_triangle ((hx y).2 (Or.inl rfl))
    ((hx z).2 (Or.inr rfl)) ((hy z).2 (Or.inr rfl)).symm)

/-- Geodesic lengths on `G` are geodesic on the tree `G - x y`. -/
theorem isGeodesic_delete (hG : IsUnicyclic G) (hx : ∀ v, G.Adj x v ↔ v = y ∨ v = z)
    (hy : ∀ v, G.Adj y v ↔ v = x ∨ v = z) {w : V → V → ℝ} (h : IsGeodesic G w) :
    IsGeodesic (G.deleteEdges {s(x, y)}) w := by
  classical
  exact tree_isGeodesic (isTree_of_triangle hG hx hy)
    ⟨h.symm, fun a b e => h.pos a b (SimpleGraph.deleteEdges_adj.1 e).1⟩

/-- The curvature of an edge `a b` other than `x y` is the same on `G` and on the tree `G - x y`.
Here the edge is oriented such that lower values of a potential at `x` and `y` do no harm. -/
theorem lly_delete_aux (hG : IsUnicyclic G) (hx : ∀ v, G.Adj x v ↔ v = y ∨ v = z)
    (hy : ∀ v, G.Adj y v ↔ v = x ∨ v = z) (hz : 2 ≤ G.degree z) {w : V → V → ℝ}
    (h : IsGeodesic G w) {a b : V} (e : (G.deleteEdges {s(x, y)}).Adj a b) (hbx : b ≠ x)
    (hby : b ≠ y) (hbz : b = z → a = x ∨ a = y) :
    lly (G.deleteEdges {s(x, y)}) (simpleWalk G) w a b * w a b =
      lly G (simpleWalk G) w a b * w a b := by
  classical
  have hconn := hG.connected.preconnected
  have hconn' := (isTree_of_triangle hG hx hy).connected.preconnected
  have h' := isGeodesic_delete hG hx hy h
  have hxy : G.Adj x y := (hx y).2 (Or.inl rfl)
  have hzx : G.Adj z x := ((hx z).2 (Or.inr rfl)).symm
  have hzy : G.Adj z y := ((hy z).2 (Or.inr rfl)).symm
  have eG : G.Adj a b := (SimpleGraph.deleteEdges_adj.1 e).1
  refine le_antisymm ?_ ?_
  · -- a potential on `G` is a potential on the tree
    obtain ⟨f, hf, hfa, hfb, hk⟩ := h.exists_potential hconn (simpleWalk G) eG
    rw [← hk]
    exact h'.le_lap hconn' (simpleWalk G) e
      (EdgeLip.lip hconn' fun c d e' => Lip.edge h.pos hf (SimpleGraph.deleteEdges_adj.1 e').1)
      hfa hfb
  · -- for a potential on the tree, the values at `x` and `y` can be lowered
    obtain ⟨f, hf, hfa, hfb, hk⟩ := h'.exists_potential hconn' (simpleWalk G) e
    have hfe : ∀ c d, G.Adj c d → s(c, d) ≠ s(x, y) → |f c - f d| ≤ w c d := fun c d e' h1 =>
      Lip.edge h'.pos hf (del_adj e' h1)
    obtain ⟨g, hg⟩ : ∃ g : V → ℝ, ∀ v, g v =
        if v = x then f z - w z x else if v = y then f z - w z y else f v := ⟨_, fun _ => rfl⟩
    have gx : g x = f z - w z x := by rw [hg x, ite_eq_left rfl]
    have gy : g y = f z - w z y := by rw [hg y, ite_eq_right hxy.ne', ite_eq_left rfl]
    have gn : ∀ v, v ≠ x → v ≠ y → g v = f v := fun v h1 h2 => by
      rw [hg v, ite_eq_right h1, ite_eq_right h2]
    have gz : g z = f z := gn z hzx.ne hzy.ne
    have lx : g x ≤ f x := by
      have h1 := (abs_le.1 (hfe z x hzx (mk_ne_left hzx.ne hzy.ne))).2
      rw [gx]
      linarith
    have ly : g y ≤ f y := by
      have h1 := (abs_le.1 (hfe z y hzy (mk_ne_left hzx.ne hzy.ne))).2
      rw [gy]
      linarith
    -- the lengths of the triangle satisfy the triangle inequality
    have h1 : |g x - g y| ≤ w x y := by
      have h2 := h.abs_dist_sub_le hconn z hxy
      rw [h.edge z x hzx, h.edge z y hzy] at h2
      have h3 : g x - g y = -(w z x - w z y) := by
        rw [gx, gy]
        ring
      rw [h3, abs_neg]
      exact h2
    have h2 : |g z - g x| ≤ w z x := by
      have h3 : g z - g x = w z x := by
        rw [gz, gx]
        ring
      rw [h3]
      exact (abs_of_pos (h.pos z x hzx)).le
    have h3 : |g z - g y| ≤ w z y := by
      have h4 : g z - g y = w z y := by
        rw [gz, gy]
        ring
      rw [h4]
      exact (abs_of_pos (h.pos z y hzy)).le
    have hrev : ∀ c d, |g c - g d| ≤ w c d → |g d - g c| ≤ w d c := fun c d h4 => by
      rw [abs_sub_comm, h.symm d c]
      exact h4
    have hgL : EdgeLip G w g := fun c d e' => by
      by_cases hc : c = x
      · rw [hc] at e' ⊢
        rcases (hx d).1 e' with hd | hd
        · rw [hd]
          exact h1
        · rw [hd]
          exact hrev z x h2
      · by_cases hc' : c = y
        · rw [hc'] at e' ⊢
          rcases (hy d).1 e' with hd | hd
          · rw [hd]
            exact hrev x y h1
          · rw [hd]
            exact hrev z y h3
        · by_cases hd : d = x
          · rw [hd] at e' ⊢
            have hcz : c = z := ((hx c).1 e'.symm).resolve_left hc'
            rw [hcz]
            exact h2
          · by_cases hd' : d = y
            · rw [hd'] at e' ⊢
              have hcz : c = z := ((hy c).1 e'.symm).resolve_left hc
              rw [hcz]
              exact h3
            · rw [gn c hc hc', gn d hd hd']
              exact hfe c d e' (mk_ne_left hc hc')
    -- the values at `a` and `b` stay
    have hb : g b = f b := gn b hbx hby
    have hax : a = x → g x = f x := fun h4 => by
      have h5 : b = z := by
        rw [h4] at eG
        exact ((hx b).1 eG).resolve_left hby
      rw [h4] at hfa hfb
      rw [h5] at hfb
      rw [gx, hfb, hfa, h.symm x z, sub_self]
    have hay : a = y → g y = f y := fun h4 => by
      have h5 : b = z := by
        rw [h4] at eG
        exact ((hy b).1 eG).resolve_left hbx
      rw [h4] at hfa hfb
      rw [h5] at hfb
      rw [gy, hfb, hfa, h.symm y z, sub_self]
    have ha : g a = f a := by
      by_cases h4 : a = x
      · rw [h4]
        exact hax h4
      · by_cases h5 : a = y
        · rw [h5]
          exact hay h5
        · exact gn a h4 h5
    have hsign : ∀ v, (simpleWalk G a v - simpleWalk G b v) * (g v - f v) ≤ 0 := fun v => by
      by_cases hv : v = x
      · rw [hv]
        by_cases h4 : a = x
        · rw [hax h4, sub_self, mul_zero]
        · have h5 := mul_nonneg (sub_nonneg.2 (simpleWalk_le hx hy hz hby hbz h4))
            (sub_nonneg.2 lx)
          linarith
      · by_cases hv' : v = y
        · rw [hv']
          by_cases h4 : a = y
          · rw [hay h4, sub_self, mul_zero]
          · have h5 := mul_nonneg (sub_nonneg.2 (simpleWalk_le hy hx hz hbx
              (fun h6 => (hbz h6).symm) h4)) (sub_nonneg.2 ly)
            linarith
        · rw [gn v hv hv', sub_self, mul_zero]
    rw [← hk]
    exact (h.le_lap hconn (simpleWalk G) eG (hgL.lip hconn) (ha.trans hfa) (hb.trans hfb)).trans
      (lap_sub_le_of_sign ha hb hsign)

/-- The curvature of an edge other than `x y` is the same on `G` and on the tree `G - x y`. -/
theorem lly_delete (hG : IsUnicyclic G) (hx : ∀ v, G.Adj x v ↔ v = y ∨ v = z)
    (hy : ∀ v, G.Adj y v ↔ v = x ∨ v = z) (hz : 2 ≤ G.degree z) {w : V → V → ℝ}
    (h : IsGeodesic G w) {a b : V} (e : (G.deleteEdges {s(x, y)}).Adj a b) :
    lly (G.deleteEdges {s(x, y)}) (simpleWalk G) w a b * w a b =
      lly G (simpleWalk G) w a b * w a b := by
  have hzx : G.Adj z x := ((hx z).2 (Or.inr rfl)).symm
  have hzy : G.Adj z y := ((hy z).2 (Or.inr rfl)).symm
  obtain ⟨eG, hne⟩ := SimpleGraph.deleteEdges_adj.1 e
  have hne' : s(a, b) ≠ s(x, y) := fun h1 => hne h1
  -- the other orientation
  have hrev : a ≠ x → a ≠ y → (a = z → b = x ∨ b = y) →
      lly (G.deleteEdges {s(x, y)}) (simpleWalk G) w a b * w a b =
        lly G (simpleWalk G) w a b * w a b := fun h1 h2 h3 => by
    have h4 := lly_delete_aux hG hx hy hz h e.symm h1 h2 h3
    have h5 := isGeodesic_delete hG hx hy h
    rw [lly_comm (isTree_of_triangle hG hx hy).connected.preconnected ⟨h5.symm, h5.pos⟩ a b,
      lly_comm hG.connected.preconnected ⟨h.symm, h.pos⟩ a b, h.symm a b]
    exact h4
  by_cases h1 : b = x
  · -- the edge is `z x`
    have h2 : a = z := by
      rw [h1] at eG
      refine ((hx a).1 eG.symm).resolve_left fun h3 => hne' ?_
      rw [h1, h3]
      exact Sym2.eq_swap
    exact hrev (fun h3 => hzx.ne (h2.symm.trans h3)) (fun h3 => hzy.ne (h2.symm.trans h3))
      fun _ => Or.inl h1
  · by_cases h2 : b = y
    · have h3 : a = z := by
        rw [h2] at eG
        refine ((hy a).1 eG.symm).resolve_left fun h4 => hne' ?_
        rw [h2, h4]
      exact hrev (fun h4 => hzx.ne (h3.symm.trans h4)) (fun h4 => hzy.ne (h3.symm.trans h4))
        fun _ => Or.inr h2
    · by_cases h3 : b = z → a = x ∨ a = y
      · exact lly_delete_aux hG hx hy hz h e h1 h2 h3
      · -- an edge at `z` off the triangle
        obtain ⟨h4, h5⟩ := Classical.not_imp.1 h3
        obtain ⟨h6, h7⟩ := not_or.1 h5
        exact hrev h6 h7 fun h8 => absurd (h8.trans h4.symm) eG.ne

theorem reflTransGen_of_imp {r r' : V → V → Prop} (h : ∀ a b, r a b → r' a b) {a b : V}
    (hab : Relation.ReflTransGen r a b) : Relation.ReflTransGen r' a b := by
  induction hab with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ h2 ih => exact ih.tail (h _ _ h2)

/-- If `z` has degree at least three, no nontrivial partition into connected subsets of the tree
`G - x y` is lumpable for the random walk of `G`. In `G` itself, `{x, y}` and the other vertices one
by one form such a partition. -/
theorem not_lumpable_delete (hG : IsUnicyclic G) (hx : ∀ v, G.Adj x v ↔ v = y ∨ v = z)
    (hy : ∀ v, G.Adj y v ↔ v = x ∨ v = z) (hz : 3 ≤ G.degree z) :
    ¬∃ s : Setoid V, IsNontrivialLumpable (G.deleteEdges {s(x, y)}) (simpleWalk G) s := by
  rintro ⟨s, hs⟩
  have hcard := hG.card.le
  have hxy : G.Adj x y := (hx y).2 (Or.inl rfl)
  have hxz : G.Adj x z := (hx z).2 (Or.inr rfl)
  have hyz : G.Adj y z := (hy z).2 (Or.inr rfl)
  -- the classes are connected in `G` as well
  have hconn : ∀ a b, s a b → Relation.ReflTransGen (fun a b => G.Adj a b ∧ s a b) a b :=
    fun a b h => reflTransGen_of_imp
      (fun c d h1 => ⟨(SimpleGraph.deleteEdges_adj.1 h1.1).1, h1.2⟩) (hs.connected a b h)
  have hGs : IsNontrivialLumpable G (simpleWalk G) s := ⟨hconn, hs.lumpable, hs.not_bot, hs.not_top⟩
  -- an edge `a c` of the tree within a class
  obtain ⟨a, b, hab, hsab⟩ := hs.not_bot
  obtain ⟨c, ⟨hac', hsac⟩, -⟩ := ((hs.connected a b hsab).cases_head).resolve_left hab
  obtain ⟨hac, hne⟩ := SimpleGraph.deleteEdges_adj.1 hac'
  -- some edge leaves this class
  obtain ⟨c₁, d, hc₁, hcd, hd⟩ : ∃ c₁ d, s a c₁ ∧ G.Adj c₁ d ∧ ¬s a d := by
    by_contra hcon
    obtain ⟨u, v, huv⟩ := hs.not_top
    have h1 : ∀ v, s a v := forall_of_closed hG.connected (S := fun v => s a v) (s.refl' a)
      fun a' b' h2 e => by
        by_contra h3
        exact hcon ⟨a', b', h2, e, h3⟩
    exact huv (s.trans' (s.symm' (h1 u)) (h1 v))
  obtain ⟨-, a', c', ha', hc', hNa, hNc⟩ :=
    lump_core hG.connected hcard hconn hGs.exists_adj hac hsac hc₁ hcd hd
  have haa' : G.Adj a a' := (hNa a').2 (Or.inr rfl)
  have hcc' : G.Adj c c' := (hNc c').2 (Or.inr rfl)
  have h1 : ∀ v, s d v → v ≠ a := fun v h2 h3 => hd (by
    rw [h3] at h2
    exact s.symm' h2)
  have h2 : ∀ v, s d v → v ≠ c := fun v h3 h4 => hd (by
    rw [h4] at h3
    exact s.trans' hsac (s.symm' h3))
  -- so `a c` lies on the cycle: the other way leads through the class of `d`
  have hcyc : OnCycle G a c := by
    refine ⟨hac, ?_⟩
    have e1 : (G.deleteEdges {s(a, c)}).Adj a a' :=
      del_adj haa' (mk_ne_right (h1 a' ha') (h2 a' ha'))
    have e2 : (G.deleteEdges {s(a, c)}).Adj c' c :=
      del_adj hcc'.symm (mk_ne_left (h1 c' hc') (h2 c' hc'))
    have e3 : (G.deleteEdges {s(a, c)}).Reachable a' c' :=
      reachable_class (hconn a' c' (s.trans' (s.symm' ha') hc')) fun u v e h3 _ =>
        del_adj e (mk_ne_left (h1 u (s.trans' ha' h3)) (h2 u (s.trans' ha' h3)))
    exact e1.reachable.trans (e3.trans e2.reachable)
  -- its ends have degree two, so they are `x` and `y`
  have da : G.degree a = 2 := degree_eq_two hNa (h2 a' ha').symm
  have dc : G.degree c = 2 := degree_eq_two hNc (h1 c' hc').symm
  have hend : ∀ v u, OnCycle G v u → G.degree v = 2 → v = x ∨ v = y := fun v u h3 h4 => by
    rcases h3.mem_triangle hG.connected hcard hxy hxz hyz.symm with h5 | h5 | h5
    · exact Or.inl h5
    · exact Or.inr h5
    · rw [h5] at h4
      omega
  have hne' : s(a, c) ≠ s(x, y) := fun h3 => hne h3
  rcases hend a c hcyc da with h3 | h3
  · rcases hend c a hcyc.symm dc with h4 | h4
    · exact hac.ne (h3.trans h4.symm)
    · exact hne' (by rw [h3, h4])
  · rcases hend c a hcyc.symm dc with h4 | h4
    · exact hne' (by
        rw [h3, h4]
        exact Sym2.eq_swap)
    · exact hac.ne (h3.trans h4.symm)

/-- **Theorem 7.3 (i)** for `(g, k) = (3, 1)`. Let `x y z` be the triangle of a unicyclic graph, let
`x` and `y` have degree two and `z` degree at least three, and let the initial lengths lie in the
geodesic cone. Then the normalized length of `x y` tends to zero, and all other normalized lengths
converge to positive limits. -/
theorem triangle_limits_paper (hG : IsUnicyclic G) (hx : ∀ v, G.Adj x v ↔ v = y ∨ v = z)
    (hy : ∀ v, G.Adj y v ↔ v = x ∨ v = z) (hz : 3 ≤ G.degree z) {w : ℝ → V → V → ℝ}
    (hw : IsSolution G (simpleWalk G) w) (h0 : IsGeodesic G (w 0)) :
    ∃ q : V → V → ℝ, (∀ a b, q a b = q b a) ∧ q x y = 0 ∧
      (∀ a b, G.Adj a b → s(a, b) ≠ s(x, y) → 0 < q a b) ∧
      ∀ a b, G.Adj a b → Tendsto (fun t => w t a b / edgeSum G (w t)) atTop (𝓝 (q a b)) := by
  classical
  have hxy : G.Adj x y := (hx y).2 (Or.inl rfl)
  have hzx : G.Adj z x := ((hx z).2 (Or.inr rfl)).symm
  have hzy : G.Adj z y := ((hy z).2 (Or.inr rfl)).symm
  have hsub : ∀ a b, (G.deleteEdges {s(x, y)}).Adj a b → G.Adj a b := fun a b e =>
    (SimpleGraph.deleteEdges_adj.1 e).1
  have hT := isTree_of_triangle hG hx hy
  have ex : (G.deleteEdges {s(x, y)}).Adj z x := del_adj hzx (mk_ne_left hzx.ne hzy.ne)
  have ey : (G.deleteEdges {s(x, y)}).Adj z y := del_adj hzy (mk_ne_left hzx.ne hzy.ne)
  have hp := isKernel_of_connected hG.connected ⟨x, y, hxy⟩
  -- the flow on the tree, with the random walk of `G`
  obtain ⟨v, κ, hv⟩ := exists_isEinstein hp hT.connected.preconnected ⟨z, x, ex⟩
    (not_lumpable_delete hG hx hy hz)
  have hw' : IsSolution (G.deleteEdges {s(x, y)}) (simpleWalk G) w := by
    refine ⟨hw.symm, fun t ht a b e => hw.pos t ht a b (hsub a b e), fun t ht a b e => ?_⟩
    have h1 := hw.deriv t ht a b (hsub a b e)
    have h2 := lly_delete hG hx hy (by omega) (hw.geodesic hG.connected h0 ht) e
    show HasDerivWithinAt (fun s => w s a b)
      (-lly (G.deleteEdges {s(x, y)}) (simpleWalk G) (w t) a b * w t a b) (Set.Ici 0) t
    rw [neg_mul, h2, ← neg_mul]
    exact h1
  obtain ⟨q, hq, hlim⟩ := geodesic_converges hT.connected hp ⟨z, x, ex⟩ hw'
    (isGeodesic_delete hG hx hy h0) hv
  -- the rescaled length of `x y` tends to zero
  have h1 : Tendsto (fun t => Real.exp (κ * t) * w t x y) atTop (𝓝 0) := by
    have h2 := ((triangle_collapse_paper hG.connected hx hy hz hw h0).2).mul
      ((hlim z x ex).add (hlim z y ey))
    rw [zero_mul] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have h3 := (add_pos (hw.pos t ht z x hzx) (hw.pos t ht z y hzy)).ne'
    show w t x y / (w t z x + w t z y) *
      (Real.exp (κ * t) * w t z x + Real.exp (κ * t) * w t z y) = Real.exp (κ * t) * w t x y
    rw [← mul_add, mul_left_comm, div_mul_cancel₀ _ h3]
  -- the limits of all rescaled lengths
  obtain ⟨r, hr⟩ : ∃ r : V → V → ℝ, ∀ a b, r a b = if s(a, b) = s(x, y) then 0 else q a b :=
    ⟨_, fun _ _ => rfl⟩
  have hr0 : r x y = 0 := by rw [hr x y, ite_eq_left rfl]
  have hr1 : ∀ a b, G.Adj a b → s(a, b) ≠ s(x, y) → 0 < r a b := fun a b e h2 => by
    rw [hr a b, ite_eq_right h2]
    exact hq.pos a b (del_adj e h2)
  have hrs : ∀ a b, r a b = r b a := fun a b => by
    rw [hr a b, hr b a, hq.symm a b, Sym2.eq_swap]
  have hrlim : ∀ a b, G.Adj a b →
      Tendsto (fun t => Real.exp (κ * t) * w t a b) atTop (𝓝 (r a b)) := fun a b e => by
    by_cases h2 : s(a, b) = s(x, y)
    · rcases Sym2.eq_iff.1 h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · rw [h3, h4, hr0]
        exact h1
      · rw [h3, h4, hrs y x, hr0]
        refine h1.congr' ?_
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        show Real.exp (κ * t) * w t x y = Real.exp (κ * t) * w t y x
        rw [hw.symm t ht x y]
    · rw [hr a b, ite_eq_right h2]
      exact hlim a b (del_adj e h2)
  have hS : 0 < edgeSum G r := by
    have h2 : ∀ a b, G.Adj a b → 0 ≤ r a b := fun a b e => by
      by_cases h3 : s(a, b) = s(x, y)
      · rw [hr a b, ite_eq_left h3]
      · exact (hr1 a b e h3).le
    have h3 := le_two_mul_edgeSum h2 hzx
    have h4 := hr1 z x hzx (mk_ne_left hzx.ne hzy.ne)
    linarith
  refine ⟨fun a b => r a b / edgeSum G r, fun a b => ?_, ?_, fun a b e h2 => ?_, fun a b e => ?_⟩
  · show r a b / edgeSum G r = r b a / edgeSum G r
    rw [hrs a b]
  · show r x y / edgeSum G r = 0
    rw [hr0, zero_div]
  · exact div_pos (hr1 a b e h2) hS
  · exact tendsto_normalized hS.ne' hrlim e

end LLYFlow
