/-
  The collapse on a triangle with trees attached at exactly one vertex (Theorem 7.3, the case
  `(g, k) = (3, 1)`).

  Let `x` and `y` be the vertices of the triangle of degree two, and `z` the third one. In the
  geodesic cone the edge `x y` has the curvature `3/2`, so its length is `e^{-3t/2}` times the
  initial one. The potential `± d(z, ·)`, with the sign `+` at `x` and `y`, shows that the sum of
  the lengths of `z x` and `z y` decays at most like `e^{-7t/6}`. So the edge `x y` collapses.
-/
module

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

end LLYFlow
