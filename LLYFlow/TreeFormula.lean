/-
  The tree formula on the geodesic cone (Lemma 7.4). For an edge `x y` let `S_x` be the total length
  of the edges at `x`, and `τ = (2 w(x, y) - S_x) / d_x + (2 w(x, y) - S_y) / d_y`. If every edge is
  a shortest path, then `κ(x, y) w(x, y) ≥ τ`. Equality holds if and only if `x` and `y` have no
  common neighbour and `d(z, z') = w(x, z) + w(x, y) + w(y, z')` for all other neighbours `z` of `x`
  and `z'` of `y`. In particular it holds at every bridge.

  For a potential `f` with `f(x) = 0` and `f(y) = w(x, y)`, the difference `Δ f (x) - Δ f (y)` is
  `τ` plus nonnegative terms, one for each other neighbour of `x` and of `y`. So equality means that
  some potential has the extreme value at each of these neighbours. If the distances are as stated,
  the largest of the functions `w(x, y) + d(y, t) - d(t, ·)` is such a potential, where `t` is `y`
  or another neighbour of `y`.
-/
module

public import LLYFlow.FlowGlobal
public import LLYFlow.UnicyclicPosition

@[expose] public section

set_option linter.unusedSectionVars false

namespace LLYFlow

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w : V → V → ℝ} {x y : V}

section cone

/-- `w` lies in the geodesic cone: it gives positive lengths to the edges, and every edge is a
shortest path between its ends. -/
structure IsGeodesic (G : SimpleGraph V) (w : V → V → ℝ) : Prop where
  symm : ∀ x y, w x y = w y x
  pos : ∀ x y, G.Adj x y → 0 < w x y
  edge : ∀ x y, G.Adj x y → pathDist G w x y = w x y

theorem IsEinstein.isGeodesic {p : V → V → ℝ} {κ : ℝ} (h : IsEinstein G p w κ) :
    IsGeodesic G w :=
  ⟨h.symm, h.pos, fun x y e => (h.edge x y e).1⟩

/-- The distance to a vertex changes by at most the length of the edge along every edge. -/
theorem IsGeodesic.abs_dist_sub_le (h : IsGeodesic G w) (hconn : G.Preconnected) (o : V) {u v : V}
    (e : G.Adj u v) : |pathDist G w o u - pathDist G w o v| ≤ w u v := by
  have h1 := pathDist_triangle hconn h.pos o v u
  have h2 := pathDist_triangle hconn h.pos o u v
  rw [h.edge v u e.symm, h.symm v u] at h1
  rw [h.edge u v e] at h2
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem IsGeodesic.isCurv (h : IsGeodesic G w) (hconn : G.Preconnected) (p : V → V → ℝ)
    (e : G.Adj x y) : IsCurv (pathDist G w) p x y (lly G p w x y * w x y) := by
  have h1 := isCurv_lly hconn h.symm h.pos p x y
  rw [h.edge x y e] at h1
  exact h1

/-- An optimal potential for an edge. -/
theorem IsGeodesic.exists_potential (h : IsGeodesic G w) (hconn : G.Preconnected)
    (p : V → V → ℝ) (e : G.Adj x y) : ∃ f : V → ℝ, Lip (pathDist G w) f ∧ f x = 0 ∧
      f y = w x y ∧ lap p f x - lap p f y = lly G p w x y * w x y := by
  obtain ⟨⟨f, ⟨hf, hfx, hfy⟩, hk⟩, -⟩ := h.isCurv hconn p e
  exact ⟨f, hf, hfx, hfy.trans (h.edge x y e), hk⟩

/-- Every potential bounds the curvature from above. -/
theorem IsGeodesic.le_lap (h : IsGeodesic G w) (hconn : G.Preconnected) (p : V → V → ℝ)
    (e : G.Adj x y) {f : V → ℝ} (hf : Lip (pathDist G w) f) (hfx : f x = 0) (hfy : f y = w x y) :
    lly G p w x y * w x y ≤ lap p f x - lap p f y :=
  (h.isCurv hconn p e).2 ⟨f, ⟨hf, hfx, hfy.trans (h.edge x y e).symm⟩, rfl⟩

end cone

section potentials

variable {d : V → V → ℝ}

/-- McShane's extension: the largest of the functions `c(t) - d(t, ·)`, where `t` runs over a finite
set, is `1`-Lipschitz. -/
theorem exists_lip_max (hsymm : ∀ a b, d a b = d b a) (htri : ∀ a b c, d a c ≤ d a b + d b c)
    {T : Finset V} (hT : T.Nonempty) (c : V → ℝ) :
    ∃ F : V → ℝ, Lip d F ∧ (∀ v, ∀ t ∈ T, c t - d t v ≤ F v) ∧
      ∀ v r, (∀ t ∈ T, c t - d t v ≤ r) → F v ≤ r := by
  obtain ⟨F, hF⟩ : ∃ F : V → ℝ, ∀ v, F v = T.sup' hT fun t => c t - d t v := ⟨_, fun _ => rfl⟩
  have hlow : ∀ v, ∀ t ∈ T, c t - d t v ≤ F v := fun v t ht => by
    rw [hF v]
    exact Finset.le_sup' (fun t => c t - d t v) ht
  have hup : ∀ v r, (∀ t ∈ T, c t - d t v ≤ r) → F v ≤ r := fun v r h => by
    rw [hF v]
    exact Finset.sup'_le hT (fun t => c t - d t v) h
  have hstep : ∀ a b, F a ≤ F b + d a b := fun a b => hup a _ fun t ht => by
    have h1 := hlow b t ht
    have h2 := htri t a b
    linarith
  refine ⟨F, fun a b => ?_, hlow, hup⟩
  have h1 := hstep a b
  have h2 := hstep b a
  rw [hsymm b a] at h2
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- If `y` is the only neighbour of `x`, every way from `x` leads through `y`. -/
theorem le_dist_of_leaf (hconn : G.Preconnected) (hw : ∀ x y, G.Adj x y → 0 < w x y)
    (hx : ∀ v, G.Adj x v → v = y) {v : V} (hv : v ≠ x) :
    w x y + pathDist G w y v ≤ pathDist G w x v := by
  obtain ⟨q, hq⟩ := (isDist_pathDist hconn hw).attained x v
  rw [← hq]
  cases q with
  | nil => exact absurd rfl hv
  | @cons _ t _ e q =>
    have h1 : t = y := hx t e
    subst h1
    have h2 := pathDist_le hw q
    rw [len_cons]
    linarith

end potentials

section sums

variable {s : Finset V} {g : V → ℝ} {i j : V}

/-- If a sum of nonnegative terms is equal to one of them, the others vanish. -/
theorem eq_zero_of_sum_eq (hg : ∀ v ∈ s, 0 ≤ g v) (hi : i ∈ s) (h : ∑ v ∈ s, g v = g i) {v : V}
    (hv : v ∈ s) (hne : v ≠ i) : g v = 0 := by
  classical
  have h1 := Finset.add_sum_erase s g hi
  have h2 : ∑ v ∈ s.erase i, g v = 0 := by linarith
  have h3 : ∀ u ∈ s.erase i, 0 ≤ g u := fun u hu => hg u (Finset.mem_of_mem_erase hu)
  exact (Finset.sum_eq_zero_iff_of_nonneg h3).1 h2 v (Finset.mem_erase.2 ⟨hne, hv⟩)

/-- Two terms of a sum of nonnegative terms are together at most the sum. -/
theorem add_le_sum (hg : ∀ v ∈ s, 0 ≤ g v) (hi : i ∈ s) (hj : j ∈ s) (hij : j ≠ i) :
    g i + g j ≤ ∑ v ∈ s, g v := by
  classical
  have h1 := Finset.add_sum_erase s g hi
  have h2 : g j ≤ ∑ v ∈ s.erase i, g v :=
    Finset.single_le_sum (f := g) (fun v hv => hg v (Finset.mem_of_mem_erase hv))
      (Finset.mem_erase.2 ⟨hij, hj⟩)
  linarith

/-- A sum with at most two terms different from zero. -/
theorem sum_eq_add_of_zero (hi : i ∈ s) (hj : j ∈ s) (hij : j ≠ i)
    (h0 : ∀ v ∈ s, v ≠ i → v ≠ j → g v = 0) : ∑ v ∈ s, g v = g i + g j := by
  classical
  have h1 := Finset.add_sum_erase s g hi
  have h2 : ∑ v ∈ s.erase i, g v = g j :=
    Finset.sum_eq_single_of_mem (f := g) j (Finset.mem_erase.2 ⟨hij, hj⟩) fun v hv hne =>
      h0 v (Finset.mem_of_mem_erase hv) (Finset.mem_erase.1 hv).1 hne
  linarith

end sums

section formula

variable [DecidableRel G.Adj]

/-- The total length `S_x` of the edges at `x`. -/
noncomputable def starLen (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → V → ℝ) (x : V) : ℝ :=
  ∑ v ∈ G.neighborFinset x, w x v

/-- The right-hand side `τ` of the tree formula at the edge `x y`. With the Ricci matrix `R_G` it is
`-(R_G w)(x, y)`. -/
noncomputable def treeRate (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → V → ℝ)
    (x y : V) : ℝ :=
  (2 * w x y - starLen G w x) / G.degree x + (2 * w x y - starLen G w y) / G.degree y

theorem lap_neighbors (f : V → ℝ) (x : V) :
    lap (simpleWalk G) f x = (∑ v ∈ G.neighborFinset x, (f v - f x)) / G.degree x := by
  classical
  rw [lap_simpleWalk f x (G.neighborFinset x) fun v => by rw [SimpleGraph.mem_neighborFinset],
    SimpleGraph.card_neighborFinset_eq_degree]

/-- The difference of the Laplacians at `x` and `y` is `τ` plus two sums that measure how far the
values of `f` at the neighbours are from the extreme ones. The term `2 w(x, y)` belongs to `y` in
the first sum and to `x` in the second one. -/
theorem lap_sub_eq {f : V → ℝ} (hx : f x = 0) (hy : f y = w x y) :
    lap (simpleWalk G) f x - lap (simpleWalk G) f y = treeRate G w x y +
      (∑ v ∈ G.neighborFinset x, (f v + w x v) - 2 * w x y) / G.degree x +
      (∑ v ∈ G.neighborFinset y, (w x y + w y v - f v) - 2 * w x y) / G.degree y := by
  have h1 : ∑ v ∈ G.neighborFinset x, (f v - f x) =
      ∑ v ∈ G.neighborFinset x, (f v + w x v) - starLen G w x := by
    unfold starLen
    rw [hx, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  have h2 : ∑ v ∈ G.neighborFinset y, (f v - f y) =
      starLen G w y - ∑ v ∈ G.neighborFinset y, (w x y + w y v - f v) := by
    unfold starLen
    rw [hy, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [lap_neighbors f x, lap_neighbors f y, h1, h2]
  unfold treeRate
  ring

/-- At the neighbours of `x`, a potential with `f(x) = 0` is at least minus the length of the
edge. -/
theorem IsGeodesic.sum_left (h : IsGeodesic G w) (e : G.Adj x y) {f : V → ℝ}
    (hf : Lip (pathDist G w) f) (hx : f x = 0) (hy : f y = w x y) :
    (∀ v ∈ G.neighborFinset x, 0 ≤ f v + w x v) ∧
      2 * w x y ≤ ∑ v ∈ G.neighborFinset x, (f v + w x v) := by
  have h1 : ∀ v ∈ G.neighborFinset x, 0 ≤ f v + w x v := fun v hv => by
    have h2 := (abs_le.1 (Lip.edge h.pos hf ((G.mem_neighborFinset x v).1 hv))).2
    rw [hx] at h2
    linarith
  refine ⟨h1, ?_⟩
  have h2 : f y + w x y ≤ ∑ v ∈ G.neighborFinset x, (f v + w x v) :=
    Finset.single_le_sum (f := fun v => f v + w x v) h1 ((G.mem_neighborFinset x y).2 e)
  rw [hy] at h2
  linarith

/-- At the neighbours of `y`, a potential with `f(y) = w(x, y)` is at most `w(x, y)` plus the length
of the edge. -/
theorem IsGeodesic.sum_right (h : IsGeodesic G w) (e : G.Adj x y) {f : V → ℝ}
    (hf : Lip (pathDist G w) f) (hx : f x = 0) (hy : f y = w x y) :
    (∀ v ∈ G.neighborFinset y, 0 ≤ w x y + w y v - f v) ∧
      2 * w x y ≤ ∑ v ∈ G.neighborFinset y, (w x y + w y v - f v) := by
  have h1 : ∀ v ∈ G.neighborFinset y, 0 ≤ w x y + w y v - f v := fun v hv => by
    have h2 := (abs_le.1 (Lip.edge h.pos hf ((G.mem_neighborFinset y v).1 hv))).1
    rw [hy] at h2
    linarith
  refine ⟨h1, ?_⟩
  have h2 : w x y + w y x - f x ≤ ∑ v ∈ G.neighborFinset y, (w x y + w y v - f v) :=
    Finset.single_le_sum (f := fun v => w x y + w y v - f v) h1
      ((G.mem_neighborFinset y x).2 e.symm)
  rw [hx, h.symm y x] at h2
  linarith

/-- **Lemma 7.4**, the inequality: on the geodesic cone, `κ(x, y) w(x, y) ≥ τ` for every edge. In
terms of the Ricci matrix, `K(w) ≥ -R_G w`. -/
theorem tree_formula_le_paper (hconn : G.Preconnected) (h : IsGeodesic G w) (e : G.Adj x y) :
    treeRate G w x y ≤ lly G (simpleWalk G) w x y * w x y := by
  obtain ⟨f, hf, hfx, hfy, hk⟩ := h.exists_potential hconn (simpleWalk G) e
  have h1 : 0 ≤ (∑ v ∈ G.neighborFinset x, (f v + w x v) - 2 * w x y) / (G.degree x : ℝ) :=
    div_nonneg (sub_nonneg.2 (h.sum_left e hf hfx hfy).2) (Nat.cast_nonneg _)
  have h2 : 0 ≤ (∑ v ∈ G.neighborFinset y, (w x y + w y v - f v) - 2 * w x y) /
      (G.degree y : ℝ) :=
    div_nonneg (sub_nonneg.2 (h.sum_right e hf hfx hfy).2) (Nat.cast_nonneg _)
  rw [← hk, lap_sub_eq (f := f) hfx hfy, add_assoc]
  exact le_add_of_nonneg_right (add_nonneg h1 h2)

/-- If the tree formula holds at the edge `x y`, some potential has the extreme values at all
neighbours of `x` and `y`. -/
theorem IsGeodesic.exists_extreme (h : IsGeodesic G w) (hconn : G.Preconnected) (e : G.Adj x y)
    (heq : lly G (simpleWalk G) w x y * w x y = treeRate G w x y) :
    ∃ f : V → ℝ, Lip (pathDist G w) f ∧ (∀ v, G.Adj x v → v ≠ y → f v = -w x v) ∧
      ∀ v, G.Adj y v → v ≠ x → f v = w x y + w y v := by
  obtain ⟨f, hf, hfx, hfy, hk⟩ := h.exists_potential hconn (simpleWalk G) e
  obtain ⟨n1, l1⟩ := h.sum_left e hf hfx hfy
  obtain ⟨n2, l2⟩ := h.sum_right e hf hfx hfy
  rw [heq, lap_sub_eq (f := f) hfx hfy] at hk
  have dx : (0 : ℝ) < G.degree x := Nat.cast_pos.2 ((G.degree_pos_iff_exists_adj x).2 ⟨y, e⟩)
  have dy : (0 : ℝ) < G.degree y :=
    Nat.cast_pos.2 ((G.degree_pos_iff_exists_adj y).2 ⟨x, e.symm⟩)
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = ∑ v ∈ G.neighborFinset x, (f v + w x v) - 2 * w x y := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = ∑ v ∈ G.neighborFinset y, (w x y + w y v - f v) - 2 * w x y :=
    ⟨_, rfl⟩
  rw [← hA, ← hB] at hk
  have hA0 : 0 ≤ A := by
    rw [hA]
    exact sub_nonneg.2 l1
  have hB0 : 0 ≤ B := by
    rw [hB]
    exact sub_nonneg.2 l2
  have h1 : 0 ≤ A / (G.degree x : ℝ) := div_nonneg hA0 dx.le
  have h2 : 0 ≤ B / (G.degree y : ℝ) := div_nonneg hB0 dy.le
  have h3 : A / (G.degree x : ℝ) = 0 := by linarith
  have h4 : B / (G.degree y : ℝ) = 0 := by linarith
  have h5 : A = 0 := (div_eq_zero_iff.1 h3).resolve_right dx.ne'
  have h6 : B = 0 := (div_eq_zero_iff.1 h4).resolve_right dy.ne'
  rw [hA] at h5
  rw [hB] at h6
  have s1 : ∑ v ∈ G.neighborFinset x, (f v + w x v) = f y + w x y := by
    rw [hfy]
    linarith
  have s2 : ∑ v ∈ G.neighborFinset y, (w x y + w y v - f v) = w x y + w y x - f x := by
    rw [hfx, h.symm y x]
    linarith
  refine ⟨f, hf, fun v hv hne => ?_, fun v hv hne => ?_⟩
  · have h7 : f v + w x v = 0 := eq_zero_of_sum_eq (g := fun v => f v + w x v) n1
      ((G.mem_neighborFinset x y).2 e) s1 ((G.mem_neighborFinset x v).2 hv) hne
    linarith
  · have h7 : w x y + w y v - f v = 0 := eq_zero_of_sum_eq (g := fun v => w x y + w y v - f v) n2
      ((G.mem_neighborFinset y x).2 e.symm) s2 ((G.mem_neighborFinset y v).2 hv) hne
    linarith

/-- Conversely, a potential with the extreme values shows that the tree formula holds. -/
theorem tree_formula_of_potential (hconn : G.Preconnected) (h : IsGeodesic G w) (e : G.Adj x y)
    {F : V → ℝ} (hF : Lip (pathDist G w) F) (hFx : F x = 0) (hFy : F y = w x y)
    (h1 : ∀ z, G.Adj x z → z ≠ y → F z = -w x z)
    (h2 : ∀ z, G.Adj y z → z ≠ x → F z = w x y + w y z) :
    lly G (simpleWalk G) w x y * w x y = treeRate G w x y := by
  have s1 : ∑ v ∈ G.neighborFinset x, (F v + w x v) = F y + w x y :=
    Finset.sum_eq_single_of_mem (f := fun v => F v + w x v) y ((G.mem_neighborFinset x y).2 e)
      fun v hv hne => by
        show F v + w x v = 0
        rw [h1 v ((G.mem_neighborFinset x v).1 hv) hne]
        ring
  have s2 : ∑ v ∈ G.neighborFinset y, (w x y + w y v - F v) = w x y + w y x - F x :=
    Finset.sum_eq_single_of_mem (f := fun v => w x y + w y v - F v) x
      ((G.mem_neighborFinset y x).2 e.symm) fun v hv hne => by
        show w x y + w y v - F v = 0
        rw [h2 v ((G.mem_neighborFinset y v).1 hv) hne]
        ring
  have h3 := h.le_lap hconn (simpleWalk G) e hF hFx hFy
  have h4 : F y + w x y - 2 * w x y = 0 := by
    rw [hFy]
    ring
  have h5 : w x y + w y x - F x - 2 * w x y = 0 := by
    rw [hFx, h.symm y x]
    ring
  rw [lap_sub_eq (f := F) hFx hFy, s1, s2, h4, h5, zero_div, zero_div, add_zero, add_zero] at h3
  exact le_antisymm h3 (tree_formula_le_paper hconn h e)

/-- **Lemma 7.4**, the case of equality. On the geodesic cone the tree formula holds at the edge
`x y` if and only if `x` and `y` have no common neighbour and
`d(z, z') = w(x, z) + w(x, y) + w(y, z')` for all neighbours `z ≠ y` of `x` and `z' ≠ x` of `y`. -/
theorem tree_formula_iff_paper (hconn : G.Preconnected) (h : IsGeodesic G w) (e : G.Adj x y) :
    lly G (simpleWalk G) w x y * w x y = treeRate G w x y ↔
      (∀ v, ¬(G.Adj x v ∧ G.Adj y v)) ∧ ∀ z z', G.Adj x z → z ≠ y → G.Adj y z' → z' ≠ x →
        pathDist G w z z' = w x z + w x y + w y z' := by
  classical
  have hcomm := pathDist_comm hconn h.symm h.pos
  have htri := pathDist_triangle hconn h.pos
  have hself : ∀ a, pathDist G w a a = 0 := pathDist_self h.pos
  constructor
  · intro heq
    obtain ⟨f, hf, f1, f2⟩ := h.exists_extreme hconn e heq
    refine ⟨fun v hv => ?_, fun z z' hz hzy hz' hzx => le_antisymm ?_ ?_⟩
    · have a1 := f1 v hv.1 hv.2.ne'
      have a2 := f2 v hv.2 hv.1.ne'
      have a3 := h.pos x v hv.1
      have a4 := h.pos y v hv.2
      have a5 := h.pos x y e
      linarith
    · have a1 := htri z x z'
      have a2 := htri x y z'
      have a3 := h.edge z x hz.symm
      have a4 := h.symm z x
      have a5 := h.edge x y e
      have a6 := h.edge y z' hz'
      linarith
    · have a1 := hf.le' z z'
      have a2 := f1 z hz hzy
      have a3 := f2 z' hz' hzx
      linarith
  · rintro ⟨-, hd⟩
    -- the two distances that the condition does not name
    have d1 : ∀ z', G.Adj y z' → z' ≠ x → w x y + w y z' ≤ pathDist G w x z' :=
      fun z' hz' hne => by
        have a0 := h.edge y z' hz'
        by_cases hz : ∃ z, G.Adj x z ∧ z ≠ y
        · obtain ⟨z, a1, a2⟩ := hz
          have a3 := hd z z' a1 a2 hz' hne
          have a4 := htri z x z'
          have a5 := h.edge z x a1.symm
          have a6 := h.symm z x
          linarith
        · have a1 : w x y + pathDist G w y z' ≤ pathDist G w x z' :=
            le_dist_of_leaf hconn h.pos (fun v hv => by
              by_contra a2
              exact hz ⟨v, hv, a2⟩) hne
          linarith
    have d2 : ∀ z, G.Adj x z → z ≠ y → w x y + w x z ≤ pathDist G w y z := fun z hz hne => by
      have a0 := h.edge x z hz
      by_cases hz' : ∃ z', G.Adj y z' ∧ z' ≠ x
      · obtain ⟨z', a1, a2⟩ := hz'
        have a3 := hd z z' hz hne a1 a2
        have a4 := htri z y z'
        have a5 := h.edge y z' a1
        have a6 := hcomm z y
        linarith
      · have a1 : w y x + pathDist G w x z ≤ pathDist G w y z :=
          le_dist_of_leaf hconn h.pos (fun v hv => by
            by_contra a2
            exact hz' ⟨v, hv, a2⟩) hne
        have a2 := h.symm y x
        linarith
    -- the potential
    have hT : ∀ t, t ∈ insert y ((G.neighborFinset y).erase x) ↔ t = y ∨ t ≠ x ∧ G.Adj y t :=
      fun t => by rw [Finset.mem_insert, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
    obtain ⟨F, hF, hlow', hup'⟩ := exists_lip_max (d := pathDist G w) hcomm htri
      (T := insert y ((G.neighborFinset y).erase x)) ⟨y, (hT y).2 (Or.inl rfl)⟩
      fun t => w x y + pathDist G w y t
    have hlow : ∀ v t, (t = y ∨ t ≠ x ∧ G.Adj y t) →
        w x y + pathDist G w y t - pathDist G w t v ≤ F v := fun v t ht =>
      hlow' v t ((hT t).2 ht)
    have hup : ∀ v r, (∀ t, (t = y ∨ t ≠ x ∧ G.Adj y t) →
        w x y + pathDist G w y t - pathDist G w t v ≤ r) → F v ≤ r := fun v r hr =>
      hup' v r fun t ht => hr t ((hT t).1 ht)
    have b0 : pathDist G w y y = 0 := hself y
    have b1 : pathDist G w y x = w x y := (h.edge y x e.symm).trans (h.symm y x)
    have hFy : F y = w x y := by
      refine le_antisymm (hup y (w x y) fun t _ => ?_) ?_
      · have a1 := hcomm y t
        linarith
      · have a1 := hlow y y (Or.inl rfl)
        linarith
    have hFx : F x = 0 := by
      refine le_antisymm (hup x 0 fun t ht => ?_) ?_
      · rcases ht with ht | ⟨h3, h4⟩
        · rw [ht]
          linarith
        · have a1 := d1 t h4 h3
          have a2 := hcomm t x
          have a3 := h.edge y t h4
          linarith
      · have a1 := hlow x y (Or.inl rfl)
        linarith
    refine tree_formula_of_potential hconn h e hF hFx hFy (fun z hz hne => ?_) fun z hz hne => ?_
    · refine le_antisymm (hup z (-w x z) fun t ht => ?_) ?_
      · rcases ht with ht | ⟨h3, h4⟩
        · have a1 := d2 z hz hne
          rw [ht]
          linarith
        · have a1 := hd z t hz hne h4 h3
          have a2 := hcomm t z
          have a3 := h.edge y t h4
          linarith
      · have a1 := hlow z y (Or.inl rfl)
        have a2 := htri y x z
        have a3 := h.edge x z hz
        linarith
    · refine le_antisymm (hup z (w x y + w y z) fun t _ => ?_) ?_
      · have a1 := htri y z t
        have a2 := hcomm z t
        have a3 := h.edge y z hz
        linarith
      · have a1 := hlow z z (Or.inr ⟨hne, hz⟩)
        have a2 := h.edge y z hz
        have a3 := hself z
        linarith

/-- **Lemma 7.4**, the last assertion: on the geodesic cone the tree formula holds at every
bridge. -/
theorem tree_formula_bridge_paper (hconn : G.Preconnected) (h : IsGeodesic G w) (e : G.Adj x y)
    (hbr : ¬(G.deleteEdges {s(x, y)}).Reachable x y) :
    lly G (simpleWalk G) w x y * w x y = treeRate G w x y := by
  classical
  -- the part of the graph at `y`
  obtain ⟨B, hBx, hBy, hB⟩ := exists_branch hbr
  have hself : ∀ a, pathDist G w a a = 0 := pathDist_self h.pos
  obtain ⟨F, hF1, hF2⟩ : ∃ F : V → ℝ, (∀ v, B v → F v = w x y + pathDist G w y v) ∧
      ∀ v, ¬B v → F v = -pathDist G w x v :=
    ⟨fun v => if B v then w x y + pathDist G w y v else -pathDist G w x v,
      fun v hv => by simp [hv], fun v hv => by simp [hv]⟩
  have hFx : F x = 0 := by rw [hF2 x hBx, hself, neg_zero]
  have hFy : F y = w x y := by rw [hF1 y hBy, hself, add_zero]
  have hcross : ∀ u v, G.Adj u v → B u → ¬B v → |F u - F v| ≤ w u v := fun u v e' hu hv => by
    obtain ⟨h1, h2⟩ := hB u v e' hu hv
    rw [h1, h2, hFx, hFy, sub_zero, abs_of_pos (h.pos x y e), h.symm y x]
  have hFL : EdgeLip G w F := fun u v e' => by
    by_cases hu : B u <;> by_cases hv : B v
    · have h1 : w x y + pathDist G w y u - (w x y + pathDist G w y v) =
          pathDist G w y u - pathDist G w y v := by ring
      rw [hF1 u hu, hF1 v hv, h1]
      exact h.abs_dist_sub_le hconn y e'
    · exact hcross u v e' hu hv
    · rw [abs_sub_comm, h.symm u v]
      exact hcross v u e'.symm hv hu
    · have h1 : -pathDist G w x u - -pathDist G w x v =
          -(pathDist G w x u - pathDist G w x v) := by ring
      rw [hF2 u hu, hF2 v hv, h1, abs_neg]
      exact h.abs_dist_sub_le hconn x e'
  refine tree_formula_of_potential hconn h e (hFL.lip hconn) hFx hFy (fun z hz hne => ?_)
    fun z hz hne => ?_
  · have h1 : ¬B z := fun h2 => hne (hB z x hz.symm h2 hBx).1
    rw [hF2 z h1, h.edge x z hz]
  · have h1 : B z := by
      by_contra h2
      exact hne (hB y z hz hBy h2).2
    rw [hF1 z h1, h.edge y z hz]

end formula

end LLYFlow
