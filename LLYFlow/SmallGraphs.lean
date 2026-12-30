/-
  The flow on two small graphs: Theorem 7.11 (b), the four-cycle, and Theorem 7.12, the triangle
  with a pendant leaf (Corollary E (c) and (d)).

  In the geodesic cone the curvature of these graphs is linear in the lengths. The sums below are
  coordinates in which the linear equations decouple, so each of them is an exponential function.
  The file also lists the Einstein metrics on the four-cycle, and it computes the limits of the
  curvature on the triangle with a leaf.

  The last section computes the total length of both graphs and derives the limits of the normalized
  lengths, as they are stated in the paper.
-/
module

public import LLYFlow.Rates
public import LLYFlow.Sun

@[expose] public section

set_option linter.unusedSectionVars false

open Filter Topology

namespace LLYFlow

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- The solution of `x' = C x`. -/
theorem eq_exp_of_deriv {x : ℝ → ℝ} {C s t : ℝ} (hst : s ≤ t)
    (h : ∀ r ∈ Set.Icc s t, HasDerivWithinAt x (C * x r) (Set.Icc s t) r) :
    x t = Real.exp (C * (t - s)) * x s := by
  have h1 := exp_mul_le (x' := fun r => C * x r) (C := C) hst h fun r _ => le_rfl
  have h2 := exp_mul_le (x := fun r => -x r) (x' := fun r => -(C * x r)) (C := C) hst
    (fun r hr => (h r hr).fun_neg) fun r _ => by
      show C * -x r ≤ -(C * x r)
      rw [mul_neg]
  have h3 : Real.exp (C * (t - s)) * -x s ≤ -x t := h2
  linarith

variable [DecidableRel G.Adj]

/-- The derivative of the length of an edge, on an interval that starts at `0`. -/
theorem IsSolution.deriv_Icc {w : ℝ → V → V → ℝ} (hw : IsSolution G (simpleWalk G) w) {t r : ℝ}
    (hr : r ∈ Set.Icc 0 t) {a b : V} (e : G.Adj a b) :
    HasDerivWithinAt (fun s => w s a b) (-(lly G (simpleWalk G) (w r) a b * w r a b))
      (Set.Icc 0 t) r := by
  have h1 : HasDerivWithinAt (fun s => w s a b) (-lly G (simpleWalk G) (w r) a b * w r a b)
      (Set.Ici 0) r := hw.deriv r (Set.mem_Ici.2 hr.1) a b e
  rw [neg_mul] at h1
  exact h1.mono fun z hz => Set.mem_Ici.2 hz.1

section square

variable {a b c d : V}

theorem starLen_two {x y z : V} (h : ∀ v, G.Adj x v ↔ v = y ∨ v = z) (hyz : y ≠ z)
    (w : V → V → ℝ) : starLen G w x = w x y + w x z := by
  classical
  have h1 : G.neighborFinset x = {y, z} := Finset.ext fun v => by
    rw [SimpleGraph.mem_neighborFinset, h v, Finset.mem_insert, Finset.mem_singleton]
  unfold starLen
  rw [h1, Finset.sum_pair hyz]

/-- The curvature of an edge of the four-cycle `a b c d` in the geodesic cone. -/
theorem square_curvature (hG : IsUnicyclic G) (hac : a ≠ c) (hbd : b ≠ d)
    (ha : ∀ v, G.Adj a v ↔ v = b ∨ v = d) (hb : ∀ v, G.Adj b v ↔ v = a ∨ v = c)
    (hc : ∀ v, G.Adj c v ↔ v = b ∨ v = d) (hd : ∀ v, G.Adj d v ↔ v = a ∨ v = c)
    {w : V → V → ℝ} (h : IsGeodesic G w) :
    lly G (simpleWalk G) w a b * w a b = (3 * w a b - w c d) / 2 := by
  have hab : G.Adj a b := (ha b).2 (Or.inl rfl)
  have hbc : G.Adj b c := (hb c).2 (Or.inr rfl)
  have hcd : G.Adj c d := (hc d).2 (Or.inr rfl)
  have hda : G.Adj d a := (hd a).2 (Or.inl rfl)
  have c1 : OnCycle G a b := onCycle_of_square hab hbc hcd hda hac hbd
  have c2 : OnCycle G b c := onCycle_of_square hbc hcd hda hab hbd hac.symm
  have c4 : OnCycle G d a := onCycle_of_square hda hab hbc hcd hbd.symm hac
  have h1 := cycle_curvature_paper hG h c4 c1 c2 hbd.symm hac
    ((degree_eq_two ha hbd).trans (degree_eq_two hb hac).symm)
  rw [h.edge d c hcd.symm, starLen_two ha hbd w, starLen_two hb hac w, degree_eq_two ha hbd] at h1
  rw [h1, h.symm d c, h.symm d a, h.symm b a]
  push_cast
  ring

/-- **Theorem 7.11 (b)** (Corollary E (c)). Let `G` be the four-cycle `a b c d`, and let the initial
lengths lie in the geodesic cone. With `s = w(a, b) + w(c, d)` and `δ = w(a, b) - w(c, d)` at the
time `0`, the length of the edge `a b` is `(e^{-t} s + e^{-2t} δ) / 2`. By symmetry this covers all
four edges. So the sums over the two pairs of opposite edges decay like `e^{-t}`, their ratio is
conserved, and the normalized lengths converge at the rate `1`. -/
theorem square_flow_paper (hG : IsUnicyclic G) (hac : a ≠ c) (hbd : b ≠ d)
    (ha : ∀ v, G.Adj a v ↔ v = b ∨ v = d) (hb : ∀ v, G.Adj b v ↔ v = a ∨ v = c)
    (hc : ∀ v, G.Adj c v ↔ v = b ∨ v = d) (hd : ∀ v, G.Adj d v ↔ v = a ∨ v = c)
    {w : ℝ → V → V → ℝ} (hw : IsSolution G (simpleWalk G) w) (h0 : IsGeodesic G (w 0)) {t : ℝ}
    (ht : 0 ≤ t) :
    w t a b + w t c d = Real.exp (-t) * (w 0 a b + w 0 c d) ∧
      w t a b = (Real.exp (-t) * (w 0 a b + w 0 c d) +
        Real.exp (-2 * t) * (w 0 a b - w 0 c d)) / 2 := by
  have hab : G.Adj a b := (ha b).2 (Or.inl rfl)
  have hcd : G.Adj c d := (hc d).2 (Or.inr rfl)
  have key : ∀ r : ℝ, r ∈ Set.Icc 0 t →
      HasDerivWithinAt (fun s => w s a b) (-((3 * w r a b - w r c d) / 2)) (Set.Icc 0 t) r ∧
      HasDerivWithinAt (fun s => w s c d) (-((3 * w r c d - w r a b) / 2)) (Set.Icc 0 t) r :=
    fun r hr => by
      have hg := hw.geodesic hG.connected h0 hr.1
      have h1 := hw.deriv_Icc hr hab
      have h2 := hw.deriv_Icc hr hcd
      rw [square_curvature hG hac hbd ha hb hc hd hg] at h1
      rw [square_curvature hG hac.symm hbd.symm (fun v => (hc v).trans or_comm)
        (fun v => (hd v).trans or_comm) (fun v => (ha v).trans or_comm)
        (fun v => (hb v).trans or_comm) hg] at h2
      exact ⟨h1, h2⟩
  have hs := eq_exp_of_deriv (x := fun s => w s a b + w s c d) (C := -1) ht fun r hr => by
    have h1 := (key r hr).1.fun_add (key r hr).2
    have h2 : -((3 * w r a b - w r c d) / 2) + -((3 * w r c d - w r a b) / 2) =
        -1 * (w r a b + w r c d) := by ring
    rw [h2] at h1
    exact h1
  have hδ := eq_exp_of_deriv (x := fun s => w s a b - w s c d) (C := -2) ht fun r hr => by
    have h1 := (key r hr).1.fun_sub (key r hr).2
    have h2 : -((3 * w r a b - w r c d) / 2) - -((3 * w r c d - w r a b) / 2) =
        -2 * (w r a b - w r c d) := by ring
    rw [h2] at h1
    exact h1
  have e1 : (-1 : ℝ) * (t - 0) = -t := by ring
  have e2 : (-2 : ℝ) * (t - 0) = -2 * t := by ring
  rw [e1] at hs
  rw [e2] at hδ
  have hs' : w t a b + w t c d = Real.exp (-t) * (w 0 a b + w 0 c d) := hs
  have hδ' : w t a b - w t c d = Real.exp (-2 * t) * (w 0 a b - w 0 c d) := hδ
  exact ⟨hs', by linarith⟩

/-- A symmetric relation holds for all edges of the four-cycle `a b c d` if it holds for `a b`,
`b c`, `c d` and `d a`. -/
theorem forall_square (hG : G.Connected) (ha : ∀ v, G.Adj a v ↔ v = b ∨ v = d)
    (hb : ∀ v, G.Adj b v ↔ v = a ∨ v = c) (hc : ∀ v, G.Adj c v ↔ v = b ∨ v = d)
    (hd : ∀ v, G.Adj d v ↔ v = a ∨ v = c) {P : V → V → Prop} (hP : ∀ x y, P x y → P y x)
    (h1 : P a b) (h2 : P b c) (h3 : P c d) (h4 : P d a) (x y : V) (e : G.Adj x y) : P x y := by
  rcases mem_square hG ha hb hc hd x with h | h | h | h
  · rw [h] at e ⊢
    rcases (ha y).1 e with h' | h'
    · rw [h']
      exact h1
    · rw [h']
      exact hP d a h4
  · rw [h] at e ⊢
    rcases (hb y).1 e with h' | h'
    · rw [h']
      exact hP a b h1
    · rw [h']
      exact h2
  · rw [h] at e ⊢
    rcases (hc y).1 e with h' | h'
    · rw [h']
      exact hP b c h2
    · rw [h']
      exact h3
  · rw [h] at e ⊢
    rcases (hd y).1 e with h' | h'
    · rw [h']
      exact h4
    · rw [h']
      exact hP c d h3

/-- If the opposite edges `a b` and `c d` of the four-cycle `a b c d` have the same length, then
`a b` is geodesic and has the curvature `1`. -/
theorem edgeEinstein_square_of_eq (hG : G.Connected) (hac : a ≠ c) (hbd : b ≠ d)
    (ha : ∀ v, G.Adj a v ↔ v = b ∨ v = d) (hb : ∀ v, G.Adj b v ↔ v = a ∨ v = c)
    (hc : ∀ v, G.Adj c v ↔ v = b ∨ v = d) (hd : ∀ v, G.Adj d v ↔ v = a ∨ v = c)
    {w : V → V → ℝ} (h : IsLength G w) (hw : w a b = w c d) :
    EdgeEinstein G w (simpleWalk G) 1 a b := by
  classical
  have hab : G.Adj a b := (ha b).2 (Or.inl rfl)
  have hbc : G.Adj b c := (hb c).2 (Or.inr rfl)
  have hcd : G.Adj c d := (hc d).2 (Or.inr rfl)
  have hda : G.Adj d a := (hd a).2 (Or.inl rfl)
  have hval : ∀ f : V → ℝ, lap (simpleWalk G) f a - lap (simpleWalk G) f b =
      (3 * (f b - f a) + f d - f c) / 2 := fun f => by
    rw [lap_two f ha hbd, lap_two f hb hac]
    ring
  -- the potential that is attained
  obtain ⟨F, hF⟩ : ∃ F : V → ℝ, ∀ v, F v = if v = b ∨ v = c then w a b else 0 :=
    ⟨_, fun _ => rfl⟩
  have Fa : F a = 0 := by rw [hF a, ite_eq_right (not_or.2 ⟨hab.ne, hac⟩)]
  have Fb : F b = w a b := by rw [hF b, ite_eq_left (Or.inl rfl)]
  have Fc : F c = w a b := by rw [hF c, ite_eq_left (Or.inr rfl)]
  have Fd : F d = 0 := by rw [hF d, ite_eq_right (not_or.2 ⟨hbd.symm, hcd.ne'⟩)]
  have habs : |w a b| ≤ w a b := (abs_of_pos (h.pos a b hab)).le
  have hLip : EdgeLip G w F := by
    refine forall_square hG ha hb hc hd (P := fun x y => |F x - F y| ≤ w x y)
      (fun x y h' => ?_) ?_ ?_ ?_ ?_
    · show |F y - F x| ≤ w y x
      rw [abs_sub_comm, h.symm y x]
      exact h'
    · show |F a - F b| ≤ w a b
      rw [Fa, Fb, zero_sub, abs_neg]
      exact habs
    · show |F b - F c| ≤ w b c
      rw [Fb, Fc, sub_self, abs_zero]
      exact (h.pos b c hbc).le
    · show |F c - F d| ≤ w c d
      rw [Fc, Fd, sub_zero, ← hw]
      exact habs
    · show |F d - F a| ≤ w d a
      rw [Fd, Fa, sub_self, abs_zero]
      exact (h.pos d a hda).le
  refine edgeEinstein_of hG.preconnected h.pos hab hLip Fa Fb ?_ fun f hf fa fb => ?_
  · rw [hval F, Fa, Fb, Fc, Fd]
    ring
  · have h1 := (abs_le.1 (Lip.edge h.pos hf hcd)).2
    rw [hval f, fa, fb]
    linarith

/-- **Theorem 7.11 (b)**, the Einstein metrics on the four-cycle `a b c d`. Lengths are a geodesic
Einstein metric if and only if opposite edges have the same length. The constant is then `1`. -/
theorem square_einstein_iff_paper (hG : IsUnicyclic G) (hac : a ≠ c) (hbd : b ≠ d)
    (ha : ∀ v, G.Adj a v ↔ v = b ∨ v = d) (hb : ∀ v, G.Adj b v ↔ v = a ∨ v = c)
    (hc : ∀ v, G.Adj c v ↔ v = b ∨ v = d) (hd : ∀ v, G.Adj d v ↔ v = a ∨ v = c)
    {w : V → V → ℝ} (h : IsLength G w) {κ : ℝ} :
    IsEinstein G (simpleWalk G) w κ ↔ κ = 1 ∧ w a b = w c d ∧ w b c = w d a := by
  have hconn := hG.connected.preconnected
  have ha' : ∀ v, G.Adj a v ↔ v = d ∨ v = b := fun v => (ha v).trans or_comm
  have hb' : ∀ v, G.Adj b v ↔ v = c ∨ v = a := fun v => (hb v).trans or_comm
  have hc' : ∀ v, G.Adj c v ↔ v = d ∨ v = b := fun v => (hc v).trans or_comm
  have hd' : ∀ v, G.Adj d v ↔ v = c ∨ v = a := fun v => (hd v).trans or_comm
  constructor
  · intro hE
    have hab : G.Adj a b := (ha b).2 (Or.inl rfl)
    have hbc : G.Adj b c := (hb c).2 (Or.inr rfl)
    have hcd : G.Adj c d := (hc d).2 (Or.inr rfl)
    have hκ := (hE.isEinsteinMetric hconn).curv
    have h1 := square_curvature hG hac hbd ha hb hc hd hE.isGeodesic
    have h2 := square_curvature hG hbd hac.symm hb' hc hd' ha hE.isGeodesic
    have h3 := square_curvature hG hac.symm hbd.symm hc' hd' ha' hb' hE.isGeodesic
    rw [hκ a b hab] at h1
    rw [hκ b c hbc] at h2
    rw [hκ c d hcd] at h3
    -- the sum over two opposite edges gives the constant
    have h4 : κ = 1 := by
      refine mul_right_cancel₀ (add_pos (h.pos a b hab) (h.pos c d hcd)).ne' ?_
      linarith
    rw [h4] at h1 h2
    exact ⟨h4, by linarith, by linarith⟩
  · rintro ⟨rfl, h1, h2⟩
    refine ⟨h.symm, h.pos, forall_square hG.connected ha hb hc hd
      (P := fun x y => EdgeEinstein G w (simpleWalk G) 1 x y)
      (fun x y h' => EdgeEinstein.symm hconn h.symm h.pos h') ?_ ?_ ?_ ?_⟩
    · exact edgeEinstein_square_of_eq hG.connected hac hbd ha hb hc hd h h1
    · exact edgeEinstein_square_of_eq hG.connected hbd hac.symm hb' hc hd' ha h h2
    · exact edgeEinstein_square_of_eq hG.connected hac.symm hbd.symm hc' hd' ha' hb' h h1.symm
    · exact edgeEinstein_square_of_eq hG.connected hbd.symm hac hd ha' hb hc' h h2.symm

end square

section triangle

variable {a b c l : V}

/-- A potential on a graph with a leaf `l` at `a`. -/
theorem leaf_potential [DecidableEq V] (hconn : G.Preconnected) {w : V → V → ℝ}
    (h : IsGeodesic G w) (hl : ∀ v, G.Adj l v ↔ v = a) :
    Lip (pathDist G w) fun s => if s = l then w a l else -pathDist G w a s := by
  have hal : G.Adj a l := ((hl a).2 rfl).symm
  have hself := pathDist_self h.pos a
  refine EdgeLip.lip hconn fun x y e => ?_
  show |(if x = l then w a l else -pathDist G w a x) -
    (if y = l then w a l else -pathDist G w a y)| ≤ w x y
  by_cases hx : x = l
  · have hyl : y ≠ l := fun hy => e.ne (hx.trans hy.symm)
    rw [hx] at e
    have hy : y = a := (hl y).1 e
    rw [ite_eq_left hx, ite_eq_right hyl, hy, hself, neg_zero, sub_zero, hx, h.symm l a]
    exact (abs_of_pos (h.pos a l hal)).le
  · by_cases hy : y = l
    · rw [hy] at e
      have hxa : x = a := (hl x).1 e.symm
      rw [ite_eq_right hx, ite_eq_left hy, hxa, hself, neg_zero, zero_sub, abs_neg, hy]
      exact (abs_of_pos (h.pos a l hal)).le
    · rw [ite_eq_right hx, ite_eq_right hy]
      have h1 := h.abs_dist_sub_le hconn a e
      have h2 : -pathDist G w a x - -pathDist G w a y =
          -(pathDist G w a x - pathDist G w a y) := by ring
      rw [h2, abs_neg]
      exact h1

/-- **Theorem 7.12 (a)**, the edges at the vertex `a` that carries the leaf `l`. -/
theorem leaf_triangle_side (hconn : G.Preconnected)
    (ha : ∀ v, G.Adj a v ↔ v = b ∨ v = c ∨ v = l) (hb : ∀ v, G.Adj b v ↔ v = a ∨ v = c)
    (hl : ∀ v, G.Adj l v ↔ v = a) (hbc : b ≠ c) (hbl : b ≠ l) (hcl : c ≠ l) {w : V → V → ℝ}
    (h : IsGeodesic G w) :
    lly G (simpleWalk G) w a b * w a b = 4 / 3 * w a b - w a c / 6 - w a l / 3 := by
  classical
  have hab : G.Adj a b := (ha b).2 (Or.inl rfl)
  have hac : G.Adj a c := (ha c).2 (Or.inr (Or.inl rfl))
  have hal : G.Adj a l := (ha l).2 (Or.inr (Or.inr rfl))
  refine le_antisymm ?_ ?_
  · -- the potential that is attained
    have hF := leaf_potential hconn h hl
    obtain ⟨f, hf⟩ : ∃ f : V → ℝ, ∀ s, f s = -(if s = l then w a l else -pathDist G w a s) :=
      ⟨_, fun _ => rfl⟩
    have hLip : Lip (pathDist G w) f := fun x y => by
      have h1 := hF y x
      have h2 : f x - f y = (if y = l then w a l else -pathDist G w a y) -
          (if x = l then w a l else -pathDist G w a x) := by
        rw [hf x, hf y]
        ring
      rw [h2, pathDist_comm hconn h.symm h.pos x y]
      exact h1
    have fa : f a = 0 := by rw [hf a, ite_eq_right hal.ne, neg_neg, pathDist_self h.pos a]
    have fb : f b = w a b := by rw [hf b, ite_eq_right hbl, neg_neg, h.edge a b hab]
    have fc : f c = w a c := by rw [hf c, ite_eq_right hcl, neg_neg, h.edge a c hac]
    have fl : f l = -w a l := by rw [hf l, ite_eq_left rfl]
    have h1 := h.le_lap hconn (simpleWalk G) hab hLip fa fb
    rw [lap_three f ha hbc hbl hcl, lap_two f hb hac.ne, fa, fb, fc, fl] at h1
    linarith
  · obtain ⟨f, hf, fa, fb, hk⟩ := h.exists_potential hconn (simpleWalk G) hab
    rw [lap_three f ha hbc hbl hcl, lap_two f hb hac.ne, fa, fb] at hk
    have h1 := (abs_le.1 (hf a c)).1
    have h2 := (abs_le.1 (hf a l)).2
    rw [h.edge a c hac, fa] at h1
    rw [h.edge a l hal, fa] at h2
    linarith

/-- **Theorem 7.12 (a)**, the edge at the leaf. -/
theorem leaf_triangle_leaf (hconn : G.Preconnected)
    (ha : ∀ v, G.Adj a v ↔ v = b ∨ v = c ∨ v = l) (hl : ∀ v, G.Adj l v ↔ v = a) (hbc : b ≠ c)
    (hbl : b ≠ l) (hcl : c ≠ l) {w : V → V → ℝ} (h : IsGeodesic G w) :
    lly G (simpleWalk G) w a l * w a l = 4 / 3 * w a l - (w a b + w a c) / 3 := by
  classical
  have hab : G.Adj a b := (ha b).2 (Or.inl rfl)
  have hac : G.Adj a c := (ha c).2 (Or.inr (Or.inl rfl))
  have hal : G.Adj a l := (ha l).2 (Or.inr (Or.inr rfl))
  refine le_antisymm ?_ ?_
  · obtain ⟨f, hf⟩ : ∃ f : V → ℝ, ∀ s, f s = if s = l then w a l else -pathDist G w a s :=
      ⟨_, fun _ => rfl⟩
    have hLip : Lip (pathDist G w) f := fun x y => by
      rw [hf x, hf y]
      exact leaf_potential hconn h hl x y
    have fa : f a = 0 := by rw [hf a, ite_eq_right hal.ne, pathDist_self h.pos a, neg_zero]
    have fb : f b = -w a b := by rw [hf b, ite_eq_right hbl, h.edge a b hab]
    have fc : f c = -w a c := by rw [hf c, ite_eq_right hcl, h.edge a c hac]
    have fl : f l = w a l := by rw [hf l, ite_eq_left rfl]
    have h1 := h.le_lap hconn (simpleWalk G) hal hLip fa fl
    rw [lap_three f ha hbc hbl hcl, lap_one f hl, fa, fb, fc, fl] at h1
    linarith
  · obtain ⟨f, hf, fa, fl, hk⟩ := h.exists_potential hconn (simpleWalk G) hal
    rw [lap_three f ha hbc hbl hcl, lap_one f hl, fa, fl] at hk
    have h1 := (abs_le.1 (hf a b)).2
    have h2 := (abs_le.1 (hf a c)).2
    rw [h.edge a b hab, fa] at h1
    rw [h.edge a c hac, fa] at h2
    linarith

/-- **Theorem 7.12 (a)**, the edge opposite the leaf. -/
theorem leaf_triangle_base (hconn : G.Preconnected) (hb : ∀ v, G.Adj b v ↔ v = a ∨ v = c)
    (hc : ∀ v, G.Adj c v ↔ v = a ∨ v = b) {w : V → V → ℝ} (h : IsGeodesic G w) :
    lly G (simpleWalk G) w b c * w b c = 3 / 2 * w b c := by
  classical
  have hbc : G.Adj b c := (hb c).2 (Or.inr rfl)
  have hac : a ≠ c := ((hc a).2 (Or.inl rfl)).ne'
  have hab : a ≠ b := ((hb a).2 (Or.inl rfl)).ne'
  obtain ⟨f, -, fb, fc, hk⟩ := h.exists_potential hconn (simpleWalk G) hbc
  rw [lap_two f hb hac, lap_two f hc hab, fb, fc] at hk
  linarith

/-- **Theorem 7.12 (b)**, the solution. Let `G` be the triangle `a b c` with a leaf `l` at `a`, and
let the initial lengths lie in the geodesic cone. Four linear combinations of the lengths are
exponential functions, and they determine the lengths. -/
theorem triangle_leaf_solution_paper (hG : G.Connected)
    (ha : ∀ v, G.Adj a v ↔ v = b ∨ v = c ∨ v = l) (hb : ∀ v, G.Adj b v ↔ v = a ∨ v = c)
    (hc : ∀ v, G.Adj c v ↔ v = a ∨ v = b) (hl : ∀ v, G.Adj l v ↔ v = a) (hbl : b ≠ l)
    (hcl : c ≠ l) {w : ℝ → V → V → ℝ} (hw : IsSolution G (simpleWalk G) w)
    (h0 : IsGeodesic G (w 0)) {t : ℝ} (ht : 0 ≤ t) :
    w t b c = Real.exp (-(3 / 2) * t) * w 0 b c ∧
    w t a b - w t a c = Real.exp (-(3 / 2) * t) * (w 0 a b - w 0 a c) ∧
    w t a b + w t a c + (Real.sqrt 33 - 1) / 4 * w t a l =
      Real.exp (-((15 - Real.sqrt 33) / 12) * t) *
        (w 0 a b + w 0 a c + (Real.sqrt 33 - 1) / 4 * w 0 a l) ∧
    w t a b + w t a c - (Real.sqrt 33 + 1) / 4 * w t a l =
      Real.exp (-((15 + Real.sqrt 33) / 12) * t) *
        (w 0 a b + w 0 a c - (Real.sqrt 33 + 1) / 4 * w 0 a l) := by
  have hconn := hG.preconnected
  have hab : G.Adj a b := (ha b).2 (Or.inl rfl)
  have hac : G.Adj a c := (ha c).2 (Or.inr (Or.inl rfl))
  have hal : G.Adj a l := (ha l).2 (Or.inr (Or.inr rfl))
  have ebc : G.Adj b c := (hb c).2 (Or.inr rfl)
  have ha' : ∀ v, G.Adj a v ↔ v = c ∨ v = b ∨ v = l := fun v => (ha v).trans or_left_comm
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = Real.sqrt 33 := ⟨_, rfl⟩
  have hss : s * s = 33 := by
    rw [hs]
    exact Real.mul_self_sqrt (by norm_num)
  rw [← hs]
  have key : ∀ r : ℝ, r ∈ Set.Icc 0 t →
      HasDerivWithinAt (fun s => w s b c) (-(3 / 2 * w r b c)) (Set.Icc 0 t) r ∧
      HasDerivWithinAt (fun s => w s a b) (-(4 / 3 * w r a b - w r a c / 6 - w r a l / 3))
        (Set.Icc 0 t) r ∧
      HasDerivWithinAt (fun s => w s a c) (-(4 / 3 * w r a c - w r a b / 6 - w r a l / 3))
        (Set.Icc 0 t) r ∧
      HasDerivWithinAt (fun s => w s a l) (-(4 / 3 * w r a l - (w r a b + w r a c) / 3))
        (Set.Icc 0 t) r := fun r hr => by
    have hg := hw.geodesic hG h0 hr.1
    have h1 := hw.deriv_Icc hr ebc
    have h2 := hw.deriv_Icc hr hab
    have h3 := hw.deriv_Icc hr hac
    have h4 := hw.deriv_Icc hr hal
    rw [leaf_triangle_base hconn hb hc hg] at h1
    rw [leaf_triangle_side hconn ha hb hl ebc.ne hbl hcl hg] at h2
    rw [leaf_triangle_side hconn ha' hc hl ebc.ne' hcl hbl hg] at h3
    rw [leaf_triangle_leaf hconn ha hl ebc.ne hbl hcl hg] at h4
    exact ⟨h1, h2, h3, h4⟩
  have e0 : ∀ C : ℝ, C * (t - 0) = C * t := fun C => by rw [sub_zero]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 := eq_exp_of_deriv (x := fun s => w s b c) (C := -(3 / 2)) ht fun r hr => by
      have h2 := (key r hr).1
      have h3 : -(3 / 2 * w r b c) = -(3 / 2) * w r b c := by ring
      rw [h3] at h2
      exact h2
    rw [e0] at h1
    exact h1
  · have h1 := eq_exp_of_deriv (x := fun s => w s a b - w s a c) (C := -(3 / 2)) ht
      fun r hr => by
        obtain ⟨-, h2, h3, -⟩ := key r hr
        have h4 := h2.fun_sub h3
        have h5 : -(4 / 3 * w r a b - w r a c / 6 - w r a l / 3) -
            -(4 / 3 * w r a c - w r a b / 6 - w r a l / 3) =
              -(3 / 2) * (w r a b - w r a c) := by ring
        rw [h5] at h4
        exact h4
    rw [e0] at h1
    exact h1
  · have h1 := eq_exp_of_deriv (x := fun z => w z a b + w z a c + (s - 1) / 4 * w z a l)
      (C := -((15 - s) / 12)) ht fun r hr => by
        obtain ⟨-, h2, h3, h4⟩ := key r hr
        have h5 := (h2.fun_add h3).fun_add (h4.const_mul ((s - 1) / 4))
        have h6 : -(4 / 3 * w r a b - w r a c / 6 - w r a l / 3) +
            -(4 / 3 * w r a c - w r a b / 6 - w r a l / 3) +
              (s - 1) / 4 * -(4 / 3 * w r a l - (w r a b + w r a c) / 3) =
            -((15 - s) / 12) * (w r a b + w r a c + (s - 1) / 4 * w r a l) := by
          linear_combination (-(w r a l) / 48) * hss
        rw [h6] at h5
        exact h5
    rw [e0] at h1
    exact h1
  · have h1 := eq_exp_of_deriv (x := fun z => w z a b + w z a c - (s + 1) / 4 * w z a l)
      (C := -((15 + s) / 12)) ht fun r hr => by
        obtain ⟨-, h2, h3, h4⟩ := key r hr
        have h5 := (h2.fun_add h3).fun_sub (h4.const_mul ((s + 1) / 4))
        have h6 : -(4 / 3 * w r a b - w r a c / 6 - w r a l / 3) +
            -(4 / 3 * w r a c - w r a b / 6 - w r a l / 3) -
              (s + 1) / 4 * -(4 / 3 * w r a l - (w r a b + w r a c) / 3) =
            -((15 + s) / 12) * (w r a b + w r a c - (s + 1) / 4 * w r a l) := by
          linear_combination (-(w r a l) / 48) * hss
        rw [h6] at h5
        exact h5
    rw [e0] at h1
    exact h1

/-- **Theorem 7.12 (b)** (Corollary E (d)), the limit and the rate. With `λ = (15 - √33) / 12` and
`ρ = (√33 - 1) / 4`, the lengths of the edges `a b`, `a c`, `a l`, `b c`, multiplied by `e^{λ t}`,
converge to `c`, `c`, `ρ c`, `0` for some `c > 0`, with errors `O(e^{-γ t})`, `γ = (3 + √33) / 12`.
So the normalized lengths converge to `(1, 1, ρ, 0) / (2 + ρ)` at the rate `γ`: the edge opposite
the leaf collapses. -/
theorem triangle_leaf_rate_paper (hG : G.Connected)
    (ha : ∀ v, G.Adj a v ↔ v = b ∨ v = c ∨ v = l) (hb : ∀ v, G.Adj b v ↔ v = a ∨ v = c)
    (hc : ∀ v, G.Adj c v ↔ v = a ∨ v = b) (hl : ∀ v, G.Adj l v ↔ v = a) (hbl : b ≠ l)
    (hcl : c ≠ l) {w : ℝ → V → V → ℝ} (hw : IsSolution G (simpleWalk G) w)
    (h0 : IsGeodesic G (w 0)) :
    ∃ m C : ℝ, 0 < m ∧ ∀ t : ℝ, 0 ≤ t →
      |Real.exp ((15 - Real.sqrt 33) / 12 * t) * w t a b - m| ≤
        C * Real.exp (-((3 + Real.sqrt 33) / 12) * t) ∧
      |Real.exp ((15 - Real.sqrt 33) / 12 * t) * w t a c - m| ≤
        C * Real.exp (-((3 + Real.sqrt 33) / 12) * t) ∧
      |Real.exp ((15 - Real.sqrt 33) / 12 * t) * w t a l - (Real.sqrt 33 - 1) / 4 * m| ≤
        C * Real.exp (-((3 + Real.sqrt 33) / 12) * t) ∧
      |Real.exp ((15 - Real.sqrt 33) / 12 * t) * w t b c| ≤
        C * Real.exp (-((3 + Real.sqrt 33) / 12) * t) := by
  have hsol := fun (t : ℝ) (ht : 0 ≤ t) =>
    triangle_leaf_solution_paper hG ha hb hc hl hbl hcl hw h0 ht
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = Real.sqrt 33 := ⟨_, rfl⟩
  have hss : s * s = 33 := by
    rw [hs]
    exact Real.mul_self_sqrt (by norm_num)
  have hs0 : 0 ≤ s := by
    rw [hs]
    exact Real.sqrt_nonneg _
  have hs3 : 3 ≤ s := by
    by_contra h
    have h1 := mul_nonneg hs0 (sub_pos.2 (not_le.1 h)).le
    linarith
  have hs11 : 3 * s ≤ s * s := mul_le_mul_of_nonneg_right hs3 hs0
  rw [← hs]
  simp only [← hs] at hsol
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = w 0 a b + w 0 a c + (s - 1) / 4 * w 0 a l := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = w 0 a b + w 0 a c - (s + 1) / 4 * w 0 a l := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = w 0 a b - w 0 a c := ⟨_, rfl⟩
  have hP0 : 0 < P := by
    have h1 := h0.pos a b ((ha b).2 (Or.inl rfl))
    have h2 := h0.pos a c ((ha c).2 (Or.inr (Or.inl rfl)))
    have h3 := h0.pos a l ((ha l).2 (Or.inr (Or.inr rfl)))
    have h4 : 0 ≤ (s - 1) / 4 * w 0 a l := mul_nonneg (by linarith) h3.le
    rw [hP]
    linarith
  refine ⟨P * (s + 33) / 132, |Q| + |D| + |w 0 b c|, by
    have h1 := mul_pos hP0 (show 0 < s + 33 by linarith)
    linarith, fun t ht => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hsol t ht
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Real.exp ((15 - s) / 12 * t) := ⟨_, rfl⟩
  obtain ⟨E₁, hE₁⟩ : ∃ E₁ : ℝ, E₁ = Real.exp (-(s / 6) * t) := ⟨_, rfl⟩
  obtain ⟨E₂, hE₂⟩ : ∃ E₂ : ℝ, E₂ = Real.exp (-((3 + s) / 12) * t) := ⟨_, rfl⟩
  rw [← hE, ← hE₂]
  have m1 : E * Real.exp (-((15 - s) / 12) * t) = 1 := by
    have h5 : (15 - s) / 12 * t + -((15 - s) / 12) * t = 0 := by ring
    rw [hE, ← Real.exp_add, h5, Real.exp_zero]
  have m2 : E * Real.exp (-((15 + s) / 12) * t) = E₁ := by
    have h5 : (15 - s) / 12 * t + -((15 + s) / 12) * t = -(s / 6) * t := by ring
    rw [hE, ← Real.exp_add, h5, hE₁]
  have m3 : E * Real.exp (-(3 / 2) * t) = E₂ := by
    have h5 : (15 - s) / 12 * t + -(3 / 2) * t = -((3 + s) / 12) * t := by ring
    rw [hE, ← Real.exp_add, h5, hE₂]
  have hE₁0 : 0 < E₁ := by
    rw [hE₁]
    exact Real.exp_pos _
  have hE₂0 : 0 < E₂ := by
    rw [hE₂]
    exact Real.exp_pos _
  have hle : E₁ ≤ E₂ := by
    have h5 : (3 + s) / 12 * t ≤ s / 6 * t := mul_le_mul_of_nonneg_right (by linarith) ht
    rw [hE₁, hE₂]
    exact Real.exp_le_exp.2 (by linarith)
  -- the four combinations of the rescaled lengths
  have e1 : E * w t a b + E * w t a c + (s - 1) / 4 * (E * w t a l) = P := by
    have h5 : E * (w t a b + w t a c + (s - 1) / 4 * w t a l) = P := by
      rw [h3, ← mul_assoc, m1, one_mul, hP]
    linarith
  have e2 : E * w t a b + E * w t a c - (s + 1) / 4 * (E * w t a l) = Q * E₁ := by
    have h5 : E * (w t a b + w t a c - (s + 1) / 4 * w t a l) = Q * E₁ := by
      rw [h4, ← mul_assoc, m2, ← hQ, mul_comm]
    linarith
  have e3 : E * w t a b - E * w t a c = D * E₂ := by
    have h5 : E * (w t a b - w t a c) = D * E₂ := by
      rw [h2, ← mul_assoc, m3, ← hD, mul_comm]
    linarith
  have e4 : E * w t b c = w 0 b c * E₂ := by
    rw [h1, ← mul_assoc, m3, mul_comm]
  have f1 : E * w t a b - P * (s + 33) / 132 = (33 - s) / 132 * (Q * E₁) + 1 / 2 * (D * E₂) := by
    linear_combination (s / 132 + 1 / 4) * e1 + (1 / 4 - s / 132) * e2 + 1 / 2 * e3 +
      (-(E * w t a l) / 264) * hss
  have f2 : E * w t a c - P * (s + 33) / 132 =
      (33 - s) / 132 * (Q * E₁) + -(1 / 2) * (D * E₂) := by
    linear_combination (s / 132 + 1 / 4) * e1 + (1 / 4 - s / 132) * e2 + -(1 / 2) * e3 +
      (-(E * w t a l) / 264) * hss
  have f3 : E * w t a l - (s - 1) / 4 * (P * (s + 33) / 132) = -(2 * s / 33) * (Q * E₁) := by
    linear_combination (2 * s / 33) * e1 - (2 * s / 33) * e2 +
      (-P / 528 - E * w t a l / 33) * hss
  -- the size of the error terms
  have q1 : |Q * E₁| ≤ |Q| * E₂ := by
    rw [abs_mul, abs_of_pos hE₁0]
    exact mul_le_mul_of_nonneg_left hle (abs_nonneg Q)
  have q2 : |D * E₂| = |D| * E₂ := by rw [abs_mul, abs_of_pos hE₂0]
  have q3 : |w 0 b c * E₂| = |w 0 b c| * E₂ := by rw [abs_mul, abs_of_pos hE₂0]
  have small : ∀ k z : ℝ, |k| ≤ 1 → |k * z| ≤ |z| := fun k z hk => by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg z) hk
  have k1 : |(33 - s) / 132| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  have k2 : |(1 / 2 : ℝ)| ≤ 1 := abs_le.2 ⟨by norm_num, by norm_num⟩
  have k3 : |(-(1 / 2) : ℝ)| ≤ 1 := abs_le.2 ⟨by norm_num, by norm_num⟩
  have k4 : |(-(2 * s / 33) : ℝ)| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  have n1 := mul_nonneg (abs_nonneg Q) hE₂0.le
  have n2 := mul_nonneg (abs_nonneg D) hE₂0.le
  have n3 := mul_nonneg (abs_nonneg (w 0 b c)) hE₂0.le
  have hC : (|Q| + |D| + |w 0 b c|) * E₂ = |Q| * E₂ + |D| * E₂ + |w 0 b c| * E₂ := by ring
  rw [f1, f2, f3, e4, hC]
  have r1 := small _ (Q * E₁) k1
  have r2 := small _ (D * E₂) k2
  have r3 := small _ (D * E₂) k3
  have r4 := small _ (Q * E₁) k4
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h5 := abs_add_le ((33 - s) / 132 * (Q * E₁)) (1 / 2 * (D * E₂))
    linarith
  · have h5 := abs_add_le ((33 - s) / 132 * (Q * E₁)) (-(1 / 2) * (D * E₂))
    linarith
  · linarith
  · linarith

/-- If `x = L + O(e^{-γ t})` with `γ > 0`, then `x` converges to `L`. -/
theorem tendsto_of_rate {x : ℝ → ℝ} {L C γ : ℝ} (hγ : 0 < γ)
    (h : ∀ t : ℝ, 0 ≤ t → |x t - L| ≤ C * Real.exp (-γ * t)) : Tendsto x atTop (𝓝 L) := by
  have h1 : Tendsto (fun t : ℝ => C * Real.exp (-(γ * t))) atTop (𝓝 0) := by
    have h2 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop hγ)).const_mul C
    rw [mul_zero] at h2
    exact h2
  refine tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm' ?_ h1)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [Real.norm_eq_abs, ← neg_mul]
  exact h t ht

/-- Let `κ x = α x + β y + δ z` on `[0, ∞)`, and let `E` be a positive function. If `E x`, `E y` and
`E z` converge to `ξ > 0`, `η` and `ζ`, then `κ` converges to `(α ξ + β η + δ ζ) / ξ`. -/
theorem tendsto_of_mul_eq {κ x y z E : ℝ → ℝ} {L ξ η ζ α β δ : ℝ} (hE : ∀ t, 0 < E t)
    (hξ : 0 < ξ) (hx : ∀ t : ℝ, 0 ≤ t → 0 < x t)
    (h : ∀ t : ℝ, 0 ≤ t → κ t * x t = α * x t + β * y t + δ * z t)
    (h1 : Tendsto (fun t => E t * x t) atTop (𝓝 ξ))
    (h2 : Tendsto (fun t => E t * y t) atTop (𝓝 η))
    (h3 : Tendsto (fun t => E t * z t) atTop (𝓝 ζ)) (hL : α * ξ + β * η + δ * ζ = L * ξ) :
    Tendsto κ atTop (𝓝 L) := by
  have h4 : Tendsto (fun t => α * (E t * x t) + β * (E t * y t) + δ * (E t * z t)) atTop
      (𝓝 (L * ξ)) := by
    rw [← hL]
    exact ((h1.const_mul α).add (h2.const_mul β)).add (h3.const_mul δ)
  have h5 := h4.div h1 hξ.ne'
  rw [mul_div_cancel_right₀ _ hξ.ne'] at h5
  refine h5.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  show (α * (E t * x t) + β * (E t * y t) + δ * (E t * z t)) / (E t * x t) = κ t
  have h6 : α * (E t * x t) + β * (E t * y t) + δ * (E t * z t) = E t * (κ t * x t) := by
    rw [h t ht]
    ring
  rw [h6, mul_div_mul_left _ _ (hE t).ne', mul_div_cancel_right₀ _ (hx t ht).ne']

/-- **Theorem 7.12 (b)**, the curvature. Let `G` be the triangle `a b c` with a leaf `l` at `a`, and
let the initial lengths lie in the geodesic cone. The curvature of the edges `a b`, `a c` and `a l`
converges to `(15 - √33) / 12`, and the curvature of `b c` is `3 / 2` at all times. -/
theorem triangle_leaf_curvature_paper (hG : G.Connected)
    (ha : ∀ v, G.Adj a v ↔ v = b ∨ v = c ∨ v = l) (hb : ∀ v, G.Adj b v ↔ v = a ∨ v = c)
    (hc : ∀ v, G.Adj c v ↔ v = a ∨ v = b) (hl : ∀ v, G.Adj l v ↔ v = a) (hbl : b ≠ l)
    (hcl : c ≠ l) {w : ℝ → V → V → ℝ} (hw : IsSolution G (simpleWalk G) w)
    (h0 : IsGeodesic G (w 0)) :
    Tendsto (fun t => lly G (simpleWalk G) (w t) a b) atTop (𝓝 ((15 - Real.sqrt 33) / 12)) ∧
      Tendsto (fun t => lly G (simpleWalk G) (w t) a c) atTop (𝓝 ((15 - Real.sqrt 33) / 12)) ∧
      Tendsto (fun t => lly G (simpleWalk G) (w t) a l) atTop (𝓝 ((15 - Real.sqrt 33) / 12)) ∧
      ∀ t : ℝ, 0 ≤ t → lly G (simpleWalk G) (w t) b c = 3 / 2 := by
  have hconn := hG.preconnected
  have hab : G.Adj a b := (ha b).2 (Or.inl rfl)
  have hac : G.Adj a c := (ha c).2 (Or.inr (Or.inl rfl))
  have hal : G.Adj a l := (ha l).2 (Or.inr (Or.inr rfl))
  have hbc : G.Adj b c := (hb c).2 (Or.inr rfl)
  have ha' : ∀ v, G.Adj a v ↔ v = c ∨ v = b ∨ v = l := fun v => (ha v).trans or_left_comm
  have hg : ∀ t : ℝ, 0 ≤ t → IsGeodesic G (w t) := fun t ht => hw.geodesic hG h0 ht
  have hss : Real.sqrt 33 * Real.sqrt 33 = 33 := Real.mul_self_sqrt (by norm_num)
  have hs : 1 < Real.sqrt 33 := by
    by_contra h
    have h1 := mul_le_mul (not_lt.1 h) (not_lt.1 h) (Real.sqrt_nonneg 33) zero_le_one
    linarith
  -- the lengths multiplied by `e^{λ t}` converge to `m`, `m` and `ρ m`
  obtain ⟨m, C, hm, hrate⟩ := triangle_leaf_rate_paper hG ha hb hc hl hbl hcl hw h0
  have hγ : 0 < (3 + Real.sqrt 33) / 12 := by linarith
  have hE : ∀ t : ℝ, 0 < Real.exp ((15 - Real.sqrt 33) / 12 * t) := fun t => Real.exp_pos _
  have hρ : 0 < (Real.sqrt 33 - 1) / 4 * m := mul_pos (by linarith) hm
  have lb := tendsto_of_rate hγ fun t ht => (hrate t ht).1
  have lc := tendsto_of_rate hγ fun t ht => (hrate t ht).2.1
  have ll := tendsto_of_rate hγ fun t ht => (hrate t ht).2.2.1
  refine ⟨?_, ?_, ?_, fun t ht => ?_⟩
  · exact tendsto_of_mul_eq (α := 4 / 3) (β := -(1 / 6)) (δ := -(1 / 3)) hE hm
      (fun t ht => hw.pos t ht a b hab) (fun t ht => by
        rw [leaf_triangle_side hconn ha hb hl hbc.ne hbl hcl (hg t ht)]
        ring) lb lc ll (by ring)
  · exact tendsto_of_mul_eq (α := 4 / 3) (β := -(1 / 6)) (δ := -(1 / 3)) hE hm
      (fun t ht => hw.pos t ht a c hac) (fun t ht => by
        rw [leaf_triangle_side hconn ha' hc hl hbc.ne' hcl hbl (hg t ht)]
        ring) lc lb ll (by ring)
  · exact tendsto_of_mul_eq (α := 4 / 3) (β := -(1 / 3)) (δ := -(1 / 3)) hE hρ
      (fun t ht => hw.pos t ht a l hal) (fun t ht => by
        rw [leaf_triangle_leaf hconn ha hl hbc.ne hbl hcl (hg t ht)]
        ring) ll lb lc (by linear_combination (m / 48) * hss)
  · exact mul_right_cancel₀ (hw.pos t ht b c hbc).ne' (leaf_triangle_base hconn hb hc (hg t ht))

end triangle

section normalized

variable {a b c d l : V}

/-- The total length is half of the sum of the numbers `S_x`. -/
theorem edgeSum_eq_starLen (f : V → V → ℝ) : edgeSum G f = (∑ x, starLen G f x) / 2 := by
  have h1 : ∀ x, ∑ y, onEdges G f x y = starLen G f x := fun x => by
    have h2 : ∑ y ∈ G.neighborFinset x, onEdges G f x y = ∑ y, onEdges G f x y :=
      Finset.sum_subset (Finset.subset_univ _) fun y _ hy =>
        onEdges_not fun e => hy ((G.mem_neighborFinset x y).2 e)
    rw [← h2]
    exact Finset.sum_congr rfl fun y hy => onEdges_adj ((G.mem_neighborFinset x y).1 hy)
  unfold edgeSum
  rw [Finset.sum_congr rfl fun x _ => h1 x]

/-- If every vertex has degree two, the total length of the uniform metric is `|V|`. -/
theorem edgeSum_one (hdeg : ∀ x, G.degree x = 2) : edgeSum G (fun _ _ => 1) = Fintype.card V := by
  have h1 : ∀ x, starLen G (fun _ _ => 1) x = 2 := fun x => by
    unfold starLen
    rw [Finset.sum_const, G.card_neighborFinset_eq_degree, hdeg x, nsmul_eq_mul, mul_one]
    norm_num
  rw [edgeSum_eq_starLen, Finset.sum_congr rfl fun x _ => h1 x, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  ring

theorem starLen_one {x y : V} (h : ∀ v, G.Adj x v ↔ v = y) (w : V → V → ℝ) :
    starLen G w x = w x y := by
  classical
  have h1 : G.neighborFinset x = {y} := Finset.ext fun v => by
    rw [SimpleGraph.mem_neighborFinset, h v, Finset.mem_singleton]
  unfold starLen
  rw [h1, Finset.sum_singleton]

theorem starLen_three {x y z t : V} (h : ∀ v, G.Adj x v ↔ v = y ∨ v = z ∨ v = t) (hyz : y ≠ z)
    (hyt : y ≠ t) (hzt : z ≠ t) (w : V → V → ℝ) : starLen G w x = w x y + w x z + w x t := by
  classical
  have h1 : G.neighborFinset x = {y, z, t} := Finset.ext fun v => by
    rw [SimpleGraph.mem_neighborFinset, h v, Finset.mem_insert, Finset.mem_insert,
      Finset.mem_singleton]
  have h2 : y ∉ ({z, t} : Finset V) := by simp [hyz, hyt]
  unfold starLen
  rw [h1, Finset.sum_insert h2, Finset.sum_pair hzt]
  ring

/-- The sum over the vertices of a graph with four vertices. -/
theorem sum_four (hall : ∀ v, v = a ∨ v = b ∨ v = c ∨ v = d) (hab : a ≠ b) (hac : a ≠ c)
    (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) (g : V → ℝ) :
    ∑ x, g x = g a + g b + g c + g d := by
  classical
  have h1 : (Finset.univ : Finset V) = {a, b, c, d} := Finset.ext fun v => by
    rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun _ => hall v, fun _ => Finset.mem_univ v⟩
  have h2 : a ∉ ({b, c, d} : Finset V) := by simp [hab, hac, had]
  have h3 : b ∉ ({c, d} : Finset V) := by simp [hbc, hbd]
  rw [h1, Finset.sum_insert h2, Finset.sum_insert h3, Finset.sum_pair hcd]
  ring

/-- The total length of the four-cycle `a b c d`. -/
theorem edgeSum_square (hG : G.Connected) (hac : a ≠ c) (hbd : b ≠ d)
    (ha : ∀ v, G.Adj a v ↔ v = b ∨ v = d) (hb : ∀ v, G.Adj b v ↔ v = a ∨ v = c)
    (hc : ∀ v, G.Adj c v ↔ v = b ∨ v = d) (hd : ∀ v, G.Adj d v ↔ v = a ∨ v = c)
    {f : V → V → ℝ} (hf : ∀ x y, f x y = f y x) :
    edgeSum G f = f a b + f b c + f c d + f d a := by
  have hab : G.Adj a b := (ha b).2 (Or.inl rfl)
  have hbc : G.Adj b c := (hb c).2 (Or.inr rfl)
  have hcd : G.Adj c d := (hc d).2 (Or.inr rfl)
  have had : G.Adj a d := (ha d).2 (Or.inr rfl)
  have hall : ∀ v, v = a ∨ v = b ∨ v = c ∨ v = d :=
    forall_of_closed (S := fun v => v = a ∨ v = b ∨ v = c ∨ v = d) hG (Or.inl rfl)
      fun u v hu e => by
        rcases hu with h | h | h | h
        · rw [h] at e
          exact Or.inr (((ha v).1 e).imp_right Or.inr)
        · rw [h] at e
          exact ((hb v).1 e).imp_right fun h' => Or.inr (Or.inl h')
        · rw [h] at e
          exact Or.inr (((hc v).1 e).imp_right Or.inr)
        · rw [h] at e
          exact ((hd v).1 e).imp_right fun h' => Or.inr (Or.inl h')
  rw [edgeSum_eq_starLen, sum_four hall hab.ne hac had.ne hbc.ne hbd hcd.ne, starLen_two ha hbd f,
    starLen_two hb hac f, starLen_two hc hbd f, starLen_two hd hac f]
  linarith [hf b a, hf c b, hf d c, hf a d]

/-- The total length of the triangle `a b c` with a leaf `l` at `a`. -/
theorem edgeSum_leaf (hG : G.Connected) (ha : ∀ v, G.Adj a v ↔ v = b ∨ v = c ∨ v = l)
    (hb : ∀ v, G.Adj b v ↔ v = a ∨ v = c) (hc : ∀ v, G.Adj c v ↔ v = a ∨ v = b)
    (hl : ∀ v, G.Adj l v ↔ v = a) (hbl : b ≠ l) (hcl : c ≠ l) {f : V → V → ℝ}
    (hf : ∀ x y, f x y = f y x) : edgeSum G f = f a b + f a c + f a l + f b c := by
  have hab : G.Adj a b := (ha b).2 (Or.inl rfl)
  have hac : G.Adj a c := (ha c).2 (Or.inr (Or.inl rfl))
  have hal : G.Adj a l := (ha l).2 (Or.inr (Or.inr rfl))
  have hbc : G.Adj b c := (hb c).2 (Or.inr rfl)
  have hall : ∀ v, v = a ∨ v = b ∨ v = c ∨ v = l :=
    forall_of_closed (S := fun v => v = a ∨ v = b ∨ v = c ∨ v = l) hG (Or.inl rfl)
      fun u v hu e => by
        rcases hu with h | h | h | h
        · rw [h] at e
          exact Or.inr ((ha v).1 e)
        · rw [h] at e
          exact ((hb v).1 e).imp_right fun h' => Or.inr (Or.inl h')
        · rw [h] at e
          exact ((hc v).1 e).imp_right Or.inl
        · rw [h] at e
          exact Or.inl ((hl v).1 e)
  rw [edgeSum_eq_starLen, sum_four hall hab.ne hac.ne hal.ne hbc.ne hbl hcl,
    starLen_three ha hbc.ne hbl hcl f, starLen_two hb hac.ne f, starLen_two hc hab.ne f,
    starLen_one hl f]
  linarith [hf b a, hf c a, hf c b, hf l a]

/-- On the four-cycle `a b c d` let `s₁` and `s₂` be the sums of the initial lengths of the two
pairs of opposite edges. The normalized length of the edge `a b` converges to `s₁ / (2 (s₁ + s₂))`.
By symmetry this covers all four edges. -/
theorem square_normalized (hG : IsUnicyclic G) (hac : a ≠ c) (hbd : b ≠ d)
    (ha : ∀ v, G.Adj a v ↔ v = b ∨ v = d) (hb : ∀ v, G.Adj b v ↔ v = a ∨ v = c)
    (hc : ∀ v, G.Adj c v ↔ v = b ∨ v = d) (hd : ∀ v, G.Adj d v ↔ v = a ∨ v = c)
    {w : ℝ → V → V → ℝ} (hw : IsSolution G (simpleWalk G) w) (h0 : IsGeodesic G (w 0)) {s₁ s₂ : ℝ}
    (h₁ : s₁ = w 0 a b + w 0 c d) (h₂ : s₂ = w 0 b c + w 0 d a) :
    Tendsto (fun t => w t a b / edgeSum G (w t)) atTop (𝓝 (s₁ / (2 * (s₁ + s₂)))) := by
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = s₁ + s₂ := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = w 0 a b - w 0 c d := ⟨_, rfl⟩
  rw [← hS]
  have h1 := (Real.tendsto_exp_neg_atTop_nhds_zero.mul_const (δ / (2 * S))).const_add
    (s₁ / (2 * S))
  rw [zero_mul, add_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  obtain ⟨e1, e2⟩ := square_flow_paper hG hac hbd ha hb hc hd hw h0 ht
  obtain ⟨e3, -⟩ := square_flow_paper hG hbd hac.symm (fun v => (hb v).trans or_comm) hc
    (fun v => (hd v).trans or_comm) ha hw h0 ht
  have e4 : edgeSum G (w t) = Real.exp (-t) * S := by
    rw [edgeSum_square hG.connected hac hbd ha hb hc hd (hw.symm t (Set.mem_Ici.2 ht)), hS, h₁, h₂]
    linarith
  have e5 : Real.exp (-2 * t) = Real.exp (-t) * Real.exp (-t) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have e6 : w t a b = Real.exp (-t) * ((s₁ + Real.exp (-t) * δ) / 2) := by
    rw [e2, e5, ← h₁, ← hδ]
    ring
  rw [e4, e6, mul_div_mul_left _ _ (Real.exp_pos _).ne']
  ring

/-- If `E x = α + O(e^{-γ t})` and `E s = σ + O(e^{-γ t})` with `E`, `σ` and `γ` positive, then
`x / s = α / σ + O(e^{-γ t})`. -/
theorem div_isBigO {E x s : ℝ → ℝ} {α σ γ A B : ℝ} (hγ : 0 < γ) (hσ : 0 < σ) (hE : ∀ t, 0 < E t)
    (hx : ∀ t : ℝ, 0 ≤ t → |E t * x t - α| ≤ A * Real.exp (-γ * t))
    (hs : ∀ t : ℝ, 0 ≤ t → |E t * s t - σ| ≤ B * Real.exp (-γ * t)) :
    (fun t => x t / s t - α / σ) =O[atTop] fun t => Real.exp (-γ * t) := by
  have hlim : Tendsto (fun t : ℝ => B * Real.exp (-(γ * t))) atTop (𝓝 0) := by
    have h1 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop hγ)).const_mul B
    rw [mul_zero] at h1
    exact h1
  refine Asymptotics.IsBigO.of_bound ((A * σ + |α| * B) * (2 / σ / σ)) ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ), hlim.eventually_lt_const (half_pos hσ)] with t ht h0
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = Real.exp (-γ * t) := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = E t * x t := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = E t * s t := ⟨_, rfl⟩
  have he0 : 0 < e := by
    rw [he]
    exact Real.exp_pos _
  have h1 := abs_le.1 (hx t ht)
  have h2 := abs_le.1 (hs t ht)
  rw [← he, ← hX] at h1
  rw [← he, ← hY] at h2
  rw [← neg_mul, ← he] at h0
  have hY0 : σ / 2 < Y := by linarith [h2.1]
  have hY1 : 0 < Y := by linarith
  -- the numerator of the difference
  have h3 : |X * σ - Y * α| ≤ (A * σ + |α| * B) * e := by
    have h4 : |(X - α) * σ| ≤ A * e * σ := by
      rw [abs_mul, abs_of_pos hσ]
      exact mul_le_mul_of_nonneg_right (abs_le.2 h1) hσ.le
    have h5 : |(Y - σ) * α| ≤ B * e * |α| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (abs_le.2 h2) (abs_nonneg α)
    have h6 := abs_le.1 h4
    have h7 := abs_le.1 h5
    exact abs_le.2 ⟨by linarith [h6.1, h7.2], by linarith [h6.2, h7.1]⟩
  have h4 : x t / s t - α / σ = (X * σ - Y * α) / (Y * σ) := by
    rw [← div_sub_div _ _ hY1.ne' hσ.ne', hX, hY, mul_div_mul_left _ _ (hE t).ne']
  have h5 : 1 ≤ 2 / σ / σ * (Y * σ) := by
    rw [mul_comm Y σ, ← mul_assoc, div_mul_cancel₀ _ hσ.ne', div_mul_eq_mul_div, le_div_iff₀ hσ]
    linarith
  show ‖x t / s t - α / σ‖ ≤ (A * σ + |α| * B) * (2 / σ / σ) * ‖Real.exp (-γ * t)‖
  rw [Real.norm_eq_abs, Real.norm_eq_abs, ← he, abs_of_pos he0, h4, abs_div,
    abs_of_pos (mul_pos hY1 hσ), div_le_iff₀ (mul_pos hY1 hσ)]
  calc |X * σ - Y * α| ≤ (A * σ + |α| * B) * e * 1 := by
        rw [mul_one]
        exact h3
    _ ≤ (A * σ + |α| * B) * e * (2 / σ / σ * (Y * σ)) :=
        mul_le_mul_of_nonneg_left h5 ((abs_nonneg _).trans h3)
    _ = (A * σ + |α| * B) * (2 / σ / σ) * e * (Y * σ) := by ring

/-- **Theorem 7.12 (b)** (Corollary E (d)) for the normalized lengths. -/
theorem triangle_leaf_normalized (hG : G.Connected)
    (ha : ∀ v, G.Adj a v ↔ v = b ∨ v = c ∨ v = l) (hb : ∀ v, G.Adj b v ↔ v = a ∨ v = c)
    (hc : ∀ v, G.Adj c v ↔ v = a ∨ v = b) (hl : ∀ v, G.Adj l v ↔ v = a) (hbl : b ≠ l)
    (hcl : c ≠ l) {w : ℝ → V → V → ℝ} (hw : IsSolution G (simpleWalk G) w)
    (h0 : IsGeodesic G (w 0)) {ρ γ : ℝ} (hρ : ρ = (Real.sqrt 33 - 1) / 4)
    (hγ : γ = (3 + Real.sqrt 33) / 12) :
    ((fun t => w t b c / edgeSum G (w t)) =O[atTop] fun t => Real.exp (-γ * t)) ∧
      ((fun t => w t a b / edgeSum G (w t) - 1 / (2 + ρ)) =O[atTop] fun t => Real.exp (-γ * t)) ∧
      ((fun t => w t a c / edgeSum G (w t) - 1 / (2 + ρ)) =O[atTop] fun t => Real.exp (-γ * t)) ∧
      (fun t => w t a l / edgeSum G (w t) - ρ / (2 + ρ)) =O[atTop] fun t => Real.exp (-γ * t) := by
  obtain ⟨m, C, hm, hrate⟩ := triangle_leaf_rate_paper hG ha hb hc hl hbl hcl hw h0
  rw [← hρ, ← hγ] at hrate
  have hs : 1 ≤ Real.sqrt 33 := Real.one_le_sqrt.2 (by norm_num)
  have hγ0 : 0 < γ := by
    rw [hγ]
    linarith
  have hρ0 : 0 < 2 + ρ := by
    rw [hρ]
    linarith
  have hσ := mul_pos hρ0 hm
  have hE : ∀ t : ℝ, 0 < Real.exp ((15 - Real.sqrt 33) / 12 * t) := fun t => Real.exp_pos _
  -- the total length
  have hsum : ∀ t : ℝ, 0 ≤ t → |Real.exp ((15 - Real.sqrt 33) / 12 * t) * edgeSum G (w t) -
      (2 + ρ) * m| ≤ 4 * C * Real.exp (-γ * t) := fun t ht => by
    obtain ⟨h1, h2, h3, h4⟩ := hrate t ht
    have k1 := abs_le.1 h1
    have k2 := abs_le.1 h2
    have k3 := abs_le.1 h3
    have k4 := abs_le.1 h4
    rw [edgeSum_leaf hG ha hb hc hl hbl hcl (hw.symm t (Set.mem_Ici.2 ht))]
    exact abs_le.2 ⟨by linarith [k1.1, k2.1, k3.1, k4.1], by linarith [k1.2, k2.2, k3.2, k4.2]⟩
  have e1 : m / ((2 + ρ) * m) = 1 / (2 + ρ) := by
    rw [← mul_div_mul_right 1 (2 + ρ) hm.ne', one_mul]
  have e2 : ρ * m / ((2 + ρ) * m) = ρ / (2 + ρ) := mul_div_mul_right _ _ hm.ne'
  have h1 := div_isBigO hγ0 hσ hE (fun t ht => (hrate t ht).1) hsum
  have h2 := div_isBigO hγ0 hσ hE (fun t ht => (hrate t ht).2.1) hsum
  have h3 := div_isBigO hγ0 hσ hE (fun t ht => (hrate t ht).2.2.1) hsum
  have h4 := div_isBigO (α := 0) (x := fun t => w t b c) hγ0 hσ hE
    (fun t ht => by
      rw [sub_zero]
      exact (hrate t ht).2.2.2) hsum
  rw [e1] at h1 h2
  rw [e2] at h3
  simp only [zero_div, sub_zero] at h4
  exact ⟨h4, h1, h2, h3⟩

end normalized

end LLYFlow
