/-
  The shortest-path distance as an infimum over walks, and a criterion for Einstein metrics. A
  potential that changes by at most the length of the edge along every edge is `1`-Lipschitz, so it
  bounds distances from below and curvatures from above. No shortest path has to be computed.
-/
module

public import LLYFlow.LimitFree

@[expose] public section

set_option linter.unusedSectionVars false

namespace LLYFlow

section distance

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w p : V → V → ℝ} {f : V → ℝ}

/-- The shortest-path distance of the edge lengths `w`: the infimum of the lengths of the walks. -/
noncomputable def pathDist (G : SimpleGraph V) (w : V → V → ℝ) (x y : V) : ℝ :=
  ⨅ q : G.Walk x y, len w q

/-- `f` changes by at most the length of the edge along every edge. -/
def EdgeLip (G : SimpleGraph V) (w : V → V → ℝ) (f : V → ℝ) : Prop :=
  ∀ x y, G.Adj x y → |f x - f y| ≤ w x y

theorem pathDist_le (hw : ∀ x y, G.Adj x y → 0 < w x y) {x y : V} (q : G.Walk x y) :
    pathDist G w x y ≤ len w q := by
  unfold pathDist
  exact ciInf_le ⟨0, by rintro _ ⟨r, rfl⟩; exact len_nonneg hw r⟩ q

theorem pathDist_le_edge (hw : ∀ x y, G.Adj x y → 0 < w x y) {x y : V} (e : G.Adj x y) :
    pathDist G w x y ≤ w x y := by
  have h := pathDist_le hw (SimpleGraph.Walk.cons e (SimpleGraph.Walk.nil : G.Walk y y))
  rwa [len_cons, len_nil, add_zero] at h

theorem pathDist_comm (hconn : G.Preconnected) (hs : ∀ x y, w x y = w y x)
    (hw : ∀ x y, G.Adj x y → 0 < w x y) (x y : V) : pathDist G w x y = pathDist G w y x := by
  have key : ∀ a b, pathDist G w a b ≤ pathDist G w b a := fun a b => by
    haveI : Nonempty (G.Walk b a) := hconn b a
    show pathDist G w a b ≤ ⨅ q : G.Walk b a, len w q
    refine le_ciInf fun q => ?_
    rw [← len_reverse hs q]
    exact pathDist_le hw q.reverse
  exact le_antisymm (key x y) (key y x)

theorem EdgeLip.le_len (hf : EdgeLip G w f) {x y : V} (q : G.Walk x y) :
    |f x - f y| ≤ len w q := by
  induction q with
  | nil => rw [sub_self, abs_zero, len_nil]
  | @cons x y z e q ih =>
    rw [len_cons]
    calc |f x - f z| ≤ |f x - f y| + |f y - f z| := abs_sub_le _ _ _
      _ ≤ w x y + len w q := add_le_add (hf x y e) ih

theorem EdgeLip.lip (hconn : G.Preconnected) (hf : EdgeLip G w f) : Lip (pathDist G w) f :=
  fun a b => by
    haveI : Nonempty (G.Walk a b) := hconn a b
    show |f a - f b| ≤ ⨅ q : G.Walk a b, len w q
    exact le_ciInf fun q => hf.le_len q

theorem Lip.edge (hw : ∀ x y, G.Adj x y → 0 < w x y) (hf : Lip (pathDist G w) f) {x y : V}
    (e : G.Adj x y) : |f x - f y| ≤ w x y :=
  (hf x y).trans (pathDist_le_edge hw e)

end distance

section symmetry

variable {V : Type*} [Fintype V] {d p : V → V → ℝ}

theorem lap_const_sub (f : V → ℝ) (c : ℝ) (x : V) : lap p (fun s => c - f s) x = -lap p f x := by
  unfold lap
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun y _ => by ring

theorem Admissible.reflect (hs : ∀ a b, d a b = d b a) {x y : V} {f : V → ℝ}
    (hf : Admissible d x y f) : Admissible d y x (fun s => d x y - f s) := by
  obtain ⟨h1, h2, h3⟩ := hf
  refine ⟨fun a b => ?_, ?_, ?_⟩
  · show |d x y - f a - (d x y - f b)| ≤ d a b
    have h4 : d x y - f a - (d x y - f b) = f b - f a := by ring
    rw [h4, hs a b]; exact h1 b a
  · show d x y - f y = 0
    rw [h3, sub_self]
  · show d x y - f x = d y x
    rw [h2, sub_zero, hs x y]

/-- The curvature of a pair does not depend on the order of its vertices. -/
theorem IsCurv.symm (hs : ∀ a b, d a b = d b a) {x y : V} {k : ℝ} (h : IsCurv d p x y k) :
    IsCurv d p y x k := by
  obtain ⟨⟨f, hf, hk⟩, hlow⟩ := h
  have hf' : Admissible d x y f := hf
  have hk' : lap p f x - lap p f y = k := hk
  constructor
  · refine ⟨_, hf'.reflect hs, ?_⟩
    show lap p (fun s => d x y - f s) y - lap p (fun s => d x y - f s) x = k
    rw [lap_const_sub, lap_const_sub]; linarith
  · rintro _ ⟨g, hg, rfl⟩
    have hg' : Admissible d y x g := hg
    show k ≤ lap p g y - lap p g x
    have h1 : k ≤ lap p (fun s => d y x - g s) x - lap p (fun s => d y x - g s) y :=
      hlow ⟨_, hg'.reflect hs, rfl⟩
    rw [lap_const_sub, lap_const_sub] at h1
    linarith

end symmetry

section criterion

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w p : V → V → ℝ} {κ : ℝ} {x y : V}

/-- The Einstein condition on the pair `x y`: it is a shortest path of length `w x y`, and
`𝒦(x, y) = κ w(x, y)`. -/
def EdgeEinstein (G : SimpleGraph V) (w p : V → V → ℝ) (κ : ℝ) (x y : V) : Prop :=
  pathDist G w x y = w x y ∧ IsCurv (pathDist G w) p x y (κ * w x y)

theorem edgeEinstein_of (hconn : G.Preconnected) (hw : ∀ x y, G.Adj x y → 0 < w x y)
    (e : G.Adj x y) {F : V → ℝ} (hF : EdgeLip G w F) (hx : F x = 0) (hy : F y = w x y)
    (hval : lap p F x - lap p F y = κ * w x y)
    (hlow : ∀ f, Lip (pathDist G w) f → f x = 0 → f y = w x y →
      κ * w x y ≤ lap p f x - lap p f y) : EdgeEinstein G w p κ x y := by
  have hL := hF.lip hconn
  have hd : pathDist G w x y = w x y := by
    refine le_antisymm (pathDist_le_edge hw e) ?_
    have h := hL.le' x y
    rw [hx, hy, sub_zero] at h
    exact h
  refine ⟨hd, ⟨F, ⟨hL, hx, hy.trans hd.symm⟩, hval⟩, ?_⟩
  rintro _ ⟨f, ⟨hf, hfx, hfy⟩, rfl⟩
  exact hlow f hf hfx (hfy.trans hd)

theorem EdgeEinstein.symm (hconn : G.Preconnected) (hs : ∀ x y, w x y = w y x)
    (hw : ∀ x y, G.Adj x y → 0 < w x y) (h : EdgeEinstein G w p κ x y) :
    EdgeEinstein G w p κ y x := by
  have hc := pathDist_comm hconn hs hw
  refine ⟨by rw [hc y x, h.1, hs x y], ?_⟩
  rw [hs y x]
  exact h.2.symm hc

end criterion

section laplacian

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The Laplacian of the simple random walk, given the set of neighbours. -/
theorem lap_simpleWalk (f : V → ℝ) (x : V) (N : Finset V) (hN : ∀ y, G.Adj x y ↔ y ∈ N) :
    lap (simpleWalk G) f x = (∑ y ∈ N, (f y - f x)) / (N.card : ℝ) := by
  have hset : G.neighborFinset x = N := by
    ext y; rw [SimpleGraph.mem_neighborFinset]; exact hN y
  have hdeg : G.degree x = N.card := by
    rw [← hset, SimpleGraph.card_neighborFinset_eq_degree]
  have hfil : (Finset.univ.filter fun y => G.Adj x y) = N := by
    ext y
    rw [Finset.mem_filter]
    exact ⟨fun h => (hN y).1 h.2, fun h => ⟨Finset.mem_univ y, (hN y).2 h⟩⟩
  calc lap (simpleWalk G) f x
      = ∑ y, if G.Adj x y then ((G.degree x : ℝ)⁻¹ * (f y - f x)) else 0 := by
        unfold lap simpleWalk
        exact Finset.sum_congr rfl fun y _ => by rw [ite_mul, zero_mul]
    _ = ∑ y ∈ Finset.univ.filter (fun y => G.Adj x y), (G.degree x : ℝ)⁻¹ * (f y - f x) :=
        (Finset.sum_filter _ _).symm
    _ = (∑ y ∈ N, (f y - f x)) / (N.card : ℝ) := by
        rw [hfil, hdeg, ← Finset.mul_sum, div_eq_inv_mul]

theorem lap_one (f : V → ℝ) {x a : V} (h : ∀ y, G.Adj x y ↔ y = a) :
    lap (simpleWalk G) f x = f a - f x := by
  rw [lap_simpleWalk f x {a} fun y => by rw [h y, Finset.mem_singleton], Finset.sum_singleton,
    Finset.card_singleton, Nat.cast_one, div_one]

theorem lap_two (f : V → ℝ) {x a b : V} (h : ∀ y, G.Adj x y ↔ y = a ∨ y = b) (hab : a ≠ b) :
    lap (simpleWalk G) f x = ((f a - f x) + (f b - f x)) / 2 := by
  rw [lap_simpleWalk f x {a, b} fun y => by rw [h y, Finset.mem_insert, Finset.mem_singleton],
    Finset.sum_pair hab, Finset.card_pair hab]
  norm_num

theorem lap_three (f : V → ℝ) {x a b c : V} (h : ∀ y, G.Adj x y ↔ y = a ∨ y = b ∨ y = c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    lap (simpleWalk G) f x = ((f a - f x) + (f b - f x) + (f c - f x)) / 3 := by
  have hcard : ({a, b, c} : Finset V).card = 3 :=
    Finset.card_eq_three.2 ⟨a, b, c, hab, hac, hbc, rfl⟩
  have hnot : a ∉ ({b, c} : Finset V) := by simp [hab, hac]
  rw [lap_simpleWalk f x {a, b, c} fun y => by
      rw [h y, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton],
    hcard, Finset.sum_insert hnot, Finset.sum_pair hbc]
  push_cast
  ring

end laplacian

end LLYFlow
