/-
  Edge lengths, the length of a walk and the shortest-path distance. Edge lengths are functions
  `w : V → V → ℝ`, of which only the values on edges matter.
-/
module

public import Mathlib

@[expose] public section

namespace LLYFlow

variable {V : Type*} {G : SimpleGraph V}

/-- The sum of `w` over the edges of a walk; the length of the walk if `w` gives the edge lengths. -/
def len (w : V → V → ℝ) : {x y : V} → G.Walk x y → ℝ
  | _, _, SimpleGraph.Walk.nil => 0
  | _, _, SimpleGraph.Walk.cons (u := x) (v := y) _ p => w x y + len w p

theorem len_nil (w : V → V → ℝ) (x : V) : len w (SimpleGraph.Walk.nil : G.Walk x x) = 0 := rfl

theorem len_cons (w : V → V → ℝ) {x y z : V} (e : G.Adj x y) (p : G.Walk y z) :
    len w (SimpleGraph.Walk.cons e p) = w x y + len w p := rfl

theorem len_append (w : V → V → ℝ) {x y z : V} (p : G.Walk x y) (q : G.Walk y z) :
    len w (p.append q) = len w p + len w q := by
  induction p with
  | nil => rw [SimpleGraph.Walk.nil_append, len_nil, zero_add]
  | cons e p ih => rw [SimpleGraph.Walk.cons_append, len_cons, len_cons, ih, add_assoc]

theorem len_mono {w w' : V → V → ℝ} (h : ∀ x y, G.Adj x y → w x y ≤ w' x y) {x y : V}
    (p : G.Walk x y) : len w p ≤ len w' p := by
  induction p with
  | nil => rw [len_nil, len_nil]
  | cons e p ih => rw [len_cons, len_cons]; exact add_le_add (h _ _ e) ih

theorem len_nonneg {w : V → V → ℝ} (h : ∀ x y, G.Adj x y → 0 < w x y) {x y : V}
    (p : G.Walk x y) : 0 ≤ len w p := by
  induction p with
  | nil => rw [len_nil]
  | cons e p ih => rw [len_cons]; exact add_nonneg (h _ _ e).le ih

theorem len_reverse {w : V → V → ℝ} (hs : ∀ x y, w x y = w y x) {x y : V} (p : G.Walk x y) :
    len w p.reverse = len w p := by
  induction p with
  | nil => rfl
  | @cons x y z e p ih =>
    simp only [SimpleGraph.Walk.reverse_cons, len_append, len_cons, len_nil, ih]
    rw [hs y x]; ring

/-- If `ρ` satisfies the triangle inequality and `ρ ≤ w` on edges, then `ρ x y` is at most the
length of every walk from `x` to `y ≠ x`. -/
theorem rho_le_len {ρ w : V → V → ℝ} (htri : ∀ x y z, ρ x z ≤ ρ x y + ρ y z)
    (hw : ∀ x y, G.Adj x y → ρ x y ≤ w x y) {x y : V} (p : G.Walk x y) :
    (x = y ∧ len w p = 0) ∨ ρ x y ≤ len w p := by
  induction p with
  | nil => exact Or.inl ⟨rfl, rfl⟩
  | @cons x y z e p ih =>
    right
    have he := hw _ _ e
    rw [len_cons]
    rcases ih with ⟨hyz, h0⟩ | h
    · rw [h0, add_zero, ← hyz]; exact he
    · exact (htri x y z).trans (add_le_add he h)

/-- `d` is the shortest-path distance of the edge lengths `w`: `d x y` is the least length of a walk
from `x` to `y`. In particular `G` is connected. -/
structure IsDist (G : SimpleGraph V) (w d : V → V → ℝ) : Prop where
  le_len : ∀ {x y : V} (p : G.Walk x y), d x y ≤ len w p
  attained : ∀ x y : V, ∃ p : G.Walk x y, len w p = d x y

namespace IsDist

variable {w d : V → V → ℝ}

theorem triangle (h : IsDist G w d) (x y z : V) : d x z ≤ d x y + d y z := by
  obtain ⟨p, hp⟩ := h.attained x y
  obtain ⟨q, hq⟩ := h.attained y z
  have := h.le_len (p.append q)
  rw [len_append, hp, hq] at this
  exact this

theorem nonneg (h : IsDist G w d) (hw : ∀ x y, G.Adj x y → 0 < w x y) (x y : V) : 0 ≤ d x y := by
  obtain ⟨p, hp⟩ := h.attained x y
  rw [← hp]; exact len_nonneg hw p

theorem self (h : IsDist G w d) (hw : ∀ x y, G.Adj x y → 0 < w x y) (x : V) : d x x = 0 :=
  le_antisymm (h.le_len (SimpleGraph.Walk.nil : G.Walk x x)) (h.nonneg hw x x)

theorem le_edge (h : IsDist G w d) {x y : V} (e : G.Adj x y) : d x y ≤ w x y := by
  have := h.le_len (SimpleGraph.Walk.cons e (SimpleGraph.Walk.nil : G.Walk y y))
  rwa [len_cons, len_nil, add_zero] at this

theorem pos (h : IsDist G w d) (hw : ∀ x y, G.Adj x y → 0 < w x y) {x y : V} (hxy : x ≠ y) :
    0 < d x y := by
  obtain ⟨p, hp⟩ := h.attained x y
  rw [← hp]
  cases p with
  | nil => exact absurd rfl hxy
  | cons e p => rw [len_cons]; exact add_pos_of_pos_of_nonneg (hw _ _ e) (len_nonneg hw p)

theorem symm (h : IsDist G w d) (hs : ∀ x y, w x y = w y x) (x y : V) : d x y = d y x := by
  have key : ∀ a b, d a b ≤ d b a := fun a b => by
    obtain ⟨p, hp⟩ := h.attained b a
    have := h.le_len p.reverse
    rwa [len_reverse hs, hp] at this
  exact le_antisymm (key x y) (key y x)

/-- Longer edges give longer distances. -/
theorem mono {w' d' : V → V → ℝ} (h : IsDist G w d) (h' : IsDist G w' d')
    (hww : ∀ x y, G.Adj x y → w x y ≤ w' x y) (x y : V) : d x y ≤ d' x y := by
  obtain ⟨p, hp⟩ := h'.attained x y
  rw [← hp]; exact (h.le_len p).trans (len_mono hww p)

end IsDist

/-- **Lemma 2.8** (metric closure). The distances of the endpoints of the edges are again edge
lengths, and their shortest-path distance is `d`. -/
theorem closure_paper {w d : V → V → ℝ} (h : IsDist G w d) (hw : ∀ x y, G.Adj x y → 0 < w x y) :
    IsDist G d d where
  le_len {x y} p := by
    rcases rho_le_len (w := d) h.triangle (fun _ _ _ => le_rfl) p with ⟨hxy, h0⟩ | h1
    · rw [h0, hxy, h.self hw]
    · exact h1
  attained x y := by
    obtain ⟨p, hp⟩ := h.attained x y
    refine ⟨p, le_antisymm ?_ ?_⟩
    · rw [← hp]; exact len_mono (fun _ _ e => h.le_edge e) p
    · rcases rho_le_len (w := d) h.triangle (fun _ _ _ => le_rfl) p with ⟨hxy, h0⟩ | h1
      · rw [h0, hxy, h.self hw]
      · exact h1

end LLYFlow
