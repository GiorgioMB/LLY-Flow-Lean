/-
  Theorem D(ii): if a graph has no nontrivial lumpable partition into connected classes and does not
  contain two edge-disjoint spanning trees, its geodesic Einstein metric is unique up to scaling.

  Let `v` and `w` be Einstein metrics and `m` the least value of `v / w`. By superadditivity,
  `u = v - m w` satisfies `T u = 0` on the edges at which the minimum is attained. These edges
  therefore connect all vertices (Lemma 6.1). The same holds for the edges at which `w / v` is
  minimal, so both sets contain a spanning tree, and the two trees share an edge.
-/
module

public import LLYFlow.Einstein
public import LLYFlow.Lumpable

@[expose] public section

set_option linter.unusedSectionVars false

namespace LLYFlow

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {p v w : V → V → ℝ} {κ κ₁ κ₂ : ℝ}

/-- The least ratio of two positive weightings. -/
theorem exists_min_ratio (hE : ∃ x y, G.Adj x y) (hv : ∀ x y, G.Adj x y → 0 < v x y)
    (hw : ∀ x y, G.Adj x y → 0 < w x y) :
    ∃ m : ℝ, 0 < m ∧ (∀ x y, G.Adj x y → m * w x y ≤ v x y) ∧
      ∃ x y, G.Adj x y ∧ v x y = m * w x y := by
  obtain ⟨x₀, y₀, e₀⟩ := hE
  have : Nonempty {e : V × V // G.Adj e.1 e.2} := ⟨⟨(x₀, y₀), e₀⟩⟩
  obtain ⟨⟨⟨a, b⟩, h⟩, hmin⟩ := Finite.exists_min
    fun e : {e : V × V // G.Adj e.1 e.2} => v e.1.1 e.1.2 / w e.1.1 e.1.2
  have hab : G.Adj a b := h
  refine ⟨v a b / w a b, div_pos (hv a b hab) (hw a b hab), fun x y e => ?_, a, b, hab, ?_⟩
  · have h1 : v a b / w a b ≤ v x y / w x y := hmin ⟨(x, y), e⟩
    exact (le_div_iff₀ (hw x y e)).1 h1
  · exact (div_mul_cancel₀ _ (hw a b hab).ne').symm

/-- `m T(w) + T(v - m w) ≤ T(v)`. -/
theorem transMap_split (hp : IsKernel p) (hconn : G.Preconnected) {m : ℝ} (hm : 0 ≤ m)
    (hw : ∀ x y, G.Adj x y → 0 ≤ w x y) (hle : ∀ x y, G.Adj x y → m * w x y ≤ v x y) (x y : V) :
    m * transMap G p w x y + transMap G p (fun a b => v a b - m * w a b) x y ≤
      transMap G p v x y := by
  have h1 := transMap_add (u := fun a b => m * w a b) (v := fun a b => v a b - m * w a b) hp hconn
    (fun a b e => mul_nonneg hm (hw a b e)) (fun a b e => sub_nonneg.2 (hle a b e)) x y
  have h2 := transMap_congr (G := G) (p := p) (w := fun a b => m * w a b + (v a b - m * w a b))
    (w' := v) (fun a b _ => by
      show m * w a b + (v a b - m * w a b) = v a b
      ring) x y
  rw [transMap_smul hp hconn hw hm x y, h2] at h1
  exact h1

/-- One inequality between the constants of two Einstein metrics (Theorem 4.2 (iv)). -/
theorem constant_le (hp : IsKernel p) (hconn : G.Preconnected) (hE : ∃ x y, G.Adj x y)
    (hv : IsEinstein G p v κ₁) (hw : IsEinstein G p w κ₂) : κ₁ ≤ κ₂ := by
  obtain ⟨m, hm, hle, x, y, e, hxy⟩ := exists_min_ratio hE hv.pos hw.pos
  have hw0 : ∀ x y, G.Adj x y → 0 ≤ w x y := fun x y e => (hw.pos x y e).le
  have h1 := transMap_split hp hconn hm.le hw0 hle x y
  have h2 := transMap_nonneg (w := fun a b => v a b - m * w a b) hp hconn
    (fun a b e => sub_nonneg.2 (hle a b e)) x y
  rw [hv.transMap_eq hp hconn e, hw.transMap_eq hp hconn e, hxy] at h1
  have h3 : 0 < m * w x y := mul_pos hm (hw.pos x y e)
  by_contra hcon
  have h4 : κ₂ < κ₁ := not_le.1 hcon
  have h5 := mul_pos (sub_pos.2 h4) h3
  linarith

/-- The edges at which the ratio of two Einstein metrics is minimal connect all vertices, unless the
random walk has a nontrivial lumpable partition into connected classes. -/
theorem connected_min (hp : IsKernel p) (hconn : G.Preconnected) (hE : ∃ x y, G.Adj x y)
    (hno : ¬∃ s : Setoid V, IsNontrivialLumpable G p s) (hv : IsEinstein G p v κ)
    (hw : IsEinstein G p w κ) :
    ∃ m : ℝ, 0 < m ∧ (∀ x y, G.Adj x y → m * w x y ≤ v x y) ∧
      ∃ H : SimpleGraph V, H.Connected ∧ H ≤ G ∧ ∀ x y, H.Adj x y → v x y = m * w x y := by
  obtain ⟨m, hm, hle, x, y, e, hxy⟩ := exists_min_ratio hE hv.pos hw.pos
  have hw0 : ∀ x y, G.Adj x y → 0 ≤ w x y := fun x y e => (hw.pos x y e).le
  obtain ⟨u, hu⟩ : ∃ u : V → V → ℝ, u = fun a b => v a b - m * w a b := ⟨_, rfl⟩
  have huab : ∀ a b, u a b = v a b - m * w a b := fun a b => by rw [hu]
  have hs : ∀ a b, u a b = u b a := fun a b => by
    rw [huab a b, huab b a, hv.symm a b, hw.symm a b]
  have hu0 : ∀ a b, G.Adj a b → 0 ≤ u a b := fun a b e => by
    rw [huab a b]
    exact sub_nonneg.2 (hle a b e)
  -- `T u` vanishes where `u` does
  have hT : ∀ a b, G.Adj a b → u a b = 0 → transMap G p u a b = 0 := fun a b e h0 => by
    have h1 := transMap_split hp hconn hm.le hw0 hle a b
    rw [← hu, hv.transMap_eq hp hconn e, hw.transMap_eq hp hconn e] at h1
    have h2 : v a b = m * w a b := by
      rw [huab a b] at h0
      linarith
    rw [h2] at h1
    refine le_antisymm ?_ (transMap_nonneg hp hconn hu0 a b)
    linarith
  refine ⟨m, hm, hle, zeroGraph G u hs, ?_, fun a b h => (zeroGraph_adj.1 h).1, fun a b h => ?_⟩
  · have hpre : (zeroGraph G u hs).Preconnected := fun a b => by
      by_contra h
      refine hno ⟨_, isNontrivialLumpable_zeroGraph hp hconn hs hu0 hT ⟨x, y, e, ?_⟩ ⟨a, b, h⟩⟩
      rw [huab x y, hxy, sub_self]
    have : Nonempty V := ⟨x⟩
    exact ⟨hpre⟩
  · have h1 := (zeroGraph_adj.1 h).2
    rw [huab a b] at h1
    linarith

/-- **Theorem D(ii)** for a general random walk. -/
theorem isEinstein_unique (hp : IsKernel p) (hconn : G.Preconnected) (hE : ∃ x y, G.Adj x y)
    (hno : ¬∃ s : Setoid V, IsNontrivialLumpable G p s)
    (htree : ¬∃ T₁ T₂ : SimpleGraph V, T₁ ≤ G ∧ T₂ ≤ G ∧ T₁.IsTree ∧ T₂.IsTree ∧
      ∀ x y, T₁.Adj x y → ¬T₂.Adj x y)
    (hv : IsEinstein G p v κ₁) (hw : IsEinstein G p w κ₂) :
    κ₁ = κ₂ ∧ ∃ c : ℝ, 0 < c ∧ ∀ x y, G.Adj x y → v x y = c * w x y := by
  have hκ : κ₁ = κ₂ := le_antisymm (constant_le hp hconn hE hv hw) (constant_le hp hconn hE hw hv)
  subst hκ
  obtain ⟨m, hm, hmle, H₁, hH₁, hG₁, h₁⟩ := connected_min hp hconn hE hno hv hw
  obtain ⟨n, hn, hnle, H₂, hH₂, hG₂, h₂⟩ := connected_min hp hconn hE hno hw hv
  obtain ⟨T₁, hT₁, ht₁⟩ := hH₁.exists_isTree_le
  obtain ⟨T₂, hT₂, ht₂⟩ := hH₂.exists_isTree_le
  -- the two spanning trees share an edge
  obtain ⟨x, y, e₁, e₂⟩ : ∃ x y, T₁.Adj x y ∧ T₂.Adj x y := by
    by_contra h
    exact htree ⟨T₁, T₂, hT₁.trans hG₁, hT₂.trans hG₂, ht₁, ht₂,
      fun x y e₁ e₂ => h ⟨x, y, e₁, e₂⟩⟩
  have a₁ : v x y = m * w x y := h₁ x y (hT₁ e₁)
  have a₂ : w x y = n * v x y := h₂ x y (hT₂ e₂)
  have hvpos : 0 < v x y := hv.pos x y (hG₁ (hT₁ e₁))
  have hmn : m * n = 1 := by
    have h3 : m * n * v x y = 1 * v x y := by
      calc m * n * v x y = m * (n * v x y) := by ring
        _ = v x y := by rw [← a₂, ← a₁]
        _ = 1 * v x y := (one_mul _).symm
    exact mul_right_cancel₀ hvpos.ne' h3
  refine ⟨rfl, m, hm, fun a b e => le_antisymm ?_ (hmle a b e)⟩
  have h3 := mul_le_mul_of_nonneg_left (hnle a b e) hm.le
  calc v a b = m * n * v a b := by rw [hmn, one_mul]
    _ = m * (n * v a b) := by ring
    _ ≤ m * w a b := h3

/-- A graph with at most `2 |V| - 3` edges does not contain two edge-disjoint spanning trees. -/
theorem not_two_trees [Fintype G.edgeSet] (hcard : G.edgeFinset.card + 3 ≤ 2 * Fintype.card V) :
    ¬∃ T₁ T₂ : SimpleGraph V, T₁ ≤ G ∧ T₂ ≤ G ∧ T₁.IsTree ∧ T₂.IsTree ∧
      ∀ x y, T₁.Adj x y → ¬T₂.Adj x y := by
  classical
  rintro ⟨T₁, T₂, h₁, h₂, t₁, t₂, hd⟩
  have c₁ := t₁.card_edgeFinset
  have c₂ := t₂.card_edgeFinset
  have hdis : Disjoint T₁.edgeFinset T₂.edgeFinset := by
    rw [Finset.disjoint_left]
    intro e
    induction e using Sym2.ind with
    | h x y =>
      intro e₁ e₂
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at e₁ e₂
      exact hd x y e₁ e₂
  have hsub : T₁.edgeFinset ∪ T₂.edgeFinset ⊆ G.edgeFinset :=
    Finset.union_subset (SimpleGraph.edgeFinset_subset_edgeFinset.2 h₁)
      (SimpleGraph.edgeFinset_subset_edgeFinset.2 h₂)
  have hle := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdis] at hle
  omega

/-- **Theorem D(ii)**, uniqueness. Let `G` be a connected graph with at least one edge whose simple
random walk has no nontrivial lumpable partition into connected classes, and suppose that `G` does
not contain two edge-disjoint spanning trees. Then any two geodesic Einstein metrics on `G` are
positive multiples of each other. -/
theorem einstein_unique_paper [DecidableRel G.Adj] (hG : G.Connected) (hE : ∃ x y, G.Adj x y)
    (hno : ¬∃ s : Setoid V, IsNontrivialLumpable G (simpleWalk G) s)
    (htree : ¬∃ T₁ T₂ : SimpleGraph V, T₁ ≤ G ∧ T₂ ≤ G ∧ T₁.IsTree ∧ T₂.IsTree ∧
      ∀ x y, T₁.Adj x y → ¬T₂.Adj x y)
    (hv : IsEinstein G (simpleWalk G) v κ₁) (hw : IsEinstein G (simpleWalk G) w κ₂) :
    κ₁ = κ₂ ∧ ∃ c : ℝ, 0 < c ∧ ∀ x y, G.Adj x y → v x y = c * w x y :=
  isEinstein_unique (isKernel_of_connected hG hE) hG.preconnected hE hno htree hv hw

/-- **Theorem D(ii)** for graphs with at most `2 |V| - 3` edges, for instance trees and unicyclic
graphs. -/
theorem einstein_unique_sparse_paper [DecidableRel G.Adj] [Fintype G.edgeSet] (hG : G.Connected)
    (hE : ∃ x y, G.Adj x y) (hno : ¬∃ s : Setoid V, IsNontrivialLumpable G (simpleWalk G) s)
    (hcard : G.edgeFinset.card + 3 ≤ 2 * Fintype.card V)
    (hv : IsEinstein G (simpleWalk G) v κ₁) (hw : IsEinstein G (simpleWalk G) w κ₂) :
    κ₁ = κ₂ ∧ ∃ c : ℝ, 0 < c ∧ ∀ x y, G.Adj x y → v x y = c * w x y :=
  einstein_unique_paper hG hE hno (not_two_trees hcard) hv hw

end LLYFlow
