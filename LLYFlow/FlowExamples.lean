/-
  Convergence of the flow on trees and on unicyclic graphs: Theorem F (iii) and Corollary 7.1, the
  latter without the rate. Existence and uniqueness of the Einstein metric and its position in the
  geodesic cone are combined with Theorem D (iii).
-/
module

public import LLYFlow.Convergence
public import LLYFlow.UnicyclicPosition

@[expose] public section

set_option linter.unusedSectionVars false

open Filter Topology

namespace LLYFlow

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **Theorem F (iii)** for the flow. Let `G` be a unicyclic graph that is not the four-cycle and
not a triangle with trees attached at two vertices or less. Then there is a geodesic Einstein metric
`u` with the following property: for all initial lengths the solution of (1.1) is geodesic from some
time on, and `e^{κ t} w(t)` converges to a multiple of `u`. This includes the cycles with at least
five edges. -/
theorem unicyclic_flow_paper (hG : IsUnicyclic G) (h3 : ¬(G.girth = 3 ∧ decorated G ≤ 2))
    (h4 : ¬(G.girth = 4 ∧ decorated G = 0)) :
    ∃ (u : V → V → ℝ) (κ : ℝ), IsEinstein G (simpleWalk G) u κ ∧
      ∀ w : ℝ → V → V → ℝ, IsSolution G (simpleWalk G) w →
        (∃ T : ℝ, 0 ≤ T ∧ ∀ t : ℝ, T ≤ t → IsGeodesic G (w t)) ∧
          ∃ c : ℝ, 0 < c ∧ ∀ x y, G.Adj x y →
            Tendsto (fun t => Real.exp (κ * t) * w t x y) atTop (𝓝 (c * u x y)) := by
  have h3' : ¬(G.girth = 3 ∧ decorated G ≤ 1) := fun h => h3 ⟨h.1, h.2.trans one_le_two⟩
  obtain ⟨u, κ, hu, huniq⟩ := unicyclic_unique_paper hG h3' h4
  have hE := hG.exists_adj
  refine ⟨u, κ, hu, fun w hw => ?_⟩
  exact attraction_paper hG.connected (isKernel_of_connected hG.connected hE) hE hu
    (fun v κ' hv => (huniq v κ' hv).2)
    (fun x y e q hq hq1 => unicyclic_interior_paper hG h3 hu e q hq hq1) hw

/-- **Corollary 7.1**, without the rate. On a tree there is a geodesic Einstein metric `u` such that
`e^{κ t} w(t)` converges to a multiple of `u`, for all initial lengths. -/
theorem tree_flow_paper (hG : G.IsTree) (hE : ∃ x y, G.Adj x y) :
    ∃ (u : V → V → ℝ) (κ : ℝ), IsEinstein G (simpleWalk G) u κ ∧
      ∀ w : ℝ → V → V → ℝ, IsSolution G (simpleWalk G) w →
        ∃ c : ℝ, 0 < c ∧ ∀ x y, G.Adj x y →
          Tendsto (fun t => Real.exp (κ * t) * w t x y) atTop (𝓝 (c * u x y)) := by
  classical
  have hconn := hG.connected
  have hg : G.girth = 0 := SimpleGraph.girth_eq_zero.2 hG.isAcyclic
  have hc : G.edgeFinset.card + 1 = Fintype.card V := hG.card_edgeFinset
  have h2 : 1 < Fintype.card V := by
    obtain ⟨x, y, e⟩ := hE
    exact Fintype.one_lt_card_iff.2 ⟨x, y, e.ne⟩
  have hcard : Nat.card G.edgeSet ≤ Nat.card V := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
    omega
  have hno : ¬∃ s : Setoid V, IsNontrivialLumpable G (simpleWalk G) s := fun hl => by
    rcases lumpable_unicyclic_paper hconn hcard hl with h | h
    · exact absurd (hg.symm.trans h.1) (by decide)
    · exact absurd (hg.symm.trans h.1) (by decide)
  obtain ⟨u, κ, hu⟩ := einstein_exists_paper hconn hE hno
  refine ⟨u, κ, hu, fun w hw => ?_⟩
  refine (attraction_paper hconn (isKernel_of_connected hconn hE) hE hu (fun v κ' hv => ?_)
    (fun x y e q hq hq1 => ?_) hw).2
  · exact (einstein_unique_sparse_paper hconn hE hno (by omega) hv hu).2
  · -- an edge is the only path between its ends
    have h1 : (⟨q, hq⟩ : G.Path x y) = SimpleGraph.Path.singleton e :=
      (hG.isAcyclic.subsingleton_path x y).elim _ _
    have h3 : q = SimpleGraph.Walk.cons e SimpleGraph.Walk.nil := congrArg Subtype.val h1
    exact absurd (show q.length = 1 by simp [h3]) hq1

/-- **Corollary 7.1**, uniqueness: on a tree with an edge, all geodesic Einstein metrics for the
simple random walk have the same constant, and they are proportional. -/
theorem tree_unique_paper (hG : G.IsTree) (hE : ∃ x y, G.Adj x y) {v w : V → V → ℝ} {κ₁ κ₂ : ℝ}
    (hv : IsEinstein G (simpleWalk G) v κ₁) (hw : IsEinstein G (simpleWalk G) w κ₂) :
    κ₁ = κ₂ ∧ ∃ c : ℝ, 0 < c ∧ ∀ x y, G.Adj x y → v x y = c * w x y := by
  classical
  have hconn := hG.connected
  have hg : G.girth = 0 := SimpleGraph.girth_eq_zero.2 hG.isAcyclic
  have hc : G.edgeFinset.card + 1 = Fintype.card V := hG.card_edgeFinset
  have h2 : 1 < Fintype.card V := by
    obtain ⟨x, y, e⟩ := hE
    exact Fintype.one_lt_card_iff.2 ⟨x, y, e.ne⟩
  have hcard : Nat.card G.edgeSet ≤ Nat.card V := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
    omega
  have hno : ¬∃ s : Setoid V, IsNontrivialLumpable G (simpleWalk G) s := fun hl => by
    rcases lumpable_unicyclic_paper hconn hcard hl with h | h
    · exact absurd (hg.symm.trans h.1) (by decide)
    · exact absurd (hg.symm.trans h.1) (by decide)
  exact einstein_unique_sparse_paper hconn hE hno (by omega) hv hw

end LLYFlow
