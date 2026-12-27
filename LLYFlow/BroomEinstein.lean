/-
  Proposition 7.14 for the graphs `B_{g,q}` with `g ≥ 6` and `q = 2, 3, 4`: existence of an unbalanced
  Einstein metric.
-/
module

public import LLYFlow.BroomCycle
public import LLYFlow.BroomMetric

@[expose] public section

namespace LLYFlow

/-- **Proposition 7.14** for `B_{g,q}`. For every `g ≥ 6` and `q = 2, 3, 4`, the graph `B_{g,q}` carries an
Einstein metric for the Lin–Lu–Yau curvature of the simple random walk, and this metric is
unbalanced. The lengths are `a j` on `c_j`, `η` on `v_0 h` and `ℓ` on the leaf edges. Every edge is a
shortest path between its ends, `𝒦(x, y) = κ w(x, y)` on every edge, and the three cycle edges
`c_g, c_1, c_2` together are longer than half the cycle. -/
theorem broom_einstein_paper {g q : ℕ} (hg : 6 ≤ g) (hq : q = 2 ∨ q = 3 ∨ q = 4)
    [DecidableRel (broom g q).Adj] :
    ∃ (a : ℕ → ℝ) (η ℓ κ : ℝ), (∀ j, 0 < a j) ∧ 0 < η ∧ 0 < ℓ ∧
      (∀ x y, (broom g q).Adj x y →
        pathDist (broom g q) (bw a η ℓ) x y = bw a η ℓ x y ∧
          IsCurv (pathDist (broom g q) (bw a η ℓ)) (simpleWalk (broom g q)) x y
            (κ * bw a η ℓ x y)) ∧
      ∑ j ∈ Finset.range g, a (j + 1) < 2 * (a g + a 1 + a 2) := by
  obtain ⟨n, rfl⟩ : ∃ n, g = n + 5 + 1 := ⟨g - 6, by omega⟩
  obtain ⟨a, η, ℓ, lam, M⟩ := exists_broomMetric n hq
  exact ⟨a, η, ℓ, -lam, M.pos, M.hub_pos, M.leaf_pos,
    fun x y e => M.einstein (by omega) e, M.unbalanced⟩

end LLYFlow
