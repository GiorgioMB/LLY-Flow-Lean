/-
  The quotient of a graph by a lumpable partition, and the convergence of the flow (1.1) to an
  Einstein metric on such a quotient (Theorem 6.9 (i) to (iv), from which Theorem G follows).

  The vertices of the quotient are the classes of a partition of the vertices. Two classes are
  adjacent if an edge joins them, and the projected random walk steps from one class into another
  with the probability that all vertices of the first class have in common.

  The proof of the theorem is still missing.
-/
module

public import LLYFlow.MinFlow
public import LLYFlow.Convergence

@[expose] public section

set_option linter.unusedSectionVars false

open Filter Topology

namespace LLYFlow

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- The quotient of `G` by a partition: two different classes are adjacent if an edge of `G` joins
them. -/
def quotGraph (G : SimpleGraph V) (s : Setoid V) : SimpleGraph (Quotient s) where
  Adj C D := C ≠ D ∧ ∃ x y, G.Adj x y ∧ Quotient.mk s x = C ∧ Quotient.mk s y = D
  symm := ⟨fun _ _ ⟨h, x, y, e, hx, hy⟩ => ⟨h.symm, y, x, e.symm, hy, hx⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

open Classical in
/-- The projected random walk: the probability to step from the class `C` into the class `D`, read
off at one element of `C`. For a lumpable partition all elements give the same value
(`quotWalk_mk`). -/
noncomputable def quotWalk (p : V → V → ℝ) (s : Setoid V) (C D : Quotient s) : ℝ :=
  ∑ v with Quotient.mk s v = D, p C.out v

open Classical in
/-- `s` is a partition into connected classes that is lumpable for `p` and has at least two classes.
The partition into single vertices is allowed. -/
structure IsLumpable (G : SimpleGraph V) (p : V → V → ℝ) (s : Setoid V) : Prop where
  connected : ∀ x y, s x y → Relation.ReflTransGen (fun a b => G.Adj a b ∧ s a b) x y
  lumpable : ∀ x y, s x y → ∀ z, ∑ v with s z v, p x v = ∑ v with s z v, p y v
  not_top : ∃ x y, ¬s x y

open Classical in
/-- **Theorem 6.9** (i) to (iv). -/
theorem quotient_paper (hG : G.Connected) (hE : ∃ x y, G.Adj x y) {p : V → V → ℝ}
    (hp : IsKernel p) :
    ∃ (s : Setoid V) (κ : ℝ) (m : ℕ), IsLumpable G p s ∧
      -- (i), (ii): every solution converges after rescaling; `u` is an Einstein metric on the quotient
      (∀ w : ℝ → V → V → ℝ, IsSolution G p w →
        ∃ (q : V → V → ℝ) (u : Quotient s → Quotient s → ℝ),
          (∀ x y, G.Adj x y →
            Tendsto (fun t : ℝ => Real.exp (κ * t) * w t x y / t ^ m) atTop (𝓝 (q x y)) ∧
            0 ≤ q x y ∧ (q x y = 0 ↔ s x y)) ∧
          IsEinstein (quotGraph G s) (quotWalk p s) u κ ∧
          (∀ x y, pathDist G q x y =
            pathDist (quotGraph G s) u (Quotient.mk s x) (Quotient.mk s y)) ∧
          ∀ x y, G.Adj x y → ¬s x y → Tendsto (fun t => lly G p (w t) x y) atTop (𝓝 κ)) ∧
      -- (iii): `κ` is the smallest Einstein constant of a quotient
      (∀ (s' : Setoid V) (u : Quotient s' → Quotient s' → ℝ) (κ' : ℝ), IsLumpable G p s' →
        IsEinsteinMetric (quotGraph G s') (quotWalk p s') u κ' → κ ≤ κ') ∧
      -- (iv): `G` itself carries an Einstein metric iff the classes are single vertices
      ((∃ (u : V → V → ℝ) (κ' : ℝ), IsEinsteinMetric G p u κ') ↔ ∀ x y, s x y → x = y) ∧
      ((∀ x y, s x y → x = y) → m = 0) := by
  sorry

end LLYFlow
