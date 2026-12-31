/-
  The quotient of a graph by a lumpable partition, and the convergence of the flow (1.1) to an
  Einstein metric on such a quotient (Theorem 6.9 (i) to (iv), from which Theorem G follows).

  The vertices of the quotient are the classes of a partition of the vertices. Two classes are
  adjacent if an edge joins them, and the projected random walk steps from one class into another
  with the probability that all vertices of the first class have in common (`quotWalk_mk`). The
  quotient of a connected graph is connected (`quotGraph_connected`).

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

section quotient

variable {p : V → V → ℝ} {s : Setoid V}

open Classical in
/-- For a lumpable partition the projected random walk can be read off at every element of the
class. -/
theorem quotWalk_mk (h : IsLumpable G p s) (x : V) (D : Quotient s) :
    quotWalk p s (Quotient.mk s x) D = ∑ v with Quotient.mk s v = D, p x v := by
  -- the class `D` consists of the vertices that are equivalent to its element `D.out`
  have hD : ∀ v, Quotient.mk s v = D ↔ s D.out v := fun v =>
    eq_comm.trans Quotient.eq_mk_iff_out
  calc quotWalk p s (Quotient.mk s x) D
      = ∑ v with s D.out v, p (Quotient.mk s x).out v :=
        Finset.sum_congr (Finset.filter_congr fun v _ => hD v) fun _ _ => rfl
    _ = ∑ v with s D.out v, p x v := h.lumpable _ _ (Quotient.mk_out x) D.out
    _ = ∑ v with Quotient.mk s v = D, p x v :=
        Finset.sum_congr (Finset.filter_congr fun v _ => (hD v).symm) fun _ _ => rfl

open Classical in
/-- The projected random walk is a random walk on the classes. -/
theorem isKernel_quotWalk (hp : IsKernel p) : IsKernel (quotWalk p s) where
  nonneg C _ := Finset.sum_nonneg fun v _ => hp.nonneg C.out v
  sum_eq_one C := by
    -- every vertex lies in exactly one class
    have h : ∑ D, quotWalk p s C D = ∑ v, p C.out v := by
      unfold quotWalk
      convert Finset.sum_fiberwise Finset.univ (Quotient.mk s) (p C.out)
    exact h.trans (hp.sum_eq_one C.out)

/-- The quotient of a connected graph is connected. -/
theorem quotGraph_connected (hG : G.Connected) : (quotGraph G s).Connected where
  preconnected C D := by
    -- a walk in `G` projects to the quotient; its edges within a class are dropped
    have key : ∀ x y, G.Walk x y →
        (quotGraph G s).Reachable (Quotient.mk s x) (Quotient.mk s y) := by
      intro x y q
      induction q with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons x y z e q ih =>
        by_cases h : Quotient.mk s x = Quotient.mk s y
        · rw [h]
          exact ih
        · have h1 : (quotGraph G s).Adj (Quotient.mk s x) (Quotient.mk s y) :=
            ⟨h, x, y, e, rfl, rfl⟩
          exact h1.reachable.trans ih
    obtain ⟨x, rfl⟩ := Quotient.exists_rep C
    obtain ⟨y, rfl⟩ := Quotient.exists_rep D
    exact (hG.preconnected x y).elim fun q => key x y q
  nonempty := hG.nonempty.map (Quotient.mk s)

/-- The partitions of Theorem D are the ones of Theorem 6.9 without the partition into single
vertices. -/
theorem isNontrivialLumpable_iff :
    IsNontrivialLumpable G p s ↔ IsLumpable G p s ∧ ∃ x y, x ≠ y ∧ s x y :=
  ⟨fun h => ⟨⟨h.connected, h.lumpable, h.not_top⟩, h.not_bot⟩,
    fun h => ⟨h.1.connected, h.1.lumpable, h.2, h.1.not_top⟩⟩

end quotient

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
