/-
  Lumpable partitions and the zeros of the transport map (Lemma 6.1). If `u` is a weighting such that
  `T u` vanishes on every edge of length zero, then the partition of the vertices into the connected
  components of the graph of these edges is lumpable for the random walk.
-/
module

public import LLYFlow.TransportMap

@[expose] public section

set_option linter.unusedSectionVars false

namespace LLYFlow

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {p u : V → V → ℝ}

open Classical in
/-- `s` is a nontrivial partition of the vertices into connected classes that is lumpable for the
random walk `p`. -/
structure IsNontrivialLumpable (G : SimpleGraph V) (p : V → V → ℝ) (s : Setoid V) : Prop where
  /-- Two vertices in the same class are joined by a path of `G` within the class. -/
  connected : ∀ x y, s x y → Relation.ReflTransGen (fun a b => G.Adj a b ∧ s a b) x y
  /-- Two vertices in the same class step into each class with the same probability. -/
  lumpable : ∀ x y, s x y → ∀ z, ∑ v with s z v, p x v = ∑ v with s z v, p y v
  /-- The partition is not the one into single vertices. -/
  not_bot : ∃ x y, x ≠ y ∧ s x y
  /-- There is more than one class. -/
  not_top : ∃ x y, ¬s x y

/-- The graph of the edges of length zero. -/
def zeroGraph (G : SimpleGraph V) (u : V → V → ℝ) (hs : ∀ x y, u x y = u y x) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ u x y = 0
  symm := ⟨fun x y h => ⟨h.1.symm, by rw [hs y x]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

theorem zeroGraph_adj {hs : ∀ x y, u x y = u y x} {x y : V} :
    (zeroGraph G u hs).Adj x y ↔ G.Adj x y ∧ u x y = 0 := Iff.rfl

/-- The positive lengths are bounded away from zero. -/
theorem exists_pos_le (hu : ∀ x y, G.Adj x y → 0 ≤ u x y) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x y, G.Adj x y → u x y ≠ 0 → δ ≤ u x y := by
  rcases isEmpty_or_nonempty {e : V × V // G.Adj e.1 e.2 ∧ u e.1 e.2 ≠ 0} with hV | hV
  · exact ⟨1, one_pos, fun x y e h => (hV.false ⟨(x, y), e, h⟩).elim⟩
  · obtain ⟨⟨⟨a, b⟩, h1, h2⟩, hmin⟩ := Finite.exists_min
      fun e : {e : V × V // G.Adj e.1 e.2 ∧ u e.1 e.2 ≠ 0} => u e.1.1 e.1.2
    exact ⟨u a b, lt_of_le_of_ne (hu a b h1) (Ne.symm h2), fun x y e h => hmin ⟨(x, y), e, h⟩⟩

/-- Along an edge of length zero with `T u = 0`, the walk gives the same mean to every function that
is constant along the edges of length zero. -/
theorem sum_eq_of_zero (hp : IsKernel p) (hconn : G.Preconnected)
    (hu : ∀ x y, G.Adj x y → 0 ≤ u x y)
    (hT : ∀ x y, G.Adj x y → u x y = 0 → transMap G p u x y = 0) {χ : V → ℝ}
    (hχ : ∀ a b, G.Adj a b → u a b = 0 → χ a = χ b) (hχ1 : ∀ a b, |χ a - χ b| ≤ 1) {x y : V}
    (e : G.Adj x y) (h0 : u x y = 0) (h0' : u y x = 0) :
    ∑ v, p x v * χ v = ∑ v, p y v * χ v := by
  obtain ⟨δ, hδ, hδu⟩ := exists_pos_le hu
  have hL : EdgeLip G u fun s => δ * χ s := fun a b h => by
    show |δ * χ a - δ * χ b| ≤ u a b
    have h1 : δ * χ a - δ * χ b = δ * (χ a - χ b) := by ring
    rw [h1, abs_mul, abs_of_pos hδ]
    by_cases h2 : u a b = 0
    · rw [hχ a b h h2, sub_self, abs_zero, mul_zero]
      exact hu a b h
    · have h3 := mul_le_mul_of_nonneg_left (hχ1 a b) hδ.le
      rw [mul_one] at h3
      exact h3.trans (hδu a b h h2)
  have h1 := gain_le_transMap hp hconn hL x y
  have h2 := gain_le_transMap hp hconn hL y x
  rw [hT x y e h0, gain_mul δ χ x y] at h1
  rw [hT y x e.symm h0', gain_comm, gain_mul δ χ x y] at h2
  have h3 : δ * gain p χ x y = 0 := le_antisymm h1 (by linarith)
  have h4 : gain p χ x y = 0 := (mul_eq_zero.1 h3).resolve_left hδ.ne'
  rw [gain_def, lap_eq hp χ y, lap_eq hp χ x, hχ x y e h0] at h4
  linarith

/-- **Lemma 6.1.** If `T u = 0` on the edges of length zero, then the connected components of the
graph of these edges form a lumpable partition into connected classes. -/
theorem isNontrivialLumpable_zeroGraph (hp : IsKernel p) (hconn : G.Preconnected)
    (hs : ∀ x y, u x y = u y x) (hu : ∀ x y, G.Adj x y → 0 ≤ u x y)
    (hT : ∀ x y, G.Adj x y → u x y = 0 → transMap G p u x y = 0)
    (hbot : ∃ x y, G.Adj x y ∧ u x y = 0) (htop : ∃ x y, ¬(zeroGraph G u hs).Reachable x y) :
    IsNontrivialLumpable G p (zeroGraph G u hs).reachableSetoid := by
  classical
  refine ⟨fun x y h => ?_, fun x y h z => ?_, ?_, htop⟩
  · -- the classes are connected
    have hpath : ∀ a b, (zeroGraph G u hs).Walk a b → Relation.ReflTransGen
        (fun a b => G.Adj a b ∧ (zeroGraph G u hs).reachableSetoid a b) a b := by
      intro a b q
      induction q with
      | nil => exact Relation.ReflTransGen.refl
      | cons e q ih =>
        exact Relation.ReflTransGen.head ⟨(zeroGraph_adj.1 e).1, e.reachable⟩ ih
    have h' : (zeroGraph G u hs).Reachable x y := h
    exact h'.elim fun q => hpath x y q
  · -- the indicator function of the class of `z`
    obtain ⟨χ, hχ⟩ : ∃ χ : V → ℝ, ∀ v, ((zeroGraph G u hs).Reachable z v → χ v = 1) ∧
        (¬(zeroGraph G u hs).Reachable z v → χ v = 0) :=
      ⟨fun v => if (zeroGraph G u hs).Reachable z v then 1 else 0,
        fun v => ⟨fun h => by simp [h], fun h => by simp [h]⟩⟩
    have hconst : ∀ c d, G.Adj c d → u c d = 0 → χ c = χ d := fun c d e h0 => by
      have hcd : (zeroGraph G u hs).Adj c d := zeroGraph_adj.2 ⟨e, h0⟩
      by_cases hc : (zeroGraph G u hs).Reachable z c
      · rw [(hχ c).1 hc, (hχ d).1 (hc.trans hcd.reachable)]
      · rw [(hχ c).2 hc, (hχ d).2 fun hd => hc (hd.trans hcd.symm.reachable)]
    have hdiff : ∀ c d, |χ c - χ d| ≤ 1 := fun c d => by
      by_cases hc : (zeroGraph G u hs).Reachable z c <;>
        by_cases hd : (zeroGraph G u hs).Reachable z d
      · rw [(hχ c).1 hc, (hχ d).1 hd]; norm_num
      · rw [(hχ c).1 hc, (hχ d).2 hd]; norm_num
      · rw [(hχ c).2 hc, (hχ d).1 hd]; norm_num
      · rw [(hχ c).2 hc, (hχ d).2 hd]; norm_num
    -- all vertices of a class give it the same mean
    have hmean : ∀ a b, (zeroGraph G u hs).Walk a b →
        ∑ v, p a v * χ v = ∑ v, p b v * χ v := by
      intro a b q
      induction q with
      | nil => rfl
      | cons e q ih =>
        have h1 := zeroGraph_adj.1 e
        have h2 := zeroGraph_adj.1 e.symm
        exact (sum_eq_of_zero hp hconn hu hT hconst hdiff h1.1 h1.2 h2.2).trans ih
    have h' : (zeroGraph G u hs).Reachable x y := h
    refine Eq.trans ?_ ((h'.elim fun q => hmean x y q).trans ?_)
    · rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun v _ => ?_
      split_ifs with h1
      · rw [(hχ v).1 h1, mul_one]
      · rw [(hχ v).2 h1, mul_zero]
    · rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun v _ => ?_
      split_ifs with h1
      · rw [(hχ v).1 h1, mul_one]
      · rw [(hχ v).2 h1, mul_zero]
  · obtain ⟨x, y, e, h0⟩ := hbot
    have h1 : (zeroGraph G u hs).Adj x y := zeroGraph_adj.2 ⟨e, h0⟩
    exact ⟨x, y, e.ne, h1.reachable⟩

end LLYFlow
