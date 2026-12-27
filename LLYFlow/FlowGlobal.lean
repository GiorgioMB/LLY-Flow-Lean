/-
  The flow `w' = -ρ(w) w` as a differential equation. The rate `ρ(w)` is any function of the lengths
  such that `ρ(w) w` is Lipschitz on boxes. A solution is a curve in the positive orthant of the
  functions on `V × V`; the coordinates of the pairs that are not edges are constant. If the
  solutions satisfy a priori bounds, `Orthant.lean` gives existence for all times and uniqueness.
-/
module

public import LLYFlow.Flow
public import LLYFlow.Orthant

@[expose] public section

set_option linter.unusedSectionVars false

namespace LLYFlow

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

section definitions

/-- `w` gives lengths to the edges: it is symmetric, and positive on the edges. -/
structure IsLength (G : SimpleGraph V) (w : V → V → ℝ) : Prop where
  symm : ∀ x y, w x y = w y x
  pos : ∀ x y, G.Adj x y → 0 < w x y

/-- The lengths of the edges lie in `[m, M]`. -/
def EdgeBox (G : SimpleGraph V) (m M : ℝ) (w : V → V → ℝ) : Prop :=
  ∀ x y, G.Adj x y → m ≤ w x y ∧ w x y ≤ M

/-- The rates `ρ(w)` for which `w' = -ρ(w) w` is a differential equation with a Lipschitz field:
`ρ(w)` is symmetric, depends only on the lengths of the edges, and `ρ(w) w` is Lipschitz in these
lengths on every box `[m, M]` with `0 < m`. -/
structure IsRate (G : SimpleGraph V) (ρ : (V → V → ℝ) → V → V → ℝ) : Prop where
  symm : ∀ w, IsLength G w → ∀ x y, G.Adj x y → ρ w x y = ρ w y x
  congr : ∀ w w' : V → V → ℝ, (∀ x y, G.Adj x y → w x y = w' x y) →
    ∀ x y, G.Adj x y → ρ w x y = ρ w' x y
  lip : ∀ m M : ℝ, 0 < m → ∃ L : ℝ, ∀ w w' : V → V → ℝ, IsLength G w → IsLength G w' →
    EdgeBox G m M w → EdgeBox G m M w' → ∀ δ : ℝ, (∀ x y, G.Adj x y → |w x y - w' x y| ≤ δ) →
      ∀ x y, G.Adj x y → |ρ w x y * w x y - ρ w' x y * w' x y| ≤ L * δ

/-- A priori bounds: up to any time `T`, the lengths of the edges stay between two positive
constants, for every solution of `w' = -ρ(w) w` that starts at `w₀`. -/
def FlowBounds (G : SimpleGraph V) (ρ : (V → V → ℝ) → V → V → ℝ) (w₀ : V → V → ℝ) : Prop :=
  ∀ T : ℝ, ∃ m M : ℝ, 0 < m ∧ (∀ x y, G.Adj x y → m < w₀ x y ∧ w₀ x y < M) ∧
    ∀ (w : ℝ → V → V → ℝ) (τ : ℝ), 0 < τ → τ ≤ T → w 0 = w₀ →
      IsFlow G (fun t => ρ (w t)) w (Set.Icc 0 τ) → ∀ x y, G.Adj x y → m < w τ x y ∧ w τ x y < M

theorem IsFlow.isLength {κ w : ℝ → V → V → ℝ} {I : Set ℝ} (h : IsFlow G κ w I) {t : ℝ}
    (ht : t ∈ I) : IsLength G (w t) := ⟨h.symm t ht, h.pos t ht⟩

/-- A solution on every interval `[0, T]` is a solution on `[0, ∞)`. -/
theorem isFlow_Ici {κ w : ℝ → V → V → ℝ} (h : ∀ T : ℝ, 0 ≤ T → IsFlow G κ w (Set.Icc 0 T)) :
    IsFlow G κ w (Set.Ici 0) where
  symm t ht := (h t ht).symm t ⟨ht, le_rfl⟩
  pos t ht := (h t ht).pos t ⟨ht, le_rfl⟩
  deriv t ht x y e := by
    have ht0 : 0 ≤ t := ht
    have h1 : t < t + 1 := lt_add_one t
    have h2 := (h (t + 1) (by linarith)).deriv t ⟨ht0, h1.le⟩ x y e
    refine h2.mono_of_mem_nhdsWithin ?_
    rw [← Set.Ici_inter_Iic]
    exact inter_mem_nhdsWithin _ (Iic_mem_nhds h1)

end definitions

section pairs

variable {w w₀ : V → V → ℝ} {u : V × V → ℝ} {x y : V}

open Classical in
/-- The lengths that a function on `V × V` defines: the mean of its values at `(x, y)` and `(y, x)`
if `x y` is an edge, and `w₀ x y` otherwise. -/
noncomputable def lengths (G : SimpleGraph V) (w₀ : V → V → ℝ) (u : V × V → ℝ) (x y : V) : ℝ :=
  if G.Adj x y then (u (x, y) + u (y, x)) / 2 else w₀ x y

open Classical in
/-- The function on `V × V` with the values of `w` on the edges, and `1` on the other pairs. -/
noncomputable def pairs (G : SimpleGraph V) (w : V → V → ℝ) (e : V × V) : ℝ :=
  if G.Adj e.1 e.2 then w e.1 e.2 else 1

theorem lengths_adj (e : G.Adj x y) : lengths G w₀ u x y = (u (x, y) + u (y, x)) / 2 := by
  unfold lengths
  exact ite_eq_left e

theorem lengths_not (e : ¬G.Adj x y) : lengths G w₀ u x y = w₀ x y := by
  unfold lengths
  exact ite_eq_right e

theorem pairs_adj (e : G.Adj x y) : pairs G w (x, y) = w x y := by
  unfold pairs
  exact ite_eq_left e

theorem pairs_not (e : ¬G.Adj x y) : pairs G w (x, y) = 1 := by
  unfold pairs
  exact ite_eq_right e

theorem lengths_comm (h₀ : ∀ x y, w₀ x y = w₀ y x) (u : V × V → ℝ) (x y : V) :
    lengths G w₀ u x y = lengths G w₀ u y x := by
  by_cases e : G.Adj x y
  · rw [lengths_adj e, lengths_adj e.symm]
    ring
  · rw [lengths_not e, lengths_not (fun h => e h.symm), h₀ x y]

theorem isLength_lengths (h₀ : ∀ x y, w₀ x y = w₀ y x) (hu : ∀ e, 0 < u e) :
    IsLength G (lengths G w₀ u) where
  symm := lengths_comm h₀ u
  pos x y e := by
    have h1 := hu (x, y)
    have h2 := hu (y, x)
    rw [lengths_adj e]
    linarith

theorem lengths_pairs (hs : ∀ x y, w x y = w y x) (e : G.Adj x y) :
    lengths G w₀ (pairs G w) x y = w x y := by
  rw [lengths_adj e, pairs_adj e, pairs_adj e.symm, hs y x]
  ring

theorem lengths_pairs_self (h₀ : ∀ x y, w₀ x y = w₀ y x) : lengths G w₀ (pairs G w₀) = w₀ := by
  funext x y
  by_cases e : G.Adj x y
  · exact lengths_pairs h₀ e
  · exact lengths_not e

end pairs

section solutions

variable {ρ : (V → V → ℝ) → V → V → ℝ} {w₀ : V → V → ℝ} {x y : V} {T : ℝ}

open Classical in
/-- The vector field on the functions on `V × V` that corresponds to the flow `w' = -ρ(w) w`. -/
noncomputable def flowField (G : SimpleGraph V) (ρ : (V → V → ℝ) → V → V → ℝ) (w₀ : V → V → ℝ)
    (u : V × V → ℝ) (e : V × V) : ℝ :=
  if G.Adj e.1 e.2 then -ρ (lengths G w₀ u) e.1 e.2 * lengths G w₀ u e.1 e.2 else 0

theorem flowField_adj {u : V × V → ℝ} (e : G.Adj x y) : flowField G ρ w₀ u (x, y) =
    -ρ (lengths G w₀ u) x y * lengths G w₀ u x y := by
  unfold flowField
  exact ite_eq_left e

theorem flowField_not {u : V × V → ℝ} (e : ¬G.Adj x y) : flowField G ρ w₀ u (x, y) = 0 := by
  unfold flowField
  exact ite_eq_right e

/-- A solution on `V × V` gives a solution of the flow. -/
theorem IsRate.isFlow (hρ : IsRate G ρ) (h₀ : ∀ x y, w₀ x y = w₀ y x) {u : ℝ → V × V → ℝ}
    (hu : IsSol (flowField G ρ w₀) u T) :
    IsFlow G (fun t => ρ (lengths G w₀ (u t))) (fun t => lengths G w₀ (u t)) (Set.Icc 0 T) where
  symm t _ := lengths_comm h₀ (u t)
  pos t ht := (isLength_lengths h₀ (hu.pos t ht)).pos
  deriv t ht x y e := by
    have hW : IsLength G (lengths G w₀ (u t)) := isLength_lengths h₀ (hu.pos t ht)
    have h1 := hasDerivWithinAt_pi.1 (hu.deriv t ht) (x, y)
    have h2 := hasDerivWithinAt_pi.1 (hu.deriv t ht) (y, x)
    have h3 : HasDerivWithinAt (fun s => u s (x, y) + u s (y, x))
        (flowField G ρ w₀ (u t) (x, y) + flowField G ρ w₀ (u t) (y, x)) (Set.Icc 0 T) t :=
      h1.add h2
    have h4 := h3.div_const 2
    have h5 : (flowField G ρ w₀ (u t) (x, y) + flowField G ρ w₀ (u t) (y, x)) / 2 =
        -ρ (lengths G w₀ (u t)) x y * lengths G w₀ (u t) x y := by
      rw [flowField_adj e, flowField_adj e.symm, ← hρ.symm _ hW x y e, hW.symm y x]
      ring
    rw [h5] at h4
    exact h4.congr (fun s _ => lengths_adj e) (lengths_adj e)

/-- The solution that starts at `pairs G w₀` is symmetric on the edges, and `1` on other pairs. -/
theorem IsRate.sol_eq (hρ : IsRate G ρ) (h₀ : ∀ x y, w₀ x y = w₀ y x) {u : ℝ → V × V → ℝ}
    (hu : IsSol (flowField G ρ w₀) u T) (hu0 : u 0 = pairs G w₀) {t : ℝ} (ht : t ∈ Set.Icc 0 T)
    (x y : V) : (G.Adj x y → u t (x, y) = lengths G w₀ (u t) x y) ∧
      (¬G.Adj x y → u t (x, y) = 1) := by
  have hflow := hρ.isFlow h₀ hu
  have hr : ∀ (f : ℝ → ℝ) (D s : ℝ), s ∈ Set.Ico 0 T → HasDerivWithinAt f D (Set.Icc 0 T) s →
      HasDerivWithinAt f D (Set.Ici s) s := fun f D s hs h =>
    h.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs)
  have hd : ∀ s ∈ Set.Icc 0 T, HasDerivWithinAt (fun r => u r (x, y))
      (flowField G ρ w₀ (u s) (x, y)) (Set.Icc 0 T) s := fun s hs =>
    hasDerivWithinAt_pi.1 (hu.deriv s hs) (x, y)
  have hc : ContinuousOn (fun r => u r (x, y)) (Set.Icc 0 T) := fun s hs =>
    (hd s hs).continuousWithinAt
  refine ⟨fun e => ?_, fun e => ?_⟩
  · -- both sides have the same derivative
    have hd' : ∀ s ∈ Set.Icc 0 T, HasDerivWithinAt (fun r => lengths G w₀ (u r) x y)
        (flowField G ρ w₀ (u s) (x, y)) (Set.Icc 0 T) s := fun s hs => by
      rw [flowField_adj e]
      exact hflow.deriv s hs x y e
    have h1 : u 0 (x, y) = lengths G w₀ (u 0) x y := by
      rw [hu0, pairs_adj e, lengths_pairs h₀ e]
    exact eq_of_has_deriv_right_eq (f := fun r => u r (x, y))
      (g := fun r => lengths G w₀ (u r) x y) (f' := fun s => flowField G ρ w₀ (u s) (x, y))
      (fun s hs => hr _ _ s hs (hd s (Set.Ico_subset_Icc_self hs)))
      (fun s hs => hr _ _ s hs (hd' s (Set.Ico_subset_Icc_self hs))) hc
      (fun s hs => (hd' s hs).continuousWithinAt) h1 t ht
  · have h1 : u t (x, y) = u 0 (x, y) :=
      constant_of_has_deriv_right_zero (f := fun r => u r (x, y)) hc (fun s hs => by
        have h2 := hr _ _ s hs (hd s (Set.Ico_subset_Icc_self hs))
        rw [flowField_not e] at h2
        exact h2) t ht
    rw [h1, hu0, pairs_not e]

theorem IsRate.lipOnBoxes (hρ : IsRate G ρ) (h₀ : ∀ x y, w₀ x y = w₀ y x) :
    LipOnBoxes (flowField G ρ w₀) := by
  intro m M hm
  obtain ⟨L, hL⟩ := hρ.lip m M hm
  refine ⟨|L|, ?_⟩
  rintro a b ha hb δ hδ ⟨x, y⟩
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans (hδ (x, y))
  have hpos : ∀ c : V × V → ℝ, InBox m M c → IsLength G (lengths G w₀ c) := fun c hc =>
    isLength_lengths h₀ fun e => hm.trans_le (hc e).1
  have hbox : ∀ c : V × V → ℝ, InBox m M c → EdgeBox G m M (lengths G w₀ c) :=
    fun c hc x y e => by
      have h1 := hc (x, y)
      have h2 := hc (y, x)
      rw [lengths_adj e]
      exact ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩
  have hdiff : ∀ x y, G.Adj x y → |lengths G w₀ a x y - lengths G w₀ b x y| ≤ δ :=
    fun x y e => by
      have h1 := abs_le.1 (hδ (x, y))
      have h2 := abs_le.1 (hδ (y, x))
      rw [lengths_adj e, lengths_adj e]
      exact abs_le.2 ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩
  by_cases e : G.Adj x y
  · have h1 := hL _ _ (hpos a ha) (hpos b hb) (hbox a ha) (hbox b hb) δ hdiff x y e
    have h2 : flowField G ρ w₀ a (x, y) - flowField G ρ w₀ b (x, y) =
        -(ρ (lengths G w₀ a) x y * lengths G w₀ a x y -
          ρ (lengths G w₀ b) x y * lengths G w₀ b x y) := by
      rw [flowField_adj e, flowField_adj e]
      ring
    rw [h2, abs_neg]
    exact h1.trans (mul_le_mul_of_nonneg_right (le_abs_self L) hδ0)
  · rw [flowField_not e, flowField_not e, sub_self, abs_zero]
    exact mul_nonneg (abs_nonneg L) hδ0

theorem IsRate.hasBounds (hρ : IsRate G ρ) (h₀ : IsLength G w₀) (hB : FlowBounds G ρ w₀) :
    HasBounds (flowField G ρ w₀) (pairs G w₀) := by
  intro T
  obtain ⟨m, M, hm, hw, hb⟩ := hB T
  have h1 : min m (1 / 2) < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have h2 : 1 < max M 2 := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  refine ⟨min m (1 / 2), max M 2, lt_min hm (by norm_num), ?_, ?_⟩
  · rintro ⟨x, y⟩
    by_cases e : G.Adj x y
    · rw [pairs_adj e]
      exact ⟨(min_le_left _ _).trans_lt (hw x y e).1, (hw x y e).2.trans_le (le_max_left _ _)⟩
    · rw [pairs_not e]
      exact ⟨h1, h2⟩
  · rintro u τ hτ0 hτ hu0 hu ⟨x, y⟩
    have h3 := hρ.sol_eq h₀.symm hu hu0 (⟨hτ0.le, le_rfl⟩ : τ ∈ Set.Icc 0 τ) x y
    by_cases e : G.Adj x y
    · have h4 : lengths G w₀ (u 0) = w₀ := by
        rw [hu0]
        exact lengths_pairs_self h₀.symm
      have h5 := hb (fun t => lengths G w₀ (u t)) τ hτ0 hτ h4 (hρ.isFlow h₀.symm hu) x y e
      rw [h3.1 e]
      exact ⟨(min_le_left _ _).trans_lt h5.1, h5.2.trans_le (le_max_left _ _)⟩
    · rw [h3.2 e]
      exact ⟨h1, h2⟩

end solutions

section main

variable {ρ : (V → V → ℝ) → V → V → ℝ}

/-- Existence for all times. -/
theorem IsRate.exists_flow (hρ : IsRate G ρ) {w₀ : V → V → ℝ} (h₀ : IsLength G w₀)
    (hB : FlowBounds G ρ w₀) :
    ∃ w : ℝ → V → V → ℝ, w 0 = w₀ ∧ IsFlow G (fun t => ρ (w t)) w (Set.Ici 0) := by
  obtain ⟨u, hu0, hu⟩ := exists_global (hρ.lipOnBoxes h₀.symm) (hρ.hasBounds h₀ hB)
  refine ⟨fun t => lengths G w₀ (u t), ?_, isFlow_Ici fun T hT => hρ.isFlow h₀.symm (hu T hT)⟩
  show lengths G w₀ (u 0) = w₀
  rw [hu0]
  exact lengths_pairs_self h₀.symm

/-- Uniqueness: two solutions that agree on the edges at the time `0` agree on them at all times. -/
theorem IsRate.flow_unique (hρ : IsRate G ρ) {w v : ℝ → V → V → ℝ} (hB : FlowBounds G ρ (w 0))
    (hw : IsFlow G (fun t => ρ (w t)) w (Set.Ici 0))
    (hv : IsFlow G (fun t => ρ (v t)) v (Set.Ici 0)) (h0 : ∀ x y, G.Adj x y → w 0 x y = v 0 x y)
    {t : ℝ} (ht : 0 ≤ t) {x y : V} (e : G.Adj x y) : w t x y = v t x y := by
  have hw0 : IsLength G (w 0) := hw.isLength Set.self_mem_Ici
  -- a solution of the flow gives a solution on `V × V`
  have hsol : ∀ z : ℝ → V → V → ℝ, IsFlow G (fun t => ρ (z t)) z (Set.Ici 0) → ∀ T,
      IsSol (flowField G ρ (w 0)) (fun t => pairs G (z t)) T := fun z hz T => by
    refine ⟨?_, fun s hs => hasDerivWithinAt_pi.2 ?_⟩
    · rintro s hs ⟨a, b⟩
      show 0 < pairs G (z s) (a, b)
      by_cases h : G.Adj a b
      · rw [pairs_adj h]
        exact hz.pos s hs.1 a b h
      · rw [pairs_not h]
        exact one_pos
    · rintro ⟨a, b⟩
      show HasDerivWithinAt (fun r => pairs G (z r) (a, b))
        (flowField G ρ (w 0) (pairs G (z s)) (a, b)) (Set.Icc 0 T) s
      by_cases h : G.Adj a b
      · have h1 : ∀ c d, G.Adj c d → lengths G (w 0) (pairs G (z s)) c d = z s c d :=
          fun c d h' => lengths_pairs (hz.symm s hs.1) h'
        have h2 : HasDerivWithinAt (fun r => z r a b) (-ρ (z s) a b * z s a b) (Set.Icc 0 T) s :=
          (hz.deriv s hs.1 a b h).mono Set.Icc_subset_Ici_self
        rw [flowField_adj h, h1 a b h, hρ.congr _ _ h1 a b h]
        exact h2.congr (fun r _ => pairs_adj h) (pairs_adj h)
      · rw [flowField_not h]
        exact (hasDerivWithinAt_const s (Set.Icc 0 T) (1 : ℝ)).congr (fun r _ => pairs_not h)
          (pairs_not h)
  have h1 : pairs G (v 0) = pairs G (w 0) := by
    funext p
    obtain ⟨a, b⟩ := p
    by_cases h : G.Adj a b
    · rw [pairs_adj h, pairs_adj h, h0 a b h]
    · rw [pairs_not h, pairs_not h]
  have h2 : pairs G (w t) = pairs G (v t) :=
    (hsol w hw t).unique (hsol v hv t) (hρ.lipOnBoxes hw0.symm) (hρ.hasBounds hw0 hB) rfl h1 t
      ⟨ht, le_rfl⟩
  have h3 : pairs G (w t) (x, y) = pairs G (v t) (x, y) := congrFun h2 (x, y)
  rw [pairs_adj e, pairs_adj e] at h3
  exact h3

/-- There is a solution on `[0, ∞)`, and every solution with the same initial lengths of the edges
agrees with it on the edges. -/
theorem IsRate.exists_unique (hρ : IsRate G ρ) {w₀ : V → V → ℝ} (h₀ : IsLength G w₀)
    (hB : FlowBounds G ρ w₀) :
    ∃ w : ℝ → V → V → ℝ, w 0 = w₀ ∧ IsFlow G (fun t => ρ (w t)) w (Set.Ici 0) ∧
      ∀ v : ℝ → V → V → ℝ, IsFlow G (fun t => ρ (v t)) v (Set.Ici 0) →
        (∀ x y, G.Adj x y → v 0 x y = w₀ x y) →
        ∀ t : ℝ, 0 ≤ t → ∀ x y, G.Adj x y → v t x y = w t x y := by
  obtain ⟨w, hw0, hw⟩ := hρ.exists_flow h₀ hB
  refine ⟨w, hw0, hw, fun v hv hv0 t ht x y e => ?_⟩
  have hB' : FlowBounds G ρ (w 0) := by
    rw [hw0]
    exact hB
  have h0 : ∀ a b, G.Adj a b → w 0 a b = v 0 a b := fun a b h => by
    rw [hw0]
    exact (hv0 a b h).symm
  exact (hρ.flow_unique hB' hw hv h0 ht e).symm

end main

end LLYFlow
