/-
  Random walks that depend on the lengths: the example in Theorem 3.4, in which the transition
  probabilities are proportional to `γ(w_xy)`, and Corollary 3.5. For `γ(r) = r` and `γ(r) = 1 / r`
  these are the walks to which the introduction of the paper applies Theorem A.

  Corollary 3.5 (c) compares the flow `w' = -κ w` (1.1) with the modified flow `w' = -κ d`. The
  latter has the form `w' = -ρ w` with `ρ = κ d / w`, so `FlowGlobal.lean` applies to it. In the
  geodesic cone `d = w`, and a solution of (1.1) that starts there stays there. So it solves both
  equations, and the solution of the modified flow is unique.
-/
module

public import LLYFlow.FlowNormalized
public import LLYFlow.TreeFormula

@[expose] public section

set_option linter.unusedSectionVars false

namespace LLYFlow

section reals

/-- The quotients `a / s` with `0 ≤ a ≤ s` and `s ≥ c` are Lipschitz in `a` and `s`. -/
theorem abs_div_sub_div_le {a b c s t : ℝ} (hc : 0 < c) (hs : c ≤ s) (ht : c ≤ t) (hb : 0 ≤ b)
    (hbt : b ≤ t) : |a / s - b / t| ≤ (|a - b| + |s - t|) / c := by
  have hs0 : 0 < s := hc.trans_le hs
  have ht0 : 0 < t := hc.trans_le ht
  have hq0 : 0 ≤ b / t := div_nonneg hb ht0.le
  have hq1 : b / t ≤ 1 := (div_le_one ht0).2 hbt
  have h1 : (a / s - b / t) * s = a - b + b / t * (t - s) := by
    have h2 : a / s * s = a := div_mul_cancel₀ a hs0.ne'
    have h3 : b / t * t = b := div_mul_cancel₀ b ht0.ne'
    have h4 : (a / s - b / t) * s = a / s * s - b / t * t + b / t * (t - s) := by ring
    rw [h4, h2, h3]
  have h2 : |b / t * (t - s)| ≤ |s - t| := by
    have h3 := mul_le_mul_of_nonneg_right hq1 (abs_nonneg (s - t))
    rw [one_mul] at h3
    rw [abs_mul, abs_of_nonneg hq0, abs_sub_comm t s]
    exact h3
  have h3 : |a / s - b / t| * s ≤ |a - b| + |s - t| := by
    calc |a / s - b / t| * s = |(a / s - b / t) * s| := by rw [abs_mul, abs_of_pos hs0]
      _ = |a - b + b / t * (t - s)| := by rw [h1]
      _ ≤ |a - b| + |b / t * (t - s)| := abs_add_le _ _
      _ ≤ |a - b| + |s - t| := add_le_add le_rfl h2
  rw [le_div_iff₀ hc]
  exact (mul_le_mul_of_nonneg_left hs (abs_nonneg _)).trans h3

/-- A positive and locally Lipschitz function on `(0, ∞)` is bounded from below by a positive
constant and Lipschitz on every interval `[m, M]` with `0 < m`. -/
theorem exists_lower_and_lip {γ : ℝ → ℝ} (hpos : ∀ r : ℝ, 0 < r → 0 < γ r)
    (hγ : LocallyLipschitzOn (Set.Ioi 0) γ) {m : ℝ} (hm : 0 < m) (M : ℝ) :
    ∃ c K : ℝ, 0 < c ∧ 0 ≤ K ∧ (∀ r : ℝ, m ≤ r ∧ r ≤ M → c ≤ γ r) ∧
      ∀ r s : ℝ, m ≤ r ∧ r ≤ M → m ≤ s ∧ s ≤ M → |γ r - γ s| ≤ K * |r - s| := by
  have hsub : Set.Icc m M ⊆ Set.Ioi 0 := fun r hr => hm.trans_le hr.1
  have hmem : ∀ r : ℝ, m ≤ r ∧ r ≤ M → r ∈ Set.Icc m M := fun r hr => ⟨hr.1, hr.2⟩
  obtain ⟨K, hK⟩ := (hγ.mono hsub).exists_lipschitzOnWith_of_compact isCompact_Icc
  have hlip : ∀ r s : ℝ, m ≤ r ∧ r ≤ M → m ≤ s ∧ s ≤ M → |γ r - γ s| ≤ K * |r - s| :=
    fun r s hr hs => by
      have h := hK.dist_le_mul r (hmem r hr) s (hmem s hs)
      rw [Real.dist_eq, Real.dist_eq] at h
      exact h
  rcases (Set.Icc m M).eq_empty_or_nonempty with hne | hne
  · refine ⟨1, K, one_pos, NNReal.coe_nonneg K, fun r hr => ?_, hlip⟩
    have h := hmem r hr
    rw [hne] at h
    exact absurd h (Set.notMem_empty r)
  · obtain ⟨a, ha, hmin⟩ := isCompact_Icc.exists_isMinOn hne hK.continuousOn
    exact ⟨γ a, K, hpos a (hsub ha), NNReal.coe_nonneg K,
      fun r hr => isMinOn_iff.1 hmin r (hmem r hr), hlip⟩

end reals

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

section walk

variable [DecidableRel G.Adj] {γ : ℝ → ℝ} {w w' : V → V → ℝ} {x y : V}

/-- The random walk with transition probabilities proportional to `γ(w_xy)` (Theorem 3.4). -/
noncomputable def gammaWalk (G : SimpleGraph V) [DecidableRel G.Adj] (γ : ℝ → ℝ)
    (w : V → V → ℝ) (x y : V) : ℝ :=
  if G.Adj x y then γ (w x y) / ∑ z ∈ G.neighborFinset x, γ (w x z) else 0

theorem gammaWalk_adj (e : G.Adj x y) :
    gammaWalk G γ w x y = γ (w x y) / ∑ z ∈ G.neighborFinset x, γ (w x z) := by
  unfold gammaWalk
  exact ite_eq_left e

theorem gammaWalk_not (e : ¬G.Adj x y) : gammaWalk G γ w x y = 0 := by
  unfold gammaWalk
  exact ite_eq_right e

theorem gammaWalk_congr (h : ∀ x y, G.Adj x y → w x y = w' x y) :
    gammaWalk G γ w = gammaWalk G γ w' := by
  funext x y
  by_cases e : G.Adj x y
  · have h1 : ∑ z ∈ G.neighborFinset x, γ (w x z) = ∑ z ∈ G.neighborFinset x, γ (w' x z) :=
      Finset.sum_congr rfl fun z hz => by rw [h x z ((G.mem_neighborFinset x z).1 hz)]
    rw [gammaWalk_adj e, gammaWalk_adj e, h x y e, h1]
  · rw [gammaWalk_not e, gammaWalk_not e]

/-- The denominator is at least each of its terms. -/
theorem gamma_le_sum (hpos : ∀ r : ℝ, 0 < r → 0 < γ r) (hw : ∀ x y, G.Adj x y → 0 < w x y)
    (e : G.Adj x y) : γ (w x y) ≤ ∑ z ∈ G.neighborFinset x, γ (w x z) :=
  Finset.single_le_sum (f := fun z => γ (w x z))
    (fun z hz => (hpos _ (hw x z ((G.mem_neighborFinset x z).1 hz))).le)
    ((G.mem_neighborFinset x y).2 e)

theorem isKernel_gammaWalk (hG : G.Connected) (hE : ∃ x y, G.Adj x y)
    (hpos : ∀ r : ℝ, 0 < r → 0 < γ r) (hw : ∀ x y, G.Adj x y → 0 < w x y) :
    IsKernel (gammaWalk G γ w) where
  nonneg x y := by
    by_cases e : G.Adj x y
    · have h1 := (hpos _ (hw x y e)).le
      rw [gammaWalk_adj e]
      exact div_nonneg h1 (h1.trans (gamma_le_sum hpos hw e))
    · exact (gammaWalk_not e).ge
  sum_eq_one x := by
    -- the denominator is positive, because `x` has a neighbour
    obtain ⟨a, b, h⟩ := hE
    have : Nontrivial V := ⟨⟨a, b, h.ne⟩⟩
    obtain ⟨y, e⟩ := hG.preconnected.exists_adj_of_nontrivial x
    have hS := (hpos _ (hw x y e)).trans_le (gamma_le_sum hpos hw e)
    have h1 : ∑ z ∈ G.neighborFinset x, gammaWalk G γ w x z = ∑ z, gammaWalk G γ w x z :=
      Finset.sum_subset (Finset.subset_univ _) fun z _ hz =>
        gammaWalk_not fun e => hz ((G.mem_neighborFinset x z).2 e)
    have h2 : ∑ z ∈ G.neighborFinset x, gammaWalk G γ w x z =
        ∑ z ∈ G.neighborFinset x, γ (w x z) / (∑ v ∈ G.neighborFinset x, γ (w x v)) :=
      Finset.sum_congr rfl fun z hz => gammaWalk_adj ((G.mem_neighborFinset x z).1 hz)
    rw [← h1, h2, ← Finset.sum_div]
    exact div_self hS.ne'

/-- **Theorem 3.4**, the example. If `γ` is positive and locally Lipschitz on `(0, ∞)`, then the
random walk with transition probabilities proportional to `γ(w_xy)` is locally Lipschitz in the
lengths. So Theorem 3.4 applies to it. -/
theorem isLipWalk_gammaWalk_paper (hG : G.Connected) (hE : ∃ x y, G.Adj x y)
    (hpos : ∀ r : ℝ, 0 < r → 0 < γ r) (hγ : LocallyLipschitzOn (Set.Ioi 0) γ) :
    IsLipWalk G (gammaWalk G γ) where
  kernel _ hw := isKernel_gammaWalk hG hE hpos hw.pos
  congr _ _ h := gammaWalk_congr h
  lip m M hm := by
    obtain ⟨c, K, hc, hK0, hlow, hlip⟩ := exists_lower_and_lip hpos hγ hm M
    refine ⟨K * (1 + Fintype.card V) / c, fun w w' hw hw' hb hb' δ hδ x y => ?_⟩
    have hδ0 : 0 ≤ δ := by
      obtain ⟨a, b, h⟩ := hE
      exact (abs_nonneg _).trans (hδ a b h)
    have hKδ : 0 ≤ K * δ := mul_nonneg hK0 hδ0
    by_cases e : G.Adj x y
    · -- the numerators and the denominators are Lipschitz, and the denominators are at least `c`
      have h1 : ∀ z, G.Adj x z → |γ (w x z) - γ (w' x z)| ≤ K * δ := fun z h =>
        (hlip (w x z) (w' x z) (hb x z h) (hb' x z h)).trans
          (mul_le_mul_of_nonneg_left (hδ x z h) hK0)
      have h2 : |∑ z ∈ G.neighborFinset x, γ (w x z) - ∑ z ∈ G.neighborFinset x, γ (w' x z)| ≤
          Fintype.card V * (K * δ) := by
        rw [← Finset.sum_sub_distrib]
        calc |∑ z ∈ G.neighborFinset x, (γ (w x z) - γ (w' x z))|
            ≤ ∑ z ∈ G.neighborFinset x, |γ (w x z) - γ (w' x z)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _z ∈ G.neighborFinset x, K * δ :=
              Finset.sum_le_sum fun z hz => h1 z ((G.mem_neighborFinset x z).1 hz)
          _ ≤ ∑ _z : V, K * δ :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => hKδ
          _ = Fintype.card V * (K * δ) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have h3 := abs_div_sub_div_le (a := γ (w x y)) hc
        ((hlow _ (hb x y e)).trans (gamma_le_sum hpos hw.pos e))
        ((hlow _ (hb' x y e)).trans (gamma_le_sum hpos hw'.pos e))
        (hpos _ (hw'.pos x y e)).le (gamma_le_sum hpos hw'.pos e)
      have h4 : K * (1 + Fintype.card V) / c * δ = (K * δ + Fintype.card V * (K * δ)) / c := by
        ring
      rw [gammaWalk_adj e, gammaWalk_adj e, h4]
      exact h3.trans (div_le_div_of_nonneg_right (add_le_add (h1 y e) h2) hc.le)
    · rw [gammaWalk_not e, gammaWalk_not e, sub_self, abs_zero]
      exact mul_nonneg (div_nonneg (mul_nonneg hK0 (add_nonneg zero_le_one (Nat.cast_nonneg _)))
        hc.le) hδ0

/-- The transition probabilities are proportional to the lengths, `γ(r) = r`. -/
theorem isLipWalk_gammaWalk_id (hG : G.Connected) (hE : ∃ x y, G.Adj x y) :
    IsLipWalk G (gammaWalk G fun r => r) := by
  have h : LocallyLipschitz fun r : ℝ => r := LocallyLipschitz.id
  exact isLipWalk_gammaWalk_paper hG hE (fun _ hr => hr) h.locallyLipschitzOn

/-- The transition probabilities are inversely proportional to the lengths, `γ(r) = 1 / r`. -/
theorem isLipWalk_gammaWalk_inv (hG : G.Connected) (hE : ∃ x y, G.Adj x y) :
    IsLipWalk G (gammaWalk G fun r => r⁻¹) := by
  have h : ContDiffOn ℝ 1 (fun r : ℝ => r⁻¹) (Set.Ioi 0) := fun r hr => by
    have hr0 : 0 < r := hr
    exact (contDiffAt_inv ℝ hr0.ne').contDiffWithinAt
  exact isLipWalk_gammaWalk_paper hG hE (fun _ hr => inv_pos.2 hr)
    (h.locallyLipschitzOn (convex_Ioi 0))

end walk

section exit

/-- What it means that the ratio of the edge `x y` does not increase. The edge is longer than the
distance of its ends at a time only if it is so at all earlier times, and the ratio never exceeds a
threshold `θ` that is at least the initial ratio. -/
theorem exit_of_antitoneOn (hconn : G.Preconnected) {w : ℝ → V → V → ℝ}
    (hw : ∀ t ∈ Set.Ici (0 : ℝ), ∀ x y, G.Adj x y → 0 < w t x y) {x y : V} (e : G.Adj x y)
    (h : AntitoneOn (fun t => w t x y / pathDist G (w t) x y) (Set.Ici 0)) :
    (∀ s t : ℝ, 0 ≤ s → s ≤ t → pathDist G (w t) x y < w t x y →
        pathDist G (w s) x y < w s x y) ∧
      ∀ θ t : ℝ, w 0 x y / pathDist G (w 0) x y ≤ θ → 0 ≤ t →
        w t x y / pathDist G (w t) x y ≤ θ := by
  have hd : ∀ t : ℝ, 0 ≤ t → 0 < pathDist G (w t) x y := fun t ht =>
    (isDist_pathDist hconn (hw t ht)).pos (hw t ht) e.ne
  have hr : ∀ s t : ℝ, 0 ≤ s → s ≤ t →
      w t x y / pathDist G (w t) x y ≤ w s x y / pathDist G (w s) x y := fun s t hs hst =>
    h hs (hs.trans hst) hst
  refine ⟨fun s t hs hst hlt => ?_, fun θ t hθ ht => (hr 0 t le_rfl ht).trans hθ⟩
  exact (one_lt_div (hd s hs)).1
    (((one_lt_div (hd t (hs.trans hst))).2 hlt).trans_le (hr s t hs hst))

variable [DecidableRel G.Adj] {γ : ℝ → ℝ} {w₀ : V → V → ℝ}

/-- **Corollary 3.5** (a) and (b), for the flow (1.1) with transition probabilities proportional to
`γ(w_xy)`, where `γ` is positive and locally Lipschitz on `(0, ∞)`. For all initial lengths there is
a solution on `[0, ∞)`, without any deletion of edges, and it is unique. The ratios
`w_e / d_w(x, y)` do not increase. So

(a) the exit condition `w_e > d_w(x, y)` holds at a time only if it holds at all earlier times;

(b) the ratio of an edge never exceeds a threshold `θ` that is at least its initial ratio, and a
surgery that removes the edge at this threshold never takes place. -/
theorem gammaWalk_flow_paper (hG : G.Connected) (hE : ∃ x y, G.Adj x y)
    (hpos : ∀ r : ℝ, 0 < r → 0 < γ r) (hγ : LocallyLipschitzOn (Set.Ioi 0) γ)
    (h₀ : IsLength G w₀) :
    ∃ w : ℝ → V → V → ℝ, w 0 = w₀ ∧
      IsFlow G (fun t => lly G (gammaWalk G γ (w t)) (w t)) w (Set.Ici 0) ∧
      -- every solution with the same initial lengths agrees with `w` on the edges
      (∀ v : ℝ → V → V → ℝ,
        IsFlow G (fun t => lly G (gammaWalk G γ (v t)) (v t)) v (Set.Ici 0) →
        (∀ x y, G.Adj x y → v 0 x y = w₀ x y) →
        ∀ t : ℝ, 0 ≤ t → ∀ x y, G.Adj x y → v t x y = w t x y) ∧
      ∀ x y, G.Adj x y →
        AntitoneOn (fun t => w t x y / pathDist G (w t) x y) (Set.Ici 0) ∧
        -- (a) the exit condition
        (∀ s t : ℝ, 0 ≤ s → s ≤ t → pathDist G (w t) x y < w t x y →
          pathDist G (w s) x y < w s x y) ∧
        -- (b) the threshold
        ∀ θ t : ℝ, w₀ x y / pathDist G w₀ x y ≤ θ → 0 ≤ t →
          w t x y / pathDist G (w t) x y ≤ θ := by
  obtain ⟨w, hw0, hw, huniq⟩ :=
    flow_exists_unique_paper hG (isLipWalk_gammaWalk_paper hG hE hpos hγ) h₀
  refine ⟨w, hw0, hw, huniq, fun x y e => ?_⟩
  have h1 := no_surgery_paper (p := fun t => gammaWalk G γ (w t)) hG Set.ordConnected_Ici hw e
  have h2 := exit_of_antitoneOn hG.preconnected hw.pos e h1
  rw [hw0] at h2
  exact ⟨h1, h2⟩

/-- **Corollary 3.5** (a) and (b), for the normalized flow (2.5) with the same random walk, started
at total length one. -/
theorem gammaWalk_normalized_paper (hG : G.Connected) (hE : ∃ x y, G.Adj x y)
    (hpos : ∀ r : ℝ, 0 < r → 0 < γ r) (hγ : LocallyLipschitzOn (Set.Ioi 0) γ)
    (h₀ : IsLength G w₀) (hs : edgeSum G w₀ = 1) :
    ∃ w : ℝ → V → V → ℝ, w 0 = w₀ ∧
      IsFlow G (fun t => normRate G (fun w => lly G (gammaWalk G γ w) w) (w t)) w (Set.Ici 0) ∧
      -- every solution with the same initial lengths agrees with `w` on the edges
      (∀ v : ℝ → V → V → ℝ,
        IsFlow G (fun t => normRate G (fun w => lly G (gammaWalk G γ w) w) (v t)) v (Set.Ici 0) →
        (∀ x y, G.Adj x y → v 0 x y = w₀ x y) →
        ∀ t : ℝ, 0 ≤ t → ∀ x y, G.Adj x y → v t x y = w t x y) ∧
      ∀ x y, G.Adj x y →
        AntitoneOn (fun t => w t x y / pathDist G (w t) x y) (Set.Ici 0) ∧
        -- (a) the exit condition
        (∀ s t : ℝ, 0 ≤ s → s ≤ t → pathDist G (w t) x y < w t x y →
          pathDist G (w s) x y < w s x y) ∧
        -- (b) the threshold
        ∀ θ t : ℝ, w₀ x y / pathDist G w₀ x y ≤ θ → 0 ≤ t →
          w t x y / pathDist G (w t) x y ≤ θ := by
  obtain ⟨w, hw0, hw, huniq⟩ :=
    normalized_exists_unique_paper hG (isLipWalk_gammaWalk_paper hG hE hpos hγ) h₀ hs
  refine ⟨w, hw0, hw, huniq, fun x y e => ?_⟩
  have h1 := no_surgery_normalized_paper (p := fun t => gammaWalk G γ (w t))
    (c := fun t => edgeSum G fun a b => lly G (gammaWalk G γ (w t)) (w t) a b * w t a b) hG
    Set.ordConnected_Ici hw e
  have h2 := exit_of_antitoneOn hG.preconnected hw.pos e h1
  rw [hw0] at h2
  exact ⟨h1, h2⟩

end exit

section modified

variable {κ : (V → V → ℝ) → V → V → ℝ} {C : ℝ} {w w₀ : V → V → ℝ} {x y : V}

/-- The rate `ρ = κ d / w` with which the modified flow `w' = -κ d` has the form `w' = -ρ w`. -/
noncomputable def modifiedRate (G : SimpleGraph V) (κ : (V → V → ℝ) → V → V → ℝ)
    (w : V → V → ℝ) (x y : V) : ℝ :=
  κ w x y * pathDist G w x y / w x y

/-- The division is harmless: `w' = -ρ w` is `w' = -κ d`, because the lengths are positive. -/
theorem modifiedRate_mul (hw : IsLength G w) (e : G.Adj x y) :
    modifiedRate G κ w x y * w x y = κ w x y * pathDist G w x y := by
  unfold modifiedRate
  exact div_mul_cancel₀ _ (hw.pos x y e).ne'

/-- In the geodesic cone the two rates are the same. -/
theorem modifiedRate_eq (hw : IsGeodesic G w) (e : G.Adj x y) :
    modifiedRate G κ w x y = κ w x y := by
  unfold modifiedRate
  rw [hw.edge x y e]
  exact mul_div_cancel_right₀ _ (hw.pos x y e).ne'

theorem IsCurvature.modifiedRate_le (hconn : G.Preconnected) (hκ : IsCurvature G κ C)
    (hw : IsLength G w) (e : G.Adj x y) : modifiedRate G κ w x y ≤ C := by
  have hd := (isDist_pathDist hconn hw.pos).nonneg hw.pos x y
  have h1 := mul_le_mul_of_nonneg_right (hκ.le w hw x y e) hd
  have h2 := mul_le_mul_of_nonneg_left (pathDist_le_edge hw.pos e) hκ.nonneg
  unfold modifiedRate
  exact (div_le_iff₀ (hw.pos x y e)).2 (h1.trans h2)

/-- The rate of the modified flow satisfies the conditions of `IsRate`. -/
theorem IsCurvature.isRate_modified (hconn : G.Preconnected) (hκ : IsCurvature G κ C) :
    IsRate G (modifiedRate G κ) where
  symm w hw x y e := by
    unfold modifiedRate
    rw [hκ.symm w hw x y e, pathDist_comm hconn hw.symm hw.pos x y, hw.symm x y]
  congr w w' h x y e := by
    unfold modifiedRate
    rw [hκ.congr w w' h x y e, pathDist_congr h, h x y e]
  lip m M hm := by
    obtain ⟨L, hL⟩ := hκ.lip m M hm
    refine ⟨L, fun w w' hw hw' hb hb' δ hδ x y e => ?_⟩
    rw [modifiedRate_mul hw e, modifiedRate_mul hw' e]
    exact hL w w' hw hw' hb hb' δ hδ x y e

/-- The a priori bounds for the modified flow. They are those of `IsCurvature.flowBounds`, but no
bound for the ratios is needed. -/
theorem IsCurvature.flowBounds_modified (hconn : G.Preconnected) (hκ : IsCurvature G κ C)
    (h₀ : IsLength G w₀) : FlowBounds G (modifiedRate G κ) w₀ := by
  intro T
  obtain ⟨a, ha, haw⟩ := exists_pos_le (G := G) (u := w₀) fun x y e => (h₀.pos x y e).le
  obtain ⟨b, hb0, hbw⟩ := exists_bound w₀
  have hC := hκ.nonneg
  have hC1 : 0 ≤ C * 1 := mul_nonneg hC zero_le_one
  have haw' : ∀ x y, G.Adj x y → a ≤ w₀ x y := fun x y e => haw x y e (h₀.pos x y e).ne'
  have hE : 1 ≤ Real.exp (C * 1 * |T|) := Real.one_le_exp (mul_nonneg hC1 (abs_nonneg T))
  refine ⟨Real.exp (-(C * |T|)) * a / 2, Real.exp (C * 1 * |T|) * b + 1,
    half_pos (mul_pos (Real.exp_pos _) ha), fun x y e => ⟨?_, ?_⟩, ?_⟩
  · exact exp_mul_half_lt hC (abs_nonneg T) ha (haw' x y e)
      (by rw [sub_zero, mul_zero, Real.exp_zero, one_mul])
  · have h1 := mul_le_mul_of_nonneg_right hE hb0
    have h2 := hbw x y
    linarith
  · intro w τ hτ0 hτ hw0 h x y e
    have hτT : τ ≤ |T| := hτ.trans (le_abs_self T)
    have hlen : ∀ t ∈ Set.Icc 0 τ, IsLength G (w t) := fun t ht => h.isLength ht
    constructor
    · have h1 := h.lower (C := C) Set.ordConnected_Icc e
        (fun t ht => hκ.modifiedRate_le hconn (hlen t ht) e)
        (⟨le_rfl, hτ0.le⟩ : (0 : ℝ) ∈ Set.Icc 0 τ) (⟨hτ0.le, le_rfl⟩ : τ ∈ Set.Icc 0 τ) hτ0.le
      rw [hw0] at h1
      exact exp_mul_half_lt hC hτT ha (haw' x y e) h1
    · have h1 := h.upper (d := w) (C := C) (R := 1) (b := b) hτ0.le hC zero_le_one
        (fun t _ x y _ => (one_mul (w t x y)).ge)
        (fun t ht B hB x y e => by
          show -(C * B) ≤ modifiedRate G κ (w t) x y * w t x y
          rw [modifiedRate_mul (hlen t ht) e]
          exact hκ.ge (w t) (hlen t ht) B hB x y e)
        (fun x y _ => by
          rw [hw0]
          exact hbw x y) e
      have h2 : Real.exp (C * 1 * τ) ≤ Real.exp (C * 1 * |T|) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hτT hC1)
      have h3 := mul_le_mul_of_nonneg_right h2 hb0
      linarith

/-- A solution of the flow (1.1) that starts in the geodesic cone also solves the modified flow. -/
theorem IsFlow.modified (hG : G.Connected) {p : (V → V → ℝ) → V → V → ℝ} {w : ℝ → V → V → ℝ}
    (hw : IsFlow G (fun t => lly G (p (w t)) (w t)) w (Set.Ici 0)) (hw0 : IsGeodesic G (w 0)) :
    IsFlow G (fun t => modifiedRate G (fun w => lly G (p w) w) (w t)) w (Set.Ici 0) where
  symm := hw.symm
  pos := hw.pos
  deriv t ht x y e := by
    have h1 : IsGeodesic G (w t) := ⟨hw.symm t ht, hw.pos t ht, fun x y e =>
      (no_surgery_geodesic_paper (p := fun t => p (w t)) hG Set.ordConnected_Ici hw e
        Set.self_mem_Ici ht ht (hw0.edge x y e).symm).symm⟩
    show HasDerivWithinAt (fun s => w s x y)
      (-modifiedRate G (fun w => lly G (p w) w) (w t) x y * w t x y) (Set.Ici 0) t
    rw [modifiedRate_eq h1 e]
    exact hw.deriv t ht x y e

/-- **Corollary 3.5** (c). For initial lengths in the geodesic cone the modified flow `w' = -κ d` of
Ma and Yang coincides with the flow `w' = -κ w` (1.1) for all times: `w` solves both
(`IsFlow.modified`), and every solution `v` of the modified flow with the same initial lengths
agrees with `w` on the edges. The paper states this for the random walk with `γ(r) = r`
(`isLipWalk_gammaWalk_id`); it holds for every random walk that is locally Lipschitz in the
lengths. -/
theorem modified_flow_paper (hG : G.Connected) {p : (V → V → ℝ) → V → V → ℝ}
    (hp : IsLipWalk G p) {w v : ℝ → V → V → ℝ}
    (hw : IsFlow G (fun t => lly G (p (w t)) (w t)) w (Set.Ici 0))
    (hv : IsFlow G (fun t => modifiedRate G (fun w => lly G (p w) w) (v t)) v (Set.Ici 0))
    (hw0 : IsGeodesic G (w 0)) (h0 : ∀ x y, G.Adj x y → v 0 x y = w 0 x y) {t : ℝ} (ht : 0 ≤ t)
    {x y : V} (e : G.Adj x y) : v t x y = w t x y := by
  have hconn := hG.preconnected
  obtain ⟨C, hκ⟩ := isCurvature_lly hG hp
  exact ((hκ.isRate_modified hconn).flow_unique
    (hκ.flowBounds_modified hconn (hw.isLength Set.self_mem_Ici)) (hw.modified hG hw0) hv
    (fun a b h => (h0 a b h).symm) ht e).symm

end modified

end LLYFlow
