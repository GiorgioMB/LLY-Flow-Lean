/-
  Theorem A for Ollivier's curvature `κ = 1 - W₁(ν_x, ν_y) / d(x, y)` (Theorem 3.4): existence and
  uniqueness of the flow. The transition measures `ν w` may depend on the lengths if they are
  locally Lipschitz in them. This includes the random walks of `FlowExistence.lean` at any fixed
  idleness.

  Here `κ d = d - W₁`. For fixed measures `W₁` is monotone and homogeneous in the distance. It is
  Lipschitz in the measures, because `μ` and `ν` have a coupling that leaves their common part
  `min μ ν` in place.
-/
module

public import LLYFlow.FlowExistence

@[expose] public section

set_option linter.unusedSectionVars false

namespace LLYFlow

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

section transport

variable {d d' : V → V → ℝ} {μ μ' ν ν' : V → ℝ} {c D η : ℝ}

theorem W1_nonneg (hd : ∀ x y, 0 ≤ d x y) (hμ : IsProb μ) (hν : IsProb ν) : 0 ≤ W1 d μ ν :=
  le_W1 (exists_coupling hμ hν) fun _ hπ => cost_nonneg hd hπ.1

theorem W1_le_of_le (hd : ∀ x y, 0 ≤ d x y) (hD : ∀ x y, d x y ≤ D) (hμ : IsProb μ)
    (hν : IsProb ν) : W1 d μ ν ≤ D := by
  obtain ⟨π, hπ⟩ := exists_coupling hμ hν
  have h1 : cost d π ≤ ∑ x, ∑ y, D * π x y := by
    unfold cost
    exact Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
      mul_le_mul_of_nonneg_right (hD x y) (hπ.1 x y)
  have h2 : ∑ x, ∑ y, D * π x y = D := by
    calc ∑ x, ∑ y, D * π x y = ∑ x, D * μ x :=
          Finset.sum_congr rfl fun x _ => by rw [← Finset.mul_sum, hπ.2.1 x]
      _ = D := by rw [← Finset.mul_sum, hμ.sum_eq_one, mul_one]
  exact (W1_le_cost hd hπ).trans (h1.trans h2.le)

theorem W1_comm (hd : ∀ x y, 0 ≤ d x y) (hs : ∀ x y, d x y = d y x) (hμ : IsProb μ)
    (hν : IsProb ν) : W1 d μ ν = W1 d ν μ := by
  have key : ∀ μ ν : V → ℝ, IsProb μ → IsProb ν → W1 d μ ν ≤ W1 d ν μ := fun μ ν hμ hν => by
    refine le_W1 (exists_coupling hν hμ) fun π hπ => ?_
    -- transpose the coupling
    have h1 : IsCoupling μ ν fun x y => π y x := ⟨fun x y => hπ.1 y x, hπ.2.2, hπ.2.1⟩
    have h2 : cost d (fun x y => π y x) = cost d π := by
      show ∑ x, ∑ y, d x y * π y x = ∑ x, ∑ y, d x y * π x y
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [hs y x]
    rw [← h2]
    exact W1_le_cost hd h1
  exact le_antisymm (key μ ν hμ hν) (key ν μ hν hμ)

theorem W1_le_mul (hd : ∀ x y, 0 ≤ d x y) (hc : 0 < c) (h : ∀ x y, d x y ≤ c * d' x y)
    (hμ : IsProb μ) (hν : IsProb ν) : W1 d μ ν ≤ c * W1 d' μ ν := by
  have h1 : W1 d μ ν / c ≤ W1 d' μ ν := le_W1 (exists_coupling hμ hν) fun π hπ => by
    have h2 : cost d π ≤ c * cost d' π := by
      unfold cost
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun y _ => ?_
      have h3 := mul_le_mul_of_nonneg_right (h x y) (hπ.1 x y)
      linarith
    exact (div_le_iff₀' hc).2 ((W1_le_cost hd hπ).trans h2)
  exact (div_le_iff₀' hc).1 h1

/-- The transport distance is at most the diameter times the mass that is not common. -/
theorem W1_le_sum_abs (hd : ∀ x y, 0 ≤ d x y) (hself : ∀ x, d x x = 0) (hD : ∀ x y, d x y ≤ D)
    (hD0 : 0 ≤ D) (hμ : IsProb μ) (hν : IsProb ν) : W1 d μ ν ≤ D * ∑ z, |μ z - ν z| := by
  classical
  -- `r` is the common part of `μ` and `ν`; the rest `a` is moved to the rest `b` in any way
  obtain ⟨r, hr⟩ : ∃ r : V → ℝ, ∀ z, r z = min (μ z) (ν z) := ⟨_, fun _ => rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : V → ℝ, ∀ z, a z = μ z - r z := ⟨_, fun _ => rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : V → ℝ, ∀ z, b z = ν z - r z := ⟨_, fun _ => rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = ∑ z, a z := ⟨_, rfl⟩
  have hr0 : ∀ z, 0 ≤ r z := fun z => by
    rw [hr]
    exact le_min (hμ.nonneg z) (hν.nonneg z)
  have ha0 : ∀ z, 0 ≤ a z := fun z => by
    rw [ha, hr]
    exact sub_nonneg.2 (min_le_left _ _)
  have hb0 : ∀ z, 0 ≤ b z := fun z => by
    rw [hb, hr]
    exact sub_nonneg.2 (min_le_right _ _)
  have hs0 : 0 ≤ s := by
    rw [hs]
    exact Finset.sum_nonneg fun z _ => ha0 z
  have hsb : ∑ z, b z = s := by
    have h1 : ∑ z, a z = 1 - ∑ z, r z := by
      rw [← hμ.sum_eq_one, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun z _ => ha z
    have h2 : ∑ z, b z = 1 - ∑ z, r z := by
      rw [← hν.sum_eq_one, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun z _ => hb z
    rw [hs, h1, h2]
  have hsle : s ≤ ∑ z, |μ z - ν z| := by
    rw [hs]
    refine Finset.sum_le_sum fun z _ => ?_
    rw [ha, hr]
    rcases le_total (μ z) (ν z) with h | h
    · rw [min_eq_left h, sub_self]
      exact abs_nonneg _
    · rw [min_eq_right h]
      exact le_abs_self _
  have hab : ∀ x y, 0 ≤ a x * b y / s := fun x y =>
    div_nonneg (mul_nonneg (ha0 x) (hb0 y)) hs0
  have hrow : ∀ x, ∑ y, a x * b y / s = a x := fun x => by
    rw [← Finset.sum_div, ← Finset.mul_sum, hsb]
    by_cases h : s = 0
    · have h1 : a x = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun z _ => ha0 z).1
        (hs.symm.trans h) x (Finset.mem_univ x)
      rw [h1, zero_mul, zero_div]
    · exact mul_div_cancel_right₀ _ h
  have hcol : ∀ y, ∑ x, a x * b y / s = b y := fun y => by
    rw [← Finset.sum_div, ← Finset.sum_mul, ← hs]
    by_cases h : s = 0
    · have h1 : b y = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun z _ => hb0 z).1
        (hsb.trans h) y (Finset.mem_univ y)
      rw [h1, mul_zero, zero_div]
    · exact mul_div_cancel_left₀ _ h
  have hdiag : ∀ x, ∑ y, (if x = y then r x else 0) = r x := fun x => by simp
  have hdiag' : ∀ y, ∑ x, (if x = y then r x else 0) = r y := fun y => by simp
  have hπ : IsCoupling μ ν fun x y => (if x = y then r x else 0) + a x * b y / s := by
    refine ⟨fun x y => ?_, fun x => ?_, fun y => ?_⟩
    · show 0 ≤ (if x = y then r x else 0) + a x * b y / s
      refine add_nonneg ?_ (hab x y)
      split_ifs
      · exact hr0 x
      · exact le_rfl
    · show ∑ y, ((if x = y then r x else 0) + a x * b y / s) = μ x
      rw [Finset.sum_add_distrib, hdiag x, hrow x, ha]
      ring
    · show ∑ x, ((if x = y then r x else 0) + a x * b y / s) = ν y
      rw [Finset.sum_add_distrib, hdiag' y, hcol y, hb]
      ring
  -- only the part `a ⊗ b / s` has a cost
  have hterm : ∀ x y, d x y * ((if x = y then r x else 0) + a x * b y / s) ≤
      D * (a x * b y / s) := fun x y => by
    by_cases h : x = y
    · have h1 : d x y = 0 := by
        rw [← h]
        exact hself x
      rw [h1, zero_mul]
      exact mul_nonneg hD0 (hab x y)
    · rw [ite_eq_right h, zero_add]
      exact mul_le_mul_of_nonneg_right (hD x y) (hab x y)
  have hcost : cost d (fun x y => (if x = y then r x else 0) + a x * b y / s) ≤ D * s := by
    calc cost d (fun x y => (if x = y then r x else 0) + a x * b y / s)
        ≤ ∑ x, ∑ y, D * (a x * b y / s) := by
          unfold cost
          exact Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hterm x y
      _ = ∑ x, D * a x :=
          Finset.sum_congr rfl fun x _ => by rw [← Finset.mul_sum, hrow x]
      _ = D * s := by rw [← Finset.mul_sum, ← hs]
  exact (W1_le_cost hd hπ).trans (hcost.trans (mul_le_mul_of_nonneg_left hsle hD0))

/-- The transport distance is Lipschitz in the measures. -/
theorem W1_le_add (hd : ∀ x y, 0 ≤ d x y) (hself : ∀ x, d x x = 0)
    (htri : ∀ x y z, d x z ≤ d x y + d y z) (hD : ∀ x y, d x y ≤ D) (hD0 : 0 ≤ D)
    (hμ : IsProb μ) (hμ' : IsProb μ') (hν : IsProb ν) (hν' : IsProb ν')
    (h1 : ∀ z, |μ z - μ' z| ≤ η) (h2 : ∀ z, |ν' z - ν z| ≤ η) :
    W1 d μ ν ≤ W1 d μ' ν' + 2 * (D * (Fintype.card V * η)) := by
  have hsum : ∀ a b : V → ℝ, (∀ z, |a z - b z| ≤ η) →
      ∑ z, |a z - b z| ≤ Fintype.card V * η := fun a b h => by
    calc ∑ z, |a z - b z| ≤ ∑ _z : V, η := Finset.sum_le_sum fun z _ => h z
      _ = Fintype.card V * η := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have a1 := W1_triangle hd htri (exists_coupling hμ hμ') (exists_coupling hμ' hν)
  have a2 := W1_triangle hd htri (exists_coupling hμ' hν') (exists_coupling hν' hν)
  have a3 := (W1_le_sum_abs hd hself hD hD0 hμ hμ').trans
    (mul_le_mul_of_nonneg_left (hsum μ μ' h1) hD0)
  have a4 := (W1_le_sum_abs hd hself hD hD0 hν' hν).trans
    (mul_le_mul_of_nonneg_left (hsum ν' ν h2) hD0)
  linarith

theorem curvature_mul_dist {d ν : V → V → ℝ} {x y : V} (hxy : d x y ≠ 0) :
    curvature d ν x y * d x y = d x y - W1 d (ν x) (ν y) := by
  unfold curvature
  rw [sub_mul, one_mul, div_mul_cancel₀ _ hxy]

end transport

section theoremA

variable {ν : (V → V → ℝ) → V → V → ℝ} {w₀ : V → V → ℝ}

theorem IsKernel.isProb {p : V → V → ℝ} (hp : IsKernel p) (x : V) : IsProb (p x) :=
  ⟨hp.nonneg x, hp.sum_eq_one x⟩

/-- The measures of a random walk at the fixed idleness `1 - h`. -/
theorem IsLipWalk.lazy [DecidableEq V] {p : (V → V → ℝ) → V → V → ℝ} (hp : IsLipWalk G p) {h : ℝ}
    (h0 : 0 ≤ h) (h1 : h ≤ 1) : IsLipWalk G fun w => lazyMeasure (p w) h where
  kernel w hw := ⟨fun x => (isProb_lazy (hp.kernel w hw) h0 h1 x).nonneg,
    fun x => (isProb_lazy (hp.kernel w hw) h0 h1 x).sum_eq_one⟩
  congr w w' hw := by
    show lazyMeasure (p w) h = lazyMeasure (p w') h
    rw [hp.congr w w' hw]
  lip m M hm := by
    obtain ⟨L, hL⟩ := hp.lip m M hm
    refine ⟨L, fun w w' hw hw' hb hb' δ hδ x y => ?_⟩
    have h2 := hL w w' hw hw' hb hb' δ hδ x y
    have h3 : lazyMeasure (p w) h x y - lazyMeasure (p w') h x y =
        h * (p w x y - p w' x y) := by
      unfold lazyMeasure
      ring
    have h4 := mul_le_mul_of_nonneg_right h1 (abs_nonneg (p w x y - p w' x y))
    show |lazyMeasure (p w) h x y - lazyMeasure (p w') h x y| ≤ L * δ
    rw [h3, abs_mul, abs_of_nonneg h0]
    linarith

/-- Ollivier's curvature has the properties that give existence and uniqueness. -/
theorem isCurvature_ollivier (hG : G.Connected) (hν : IsLipWalk G ν) :
    ∃ C, IsCurvature G (fun w => curvature (pathDist G w) (ν w)) C := by
  have hconn := hG.preconnected
  obtain ⟨N, hN0, hN⟩ := exists_diam hconn
  have hdist : ∀ w, IsLength G w → IsDist G w (pathDist G w) := fun w hw =>
    isDist_pathDist hconn hw.pos
  have hnn : ∀ w, IsLength G w → ∀ x y, 0 ≤ pathDist G w x y := fun w hw =>
    (hdist w hw).nonneg hw.pos
  have hprob : ∀ w, IsLength G w → ∀ x, IsProb (ν w x) := fun w hw => (hν.kernel w hw).isProb
  have hmul : ∀ w, IsLength G w → ∀ x y, G.Adj x y →
      curvature (pathDist G w) (ν w) x y * pathDist G w x y =
        pathDist G w x y - W1 (pathDist G w) (ν w x) (ν w y) := fun w hw x y e =>
    curvature_mul_dist ((hdist w hw).pos hw.pos e.ne).ne'
  refine ⟨N + 1, ⟨by linarith, fun w hw x y _ => ?_, fun w w' h x y _ => ?_,
    fun w hw x y q hq => ?_, fun w hw x y _ => ?_, fun w hw B hB x y e => ?_, fun m M hm => ?_⟩⟩
  · have hs := pathDist_comm hconn hw.symm hw.pos
    show curvature (pathDist G w) (ν w) x y = curvature (pathDist G w) (ν w) y x
    unfold curvature
    rw [W1_comm (hnn w hw) hs (hprob w hw x) (hprob w hw y), hs x y]
  · show curvature (pathDist G w) (ν w) x y = curvature (pathDist G w') (ν w') x y
    rw [hν.congr w w' h, pathDist_congr h]
  · exact path_rate_ollivier hw.pos (hdist w hw) (hprob w hw) q hq
  · have h1 : 0 ≤ W1 (pathDist G w) (ν w x) (ν w y) / pathDist G w x y :=
      div_nonneg (W1_nonneg (hnn w hw) (hprob w hw x) (hprob w hw y)) (hnn w hw x y)
    show curvature (pathDist G w) (ν w) x y ≤ N + 1
    unfold curvature
    linarith
  · have hB0 : 0 ≤ B := (hw.pos x y e).le.trans (hB x y e)
    have h1 := W1_le_of_le (hnn w hw) (hN w B hw.pos hB0 hB) (hprob w hw x) (hprob w hw y)
    have h2 := hnn w hw x y
    show -((N + 1) * B) ≤ curvature (pathDist G w) (ν w) x y * pathDist G w x y
    rw [hmul w hw x y e]
    linarith
  · obtain ⟨L, hL⟩ := hν.lip m M hm
    refine ⟨N * M / m + (N * M / m + 2 * (N * M * (Fintype.card V * L))), ?_⟩
    intro w w' hw hw' hb hb' δ hδ x y e
    have hδ0 : 0 ≤ δ := (abs_nonneg _).trans (hδ x y e)
    have hδ' : ∀ x y, G.Adj x y → |w' x y - w x y| ≤ δ := fun x y e => by
      rw [abs_sub_comm]
      exact hδ x y e
    have hM0 : 0 ≤ M := (hw.pos x y e).le.trans (hb x y e).2
    have hD0 : 0 ≤ N * M := mul_nonneg hN0 hM0
    have hD : ∀ a b, pathDist G w a b ≤ N * M := hN w M hw.pos hM0 fun a b h => (hb a b h).2
    have hD' : ∀ a b, pathDist G w' a b ≤ N * M := hN w' M hw'.pos hM0 fun a b h => (hb' a b h).2
    have hc : 0 < 1 + δ / m := add_pos_of_pos_of_nonneg one_pos (div_nonneg hδ0 hm.le)
    have hp := hprob w hw
    have hp' := hprob w' hw'
    have hl : ∀ a b, |ν w a b - ν w' a b| ≤ L * δ := hL w w' hw hw' hb hb' δ hδ
    have hl' : ∀ a b, |ν w' a b - ν w a b| ≤ L * δ := fun a b => by
      rw [abs_sub_comm]
      exact hl a b
    -- the distance, `W₁` for fixed measures, and the dependence on the measures
    have h1 := abs_pathDist_sub_le hconn hm hb hb' hδ0 hδ hD hD' x y
    have h2 : |W1 (pathDist G w) (ν w x) (ν w y) - W1 (pathDist G w') (ν w x) (ν w y)| ≤
        N * M / m * δ :=
      abs_sub_le_of_le_mul hm hδ0
        (W1_le_mul (hnn w hw) hc (pathDist_le_mul hconn hw.pos hw'.pos (hb'.le_mul hm hδ))
          (hp x) (hp y))
        (W1_le_mul (hnn w' hw') hc (pathDist_le_mul hconn hw'.pos hw.pos (hb.le_mul hm hδ'))
          (hp x) (hp y))
        (W1_le_of_le (hnn w hw) hD (hp x) (hp y)) (W1_le_of_le (hnn w' hw') hD' (hp x) (hp y))
    have hself := (hdist w' hw').self hw'.pos
    have htri := (hdist w' hw').triangle
    have h3 := W1_le_add (hnn w' hw') hself htri hD' hD0 (hp x) (hp' x) (hp y) (hp' y) (hl x)
      (hl' y)
    have h4 := W1_le_add (hnn w' hw') hself htri hD' hD0 (hp' x) (hp x) (hp' y) (hp y) (hl' x)
      (hl y)
    have a1 := abs_le.1 h1
    have a2 := abs_le.1 h2
    show |curvature (pathDist G w) (ν w) x y * pathDist G w x y -
      curvature (pathDist G w') (ν w') x y * pathDist G w' x y| ≤ _
    rw [hmul w hw x y e, hmul w' hw' x y e]
    have h5 : (N * M / m + (N * M / m + 2 * (N * M * (Fintype.card V * L)))) * δ =
        N * M / m * δ + (N * M / m * δ + 2 * (N * M * (Fintype.card V * (L * δ)))) := by
      ring
    rw [h5]
    exact abs_le.2 ⟨by linarith [a1.1, a2.2], by linarith [a1.2, a2.1]⟩

/-- **Theorem A**, existence and uniqueness, for Ollivier's curvature (Theorem 3.4). The measures
`ν w` are locally Lipschitz in the lengths. For a random walk `p` of fixed idleness `1 - h` take
`ν w = lazyMeasure (p w) h`, by `IsLipWalk.lazy`. -/
theorem flow_exists_unique_ollivier_paper (hG : G.Connected) (hν : IsLipWalk G ν)
    (h₀ : IsLength G w₀) :
    ∃ w : ℝ → V → V → ℝ, w 0 = w₀ ∧
      IsFlow G (fun t => curvature (pathDist G (w t)) (ν (w t))) w (Set.Ici 0) ∧
      ∀ v : ℝ → V → V → ℝ,
        IsFlow G (fun t => curvature (pathDist G (v t)) (ν (v t))) v (Set.Ici 0) →
        (∀ x y, G.Adj x y → v 0 x y = w₀ x y) →
        ∀ t : ℝ, 0 ≤ t → ∀ x y, G.Adj x y → v t x y = w t x y := by
  obtain ⟨C, hκ⟩ := isCurvature_ollivier hG hν
  exact hκ.exists_unique hG h₀

end theoremA

end LLYFlow
