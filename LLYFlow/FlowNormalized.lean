/-
  The normalized flow `w' = -κ w + w ∑ κ w` (2.5), where the sum runs over the edges, started at
  total length one (Theorem 3.4): existence and uniqueness. The total length remains one, so the
  lengths are bounded. The ratios do not increase, so `κ w` is bounded on the edges, and therefore
  the lengths decay at most exponentially.
-/
module

public import LLYFlow.FlowOllivier

@[expose] public section

set_option linter.unusedSectionVars false

namespace LLYFlow

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

section sums

variable {f g : V → V → ℝ} {x y : V} {X : ℝ}

open Classical in
/-- `f` on the edges, and `0` on the other pairs. -/
noncomputable def onEdges (G : SimpleGraph V) (f : V → V → ℝ) (x y : V) : ℝ :=
  if G.Adj x y then f x y else 0

/-- The sum of a symmetric function over the edges: half of its sum over the ordered pairs. -/
noncomputable def edgeSum (G : SimpleGraph V) (f : V → V → ℝ) : ℝ :=
  (∑ x, ∑ y, onEdges G f x y) / 2

theorem onEdges_adj (e : G.Adj x y) : onEdges G f x y = f x y := by
  unfold onEdges
  exact ite_eq_left e

theorem onEdges_not (e : ¬G.Adj x y) : onEdges G f x y = 0 := by
  unfold onEdges
  exact ite_eq_right e

theorem edgeSum_congr (h : ∀ x y, G.Adj x y → f x y = g x y) : edgeSum G f = edgeSum G g := by
  have h1 : ∀ x y, onEdges G f x y = onEdges G g x y := fun x y => by
    by_cases e : G.Adj x y
    · rw [onEdges_adj e, onEdges_adj e, h x y e]
    · rw [onEdges_not e, onEdges_not e]
  have h2 : ∑ x, ∑ y, onEdges G f x y = ∑ x, ∑ y, onEdges G g x y :=
    Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => h1 x y
  unfold edgeSum
  rw [h2]

theorem edgeSum_sub (f g : V → V → ℝ) :
    edgeSum G f - edgeSum G g = edgeSum G fun a b => f a b - g a b := by
  have h1 : ∀ x y, onEdges G (fun a b => f a b - g a b) x y =
      onEdges G f x y - onEdges G g x y := fun x y => by
    by_cases e : G.Adj x y
    · rw [onEdges_adj e, onEdges_adj e, onEdges_adj e]
    · rw [onEdges_not e, onEdges_not e, onEdges_not e, sub_zero]
  have h2 : ∑ x, ∑ y, onEdges G (fun a b => f a b - g a b) x y =
      ∑ x, ∑ y, onEdges G f x y - ∑ x, ∑ y, onEdges G g x y := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun y _ => h1 x y
  unfold edgeSum
  rw [h2]
  ring

/-- The derivative of the total length under `w' = -(κ - c) w`. -/
theorem edgeSum_rate (c : ℝ) (κ w : V → V → ℝ) :
    edgeSum G (fun a b => -(κ a b - c) * w a b) =
      c * edgeSum G w - edgeSum G fun a b => κ a b * w a b := by
  have h1 : ∀ x y, onEdges G (fun a b => -(κ a b - c) * w a b) x y =
      c * onEdges G w x y - onEdges G (fun a b => κ a b * w a b) x y := fun x y => by
    by_cases e : G.Adj x y
    · rw [onEdges_adj e, onEdges_adj e, onEdges_adj e]
      ring
    · rw [onEdges_not e, onEdges_not e, onEdges_not e]
      ring
  have h2 : ∑ x, ∑ y, onEdges G (fun a b => -(κ a b - c) * w a b) x y =
      c * ∑ x, ∑ y, onEdges G w x y - ∑ x, ∑ y, onEdges G (fun a b => κ a b * w a b) x y := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun y _ => h1 x y
  unfold edgeSum
  rw [h2]
  ring

theorem abs_edgeSum_le (hX : 0 ≤ X) (h : ∀ x y, G.Adj x y → |f x y| ≤ X) :
    |edgeSum G f| ≤ Fintype.card V * Fintype.card V * X := by
  have h1 : ∀ x y, |onEdges G f x y| ≤ X := fun x y => by
    by_cases e : G.Adj x y
    · rw [onEdges_adj e]
      exact h x y e
    · rw [onEdges_not e, abs_zero]
      exact hX
  have h2 : ∀ x, |∑ y, onEdges G f x y| ≤ Fintype.card V * X := fun x => by
    calc |∑ y, onEdges G f x y| ≤ ∑ y, |onEdges G f x y| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _y : V, X := Finset.sum_le_sum fun y _ => h1 x y
      _ = Fintype.card V * X := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h3 : |∑ x, ∑ y, onEdges G f x y| ≤ Fintype.card V * (Fintype.card V * X) := by
    calc |∑ x, ∑ y, onEdges G f x y| ≤ ∑ x, |∑ y, onEdges G f x y| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _x : V, Fintype.card V * X := Finset.sum_le_sum fun x _ => h2 x
      _ = Fintype.card V * (Fintype.card V * X) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h4 := abs_le.1 h3
  have h5 := (abs_nonneg _).trans h3
  rw [mul_assoc]
  unfold edgeSum
  exact abs_le.2 ⟨by linarith [h4.1], by linarith [h4.2]⟩

theorem le_two_mul_edgeSum (h : ∀ x y, G.Adj x y → 0 ≤ f x y) (e : G.Adj x y) :
    f x y ≤ 2 * edgeSum G f := by
  have h0 : ∀ a b, 0 ≤ onEdges G f a b := fun a b => by
    by_cases h' : G.Adj a b
    · rw [onEdges_adj h']
      exact h a b h'
    · rw [onEdges_not h']
  have h1 : onEdges G f x y ≤ ∑ b, onEdges G f x b :=
    Finset.single_le_sum (f := fun b => onEdges G f x b) (fun b _ => h0 x b) (Finset.mem_univ y)
  have h2 : ∑ b, onEdges G f x b ≤ ∑ a, ∑ b, onEdges G f a b :=
    Finset.single_le_sum (f := fun a => ∑ b, onEdges G f a b)
      (fun a _ => Finset.sum_nonneg fun b _ => h0 a b) (Finset.mem_univ x)
  rw [onEdges_adj e] at h1
  unfold edgeSum
  linarith

theorem hasDerivWithinAt_edgeSum {F : ℝ → V → V → ℝ} {F' : V → V → ℝ} {I : Set ℝ} {t : ℝ}
    (h : ∀ x y, G.Adj x y → HasDerivWithinAt (fun s => F s x y) (F' x y) I t) :
    HasDerivWithinAt (fun s => edgeSum G (F s)) (edgeSum G F') I t := by
  have h1 : ∀ x y, HasDerivWithinAt (fun s => onEdges G (F s) x y) (onEdges G F' x y) I t :=
    fun x y => by
      by_cases e : G.Adj x y
      · rw [onEdges_adj e]
        exact (h x y e).congr (fun s _ => onEdges_adj e) (onEdges_adj e)
      · rw [onEdges_not e]
        exact (hasDerivWithinAt_const t I (0 : ℝ)).congr (fun s _ => onEdges_not e)
          (onEdges_not e)
  have h2 : HasDerivWithinAt (fun s => ∑ x, ∑ y, onEdges G (F s) x y)
      (∑ x, ∑ y, onEdges G F' x y) I t :=
    HasDerivWithinAt.fun_sum fun x _ => HasDerivWithinAt.fun_sum fun y _ => h1 x y
  exact h2.div_const 2

end sums

section rate

variable {κ : (V → V → ℝ) → V → V → ℝ} {C : ℝ}

/-- The rate of the normalized flow (2.5): `κ(x, y)` minus the sum of `κ w` over the edges. -/
noncomputable def normRate (G : SimpleGraph V) (κ : (V → V → ℝ) → V → V → ℝ) (w : V → V → ℝ)
    (x y : V) : ℝ :=
  κ w x y - edgeSum G fun a b => κ w a b * w a b

/-- On a box, `ρ(w) w` is bounded. -/
theorem IsRate.exists_abs_le {ρ : (V → V → ℝ) → V → V → ℝ} (hρ : IsRate G ρ) {m : ℝ}
    (hm : 0 < m) (M : ℝ) : ∃ X : ℝ, 0 ≤ X ∧ ∀ w, IsLength G w → EdgeBox G m M w →
      ∀ x y, G.Adj x y → |ρ w x y * w x y| ≤ X := by
  obtain ⟨L, hL⟩ := hρ.lip m M hm
  obtain ⟨b, hb0, hb⟩ := exists_bound fun x y => |ρ (fun _ _ => M) x y * M|
  refine ⟨b + |L| * |M|, add_nonneg hb0 (mul_nonneg (abs_nonneg L) (abs_nonneg M)),
    fun w hw hwb x y e => ?_⟩
  -- compare `w` with the constant lengths `M`
  have hmM : m ≤ M := (hwb x y e).1.trans (hwb x y e).2
  have hM : 0 < M := hm.trans_le hmM
  have h1 : ∀ a b, G.Adj a b → |w a b - M| ≤ M := fun a b h => by
    have h2 := hwb a b h
    exact abs_le.2 ⟨by linarith [h2.1], by linarith [h2.2]⟩
  have h2 : |ρ w x y * w x y - ρ (fun _ _ => M) x y * M| ≤ L * M :=
    hL w (fun _ _ => M) hw ⟨fun _ _ => rfl, fun _ _ _ => hM⟩ hwb (fun _ _ _ => ⟨hmM, le_rfl⟩) M h1
      x y e
  have h3 : L * M ≤ |L| * |M| := by
    rw [← abs_mul]
    exact le_abs_self _
  have h4 : |ρ (fun _ _ => M) x y * M| ≤ b := hb x y
  have h5 := abs_le.1 h2
  have h6 := abs_le.1 h4
  exact abs_le.2 ⟨by linarith [h5.1, h6.1], by linarith [h5.2, h6.2]⟩

/-- The rate of the normalized flow satisfies the conditions of `IsRate`. -/
theorem IsRate.normalized (hκ : IsRate G κ) : IsRate G (normRate G κ) where
  symm w hw x y e := by
    unfold normRate
    rw [hκ.symm w hw x y e]
  congr w w' h x y e := by
    have h1 : edgeSum G (fun a b => κ w a b * w a b) = edgeSum G fun a b => κ w' a b * w' a b :=
      edgeSum_congr fun a b h' => by
        show κ w a b * w a b = κ w' a b * w' a b
        rw [hκ.congr w w' h a b h', h a b h']
    unfold normRate
    rw [hκ.congr w w' h x y e, h1]
  lip m M hm := by
    obtain ⟨L, hL⟩ := hκ.lip m M hm
    obtain ⟨X, hX0, hX⟩ := hκ.exists_abs_le hm M
    obtain ⟨n, hn⟩ : ∃ n : ℝ, n = Fintype.card V * Fintype.card V := ⟨_, rfl⟩
    refine ⟨L + (n * L * M + n * X * 1), ?_⟩
    intro w w' hw hw' hb hb' δ hδ x y e
    have h1 := hL w w' hw hw' hb hb' δ hδ
    have h2 : |edgeSum G (fun a b => κ w a b * w a b) - edgeSum G (fun a b => κ w' a b * w' a b)| ≤
        n * L * δ := by
      rw [edgeSum_sub, hn, mul_assoc _ L δ]
      exact abs_edgeSum_le ((abs_nonneg _).trans (h1 x y e)) h1
    have h3 : |edgeSum G (fun a b => κ w' a b * w' a b)| ≤ n * X := by
      rw [hn]
      exact abs_edgeSum_le hX0 (hX w' hw' hb')
    have h4 : |w x y| ≤ M := by
      rw [abs_of_nonneg (hw.pos x y e).le]
      exact (hb x y e).2
    have h5 : |w x y - w' x y| ≤ 1 * δ := by
      rw [one_mul]
      exact hδ x y e
    have h6 := abs_le.1 (abs_mul_sub_mul_le h3 h4 h2 h5)
    have h7 := abs_le.1 (h1 x y e)
    unfold normRate
    exact abs_le.2 ⟨by linarith [h6.2, h7.1], by linarith [h6.1, h7.2]⟩

/-- If the ratios are at most `R` and the lengths at most `B`, then `κ w` is bounded on the
edges. -/
theorem IsCurvature.abs_mul_le (hκ : IsCurvature G κ C) {w : V → V → ℝ} (hw : IsLength G w)
    {R B : ℝ} (hR : 0 ≤ R) (hB : ∀ x y, G.Adj x y → w x y ≤ B)
    (hratio : ∀ x y, G.Adj x y → w x y ≤ R * pathDist G w x y) {x y : V} (e : G.Adj x y) :
    |κ w x y * w x y| ≤ C * (1 + R) * B := by
  have hC := hκ.nonneg
  have hw0 := hw.pos x y e
  have hB0 : 0 ≤ B := hw0.le.trans (hB x y e)
  have h1 := hκ.ge w hw B hB x y e
  have h2 := mul_le_mul_of_nonneg_right (hκ.le w hw x y e) hw0.le
  have h3 := mul_le_mul_of_nonneg_left (hB x y e) hC
  have h4 := mul_nonneg hC hB0
  have h5 := mul_nonneg hR h4
  refine abs_le.2 ⟨?_, by linarith⟩
  rcases le_total 0 (κ w x y) with h6 | h6
  · have h7 := mul_nonneg h6 hw0.le
    linarith
  · have h7 := mul_le_mul_of_nonpos_left (hratio x y e) h6
    have h8 := mul_le_mul_of_nonneg_left h1 hR
    linarith

end rate

section bounds

/-- The normalized flow preserves the total length one. -/
theorem IsFlow.edgeSum_eq_one {κ w : ℝ → V → V → ℝ} {T K : ℝ}
    (h : IsFlow G (fun t a b => κ t a b - edgeSum G fun x y => κ t x y * w t x y) w
      (Set.Icc 0 T))
    (hK : ∀ t ∈ Set.Icc 0 T, |edgeSum G (fun x y => κ t x y * w t x y)| ≤ K)
    (h0 : edgeSum G (w 0) = 1) : ∀ t ∈ Set.Icc 0 T, edgeSum G (w t) = 1 := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ → ℝ, ∀ t, c t = edgeSum G fun x y => κ t x y * w t x y :=
    ⟨fun t => edgeSum G fun x y => κ t x y * w t x y, fun _ => rfl⟩
  -- `S - 1` solves the linear equation `z' = c z`, where `S` is the total length
  have hd : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt (fun s => edgeSum G (w s) - 1)
      (c t * (edgeSum G (w t) - 1)) (Set.Icc 0 T) t := fun t ht => by
    have h1 : HasDerivWithinAt (fun s => edgeSum G (w s))
        (edgeSum G fun a b => -(κ t a b - c t) * w t a b) (Set.Icc 0 T) t :=
      hasDerivWithinAt_edgeSum fun a b e => by
        rw [hc t]
        exact h.deriv t ht a b e
    have h2 : edgeSum G (fun a b => -(κ t a b - c t) * w t a b) =
        c t * (edgeSum G (w t) - 1) := by
      rw [edgeSum_rate (c t) (κ t) (w t), ← hc t]
      ring
    rw [h2] at h1
    exact h1.sub_const 1
  have hz := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (f := fun s => edgeSum G (w s) - 1) (f' := fun t => c t * (edgeSum G (w t) - 1)) (K := K)
    (a := 0) (b := T) (fun t ht => (hd t ht).continuousWithinAt)
    (fun t ht => (hd t (Set.Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht))
    (by
      show edgeSum G (w 0) - 1 = 0
      rw [h0, sub_self])
    (fun t ht => by
      show ‖c t * (edgeSum G (w t) - 1)‖ ≤ K * ‖edgeSum G (w t) - 1‖
      rw [norm_mul, Real.norm_eq_abs (c t), hc t]
      exact mul_le_mul_of_nonneg_right (hK t (Set.Ico_subset_Icc_self ht)) (norm_nonneg _))
  intro t ht
  have h1 : edgeSum G (w t) - 1 = 0 := hz t ht
  linarith

variable {κ : (V → V → ℝ) → V → V → ℝ} {C : ℝ} {w₀ : V → V → ℝ}

theorem IsCurvature.normalized_flowBounds (hconn : G.Preconnected) (hκ : IsCurvature G κ C)
    (h₀ : IsLength G w₀) (h1 : edgeSum G w₀ = 1) : FlowBounds G (normRate G κ) w₀ := by
  intro T
  obtain ⟨a, ha, haw⟩ := exists_pos_le (G := G) (u := w₀) fun x y e => (h₀.pos x y e).le
  obtain ⟨R, hR0, hR⟩ := exists_bound fun x y => w₀ x y / pathDist G w₀ x y
  have hC := hκ.nonneg
  have hCR : 0 ≤ C * (1 + R) := mul_nonneg hC (by linarith)
  have haw' : ∀ x y, G.Adj x y → a ≤ w₀ x y := fun x y e => haw x y e (h₀.pos x y e).ne'
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = Fintype.card V * Fintype.card V := ⟨_, rfl⟩
  have hn0 : 0 ≤ n := by
    rw [hn]
    exact mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  -- a bound for the sum of `κ w`
  have hsum : ∀ w, IsLength G w → ∀ B : ℝ, 0 ≤ B → (∀ x y, G.Adj x y → w x y ≤ B) →
      (∀ x y, G.Adj x y → w x y ≤ R * pathDist G w x y) →
      |edgeSum G (fun a b => κ w a b * w a b)| ≤ n * (C * (1 + R) * B) :=
    fun w hw B hB0 hB hr => by
      rw [hn]
      exact abs_edgeSum_le (mul_nonneg hCR hB0) fun x y e => hκ.abs_mul_le hw hR0 hB hr e
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = C + n * (C * (1 + R) * 2) := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := by
    rw [hE]
    exact add_nonneg hC (mul_nonneg hn0 (mul_nonneg hCR zero_le_two))
  refine ⟨Real.exp (-(E * |T|)) * a / 2, 3, half_pos (mul_pos (Real.exp_pos _) ha),
    fun x y e => ⟨?_, ?_⟩, ?_⟩
  · exact exp_mul_half_lt hE0 (abs_nonneg T) ha (haw' x y e)
      (by rw [sub_zero, mul_zero, Real.exp_zero, one_mul])
  · have h2 := le_two_mul_edgeSum (fun x y e => (h₀.pos x y e).le) e
    rw [h1] at h2
    linarith
  · intro w τ hτ0 hτ hw0 h x y e
    have h0τ : (0 : ℝ) ∈ Set.Icc 0 τ := ⟨le_rfl, hτ0.le⟩
    have hττ : τ ∈ Set.Icc 0 τ := ⟨hτ0.le, le_rfl⟩
    have hlen : ∀ t ∈ Set.Icc 0 τ, IsLength G (w t) := fun t ht => h.isLength ht
    have hle : ∀ t ∈ Set.Icc 0 τ, ∀ x y, G.Adj x y → w t x y ≤ 2 * edgeSum G (w t) :=
      fun t ht x y e => le_two_mul_edgeSum (fun a b h' => ((hlen t ht).pos a b h').le) e
    have hratio := h.le_mul_dist (d := fun t => pathDist G (w t)) (R := R)
      (fun t ht => isDist_pathDist hconn (h.pos t ht))
      (fun t ht x y _ q hq => rate_sub (κ := κ (w t)) (d := pathDist G (w t))
        (edgeSum G fun a b => κ (w t) a b * w t a b) hq (hκ.rate (w t) (hlen t ht) x y q hq))
      (fun x y _ => by
        show w 0 x y / pathDist G (w 0) x y ≤ R
        rw [hw0]
        exact hR x y)
    -- the total length remains one
    have hS : ∀ t ∈ Set.Icc 0 τ, edgeSum G (w t) = 1 := by
      have hc : ContinuousOn (fun t => edgeSum G (w t)) (Set.Icc 0 τ) := fun t ht =>
        (hasDerivWithinAt_edgeSum (h.deriv t ht)).continuousWithinAt
      obtain ⟨S, hS⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
      have hS1 : ∀ t ∈ Set.Icc 0 τ, edgeSum G (w t) ≤ S := fun t ht =>
        (Real.le_norm_self _).trans (hS t ht)
      have hS0 : 0 ≤ S := (norm_nonneg _).trans (hS 0 h0τ)
      have hw1 : edgeSum G (w 0) = 1 := by
        rw [hw0]
        exact h1
      refine IsFlow.edgeSum_eq_one (κ := fun t => κ (w t)) (w := w)
        (K := n * (C * (1 + R) * (2 * S))) h (fun t ht => ?_) hw1
      refine hsum (w t) (hlen t ht) (2 * S) (by linarith) (fun x y e => ?_) (hratio t ht)
      have h2 := hle t ht x y e
      have h3 := hS1 t ht
      linarith
    constructor
    · have h2 : ∀ t ∈ Set.Icc 0 τ, normRate G κ (w t) x y ≤ E := fun t ht => by
        have h3 := hκ.le (w t) (hlen t ht) x y e
        have h4 : ∀ a b, G.Adj a b → w t a b ≤ 2 := fun a b h' => by
          have h5 := hle t ht a b h'
          rw [hS t ht] at h5
          linarith
        have h5 := (abs_le.1 (hsum (w t) (hlen t ht) 2 zero_le_two h4 (hratio t ht))).1
        unfold normRate
        rw [hE]
        linarith
      have h3 := h.lower (C := E) Set.ordConnected_Icc e h2 h0τ hττ hτ0.le
      rw [hw0] at h3
      exact exp_mul_half_lt hE0 (hτ.trans (le_abs_self T)) ha (haw' x y e) h3
    · have h2 := hle τ hττ x y e
      rw [hS τ hττ] at h2
      linarith

/-- Existence and uniqueness of the normalized flow for a general curvature. -/
theorem IsCurvature.normalized_exists_unique (hG : G.Connected) (hκ : IsCurvature G κ C)
    (h₀ : IsLength G w₀) (h1 : edgeSum G w₀ = 1) :
    ∃ w : ℝ → V → V → ℝ, w 0 = w₀ ∧ IsFlow G (fun t => normRate G κ (w t)) w (Set.Ici 0) ∧
      ∀ v : ℝ → V → V → ℝ, IsFlow G (fun t => normRate G κ (v t)) v (Set.Ici 0) →
        (∀ x y, G.Adj x y → v 0 x y = w₀ x y) →
        ∀ t : ℝ, 0 ≤ t → ∀ x y, G.Adj x y → v t x y = w t x y :=
  (hκ.isRate hG.preconnected).normalized.exists_unique h₀
    (hκ.normalized_flowBounds hG.preconnected h₀ h1)

/-- The normalized flow of a general curvature preserves the total length one. -/
theorem IsCurvature.normalized_total (hconn : G.Preconnected) (hκ : IsCurvature G κ C)
    {w : ℝ → V → V → ℝ} (h : IsFlow G (fun t => normRate G κ (w t)) w (Set.Ici 0))
    (h1 : edgeSum G (w 0) = 1) {τ : ℝ} (hτ : 0 ≤ τ) : edgeSum G (w τ) = 1 := by
  have hsub : Set.Icc 0 τ ⊆ Set.Ici 0 := Set.Icc_subset_Ici_self
  have h' : IsFlow G (fun t => normRate G κ (w t)) w (Set.Icc 0 τ) :=
    ⟨fun t ht => h.symm t (hsub ht), fun t ht => h.pos t (hsub ht),
      fun t ht x y e => (h.deriv t (hsub ht) x y e).mono hsub⟩
  have h0τ : (0 : ℝ) ∈ Set.Icc 0 τ := ⟨le_rfl, hτ⟩
  obtain ⟨R, hR0, hR⟩ := exists_bound fun x y => w 0 x y / pathDist G (w 0) x y
  have hCR : 0 ≤ C * (1 + R) := mul_nonneg hκ.nonneg (by linarith)
  have hlen : ∀ t ∈ Set.Icc 0 τ, IsLength G (w t) := fun t ht => h'.isLength ht
  have hratio := h'.le_mul_dist (d := fun t => pathDist G (w t)) (R := R)
    (fun t ht => isDist_pathDist hconn (h'.pos t ht))
    (fun t ht x y _ q hq => rate_sub (κ := κ (w t)) (d := pathDist G (w t))
      (edgeSum G fun a b => κ (w t) a b * w t a b) hq (hκ.rate (w t) (hlen t ht) x y q hq))
    (fun x y _ => hR x y)
  have hc : ContinuousOn (fun t => edgeSum G (w t)) (Set.Icc 0 τ) := fun t ht =>
    (hasDerivWithinAt_edgeSum (h'.deriv t ht)).continuousWithinAt
  obtain ⟨S, hS⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hS0 : 0 ≤ S := (norm_nonneg _).trans (hS 0 h0τ)
  refine IsFlow.edgeSum_eq_one (κ := fun t => κ (w t)) (w := w)
    (K := Fintype.card V * Fintype.card V * (C * (1 + R) * (2 * S))) h' (fun t ht => ?_) h1
    τ ⟨hτ, le_rfl⟩
  refine abs_edgeSum_le (mul_nonneg hCR (by linarith)) fun x y e =>
    hκ.abs_mul_le (hlen t ht) hR0 (fun a b e' => ?_) (hratio t ht) e
  have h2 := le_two_mul_edgeSum (fun a b e'' => ((hlen t ht).pos a b e'').le) e'
  have h3 : edgeSum G (w t) ≤ S := (Real.le_norm_self _).trans (hS t ht)
  linarith

end bounds

section theoremA

variable {p ν : (V → V → ℝ) → V → V → ℝ} {w₀ : V → V → ℝ}

/-- **Theorem A**, existence and uniqueness, for the normalized flow (2.5) with the Lin–Lu–Yau
curvature, started at total length one (Theorem 3.4). By `no_surgery_normalized_paper` its ratios
do not increase. -/
theorem normalized_exists_unique_paper (hG : G.Connected) (hp : IsLipWalk G p)
    (h₀ : IsLength G w₀) (h1 : edgeSum G w₀ = 1) :
    ∃ w : ℝ → V → V → ℝ, w 0 = w₀ ∧
      IsFlow G (fun t => normRate G (fun w => lly G (p w) w) (w t)) w (Set.Ici 0) ∧
      ∀ v : ℝ → V → V → ℝ,
        IsFlow G (fun t => normRate G (fun w => lly G (p w) w) (v t)) v (Set.Ici 0) →
        (∀ x y, G.Adj x y → v 0 x y = w₀ x y) →
        ∀ t : ℝ, 0 ≤ t → ∀ x y, G.Adj x y → v t x y = w t x y := by
  obtain ⟨C, hκ⟩ := isCurvature_lly hG hp
  exact hκ.normalized_exists_unique hG h₀ h1

/-- **Theorem A**, existence and uniqueness, for the normalized flow with Ollivier's curvature,
started at total length one (Theorem 3.4). By `no_surgery_ollivier_paper` its ratios do not
increase. -/
theorem normalized_exists_unique_ollivier_paper (hG : G.Connected) (hν : IsLipWalk G ν)
    (h₀ : IsLength G w₀) (h1 : edgeSum G w₀ = 1) :
    ∃ w : ℝ → V → V → ℝ, w 0 = w₀ ∧
      IsFlow G (fun t => normRate G (fun w => curvature (pathDist G w) (ν w)) (w t)) w
        (Set.Ici 0) ∧
      ∀ v : ℝ → V → V → ℝ,
        IsFlow G (fun t => normRate G (fun w => curvature (pathDist G w) (ν w)) (v t)) v
          (Set.Ici 0) →
        (∀ x y, G.Adj x y → v 0 x y = w₀ x y) →
        ∀ t : ℝ, 0 ≤ t → ∀ x y, G.Adj x y → v t x y = w t x y := by
  obtain ⟨C, hκ⟩ := isCurvature_ollivier hG hν
  exact hκ.normalized_exists_unique hG h₀ h1

/-- The normalized flow with the Lin–Lu–Yau curvature, started at total length one, keeps the
total length one (Theorem 3.4). -/
theorem normalized_total_paper (hG : G.Connected) (hp : IsLipWalk G p) {w : ℝ → V → V → ℝ}
    (hw : IsFlow G (fun t => normRate G (fun w => lly G (p w) w) (w t)) w (Set.Ici 0))
    (h1 : edgeSum G (w 0) = 1) {t : ℝ} (ht : 0 ≤ t) : edgeSum G (w t) = 1 := by
  obtain ⟨C, hκ⟩ := isCurvature_lly hG hp
  exact hκ.normalized_total hG.preconnected hw h1 ht

/-- The same for Ollivier's curvature. -/
theorem normalized_total_ollivier_paper (hG : G.Connected) (hν : IsLipWalk G ν)
    {w : ℝ → V → V → ℝ}
    (hw : IsFlow G (fun t => normRate G (fun w => curvature (pathDist G w) (ν w)) (w t)) w
      (Set.Ici 0))
    (h1 : edgeSum G (w 0) = 1) {t : ℝ} (ht : 0 ≤ t) : edgeSum G (w t) = 1 := by
  obtain ⟨C, hκ⟩ := isCurvature_ollivier hG hν
  exact hκ.normalized_total hG.preconnected hw h1 ht

end theoremA

end LLYFlow
