/-
  Existence and uniqueness of the flow `w' = -κ(w) w` for every curvature `κ` that satisfies (3.1),
  is bounded, and is Lipschitz in the lengths on boxes. The bounds are those of the proof of
  Theorem 3.1: by `κ ≤ C` the lengths decay at most exponentially, and because the ratios
  `w_e / d(x, y)` do not increase, the longest edge grows at most exponentially.
-/
module

public import LLYFlow.FlowGlobal
public import LLYFlow.Lumpable

@[expose] public section

set_option linter.unusedSectionVars false

namespace LLYFlow

section reals

/-- The product of two bounded quantities that are Lipschitz. -/
theorem abs_mul_sub_mul_le {x x' y y' X Y a b δ : ℝ} (hx : |x'| ≤ X) (hy : |y| ≤ Y)
    (h1 : |x - x'| ≤ a * δ) (h2 : |y - y'| ≤ b * δ) :
    |x * y - x' * y'| ≤ (a * Y + X * b) * δ := by
  have h3 : |(x - x') * y| ≤ a * δ * Y := by
    rw [abs_mul]
    exact mul_le_mul h1 hy (abs_nonneg _) ((abs_nonneg _).trans h1)
  have h4 : |x' * (y - y')| ≤ X * (b * δ) := by
    rw [abs_mul]
    exact mul_le_mul hx h2 (abs_nonneg _) ((abs_nonneg _).trans hx)
  have h5 : x * y - x' * y' = (x - x') * y + x' * (y - y') := by ring
  rw [h5]
  calc |(x - x') * y + x' * (y - y')| ≤ |(x - x') * y| + |x' * (y - y')| := abs_add_le _ _
    _ ≤ a * δ * Y + X * (b * δ) := add_le_add h3 h4
    _ = (a * Y + X * b) * δ := by ring

/-- Two numbers in `[m, ∞)` that differ by at most `δ` agree up to the factor `1 + δ / m`. -/
theorem le_mul_of_abs_sub_le {a b m δ : ℝ} (hm : 0 < m) (hb : m ≤ b) (h : |a - b| ≤ δ) :
    a ≤ (1 + δ / m) * b := by
  have hδ : 0 ≤ δ := (abs_nonneg _).trans h
  have h1 : δ ≤ δ / m * b := by
    calc δ = δ / m * m := (div_mul_cancel₀ δ hm.ne').symm
      _ ≤ δ / m * b := mul_le_mul_of_nonneg_left hb (div_nonneg hδ hm.le)
  have h2 := (abs_le.1 h).2
  linarith

/-- Two numbers in `(-∞, D]` that agree up to the factor `1 + δ / m` differ by at most
`D / m * δ`. -/
theorem abs_sub_le_of_le_mul {a b D m δ : ℝ} (hm : 0 < m) (hδ : 0 ≤ δ)
    (h1 : a ≤ (1 + δ / m) * b) (h2 : b ≤ (1 + δ / m) * a) (ha : a ≤ D) (hb : b ≤ D) :
    |a - b| ≤ D / m * δ := by
  have h3 : 0 ≤ δ / m := div_nonneg hδ hm.le
  have h4 := mul_le_mul_of_nonneg_left ha h3
  have h5 := mul_le_mul_of_nonneg_left hb h3
  have h6 : D / m * δ = δ / m * D := by ring
  rw [h6]
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- Exponential decay from `u ≥ a` stays above `e^{-C |T|} a / 2` for all times up to `|T|`. -/
theorem exp_mul_half_lt {C T τ a u v : ℝ} (hC : 0 ≤ C) (hτ : τ ≤ |T|) (ha : 0 < a) (hau : a ≤ u)
    (h : Real.exp (-C * (τ - 0)) * u ≤ v) : Real.exp (-(C * |T|)) * a / 2 < v := by
  have h1 := mul_le_mul_of_nonneg_left hτ hC
  have h2 : Real.exp (-(C * |T|)) ≤ Real.exp (-C * (τ - 0)) :=
    Real.exp_le_exp.2 (by linarith)
  have h3 := mul_le_mul h2 hau ha.le (Real.exp_pos (-C * (τ - 0))).le
  have h4 := mul_pos (Real.exp_pos (-(C * |T|))) ha
  linarith

end reals

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

section distance

variable {w w' : V → V → ℝ} {c m M D δ : ℝ}

/-- A function of two vertices is bounded above. -/
theorem exists_bound (g : V → V → ℝ) : ∃ b : ℝ, 0 ≤ b ∧ ∀ x y, g x y ≤ b := by
  have h1 : ∀ x, 0 ≤ ∑ y, |g x y| := fun x => Finset.sum_nonneg fun y _ => abs_nonneg (g x y)
  refine ⟨∑ x, ∑ y, |g x y|, Finset.sum_nonneg fun x _ => h1 x, fun x y => ?_⟩
  calc g x y ≤ |g x y| := le_abs_self _
    _ ≤ ∑ y, |g x y| :=
        Finset.single_le_sum (f := fun y => |g x y|) (fun y _ => abs_nonneg (g x y))
          (Finset.mem_univ y)
    _ ≤ ∑ x, ∑ y, |g x y| :=
        Finset.single_le_sum (f := fun x => ∑ y, |g x y|) (fun x _ => h1 x) (Finset.mem_univ x)

theorem pathDist_le_mul (hconn : G.Preconnected) (hw : ∀ x y, G.Adj x y → 0 < w x y)
    (hw' : ∀ x y, G.Adj x y → 0 < w' x y) (h : ∀ x y, G.Adj x y → w x y ≤ c * w' x y)
    (x y : V) : pathDist G w x y ≤ c * pathDist G w' x y := by
  obtain ⟨q, hq⟩ := (isDist_pathDist hconn hw').attained x y
  calc pathDist G w x y ≤ len w q := pathDist_le hw q
    _ ≤ len (fun a b => c * w' a b) q := len_mono h q
    _ = c * pathDist G w' x y := by rw [len_mul c w' q, hq]

theorem le_pathDist (hconn : G.Preconnected) (hm : 0 < m) (hw : ∀ x y, G.Adj x y → m ≤ w x y)
    {x y : V} (hxy : x ≠ y) : m ≤ pathDist G w x y := by
  have hw0 : ∀ x y, G.Adj x y → 0 < w x y := fun x y e => hm.trans_le (hw x y e)
  obtain ⟨q, hq⟩ := (isDist_pathDist hconn hw0).attained x y
  rw [← hq]
  cases q with
  | nil => exact absurd rfl hxy
  | cons e q =>
    rw [len_cons]
    have h1 := hw _ _ e
    have h2 := len_nonneg hw0 q
    linarith

/-- The distances are at most a constant times the length of the longest edge. -/
theorem exists_diam (hconn : G.Preconnected) :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ (w : V → V → ℝ) (B : ℝ), (∀ x y, G.Adj x y → 0 < w x y) → 0 ≤ B →
      (∀ x y, G.Adj x y → w x y ≤ B) → ∀ x y, pathDist G w x y ≤ N * B := by
  have q : ∀ x y, G.Walk x y := fun x y => Classical.choice (hconn x y)
  obtain ⟨N, hN0, hN⟩ := exists_bound fun x y => len (fun _ _ => (1 : ℝ)) (q x y)
  refine ⟨N, hN0, fun w B hw hB h x y => ?_⟩
  have h1 : ∀ a b, G.Adj a b → w a b ≤ B * 1 := fun a b e => by
    rw [mul_one]
    exact h a b e
  calc pathDist G w x y ≤ len w (q x y) := pathDist_le hw (q x y)
    _ ≤ len (fun _ _ => B * 1) (q x y) := len_mono h1 (q x y)
    _ = B * len (fun _ _ => (1 : ℝ)) (q x y) := len_mul B (fun _ _ => 1) (q x y)
    _ ≤ B * N := mul_le_mul_of_nonneg_left (hN x y) hB
    _ = N * B := mul_comm B N

theorem EdgeBox.pos (hm : 0 < m) (hw : EdgeBox G m M w) (x y : V) (e : G.Adj x y) : 0 < w x y :=
  hm.trans_le (hw x y e).1

/-- Lengths in a box that differ by at most `δ` agree up to the factor `1 + δ / m`. -/
theorem EdgeBox.le_mul (hm : 0 < m) (hw' : EdgeBox G m M w')
    (hδ : ∀ x y, G.Adj x y → |w x y - w' x y| ≤ δ) (x y : V) (e : G.Adj x y) :
    w x y ≤ (1 + δ / m) * w' x y :=
  le_mul_of_abs_sub_le hm (hw' x y e).1 (hδ x y e)

/-- The distance is Lipschitz in the lengths on boxes. -/
theorem abs_pathDist_sub_le (hconn : G.Preconnected) (hm : 0 < m) (hw : EdgeBox G m M w)
    (hw' : EdgeBox G m M w') (hδ0 : 0 ≤ δ) (hδ : ∀ x y, G.Adj x y → |w x y - w' x y| ≤ δ)
    (hD : ∀ x y, pathDist G w x y ≤ D) (hD' : ∀ x y, pathDist G w' x y ≤ D) (x y : V) :
    |pathDist G w x y - pathDist G w' x y| ≤ D / m * δ := by
  have hδ' : ∀ x y, G.Adj x y → |w' x y - w x y| ≤ δ := fun x y e => by
    rw [abs_sub_comm]
    exact hδ x y e
  exact abs_sub_le_of_le_mul hm hδ0
    (pathDist_le_mul hconn (hw.pos hm) (hw'.pos hm) (hw'.le_mul hm hδ) x y)
    (pathDist_le_mul hconn (hw'.pos hm) (hw.pos hm) (hw.le_mul hm hδ') x y) (hD x y) (hD' x y)

end distance

section curvature

variable {κ : (V → V → ℝ) → V → V → ℝ} {C : ℝ}

/-- The properties of a curvature `κ(w)` that give existence and uniqueness of the flow
`w' = -κ(w) w`. Besides inequality (3.1) for shortest walks these are the bounds `κ ≤ C` and
`κ(x, y) d(x, y) ≥ -C max w`, and that `κ d` is Lipschitz in the lengths on boxes. -/
structure IsCurvature (G : SimpleGraph V) (κ : (V → V → ℝ) → V → V → ℝ) (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  symm : ∀ w, IsLength G w → ∀ x y, G.Adj x y → κ w x y = κ w y x
  congr : ∀ w w' : V → V → ℝ, (∀ x y, G.Adj x y → w x y = w' x y) →
    ∀ x y, G.Adj x y → κ w x y = κ w' x y
  rate : ∀ w, IsLength G w → ∀ x y (q : G.Walk x y), len w q = pathDist G w x y →
    len (fun a b => κ w a b * w a b) q ≤ κ w x y * pathDist G w x y
  le : ∀ w, IsLength G w → ∀ x y, G.Adj x y → κ w x y ≤ C
  ge : ∀ w, IsLength G w → ∀ B : ℝ, (∀ x y, G.Adj x y → w x y ≤ B) →
    ∀ x y, G.Adj x y → -(C * B) ≤ κ w x y * pathDist G w x y
  lip : ∀ m M : ℝ, 0 < m → ∃ L : ℝ, ∀ w w' : V → V → ℝ, IsLength G w → IsLength G w' →
    EdgeBox G m M w → EdgeBox G m M w' → ∀ δ : ℝ, (∀ x y, G.Adj x y → |w x y - w' x y| ≤ δ) →
      ∀ x y, G.Adj x y →
        |κ w x y * pathDist G w x y - κ w' x y * pathDist G w' x y| ≤ L * δ

/-- On a box, `κ(x, y) d(x, y)` is bounded. -/
theorem IsCurvature.exists_abs_le (hconn : G.Preconnected) (hκ : IsCurvature G κ C) (m M : ℝ) :
    ∃ X : ℝ, ∀ w, IsLength G w → EdgeBox G m M w → ∀ x y, G.Adj x y →
      |κ w x y * pathDist G w x y| ≤ X := by
  obtain ⟨N, hN0, hN⟩ := exists_diam hconn
  refine ⟨C * (N * M) + C * M, fun w hw hb x y e => ?_⟩
  have hM0 : 0 ≤ M := (hw.pos x y e).le.trans (hb x y e).2
  have hd0 : 0 ≤ pathDist G w x y := (isDist_pathDist hconn hw.pos).nonneg hw.pos x y
  have h1 := hκ.ge w hw M (fun a b h => (hb a b h).2) x y e
  have h2 := mul_le_mul_of_nonneg_right (hκ.le w hw x y e) hd0
  have h3 := mul_le_mul_of_nonneg_left (hN w M hw.pos hM0 (fun a b h => (hb a b h).2) x y)
    hκ.nonneg
  have h4 := mul_nonneg hκ.nonneg (mul_nonneg hN0 hM0)
  have h5 := mul_nonneg hκ.nonneg hM0
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The rate `κ(w)` satisfies the conditions of `IsRate`. -/
theorem IsCurvature.isRate (hconn : G.Preconnected) (hκ : IsCurvature G κ C) : IsRate G κ where
  symm := hκ.symm
  congr := hκ.congr
  lip m M hm := by
    obtain ⟨L, hL⟩ := hκ.lip m M hm
    obtain ⟨X, hX⟩ := hκ.exists_abs_le hconn m M
    obtain ⟨N, -, hN⟩ := exists_diam hconn
    refine ⟨L * (M * m⁻¹) + X * (1 * m⁻¹ + M * (m⁻¹ * (N * M / m) * m⁻¹)), ?_⟩
    intro w w' hw hw' hb hb' δ hδ x y e
    have hδ0 : 0 ≤ δ := (abs_nonneg _).trans (hδ x y e)
    have hM0 : 0 ≤ M := (hw.pos x y e).le.trans (hb x y e).2
    have hD : ∀ a b, pathDist G w a b ≤ N * M := hN w M hw.pos hM0 fun a b h => (hb a b h).2
    have hD' : ∀ a b, pathDist G w' a b ≤ N * M := hN w' M hw'.pos hM0 fun a b h => (hb' a b h).2
    have hd : m ≤ pathDist G w x y := le_pathDist hconn hm (fun a b h => (hb a b h).1) e.ne
    have hd' : m ≤ pathDist G w' x y := le_pathDist hconn hm (fun a b h => (hb' a b h).1) e.ne
    have hd0 : 0 < pathDist G w x y := hm.trans_le hd
    have hd0' : 0 < pathDist G w' x y := hm.trans_le hd'
    have hi : (pathDist G w x y)⁻¹ ≤ m⁻¹ := inv_anti₀ hm hd
    have hi' : (pathDist G w' x y)⁻¹ ≤ m⁻¹ := inv_anti₀ hm hd'
    have hi0 : 0 ≤ (pathDist G w x y)⁻¹ := inv_nonneg.2 hd0.le
    have hi0' : 0 ≤ (pathDist G w' x y)⁻¹ := inv_nonneg.2 hd0'.le
    -- `κ w` is the product of `κ d` and `w / d`
    have h1 := hL w w' hw hw' hb hb' δ hδ x y e
    have h2 := hX w' hw' hb' x y e
    have h3 : |w x y * (pathDist G w x y)⁻¹| ≤ M * m⁻¹ := by
      rw [abs_of_nonneg (mul_nonneg (hw.pos x y e).le hi0)]
      exact mul_le_mul (hb x y e).2 hi hi0 hM0
    have h4 : |(pathDist G w x y)⁻¹ - (pathDist G w' x y)⁻¹| ≤
        m⁻¹ * (N * M / m) * m⁻¹ * δ := by
      have h5 := abs_pathDist_sub_le hconn hm hb hb' hδ0 hδ hD hD' x y
      rw [inv_sub_inv' hd0.ne' hd0'.ne', abs_mul, abs_mul, abs_of_nonneg hi0, abs_of_nonneg hi0',
        abs_sub_comm]
      calc (pathDist G w x y)⁻¹ * |pathDist G w x y - pathDist G w' x y| * (pathDist G w' x y)⁻¹
          ≤ m⁻¹ * (N * M / m * δ) * m⁻¹ :=
            mul_le_mul (mul_le_mul hi h5 (abs_nonneg _) (inv_nonneg.2 hm.le)) hi' hi0'
              (mul_nonneg (inv_nonneg.2 hm.le) ((abs_nonneg _).trans h5))
        _ = m⁻¹ * (N * M / m) * m⁻¹ * δ := by ring
    have h5 : |w x y * (pathDist G w x y)⁻¹ - w' x y * (pathDist G w' x y)⁻¹| ≤
        (1 * m⁻¹ + M * (m⁻¹ * (N * M / m) * m⁻¹)) * δ := by
      refine abs_mul_sub_mul_le ?_ ?_ ?_ h4
      · rw [abs_of_nonneg (hw'.pos x y e).le]
        exact (hb' x y e).2
      · rw [abs_of_nonneg hi0]
        exact hi
      · rw [one_mul]
        exact hδ x y e
    have h6 : ∀ k a d : ℝ, d ≠ 0 → k * a = k * d * (a * d⁻¹) := fun k a d hd => by
      have h7 : k * d * (a * d⁻¹) = k * a * (d * d⁻¹) := by ring
      rw [h7, mul_inv_cancel₀ hd, mul_one]
    rw [h6 (κ w x y) (w x y) _ hd0.ne', h6 (κ w' x y) (w' x y) _ hd0'.ne']
    exact abs_mul_sub_mul_le h2 h3 h1 h5

end curvature

section bounds

/-- If the ratios are at most `R`, and `κ(x, y) d(x, y) ≥ -C max w`, then the longest edge grows at
most like `e^{C R t}`. -/
theorem IsFlow.upper {κ w d : ℝ → V → V → ℝ} {T C R b : ℝ} (h : IsFlow G κ w (Set.Icc 0 T))
    (hT : 0 ≤ T) (hC : 0 ≤ C) (hR : 0 ≤ R)
    (hratio : ∀ t ∈ Set.Icc 0 T, ∀ x y, G.Adj x y → w t x y ≤ R * d t x y)
    (hge : ∀ t ∈ Set.Icc 0 T, ∀ B : ℝ, (∀ x y, G.Adj x y → w t x y ≤ B) →
      ∀ x y, G.Adj x y → -(C * B) ≤ κ t x y * d t x y)
    (hb : ∀ x y, G.Adj x y → w 0 x y ≤ b) {x y : V} (e : G.Adj x y) :
    w T x y ≤ Real.exp (C * R * T) * b := by
  have hne : Nonempty {e : V × V // G.Adj e.1 e.2} := ⟨⟨(x, y), e⟩⟩
  -- the longest edge at every time
  choose k hk using fun s : ℝ => Finite.exists_max fun q : {e : V × V // G.Adj e.1 e.2} =>
    Real.exp (-(C * R) * s) * w s q.1.1 q.1.2
  have hk' : ∀ (s : ℝ) (q : {e : V × V // G.Adj e.1 e.2}),
      Real.exp (-(C * R) * s) * w s q.1.1 q.1.2 ≤
        Real.exp (-(C * R) * s) * w s (k s).1.1 (k s).1.2 := hk
  have hmax : Real.exp (-(C * R) * T) * w T (k T).1.1 (k T).1.2 ≤
      Real.exp (-(C * R) * 0) * w 0 (k 0).1.1 (k 0).1.2 := by
    refine max_le_of_deriv_nonpos
      (F := fun (q : {e : V × V // G.Adj e.1 e.2}) s =>
        Real.exp (-(C * R) * s) * w s q.1.1 q.1.2)
      (M := fun s => Real.exp (-(C * R) * s) * w s (k s).1.1 (k s).1.2) hT
      (fun t _ q => hk' t q) (fun t _ => ⟨k t, rfl⟩) fun t ht q => ?_
    have hw : 0 < w t q.1.1 q.1.2 := h.pos t ht _ _ q.2
    have hE : 0 < Real.exp (-(C * R) * t) := Real.exp_pos _
    refine ⟨Real.exp (-(C * R) * t) * (-(C * R) * 1) * w t q.1.1 q.1.2 +
      Real.exp (-(C * R) * t) * (-κ t q.1.1 q.1.2 * w t q.1.1 q.1.2),
      ((hasDerivAt_id' t).const_mul (-(C * R))).exp.hasDerivWithinAt.fun_mul
        (h.deriv t ht _ _ q.2), fun hq => ?_⟩
    have hq' : Real.exp (-(C * R) * t) * w t q.1.1 q.1.2 =
        Real.exp (-(C * R) * t) * w t (k t).1.1 (k t).1.2 := hq
    -- `q` is a longest edge at the time `t`
    have h1 : ∀ a b, G.Adj a b → w t a b ≤ w t q.1.1 q.1.2 := fun a b e' => by
      have h2 : Real.exp (-(C * R) * t) * w t a b ≤
          Real.exp (-(C * R) * t) * w t (k t).1.1 (k t).1.2 := hk' t ⟨(a, b), e'⟩
      rw [← hq'] at h2
      exact le_of_mul_le_mul_left h2 hE
    have h2 := hge t ht _ h1 _ _ q.2
    have h3 := hratio t ht _ _ q.2
    have h4 : 0 ≤ C * R * w t q.1.1 q.1.2 + κ t q.1.1 q.1.2 * w t q.1.1 q.1.2 := by
      rcases le_total 0 (κ t q.1.1 q.1.2) with h5 | h5
      · exact add_nonneg (mul_nonneg (mul_nonneg hC hR) hw.le) (mul_nonneg h5 hw.le)
      · have h6 := mul_le_mul_of_nonpos_left h3 h5
        have h7 := mul_le_mul_of_nonneg_left h2 hR
        linarith
    have h5 := mul_nonneg hE.le h4
    linarith
  have h1 : Real.exp (-(C * R) * T) * w T x y ≤
      Real.exp (-(C * R) * T) * w T (k T).1.1 (k T).1.2 := hk' T ⟨(x, y), e⟩
  have h2 : Real.exp (-(C * R) * 0) = 1 := by rw [mul_zero, Real.exp_zero]
  rw [h2, one_mul] at hmax
  have h3 := mul_le_mul_of_nonneg_left (h1.trans (hmax.trans (hb _ _ (k 0).2)))
    (Real.exp_pos (C * R * T)).le
  have h4 : Real.exp (C * R * T) * (Real.exp (-(C * R) * T) * w T x y) = w T x y := by
    have h5 : C * R * T + -(C * R) * T = 0 := by ring
    rw [← mul_assoc, ← Real.exp_add, h5, Real.exp_zero, one_mul]
  rw [h4] at h3
  exact h3

/-- The ratios are at most their initial values. -/
theorem IsFlow.le_mul_dist {κ w d : ℝ → V → V → ℝ} {T R : ℝ} (h : IsFlow G κ w (Set.Icc 0 T))
    (hd : ∀ t ∈ Set.Icc 0 T, IsDist G (w t) (d t))
    (hrate : ∀ t ∈ Set.Icc 0 T, ∀ x y, G.Adj x y → ∀ q : G.Walk x y, len (w t) q = d t x y →
      len (fun a b => κ t a b * w t a b) q ≤ κ t x y * d t x y)
    (hR : ∀ x y, G.Adj x y → w 0 x y / d 0 x y ≤ R) :
    ∀ t ∈ Set.Icc 0 T, ∀ x y, G.Adj x y → w t x y ≤ R * d t x y := by
  intro t ht x y e
  have h0 : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  have h1 : w t x y / d t x y ≤ w 0 x y / d 0 x y :=
    h.ratio_antitoneOn Set.ordConnected_Icc hd e (fun s hs => hrate s hs x y e) h0 ht ht.1
  exact (div_le_iff₀ ((hd t ht).pos (h.pos t ht) e.ne)).1 (h1.trans (hR x y e))

variable {κ : (V → V → ℝ) → V → V → ℝ} {C : ℝ} {w₀ : V → V → ℝ}

theorem IsCurvature.flowBounds (hconn : G.Preconnected) (hκ : IsCurvature G κ C)
    (h₀ : IsLength G w₀) : FlowBounds G κ w₀ := by
  intro T
  obtain ⟨a, ha, haw⟩ := exists_pos_le (G := G) (u := w₀) fun x y e => (h₀.pos x y e).le
  obtain ⟨b, hb0, hbw⟩ := exists_bound w₀
  obtain ⟨R, hR0, hR⟩ := exists_bound fun x y => w₀ x y / pathDist G w₀ x y
  have hC := hκ.nonneg
  have haw' : ∀ x y, G.Adj x y → a ≤ w₀ x y := fun x y e => haw x y e (h₀.pos x y e).ne'
  have hE : 1 ≤ Real.exp (C * R * |T|) :=
    Real.one_le_exp (mul_nonneg (mul_nonneg hC hR0) (abs_nonneg T))
  refine ⟨Real.exp (-(C * |T|)) * a / 2, Real.exp (C * R * |T|) * b + 1,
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
        (fun t ht => hκ.le (w t) (hlen t ht) x y e) (⟨le_rfl, hτ0.le⟩ : (0 : ℝ) ∈ Set.Icc 0 τ)
        (⟨hτ0.le, le_rfl⟩ : τ ∈ Set.Icc 0 τ) hτ0.le
      rw [hw0] at h1
      exact exp_mul_half_lt hC hτT ha (haw' x y e) h1
    · have h1 := h.le_mul_dist (d := fun t => pathDist G (w t)) (R := R)
        (fun t ht => isDist_pathDist hconn (h.pos t ht))
        (fun t ht x y _ q hq => hκ.rate (w t) (hlen t ht) x y q hq) (fun x y _ => by
          show w 0 x y / pathDist G (w 0) x y ≤ R
          rw [hw0]
          exact hR x y)
      have h2 := h.upper (d := fun t => pathDist G (w t)) (b := b) hτ0.le hC hR0 h1
        (fun t ht B hB => hκ.ge (w t) (hlen t ht) B hB) (fun x y _ => by
          rw [hw0]
          exact hbw x y) e
      have h3 : Real.exp (C * R * τ) ≤ Real.exp (C * R * |T|) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hτT (mul_nonneg hC hR0))
      have h4 := mul_le_mul_of_nonneg_right h3 hb0
      linarith

/-- Existence and uniqueness of the flow for a general curvature. -/
theorem IsCurvature.exists_unique (hG : G.Connected) (hκ : IsCurvature G κ C)
    (h₀ : IsLength G w₀) :
    ∃ w : ℝ → V → V → ℝ, w 0 = w₀ ∧ IsFlow G (fun t => κ (w t)) w (Set.Ici 0) ∧
      ∀ v : ℝ → V → V → ℝ, IsFlow G (fun t => κ (v t)) v (Set.Ici 0) →
        (∀ x y, G.Adj x y → v 0 x y = w₀ x y) →
        ∀ t : ℝ, 0 ≤ t → ∀ x y, G.Adj x y → v t x y = w t x y :=
  (hκ.isRate hG.preconnected).exists_unique h₀ (hκ.flowBounds hG.preconnected h₀)

end bounds

end LLYFlow
