/-
  The flow `w' = 2 (T(w) - w)` (4.1) on the positive orthant, for a monotone, superadditive and
  homogeneous map `T`. This file contains the parts of Theorems B, C and D that use no other
  property of the transport map.

  Comparison (Theorem 4.2). An inequality `u ≤ b v` between two solutions is preserved, because the
  ratio `u / v` does not increase where it is largest. For `b = 1` it decays at most like `e^{-2t}`.

  Recurrence. Let a solution `W` come back to its starting point at arbitrarily late times, up to
  scaling. Then the best constant `b` in `W(s + α) ≤ b W(s + β)` is the same for all `s`, and by the
  strict comparison it is attained at one fixed coordinate for all `s`. If the largest and the
  smallest ratio of `W(s + τ)` and `W(s)` were different, two coordinates would drift apart
  exponentially, and `W` would not come back. So `W(τ)` is a multiple of `W(0)` for every `τ`, and
  `W(0)` is an eigenvector of `T`.

  Convergence (Theorem 5.4). If the normalized solution `w` has an accumulation point `q` with
  positive coordinates, then the solution that starts at `q` comes back to it, so `q` is an
  eigenvector.

  The recurrence argument is that of Li and Münch in the proof of their convergence theorem for
  discrete-time nonlinear Markov chains (arXiv:2407.00314, Theorem 2), carried over to continuous
  time.
-/
module

public import LLYFlow.Eigenvector
public import LLYFlow.Flow

@[expose] public section

set_option linter.unusedSectionVars false

open Filter Topology

namespace LLYFlow

section reals

/-- A bound that holds up to factors close to one holds. -/
theorem le_of_forall_one_lt {x y : ℝ} (n : ℕ) (h : ∀ a : ℝ, 1 < a → x ≤ a ^ n * y) : x ≤ y := by
  have hc : Continuous fun a : ℝ => a ^ n * y := by fun_prop
  have h1 : Tendsto (fun a : ℝ => a ^ n * y) (𝓝[>] 1) (𝓝 (1 ^ n * y)) :=
    (hc.tendsto 1).mono_left nhdsWithin_le_nhds
  rw [one_pow, one_mul] at h1
  exact ge_of_tendsto h1 (eventually_nhdsWithin_of_forall fun a ha => h a (Set.mem_Ioi.1 ha))

/-- If `x' ≥ C x` on `[s, t]`, then `x(t) ≥ e^{C (t - s)} x(s)`. -/
theorem exp_mul_le {x x' : ℝ → ℝ} {s t C : ℝ} (hst : s ≤ t)
    (hd : ∀ r ∈ Set.Icc s t, HasDerivWithinAt x (x' r) (Set.Icc s t) r)
    (h : ∀ r ∈ Set.Icc s t, C * x r ≤ x' r) : Real.exp (C * (t - s)) * x s ≤ x t := by
  have hder : ∀ r ∈ Set.Icc s t, HasDerivWithinAt (fun r => Real.exp (-C * r) * x r)
      (Real.exp (-C * r) * (-C * 1) * x r + Real.exp (-C * r) * x' r) (Set.Icc s t) r :=
    fun r hr => ((hasDerivAt_id' r).const_mul (-C)).exp.hasDerivWithinAt.fun_mul (hd r hr)
  have hmono : MonotoneOn (fun r => Real.exp (-C * r) * x r) (Set.Icc s t) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc s t)
      (fun r hr => (hder r hr).continuousWithinAt)
      (fun r hr => (hder r (interior_subset hr)).mono interior_subset) fun r hr => ?_
    have h1 := mul_le_mul_of_nonneg_left (h r (interior_subset hr)) (Real.exp_pos (-C * r)).le
    show 0 ≤ Real.exp (-C * r) * (-C * 1) * x r + Real.exp (-C * r) * x' r
    linarith
  have h1 : Real.exp (-C * s) * x s ≤ Real.exp (-C * t) * x t :=
    hmono ⟨le_rfl, hst⟩ ⟨hst, le_rfl⟩ hst
  have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (C * t)).le
  have h3 : Real.exp (C * t) * (Real.exp (-C * s) * x s) = Real.exp (C * (t - s)) * x s := by
    have h4 : C * (t - s) = C * t + -C * s := by ring
    rw [h4, Real.exp_add, mul_assoc]
  have h5 : Real.exp (C * t) * (Real.exp (-C * t) * x t) = x t := by
    have h6 : C * t + -C * t = 0 := by ring
    rw [← mul_assoc, ← Real.exp_add, h6, Real.exp_zero, one_mul]
  rw [h3, h5] at h2
  exact h2

/-- A positive function whose late values agree up to factors arbitrarily close to one has a
positive limit. -/
theorem exists_tendsto_of_ratio {x : ℝ → ℝ} (hx : ∀ t : ℝ, 0 ≤ t → 0 < x t) (n : ℕ)
    (h : ∀ a : ℝ, 1 < a → ∃ S : ℝ, 0 ≤ S ∧ ∀ t t' : ℝ, S ≤ t → S ≤ t' → x t ≤ a ^ n * x t') :
    ∃ L, 0 < L ∧ Tendsto x atTop (𝓝 L) := by
  have hc : CauchySeq fun t => Real.log (x t) := by
    refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    obtain ⟨S, hS0, hS⟩ :=
      h (Real.exp (ε / ((n : ℝ) + 1))) (Real.one_lt_exp_iff.2 (div_pos hε hn))
    have h2 : (n : ℝ) * (ε / ((n : ℝ) + 1)) < ε := by
      have h3 : ε * ((n : ℝ) + 1) = (n : ℝ) * ε + ε := by ring
      rw [← mul_div_assoc, div_lt_iff₀ hn, h3]
      linarith
    have hlog : ∀ t t', S ≤ t → S ≤ t' → Real.log (x t) - Real.log (x t') < ε :=
      fun t t' ht ht' => by
        have h1 := Real.log_le_log (hx t (hS0.trans ht)) (hS t t' ht ht')
        rw [Real.log_mul (pow_pos (Real.exp_pos _) n).ne' (hx t' (hS0.trans ht')).ne',
          Real.log_pow, Real.log_exp] at h1
        linarith
    refine ⟨S, fun t ht => ?_⟩
    have h3 := hlog S t le_rfl ht
    have h4 := hlog t S ht le_rfl
    show |Real.log (x t) - Real.log (x S)| < ε
    exact abs_lt.2 ⟨by linarith, h4⟩
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨Real.exp L, Real.exp_pos L, ?_⟩
  have h1 : Tendsto (fun t => Real.exp (Real.log (x t))) atTop (𝓝 (Real.exp L)) :=
    (Real.continuous_exp.tendsto L).comp hL
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact Real.exp_log (hx t ht)

end reals

variable {ι : Type*} {T : (ι → ℝ) → ι → ℝ}

theorem IsSuperlinear.le_mul (hT : IsSuperlinear T) {u v : ι → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) (h : ∀ i, u i ≤ c * v i) (i : ι) :
    T u i ≤ c * T v i := by
  have h1 := hT.mono u (fun j => c * v j) hu h i
  rw [hT.smul c v hc hv i] at h1
  exact h1

/-- A positive solution of `w' = 2 (T(w) - w)` on `[0, ∞)`. -/
structure IsTraj (T : (ι → ℝ) → ι → ℝ) (w : ℝ → ι → ℝ) : Prop where
  pos : ∀ t : ℝ, 0 ≤ t → ∀ i, 0 < w t i
  deriv : ∀ t : ℝ, 0 ≤ t → ∀ i,
    HasDerivWithinAt (fun s => w s i) (2 * (T (w t) i - w t i)) (Set.Ici 0) t

section comparison

variable {u v w : ℝ → ι → ℝ} {s t : ℝ}

theorem IsTraj.deriv_Icc (h : IsTraj T w) (hs : 0 ≤ s) {r : ℝ} (hr : r ∈ Set.Icc s t) (i : ι) :
    HasDerivWithinAt (fun z => w z i) (2 * (T (w r) i - w r i)) (Set.Icc s t) r :=
  (h.deriv r (hs.trans hr.1) i).mono fun _ hz => Set.mem_Ici.2 (hs.trans hz.1)

/-- **Theorem 4.2 (i), (iii)**, comparison. If `u ≤ b v` at the time `s`, then also at all later
times. -/
theorem IsTraj.le_mul [Finite ι] (hT : IsSuperlinear T) (hu : IsTraj T u) (hv : IsTraj T v)
    (hs : 0 ≤ s) (hst : s ≤ t) {b : ℝ} (h : ∀ i, u s i ≤ b * v s i) (i : ι) :
    u t i ≤ b * v t i := by
  have hne : Nonempty ι := ⟨i⟩
  have ht : 0 ≤ t := hs.trans hst
  -- the coordinate with the largest ratio at every time
  choose k hk using fun r : ℝ => Finite.exists_max fun j : ι => u r j / v r j
  have hk' : ∀ (r : ℝ) (j : ι), u r j / v r j ≤ u r (k r) / v r (k r) := hk
  have hmax : u t (k t) / v t (k t) ≤ u s (k s) / v s (k s) := by
    refine max_le_of_deriv_nonpos (F := fun (j : ι) r => u r j / v r j)
      (M := fun r => u r (k r) / v r (k r)) hst (fun r _ j => hk' r j) (fun r _ => ⟨k r, rfl⟩)
      fun r hr j => ?_
    have hr0 : 0 ≤ r := hs.trans hr.1
    have hU := hu.pos r hr0 j
    have hW := hv.pos r hr0 j
    refine ⟨(2 * (T (u r) j - u r j) * v r j - u r j * (2 * (T (v r) j - v r j))) / v r j ^ 2,
      (hu.deriv_Icc hs hr j).fun_div (hv.deriv_Icc hs hr j) hW.ne', fun hq => ?_⟩
    have hq' : u r j / v r j = u r (k r) / v r (k r) := hq
    -- with the largest ratio `m`, `u ≤ m v`, and so `T(u) ≤ m T(v)`
    obtain ⟨m, hm⟩ : ∃ m : ℝ, m = u r j / v r j := ⟨_, rfl⟩
    have hm0 : 0 ≤ m := by
      rw [hm]
      exact (div_pos hU hW).le
    have h1 : u r j = m * v r j := by
      rw [hm]
      exact (div_mul_cancel₀ _ hW.ne').symm
    have h2 : ∀ l, u r l ≤ m * v r l := fun l => by
      have h3 := hk' r l
      rw [← hq', ← hm] at h3
      exact (div_le_iff₀ (hv.pos r hr0 l)).1 h3
    have h3 := hT.le_mul hm0 (fun l => (hu.pos r hr0 l).le) (fun l => (hv.pos r hr0 l).le) h2 j
    have h4 := mul_le_mul_of_nonneg_left h3 hW.le
    refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
    rw [h1]
    linarith
  have h1 : u s (k s) / v s (k s) ≤ b := (div_le_iff₀ (hv.pos s hs (k s))).2 (h (k s))
  exact (div_le_iff₀ (hv.pos t ht i)).1 ((hk' t i).trans (hmax.trans h1))

/-- A solution decays at most like `e^{-2t}`. -/
theorem IsTraj.lower (hT : IsSuperlinear T) (h : IsTraj T w) (hs : 0 ≤ s) (hst : s ≤ t) (i : ι) :
    Real.exp (-2 * (t - s)) * w s i ≤ w t i :=
  exp_mul_le (x := fun r => w r i) hst (fun _ hr => h.deriv_Icc hs hr i) fun r hr => by
    have h1 := hT.nonneg (fun j => (h.pos r (hs.trans hr.1) j).le) i
    show -2 * w r i ≤ 2 * (T (w r) i - w r i)
    linarith

/-- **Theorem 4.2 (ii)**, the strict form of the comparison. -/
theorem IsTraj.strict [Finite ι] (hT : IsSuperlinear T) (hu : IsTraj T u) (hv : IsTraj T v)
    (hs : 0 ≤ s) (hst : s ≤ t) (h : ∀ i, u s i ≤ v s i) (i : ι) :
    Real.exp (-2 * (t - s)) * (v s i - u s i) ≤ v t i - u t i := by
  have hle : ∀ r ∈ Set.Icc s t, ∀ j, u r j ≤ v r j := fun r hr j => by
    have h1 := hu.le_mul hT hv hs hr.1 (b := 1) (fun l => by
      rw [one_mul]
      exact h l) j
    rw [one_mul] at h1
    exact h1
  exact exp_mul_le (x := fun r => v r i - u r i) hst
    (fun r hr => (hv.deriv_Icc hs hr i).fun_sub (hu.deriv_Icc hs hr i)) fun r hr => by
      have h1 := hT.mono (u r) (v r) (fun j => (hu.pos r (hs.trans hr.1) j).le) (hle r hr) i
      show -2 * (v r i - u r i) ≤ 2 * (T (v r) i - v r i) - 2 * (T (u r) i - u r i)
      linarith

theorem IsTraj.shift (h : IsTraj T w) {τ : ℝ} (hτ : 0 ≤ τ) : IsTraj T fun t => w (t + τ) where
  pos t ht := h.pos (t + τ) (add_nonneg ht hτ)
  deriv t ht i := by
    have h1 : HasDerivWithinAt (fun s : ℝ => s + τ) 1 (Set.Ici 0) t :=
      ((hasDerivAt_id' t).add_const τ).hasDerivWithinAt
    have h2 := (h.deriv (t + τ) (add_nonneg ht hτ) i).comp t h1 fun s hs =>
      Set.mem_Ici.2 (add_nonneg (Set.mem_Ici.1 hs) hτ)
    rw [mul_one] at h2
    exact h2

theorem IsTraj.smul (hT : IsSuperlinear T) (h : IsTraj T w) {c : ℝ} (hc : 0 < c) :
    IsTraj T fun t i => c * w t i where
  pos t ht i := mul_pos hc (h.pos t ht i)
  deriv t ht i := by
    have h1 := (h.deriv t ht i).const_mul c
    have h2 : c * (2 * (T (w t) i - w t i)) =
        2 * (T (fun j => c * w t j) i - c * w t i) := by
      rw [hT.smul c (w t) hc.le (fun j => (h.pos t ht j).le) i]
      ring
    rw [h2] at h1
    exact h1

/-- An eigenvector `T(v) = ρ v` gives the solution `e^{-κ t} v` with `κ = 2 (1 - ρ)`. -/
theorem isTraj_exp (hT : IsSuperlinear T) {v : ι → ℝ} {ρ : ℝ} (hv : ∀ i, 0 < v i)
    (h : ∀ i, T v i = ρ * v i) :
    IsTraj T fun t i => Real.exp (-(2 * (1 - ρ)) * t) * v i where
  pos _ _ i := mul_pos (Real.exp_pos _) (hv i)
  deriv t _ i := by
    have h1 : HasDerivWithinAt (fun s => Real.exp (-(2 * (1 - ρ)) * s) * v i)
        (Real.exp (-(2 * (1 - ρ)) * t) * (-(2 * (1 - ρ)) * 1) * v i) (Set.Ici 0) t :=
      (((hasDerivAt_id' t).const_mul (-(2 * (1 - ρ)))).exp.mul_const (v i)).hasDerivWithinAt
    have h2 : Real.exp (-(2 * (1 - ρ)) * t) * (-(2 * (1 - ρ)) * 1) * v i =
        2 * (T (fun j => Real.exp (-(2 * (1 - ρ)) * t) * v j) i -
          Real.exp (-(2 * (1 - ρ)) * t) * v i) := by
      rw [hT.smul _ v (Real.exp_pos _).le (fun j => (hv j).le) i, h i]
      ring
    rw [h2] at h1
    exact h1

end comparison

section recurrence

variable {w W : ℝ → ι → ℝ} {n : ℕ}

/-- Up to scaling, `w` comes close to `q` at arbitrarily late times: for every `a > 1` there are
such times `t` and numbers `c > 0` with `c q ≤ aⁿ w(t)` and `w(t) ≤ aⁿ c q`. -/
def Returns (w : ℝ → ι → ℝ) (q : ι → ℝ) (n : ℕ) : Prop :=
  ∀ a : ℝ, 1 < a → ∀ N : ℝ, ∃ t : ℝ, 0 ≤ t ∧ N ≤ t ∧ ∃ c : ℝ, 0 < c ∧
    ∀ i, c * q i ≤ a ^ n * w t i ∧ w t i ≤ a ^ n * (c * q i)

/-- If a solution comes close to `W(0)` at arbitrarily late times, then so does `W` itself. -/
theorem Returns.self [Finite ι] (hT : IsSuperlinear T) (hw : IsTraj T w) (hW : IsTraj T W)
    (h : Returns w (W 0) n) : Returns W (W 0) (n + n) := by
  intro a ha N
  obtain ⟨t₁, ht₁, -, c₁, hc₁, h₁⟩ := h a ha 0
  obtain ⟨t₂, ht₂, hN₂, c₂, hc₂, h₂⟩ := h a ha (t₁ + max N 0)
  have m1 := le_max_left N 0
  have m2 := le_max_right N 0
  have hs : 0 ≤ t₂ - t₁ := by linarith
  have han : 0 < a ^ n := pow_pos (zero_lt_one.trans ha) n
  have hsh := hw.shift ht₁
  have e₂ : t₂ - t₁ + t₁ = t₂ := by ring
  -- compare `W` with the shifted solution
  have b₁ : ∀ i, W (t₂ - t₁) i ≤ a ^ n / c₁ * w t₂ i := fun i => by
    have h3 := hW.le_mul hT hsh le_rfl hs (b := a ^ n / c₁) (fun j => by
      show W 0 j ≤ a ^ n / c₁ * w (0 + t₁) j
      rw [zero_add, div_mul_eq_mul_div, le_div_iff₀ hc₁, mul_comm (W 0 j) c₁]
      exact (h₁ j).1) i
    have h4 : W (t₂ - t₁) i ≤ a ^ n / c₁ * w (t₂ - t₁ + t₁) i := h3
    rw [e₂] at h4
    exact h4
  have b₂ : ∀ i, w t₂ i ≤ a ^ n * c₁ * W (t₂ - t₁) i := fun i => by
    have h3 := hsh.le_mul hT hW le_rfl hs (b := a ^ n * c₁) (fun j => by
      show w (0 + t₁) j ≤ a ^ n * c₁ * W 0 j
      rw [zero_add, mul_assoc]
      exact (h₁ j).2) i
    have h4 : w (t₂ - t₁ + t₁) i ≤ a ^ n * c₁ * W (t₂ - t₁) i := h3
    rw [e₂] at h4
    exact h4
  refine ⟨t₂ - t₁, hs, by linarith, c₂ / c₁, div_pos hc₂ hc₁, fun i => ⟨?_, ?_⟩⟩
  · have h3 := mul_le_mul_of_nonneg_left (b₂ i) han.le
    have h4 : a ^ n * (a ^ n * c₁ * W (t₂ - t₁) i) = a ^ (n + n) * W (t₂ - t₁) i * c₁ := by
      rw [pow_add]
      ring
    rw [h4] at h3
    rw [div_mul_eq_mul_div, div_le_iff₀ hc₁]
    exact (h₂ i).1.trans h3
  · have h3 := mul_le_mul_of_nonneg_left (h₂ i).2 (div_pos han hc₁).le
    have h4 : a ^ n / c₁ * (a ^ n * (c₂ * W 0 i)) = a ^ (n + n) * (c₂ / c₁ * W 0 i) := by
      rw [pow_add]
      ring
    rw [h4] at h3
    exact (b₁ i).trans h3

/-- Let `W` come back to its starting point. An inequality between two of its shifts that holds at
some time holds at the start. -/
theorem IsTraj.shift_le [Finite ι] (hT : IsSuperlinear T) (hW : IsTraj T W)
    (h : Returns W (W 0) n) {α β s b : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hs : 0 ≤ s) (hb : 0 ≤ b)
    (hle : ∀ i, W (s + α) i ≤ b * W (s + β) i) (i : ι) : W α i ≤ b * W β i := by
  refine le_of_forall_one_lt (n + n) fun a ha => ?_
  obtain ⟨r, hr, hsr, c, hc, h1⟩ := h a ha s
  have han : 0 < a ^ n := pow_pos (zero_lt_one.trans ha) n
  have hac : 0 < a ^ n / c := div_pos han hc
  -- the inequality at the later time `r`
  have h2 : W (r + α) i ≤ b * W (r + β) i :=
    (hW.shift hα).le_mul hT (hW.shift hβ) hs hsr hle i
  -- `W` compared with its shift by `r`
  have h3 : W α i ≤ a ^ n / c * W (r + α) i := by
    have h4 := hW.le_mul hT (hW.shift hr) le_rfl hα (b := a ^ n / c) (fun j => by
      show W 0 j ≤ a ^ n / c * W (0 + r) j
      rw [zero_add, div_mul_eq_mul_div, le_div_iff₀ hc, mul_comm (W 0 j) c]
      exact (h1 j).1) i
    have h5 : W α i ≤ a ^ n / c * W (α + r) i := h4
    rw [add_comm α r] at h5
    exact h5
  have h6 : W (r + β) i ≤ a ^ n * c * W β i := by
    have h4 := (hW.shift hr).le_mul hT hW le_rfl hβ (b := a ^ n * c) (fun j => by
      show W (0 + r) j ≤ a ^ n * c * W 0 j
      rw [zero_add, mul_assoc]
      exact (h1 j).2) i
    have h5 : W (β + r) i ≤ a ^ n * c * W β i := h4
    rw [add_comm β r] at h5
    exact h5
  have h7 : c / c = 1 := div_self hc.ne'
  have h8 : a ^ n / c * (b * (a ^ n * c * W β i)) = a ^ (n + n) * (b * W β i) := by
    calc a ^ n / c * (b * (a ^ n * c * W β i)) = a ^ n * a ^ n * (b * W β i) * (c / c) := by ring
      _ = a ^ (n + n) * (b * W β i) := by rw [h7, mul_one, pow_add]
  calc W α i ≤ a ^ n / c * W (r + α) i := h3
    _ ≤ a ^ n / c * (b * W (r + β) i) := mul_le_mul_of_nonneg_left h2 hac.le
    _ ≤ a ^ n / c * (b * (a ^ n * c * W β i)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h6 hb) hac.le
    _ = a ^ (n + n) * (b * W β i) := h8

/-- Let `W` come back to its starting point. Then the best constant `b` in
`W(s + α) ≤ b W(s + β)` is the same for all `s ≥ 0`, and it is attained at one coordinate `i` for
all `s ≥ 0`. -/
theorem IsTraj.exists_best [Finite ι] [Nonempty ι] (hT : IsSuperlinear T) (hW : IsTraj T W)
    (h : Returns W (W 0) n) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    ∃ (b : ℝ) (i : ι), 0 < b ∧ (∀ s : ℝ, 0 ≤ s → ∀ j, W (s + α) j ≤ b * W (s + β) j) ∧
      ∀ s : ℝ, 0 ≤ s → W (s + α) i = b * W (s + β) i := by
  obtain ⟨j₀, hj₀⟩ := Finite.exists_max fun j => W α j / W β j
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = W α j₀ / W β j₀ := ⟨_, rfl⟩
  have hb0 : 0 < b := by
    rw [hb]
    exact div_pos (hW.pos α hα j₀) (hW.pos β hβ j₀)
  have hstart : ∀ l, W α l ≤ b * W β l := fun l => by
    have h1 : W α l / W β l ≤ W α j₀ / W β j₀ := hj₀ l
    rw [← hb] at h1
    exact (div_le_iff₀ (hW.pos β hβ l)).1 h1
  have hall : ∀ s : ℝ, 0 ≤ s → ∀ j, W (s + α) j ≤ b * W (s + β) j := fun s hs j => by
    refine (hW.shift hα).le_mul hT (hW.shift hβ) le_rfl hs (fun l => ?_) j
    show W (0 + α) l ≤ b * W (0 + β) l
    rw [zero_add, zero_add]
    exact hstart l
  by_contra hcon
  -- otherwise every inequality is strict at some time, and therefore at all later times
  have h1 : ∀ i, ∃ s : ℝ, 0 ≤ s ∧ W (s + α) i < b * W (s + β) i := fun i => by
    by_contra h2
    refine hcon ⟨b, i, hb0, hall, fun s hs => le_antisymm (hall s hs i) (not_lt.1 fun h3 => ?_)⟩
    exact h2 ⟨s, hs, h3⟩
  choose σ hσ0 hσ using h1
  obtain ⟨S, hS⟩ := Finite.exists_le σ
  have hS0 : 0 ≤ S := (hσ0 j₀).trans (hS j₀)
  have h2 : ∀ i, W (S + α) i < b * W (S + β) i := fun i => by
    have h3 := (hW.shift hα).strict hT ((hW.shift hβ).smul hT hb0) (hσ0 i) (hS i)
      (hall (σ i) (hσ0 i)) i
    have h4 : Real.exp (-2 * (S - σ i)) * (b * W (σ i + β) i - W (σ i + α) i) ≤
        b * W (S + β) i - W (S + α) i := h3
    have h5 := mul_pos (Real.exp_pos (-2 * (S - σ i))) (sub_pos.2 (hσ i))
    linarith
  -- so a smaller constant works at this time, and then at the start
  obtain ⟨j₁, hj₁⟩ := Finite.exists_max fun j => W (S + α) j / W (S + β) j
  obtain ⟨b', hb'⟩ : ∃ b' : ℝ, b' = W (S + α) j₁ / W (S + β) j₁ := ⟨_, rfl⟩
  have pα := hW.pos (S + α) (add_nonneg hS0 hα)
  have pβ := hW.pos (S + β) (add_nonneg hS0 hβ)
  have hb'0 : 0 ≤ b' := by
    rw [hb']
    exact (div_pos (pα j₁) (pβ j₁)).le
  have hlt : b' < b := by
    rw [hb']
    exact (div_lt_iff₀ (pβ j₁)).2 (h2 j₁)
  have hle' : ∀ l, W (S + α) l ≤ b' * W (S + β) l := fun l => by
    have h3 : W (S + α) l / W (S + β) l ≤ W (S + α) j₁ / W (S + β) j₁ := hj₁ l
    rw [← hb'] at h3
    exact (div_le_iff₀ (pβ l)).1 h3
  have h3 := hW.shift_le hT h hα hβ hS0 hb'0 hle' j₀
  have h4 : b ≤ b' := by
    rw [hb]
    exact (div_le_iff₀ (hW.pos β hβ j₀)).2 h3
  exact absurd hlt (not_lt.2 h4)

/-- A solution that comes back to its starting point moves along a ray. -/
theorem IsTraj.proportional [Finite ι] [Nonempty ι] (hT : IsSuperlinear T) (hW : IsTraj T W)
    (h : Returns W (W 0) n) {τ : ℝ} (hτ : 0 < τ) : ∃ m : ℝ, ∀ i, W τ i = m * W 0 i := by
  obtain ⟨M, e, hM, hMle, hMe⟩ := hW.exists_best hT h hτ.le le_rfl
  obtain ⟨M', f, hM', hMle', hMf⟩ := hW.exists_best hT h le_rfl hτ.le
  simp only [add_zero] at hMle hMe hMle' hMf
  have p0 := hW.pos 0 le_rfl
  have pτ := hW.pos τ hτ.le
  by_cases hle : M * M' ≤ 1
  · -- the largest and the smallest ratio agree
    refine ⟨M, fun i => le_antisymm ?_ ?_⟩
    · have h1 := hMle 0 le_rfl i
      rw [zero_add] at h1
      exact h1
    · have h1 := hMle' 0 le_rfl i
      rw [zero_add] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 hM.le
      have h3 := mul_le_mul_of_nonneg_right hle (pτ i).le
      linarith
  · exfalso
    have hlt : 1 < M * M' := not_le.1 hle
    -- the two extreme coordinates after `k` steps
    have hE : ∀ (k : ℕ) (r : ℝ), 0 ≤ r → W (r + (k : ℝ) * τ) e = M ^ k * W r e := by
      intro k
      induction k with
      | zero =>
        intro r _
        rw [Nat.cast_zero, zero_mul, add_zero, pow_zero, one_mul]
      | succ k ih =>
        intro r hr
        have h1 : r + ((k + 1 : ℕ) : ℝ) * τ = r + (k : ℝ) * τ + τ := by
          push_cast
          ring
        have h2 : 0 ≤ r + (k : ℝ) * τ := add_nonneg hr (mul_nonneg (Nat.cast_nonneg k) hτ.le)
        rw [h1, hMe _ h2, ih r hr, pow_succ]
        ring
    have hF : ∀ (k : ℕ) (r : ℝ), 0 ≤ r → W r f = M' ^ k * W (r + (k : ℝ) * τ) f := by
      intro k
      induction k with
      | zero =>
        intro r _
        rw [Nat.cast_zero, zero_mul, add_zero, pow_zero, one_mul]
      | succ k ih =>
        intro r hr
        have h1 : r + ((k + 1 : ℕ) : ℝ) * τ = r + (k : ℝ) * τ + τ := by
          push_cast
          ring
        have h2 : 0 ≤ r + (k : ℝ) * τ := add_nonneg hr (mul_nonneg (Nat.cast_nonneg k) hτ.le)
        have h3 := ih r hr
        rw [hMf _ h2] at h3
        rw [h1, h3, pow_succ]
        ring
    -- bounds on `[0, τ]`
    obtain ⟨A, hA⟩ : ∃ A : ℝ, A = Real.exp (-2 * τ) * W 0 e := ⟨_, rfl⟩
    obtain ⟨B, hB⟩ : ∃ B : ℝ, B = Real.exp (2 * τ) * W τ f := ⟨_, rfl⟩
    have hA0 : 0 < A := by
      rw [hA]
      exact mul_pos (Real.exp_pos _) (p0 e)
    have lowE : ∀ r : ℝ, 0 ≤ r → r ≤ τ → A ≤ W r e := fun r hr hrτ => by
      have h1 := hW.lower hT le_rfl hr e
      have h2 : Real.exp (-2 * τ) ≤ Real.exp (-2 * (r - 0)) := Real.exp_le_exp.2 (by linarith)
      have h3 := mul_le_mul_of_nonneg_right h2 (p0 e).le
      rw [hA]
      exact h3.trans h1
    have upF : ∀ r : ℝ, 0 ≤ r → r ≤ τ → W r f ≤ B := fun r hr hrτ => by
      have h1 := hW.lower hT hr hrτ f
      have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (2 * (τ - r))).le
      have h3 : Real.exp (2 * (τ - r)) * (Real.exp (-2 * (τ - r)) * W r f) = W r f := by
        have h4 : 2 * (τ - r) + -2 * (τ - r) = 0 := by ring
        rw [← mul_assoc, ← Real.exp_add, h4, Real.exp_zero, one_mul]
      rw [h3] at h2
      have h5 : Real.exp (2 * (τ - r)) ≤ Real.exp (2 * τ) := Real.exp_le_exp.2 (by linarith)
      have h6 := mul_le_mul_of_nonneg_right h5 (pτ f).le
      rw [hB]
      exact h2.trans h6
    -- the quotient of the two coordinates grows without bound, but `W` comes back
    obtain ⟨C, hC⟩ : ∃ C : ℝ, C = (2 : ℝ) ^ n := ⟨_, rfl⟩
    have hC0 : 0 < C := by
      rw [hC]
      exact pow_pos two_pos n
    obtain ⟨k₀, hk₀⟩ := pow_unbounded_of_one_lt (C * C * B * W 0 e / (A * W 0 f)) hlt
    obtain ⟨s, hs0, hs, c, hc, hret⟩ := h 2 one_lt_two ((k₀ : ℝ) * τ)
    have hsτ : 0 ≤ s / τ := div_nonneg hs0 hτ.le
    obtain ⟨k, hk⟩ : ∃ k : ℕ, k = ⌊s / τ⌋₊ := ⟨_, rfl⟩
    have h1 : (k : ℝ) * τ ≤ s := by
      rw [hk]
      exact (le_div_iff₀ hτ).1 (Nat.floor_le hsτ)
    have h2 : s < ((k : ℝ) + 1) * τ := by
      have h3 := Nat.lt_floor_add_one (s / τ)
      rw [← hk] at h3
      exact (div_lt_iff₀ hτ).1 h3
    have hkk : k₀ ≤ k := by
      rw [hk]
      exact Nat.le_floor ((le_div_iff₀ hτ).2 hs)
    obtain ⟨r, hr⟩ : ∃ r : ℝ, r = s - (k : ℝ) * τ := ⟨_, rfl⟩
    have hr0 : 0 ≤ r := by
      rw [hr]
      linarith
    have hrτ : r ≤ τ := by
      rw [hr]
      linarith
    have hrs : r + (k : ℝ) * τ = s := by
      rw [hr]
      ring
    have h3 := hE k r hr0
    have h4 := hF k r hr0
    rw [hrs] at h3 h4
    have h5 := lowE r hr0 hrτ
    have h6 := upF r hr0 hrτ
    have h7 := (hret e).2
    have h8 := (hret f).1
    rw [← hC] at h7 h8
    have hMk : 0 < M ^ k := pow_pos hM k
    have hMk' : 0 < M' ^ k := pow_pos hM' k
    have h9 : (M * M') ^ k * (A * W 0 f) ≤ C * C * B * W 0 e := by
      calc (M * M') ^ k * (A * W 0 f) = M' ^ k * (M ^ k * A) * W 0 f := by
            rw [mul_pow]
            ring
        _ ≤ M' ^ k * (M ^ k * W r e) * W 0 f :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h5 hMk.le) hMk'.le) (p0 f).le
        _ = M' ^ k * W s e * W 0 f := by rw [h3]
        _ ≤ M' ^ k * (C * (c * W 0 e)) * W 0 f :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h7 hMk'.le) (p0 f).le
        _ = M' ^ k * C * W 0 e * (c * W 0 f) := by ring
        _ ≤ M' ^ k * C * W 0 e * (C * W s f) :=
            mul_le_mul_of_nonneg_left h8 (mul_nonneg (mul_nonneg hMk'.le hC0.le) (p0 e).le)
        _ = C * C * W 0 e * (M' ^ k * W s f) := by ring
        _ = C * C * W 0 e * W r f := by rw [h4]
        _ ≤ C * C * W 0 e * B :=
            mul_le_mul_of_nonneg_left h6 (mul_nonneg (mul_nonneg hC0.le hC0.le) (p0 e).le)
        _ = C * C * B * W 0 e := by ring
    have h10 : (M * M') ^ k ≤ C * C * B * W 0 e / (A * W 0 f) :=
      (le_div_iff₀ (mul_pos hA0 (p0 f))).2 h9
    have h11 : (M * M') ^ k₀ ≤ (M * M') ^ k := pow_le_pow_right₀ hlt.le hkk
    exact absurd (hk₀.trans_le (h11.trans h10)) (lt_irrefl _)

/-- The starting point of a solution that comes back to it is an eigenvector of `T`. -/
theorem IsTraj.eigen [Finite ι] [Nonempty ι] (hT : IsSuperlinear T) (hW : IsTraj T W)
    (h : Returns W (W 0) n) : ∃ ρ : ℝ, ∀ i, T (W 0) i = ρ * W 0 i := by
  have p0 := hW.pos 0 le_rfl
  -- the coordinates stay proportional, and so do their derivatives at `0`
  have h1 : ∀ i j, 2 * (T (W 0) i - W 0 i) * W 0 j = 2 * (T (W 0) j - W 0 j) * W 0 i :=
    fun i j => by
      have d1 : HasDerivWithinAt (fun s => W s i * W 0 j) (2 * (T (W 0) i - W 0 i) * W 0 j)
          (Set.Ici 0) 0 := (hW.deriv 0 le_rfl i).mul_const (W 0 j)
      have d2 : HasDerivWithinAt (fun s => W s j * W 0 i) (2 * (T (W 0) j - W 0 j) * W 0 i)
          (Set.Ici 0) 0 := (hW.deriv 0 le_rfl j).mul_const (W 0 i)
      have h2 : ∀ s ∈ Set.Ici (0 : ℝ), W s i * W 0 j = W s j * W 0 i := fun s hs => by
        rcases (Set.mem_Ici.1 hs).eq_or_lt with h3 | h3
        · rw [← h3]
          exact mul_comm _ _
        · obtain ⟨m, hm⟩ := hW.proportional hT h h3
          rw [hm i, hm j]
          ring
      have d3 : HasDerivWithinAt (fun s => W s i * W 0 j) (2 * (T (W 0) j - W 0 j) * W 0 i)
          (Set.Ici 0) 0 := d2.congr h2 (h2 0 Set.self_mem_Ici)
      exact UniqueDiffWithinAt.eq_deriv _ (uniqueDiffWithinAt_Ici 0) d1 d3
  obtain ⟨j₀⟩ := ‹Nonempty ι›
  refine ⟨T (W 0) j₀ / W 0 j₀, fun i => ?_⟩
  have h2 := h1 i j₀
  rw [div_mul_eq_mul_div, eq_div_iff (p0 j₀).ne']
  linarith

end recurrence

section convergence

variable {w : ℝ → ι → ℝ}

/-- If the coordinates of a positive function stay comparable at arbitrarily late times, then its
normalization has an accumulation point `q` with positive coordinates, and the function comes close
to `q` in the sense of `Returns`. -/
theorem exists_returns [Fintype ι] [Nonempty ι] (hw : ∀ t : ℝ, 0 ≤ t → ∀ i, 0 < w t i) {δ : ℝ}
    (hδ : 0 < δ) (h : ∀ N : ℝ, ∃ t : ℝ, 0 ≤ t ∧ N ≤ t ∧ ∀ i j, δ * w t j ≤ w t i) :
    ∃ q : ι → ℝ, (∀ i, 0 < q i) ∧ Returns w q 1 ∧ ∃ t : ℕ → ℝ, (∀ k, 0 ≤ t k) ∧
      ∀ i, Tendsto (fun k => w (t k) i / ∑ j, w (t k) j) atTop (𝓝 (q i)) := by
  choose t ht0 htN ht using fun k : ℕ => h (k : ℝ)
  have hS : ∀ k, 0 < ∑ j, w (t k) j := fun k =>
    Finset.sum_pos (fun j _ => hw (t k) (ht0 k) j) Finset.univ_nonempty
  obtain ⟨z, hz⟩ : ∃ z : ℕ → ι → ℝ, ∀ k i, z k i = w (t k) i / ∑ j, w (t k) j :=
    ⟨_, fun _ _ => rfl⟩
  have hz0 : ∀ k i, 0 ≤ z k i := fun k i => by
    rw [hz k i]
    exact (div_pos (hw (t k) (ht0 k) i) (hS k)).le
  have hz1 : ∀ k, ∑ i, z k i = 1 := fun k => by
    calc ∑ i, z k i = ∑ i, w (t k) i / ∑ j, w (t k) j := Finset.sum_congr rfl fun i _ => hz k i
      _ = 1 := by
          rw [← Finset.sum_div]
          exact div_self (hS k).ne'
  obtain ⟨q, hq0, hq1, φ, hφ, hlim⟩ := simplex_subseq hz0 hz1
  have hlim' : ∀ i, Tendsto (fun k => z (φ k) i) atTop (𝓝 (q i)) := fun i =>
    tendsto_pi_nhds.1 hlim i
  -- the limit is positive
  have hqpos : ∀ i, 0 < q i := by
    obtain ⟨j, hj⟩ : ∃ j, 0 < q j := by
      by_contra hcon
      have h1 : ∀ j, q j = 0 := fun j =>
        le_antisymm (not_lt.1 fun h2 => hcon ⟨j, h2⟩) (hq0 j)
      have h2 : ∑ j, q j = 0 := Finset.sum_eq_zero fun j _ => h1 j
      rw [hq1] at h2
      exact one_ne_zero h2
    intro i
    have h1 : δ * q j ≤ q i :=
      le_of_tendsto_of_tendsto' ((hlim' j).const_mul δ) (hlim' i) fun k => by
        show δ * z (φ k) j ≤ z (φ k) i
        rw [hz (φ k) j, hz (φ k) i, ← mul_div_assoc]
        exact div_le_div_of_nonneg_right (ht (φ k) i j) (hS (φ k)).le
    exact (mul_pos hδ hj).trans_le h1
  refine ⟨q, hqpos, fun a ha N => ?_, fun k => t (φ k), fun k => ht0 (φ k), fun i => ?_⟩
  · -- far along the sequence the normalized values are close to `q`
    have ha0 : 0 < a := zero_lt_one.trans ha
    have h1 : ∀ᶠ k in atTop, ∀ i, q i / a < z (φ k) i ∧ z (φ k) i < a * q i := by
      refine eventually_all.2 fun i => ?_
      have h2 := mul_lt_mul_of_pos_right ha (hqpos i)
      have h3 : q i / a < q i := (div_lt_iff₀ ha0).2 (by linarith)
      have h4 : q i < a * q i := by linarith
      exact ((hlim' i).eventually_const_lt h3).and ((hlim' i).eventually_lt_const h4)
    have h2 : ∀ᶠ k in atTop, N ≤ ((φ k : ℕ) : ℝ) :=
      ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hφ.tendsto_atTop).eventually_ge_atTop N
    obtain ⟨k, hk1, hk2⟩ := (h1.and h2).exists
    have hSk := hS (φ k)
    refine ⟨t (φ k), ht0 (φ k), hk2.trans (htN (φ k)), ∑ j, w (t (φ k)) j, hSk,
      fun i => ⟨?_, ?_⟩⟩
    · have h3 := (hk1 i).1
      rw [hz (φ k) i, div_lt_div_iff₀ ha0 hSk] at h3
      rw [pow_one]
      linarith
    · have h3 := (hk1 i).2
      rw [hz (φ k) i, div_lt_iff₀ hSk] at h3
      rw [pow_one]
      linarith
  · have h1 : (fun k => w (t (φ k)) i / ∑ j, w (t (φ k)) j) = fun k => z (φ k) i :=
      funext fun k => (hz (φ k) i).symm
    show Tendsto (fun k => w (t (φ k)) i / ∑ j, w (t (φ k)) j) atTop (𝓝 (q i))
    rw [h1]
    exact hlim' i

/-- One inequality between the eigenvalues of two positive eigenvectors. -/
theorem eigenvalue_le [Finite ι] [Nonempty ι] (hT : IsSuperlinear T) {u v : ι → ℝ} {ρ σ : ℝ}
    (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) (h1 : ∀ i, T u i = ρ * u i)
    (h2 : ∀ i, T v i = σ * v i) : ρ ≤ σ := by
  obtain ⟨j, hj⟩ := Finite.exists_max fun i => u i / v i
  have hm : 0 < u j / v j := div_pos (hu j) (hv j)
  have h3 : ∀ i, u i ≤ u j / v j * v i := fun i => by
    have h4 : u i / v i ≤ u j / v j := hj i
    exact (div_le_iff₀ (hv i)).1 h4
  have h4 := hT.le_mul hm.le (fun i => (hu i).le) (fun i => (hv i).le) h3 j
  have h5 : u j / v j * (σ * v j) = σ * u j := by
    calc u j / v j * (σ * v j) = σ * (u j / v j * v j) := by ring
      _ = σ * u j := by rw [div_mul_cancel₀ _ (hv j).ne']
  rw [h1 j, h2 j, h5] at h4
  exact le_of_mul_le_mul_right h4 (hu j)

/-- **Theorem 5.4 (i)** for monotone maps. If `T` has a positive eigenvector with the eigenvalue
`ρ`, then `e^{κ t} w(t)` with `κ = 2 (1 - ρ)` converges to such an eigenvector, for every solution
`w`. The hypothesis `hex` says that there are solutions that start at the accumulation points of
the normalized solution. -/
theorem IsTraj.tendsto [Fintype ι] [Nonempty ι] (hT : IsSuperlinear T) (hw : IsTraj T w)
    {v : ι → ℝ} {ρ : ℝ} (hv : ∀ i, 0 < v i) (hTv : ∀ i, T v i = ρ * v i)
    (hex : ∀ q : ι → ℝ, (∀ i, 0 < q i) → (∃ t : ℕ → ℝ, (∀ k, 0 ≤ t k) ∧
      ∀ i, Tendsto (fun k => w (t k) i / ∑ j, w (t k) j) atTop (𝓝 (q i))) →
      ∃ W : ℝ → ι → ℝ, IsTraj T W ∧ W 0 = q) :
    ∃ q : ι → ℝ, (∀ i, 0 < q i) ∧ (∀ i, T q i = ρ * q i) ∧
      ∀ i, Tendsto (fun t => Real.exp (2 * (1 - ρ) * t) * w t i) atTop (𝓝 (q i)) := by
  have hE := isTraj_exp hT hv hTv
  have p0 := hw.pos 0 le_rfl
  have hEE : ∀ t : ℝ,
      Real.exp (2 * (1 - ρ) * t) * Real.exp (-(2 * (1 - ρ)) * t) = 1 := fun t => by
    have h1 : 2 * (1 - ρ) * t + -(2 * (1 - ρ)) * t = 0 := by ring
    rw [← Real.exp_add, h1, Real.exp_zero]
  -- `w` stays between two multiples of `e^{-κ t} v`
  obtain ⟨j₁, hj₁⟩ := Finite.exists_max fun i => w 0 i / v i
  obtain ⟨j₂, hj₂⟩ := Finite.exists_max fun i => v i / w 0 i
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = w 0 j₁ / v j₁ := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = v j₂ / w 0 j₂ := ⟨_, rfl⟩
  have hb0 : 0 < b := by
    rw [hb]
    exact div_pos (p0 j₁) (hv j₁)
  have ha0 : 0 < a := by
    rw [ha]
    exact div_pos (hv j₂) (p0 j₂)
  have hup : ∀ t : ℝ, 0 ≤ t → ∀ i, w t i ≤ b * (Real.exp (-(2 * (1 - ρ)) * t) * v i) :=
    fun t ht i => by
      refine hw.le_mul hT hE le_rfl ht (fun j => ?_) i
      show w 0 j ≤ b * (Real.exp (-(2 * (1 - ρ)) * 0) * v j)
      rw [mul_zero, Real.exp_zero, one_mul]
      have h1 : w 0 j / v j ≤ w 0 j₁ / v j₁ := hj₁ j
      rw [← hb] at h1
      exact (div_le_iff₀ (hv j)).1 h1
  have hlow : ∀ t : ℝ, 0 ≤ t → ∀ i, Real.exp (-(2 * (1 - ρ)) * t) * v i ≤ a * w t i :=
    fun t ht i => by
      refine hE.le_mul hT hw le_rfl ht (fun j => ?_) i
      show Real.exp (-(2 * (1 - ρ)) * 0) * v j ≤ a * w 0 j
      rw [mul_zero, Real.exp_zero, one_mul]
      have h1 : v j / w 0 j ≤ v j₂ / w 0 j₂ := hj₂ j
      rw [← ha] at h1
      exact (div_le_iff₀ (p0 j)).1 h1
  -- so its coordinates stay comparable
  obtain ⟨⟨i₁, i₂⟩, hmin⟩ := Finite.exists_min fun e : ι × ι => v e.1 / v e.2
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = v i₁ / v i₂ := ⟨_, rfl⟩
  have hm0 : 0 < m := by
    rw [hm]
    exact div_pos (hv i₁) (hv i₂)
  have hmv : ∀ i j, m * v j ≤ v i := fun i j => by
    have h1 : v i₁ / v i₂ ≤ v i / v j := hmin (i, j)
    rw [← hm] at h1
    exact (le_div_iff₀ (hv j)).1 h1
  have hab : 0 < a * b := mul_pos ha0 hb0
  have hcomp : ∀ t : ℝ, 0 ≤ t → ∀ i j, m / (a * b) * w t j ≤ w t i := fun t ht i j => by
    have h1 := mul_le_mul_of_nonneg_left (hup t ht j) hm0.le
    have h2 := mul_le_mul_of_nonneg_left (hmv i j) (Real.exp_pos (-(2 * (1 - ρ)) * t)).le
    have h3 := mul_le_mul_of_nonneg_left (h2.trans (hlow t ht i)) hb0.le
    rw [div_mul_eq_mul_div, div_le_iff₀ hab]
    linarith
  -- an accumulation point is an eigenvector
  obtain ⟨q, hq, hret, hlimq⟩ := exists_returns hw.pos (div_pos hm0 hab) fun N =>
    ⟨max N 0, le_max_right _ _, le_max_left _ _, hcomp _ (le_max_right _ _)⟩
  obtain ⟨W, hW, hW0⟩ := hex q hq hlimq
  have hret' : Returns w (W 0) 1 := by
    rw [hW0]
    exact hret
  obtain ⟨σ, hσ⟩ := hW.eigen hT (hret'.self hT hw hW)
  rw [hW0] at hσ
  have hσρ : σ = ρ :=
    le_antisymm (eigenvalue_le hT hq hv hσ hTv) (eigenvalue_le hT hv hq hTv hσ)
  rw [hσρ] at hσ
  have hQ := isTraj_exp hT hq hσ
  obtain ⟨x, hx⟩ : ∃ x : ℝ → ι → ℝ, ∀ t i, x t i = Real.exp (2 * (1 - ρ) * t) * w t i :=
    ⟨_, fun _ _ => rfl⟩
  -- from some time on, `x = e^{κ t} w` is close to one multiple of `q`
  have key : ∀ r : ℝ, 1 < r → ∃ S : ℝ, 0 ≤ S ∧ ∃ c : ℝ, 0 < c ∧
      ∀ t : ℝ, S ≤ t → ∀ i, c * q i ≤ r * x t i ∧ x t i ≤ r * (c * q i) := by
    intro r hr
    obtain ⟨S, hS0, -, c, hc, h1⟩ := hret r hr 0
    simp only [pow_one] at h1
    obtain ⟨c', hc'⟩ : ∃ c' : ℝ, c' = c * Real.exp (2 * (1 - ρ) * S) := ⟨_, rfl⟩
    have hc'0 : 0 < c' := by
      rw [hc']
      exact mul_pos hc (Real.exp_pos _)
    have h2 : ∀ i, c' * (Real.exp (-(2 * (1 - ρ)) * S) * q i) = c * q i := fun i => by
      calc c' * (Real.exp (-(2 * (1 - ρ)) * S) * q i)
          = c * (Real.exp (2 * (1 - ρ) * S) * Real.exp (-(2 * (1 - ρ)) * S)) * q i := by
            rw [hc']
            ring
        _ = c * q i := by rw [hEE S, mul_one]
    refine ⟨S, hS0, c', hc'0, fun t ht i => ⟨?_, ?_⟩⟩
    · have h3 := hQ.le_mul hT hw hS0 ht (b := r / c') (fun j => by
        show Real.exp (-(2 * (1 - ρ)) * S) * q j ≤ r / c' * w S j
        rw [div_mul_eq_mul_div, le_div_iff₀ hc'0, mul_comm _ c', h2 j]
        exact (h1 j).1) i
      have h4 : Real.exp (-(2 * (1 - ρ)) * t) * q i ≤ r / c' * w t i := h3
      rw [div_mul_eq_mul_div, le_div_iff₀ hc'0] at h4
      have h5 := mul_le_mul_of_nonneg_left h4 (Real.exp_pos (2 * (1 - ρ) * t)).le
      rw [hx t i]
      calc c' * q i
          = Real.exp (2 * (1 - ρ) * t) * Real.exp (-(2 * (1 - ρ)) * t) * (q i * c') := by
            rw [hEE t]
            ring
        _ = Real.exp (2 * (1 - ρ) * t) * (Real.exp (-(2 * (1 - ρ)) * t) * q i * c') := by ring
        _ ≤ Real.exp (2 * (1 - ρ) * t) * (r * w t i) := h5
        _ = r * (Real.exp (2 * (1 - ρ) * t) * w t i) := by ring
    · have h3 := hw.le_mul hT hQ hS0 ht (b := r * c') (fun j => by
        show w S j ≤ r * c' * (Real.exp (-(2 * (1 - ρ)) * S) * q j)
        rw [mul_assoc, h2 j]
        exact (h1 j).2) i
      have h4 : w t i ≤ r * c' * (Real.exp (-(2 * (1 - ρ)) * t) * q i) := h3
      have h5 := mul_le_mul_of_nonneg_left h4 (Real.exp_pos (2 * (1 - ρ) * t)).le
      rw [hx t i]
      calc Real.exp (2 * (1 - ρ) * t) * w t i
          ≤ Real.exp (2 * (1 - ρ) * t) *
              (r * c' * (Real.exp (-(2 * (1 - ρ)) * t) * q i)) := h5
        _ = r * (c' * q i) *
              (Real.exp (2 * (1 - ρ) * t) * Real.exp (-(2 * (1 - ρ)) * t)) := by ring
        _ = r * (c' * q i) := by rw [hEE t, mul_one]
  -- so every coordinate converges
  have hxpos : ∀ i, ∀ t : ℝ, 0 ≤ t → 0 < x t i := fun i t ht => by
    rw [hx t i]
    exact mul_pos (Real.exp_pos _) (hw.pos t ht i)
  have hlim : ∀ i, ∃ L : ℝ, 0 < L ∧ Tendsto (fun t => x t i) atTop (𝓝 L) := fun i => by
    refine exists_tendsto_of_ratio (hxpos i) 2 fun r hr => ?_
    obtain ⟨S, hS0, c, hc, h1⟩ := key r hr
    refine ⟨S, hS0, fun t t' ht ht' => ?_⟩
    have hr0 : 0 < r := zero_lt_one.trans hr
    calc x t i ≤ r * (c * q i) := (h1 t ht i).2
      _ ≤ r * (r * x t' i) := mul_le_mul_of_nonneg_left (h1 t' ht' i).1 hr0.le
      _ = r ^ 2 * x t' i := by ring
  choose L hL0 hL using hlim
  -- and the limit is a multiple of `q`
  have hLq : ∀ i j, L i * q j ≤ L j * q i := fun i j => by
    refine le_of_forall_one_lt 2 fun r hr => ?_
    obtain ⟨S, hS0, c, hc, h1⟩ := key r hr
    have hr0 : 0 < r := zero_lt_one.trans hr
    have h2 : L i ≤ r * (c * q i) :=
      le_of_tendsto (hL i) ((eventually_ge_atTop S).mono fun t ht => (h1 t ht i).2)
    have h3 : c * q j ≤ r * L j :=
      ge_of_tendsto ((hL j).const_mul r) ((eventually_ge_atTop S).mono fun t ht => (h1 t ht j).1)
    calc L i * q j ≤ r * (c * q i) * q j := mul_le_mul_of_nonneg_right h2 (hq j).le
      _ = r * q i * (c * q j) := by ring
      _ ≤ r * q i * (r * L j) := mul_le_mul_of_nonneg_left h3 (mul_pos hr0 (hq i)).le
      _ = r ^ 2 * (L j * q i) := by ring
  obtain ⟨j₀⟩ := ‹Nonempty ι›
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = L j₀ / q j₀ := ⟨_, rfl⟩
  have hl0 : 0 < l := by
    rw [hl]
    exact div_pos (hL0 j₀) (hq j₀)
  have hLm : ∀ i, L i = l * q i := fun i => by
    rw [hl, div_mul_eq_mul_div, eq_div_iff (hq j₀).ne']
    exact le_antisymm (hLq i j₀) (hLq j₀ i)
  refine ⟨L, hL0, fun i => ?_, fun i => ?_⟩
  · have h1 : L = fun j => l * q j := funext hLm
    have h2 := hT.smul l q hl0.le (fun j => (hq j).le) i
    rw [hσ i] at h2
    rw [h1]
    show T (fun j => l * q j) i = ρ * (l * q i)
    rw [h2]
    ring
  · have h1 : (fun t => Real.exp (2 * (1 - ρ) * t) * w t i) = fun t => x t i :=
      funext fun t => (hx t i).symm
    rw [h1]
    exact hL i

end convergence

section collapse

variable {w : ℝ → ι → ℝ}

/-- The total length grows at most by a constant factor in one unit of time. -/
theorem IsTraj.exists_growth [Fintype ι] (hT : IsSuperlinear T) (hw : IsTraj T w) :
    ∃ K : ℝ, 0 < K ∧ ∀ t : ℝ, 0 ≤ t → ∑ j, w (t + 1) j ≤ K * ∑ j, w t j := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = ∑ j, T (fun _ => 1) j := ⟨_, rfl⟩
  refine ⟨Real.exp (2 * c), Real.exp_pos _, fun t ht => ?_⟩
  have hst : t ≤ t + 1 := by linarith
  -- `x = -∑ w` satisfies `x' ≥ 2 c x`
  have hd : ∀ r ∈ Set.Icc t (t + 1), HasDerivWithinAt (fun z => -∑ j, w z j)
      (-∑ j, 2 * (T (w r) j - w r j)) (Set.Icc t (t + 1)) r := fun r hr => by
    have h1 : HasDerivWithinAt (fun z => ∑ j, w z j) (∑ j, 2 * (T (w r) j - w r j))
        (Set.Icc t (t + 1)) r := HasDerivWithinAt.fun_sum fun j _ => hw.deriv_Icc ht hr j
    exact h1.fun_neg
  have hx : ∀ r ∈ Set.Icc t (t + 1),
      2 * c * -∑ j, w r j ≤ -∑ j, 2 * (T (w r) j - w r j) := fun r hr => by
    have hr0 : 0 ≤ r := ht.trans hr.1
    have hS : ∀ j, w r j ≤ (∑ l, w r l) * 1 := fun j => by
      rw [mul_one]
      exact Finset.single_le_sum (f := fun l => w r l) (fun l _ => (hw.pos r hr0 l).le)
        (Finset.mem_univ j)
    have hS0 : 0 ≤ ∑ l, w r l := Finset.sum_nonneg fun l _ => (hw.pos r hr0 l).le
    have h2 : ∑ j, T (w r) j ≤ (∑ l, w r l) * c := by
      rw [hc, Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ => hT.le_mul hS0 (fun l => (hw.pos r hr0 l).le)
        (fun _ => zero_le_one) hS j
    have h3 : ∑ j, 2 * (T (w r) j - w r j) = 2 * (∑ j, T (w r) j - ∑ j, w r j) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    rw [h3]
    linarith
  have h1 := exp_mul_le (C := 2 * c) hst hd hx
  have h2 : 2 * c * (t + 1 - t) = 2 * c := by ring
  rw [h2] at h1
  have h3 : Real.exp (2 * c) * -∑ j, w t j ≤ -∑ j, w (t + 1) j := h1
  linarith

/-- There is `θ > 0` with `θ T(w(t)) ≤ w(t + 1)`: a coordinate can become small only where `T(w)`
was small before. -/
theorem IsTraj.exists_transport_le (hT : IsSuperlinear T) (hw : IsTraj T w) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ t : ℝ, 0 ≤ t → ∀ i, θ * T (w t) i ≤ w (t + 1) i := by
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = Real.exp (-2) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by
    rw [hε]
    exact Real.exp_pos _
  have hε1 : ε < 1 := by
    rw [hε, ← Real.exp_zero]
    exact Real.exp_lt_exp.2 (by norm_num)
  refine ⟨ε * (1 - ε), mul_pos hε0 (sub_pos.2 hε1), fun t ht i => ?_⟩
  have hst : t ≤ t + 1 := by linarith
  have hpt : ∀ j, 0 ≤ w t j := fun j => (hw.pos t ht j).le
  -- on `[t, t + 1]` the lengths are at least `ε w(t)`, so `T(w) ≥ ε T(w(t))`
  have hlow : ∀ r ∈ Set.Icc t (t + 1), ε * T (w t) i ≤ T (w r) i := fun r hr => by
    have hr0 : 0 ≤ r := ht.trans hr.1
    have h1 := hT.mono (fun j => ε * w t j) (w r) (fun j => mul_nonneg hε0.le (hpt j))
      (fun j => by
        have h2 := hw.lower hT ht hr.1 j
        have h3 : ε ≤ Real.exp (-2 * (r - t)) := by
          rw [hε]
          exact Real.exp_le_exp.2 (by linarith [hr.2])
        exact (mul_le_mul_of_nonneg_right h3 (hpt j)).trans h2) i
    rw [hT.smul ε (w t) hε0.le hpt i] at h1
    exact h1
  -- `x = w - ε T(w(t))` satisfies `x' ≥ -2 x`
  have hd : ∀ r ∈ Set.Icc t (t + 1), HasDerivWithinAt (fun z => w z i - ε * T (w t) i)
      (2 * (T (w r) i - w r i)) (Set.Icc t (t + 1)) r := fun r hr =>
    (hw.deriv_Icc ht hr i).sub_const (ε * T (w t) i)
  have h1 := exp_mul_le (C := -2) hst hd fun r hr => by
    have h2 := hlow r hr
    show -2 * (w r i - ε * T (w t) i) ≤ 2 * (T (w r) i - w r i)
    linarith
  have h2 : -2 * (t + 1 - t) = (-2 : ℝ) := by ring
  rw [h2, ← hε] at h1
  have h3 : ε * (w t i - ε * T (w t) i) ≤ w (t + 1) i - ε * T (w t) i := h1
  have h4 := mul_nonneg hε0.le (hpt i)
  linarith

/-- An accumulation point of the normalized solution with the fewest zeros. At its zeros, `T(v)`
vanishes as well. This is the argument behind the collapse of edges in Theorem 6.2 (i). -/
theorem IsTraj.exists_zero_limit [Fintype ι] [Nonempty ι] (hT : IsSuperlinear T)
    (hw : IsTraj T w) :
    ∃ v : ι → ℝ, (∀ i, 0 ≤ v i) ∧ ∑ i, v i = 1 ∧ (∀ i, v i = 0 → T v i = 0) ∧
      ∃ t : ℕ → ℝ, (∀ k, 0 ≤ t k) ∧ Tendsto t atTop atTop ∧
        ∀ i, Tendsto (fun k => w (t k) i / ∑ j, w (t k) j) atTop (𝓝 (v i)) := by
  classical
  have hS : ∀ t : ℝ, 0 ≤ t → 0 < ∑ j, w t j := fun t ht =>
    Finset.sum_pos (fun j _ => hw.pos t ht j) Finset.univ_nonempty
  -- every sequence of times has a subsequence along which the normalized solution converges
  have hsub : ∀ t : ℕ → ℝ, (∀ k, 0 ≤ t k) → ∃ (v : ι → ℝ) (φ : ℕ → ℕ), StrictMono φ ∧
      (∀ i, 0 ≤ v i) ∧ ∑ i, v i = 1 ∧
      ∀ i, Tendsto (fun k => w (t (φ k)) i / ∑ j, w (t (φ k)) j) atTop (𝓝 (v i)) := by
    intro t ht
    obtain ⟨v, hv0, hv1, φ, hφ, hlim⟩ :=
      simplex_subseq (w := fun k i => w (t k) i / ∑ j, w (t k) j)
        (fun k i => (div_pos (hw.pos (t k) (ht k) i) (hS (t k) (ht k))).le) (fun k => by
          show ∑ i, w (t k) i / ∑ j, w (t k) j = 1
          rw [← Finset.sum_div]
          exact div_self (hS (t k) (ht k)).ne')
    exact ⟨v, φ, hφ, hv0, hv1, fun i => tendsto_pi_nhds.1 hlim i⟩
  -- the accumulation points, and one with the least number of zeros
  obtain ⟨P, hP⟩ : ∃ P : (ι → ℝ) → Prop, ∀ v, P v ↔ (∀ i, 0 ≤ v i) ∧ ∑ i, v i = 1 ∧
      ∃ t : ℕ → ℝ, (∀ k, 0 ≤ t k) ∧ Tendsto t atTop atTop ∧
        ∀ i, Tendsto (fun k => w (t k) i / ∑ j, w (t k) j) atTop (𝓝 (v i)) :=
    ⟨_, fun _ => Iff.rfl⟩
  have hne : ∃ m : ℕ, ∃ v, P v ∧ (Finset.univ.filter fun i => v i = 0).card = m := by
    obtain ⟨v, φ, hφ, hv0, hv1, hlim⟩ := hsub (fun k => (k : ℝ)) fun k => Nat.cast_nonneg k
    exact ⟨_, v, (hP v).2 ⟨hv0, hv1, fun k => ((φ k : ℕ) : ℝ), fun k => Nat.cast_nonneg _,
      (tendsto_natCast_atTop_atTop (R := ℝ)).comp hφ.tendsto_atTop, hlim⟩, rfl⟩
  obtain ⟨m, ⟨v, hv, hvm⟩, hmin⟩ : ∃ m : ℕ,
      (∃ v, P v ∧ (Finset.univ.filter fun i => v i = 0).card = m) ∧
      ∀ v, P v → m ≤ (Finset.univ.filter fun i => v i = 0).card :=
    ⟨Nat.find hne, Nat.find_spec hne, fun v hv => Nat.find_min' hne ⟨v, hv, rfl⟩⟩
  obtain ⟨hv0, hv1, t, ht0, htlim, hlim⟩ := (hP v).1 hv
  refine ⟨v, hv0, hv1, fun i hi => ?_, t, ht0, htlim, hlim⟩
  obtain ⟨K, hK, hgrow⟩ := hw.exists_growth hT
  obtain ⟨θ, hθ, htrans⟩ := hw.exists_transport_le hT
  -- one unit of time later, along a subsequence
  have ht1 : ∀ k, 0 ≤ t k + 1 := fun k => add_nonneg (ht0 k) zero_le_one
  obtain ⟨v', φ, hφ, hv'0, hv'1, hlim'⟩ := hsub (fun k => t k + 1) ht1
  have hv' : P v' := (hP v').2 ⟨hv'0, hv'1, fun k => t (φ k) + 1, fun k => ht1 (φ k),
    tendsto_atTop_add_const_right _ _ (htlim.comp hφ.tendsto_atTop), hlim'⟩
  have hlimφ : ∀ j, Tendsto (fun k => w (t (φ k)) j / ∑ l, w (t (φ k)) l) atTop (𝓝 (v j)) :=
    fun j => (hlim j).comp hφ.tendsto_atTop
  -- a coordinate that vanishes in `v'` vanishes in `v`
  have hzero : ∀ j, v' j = 0 → v j = 0 := fun j hj => by
    have hc : 0 < Real.exp (-2) / K := div_pos (Real.exp_pos _) hK
    have h1 : Real.exp (-2) / K * v j ≤ v' j :=
      le_of_tendsto_of_tendsto' ((hlimφ j).const_mul (Real.exp (-2) / K)) (hlim' j) fun k => by
        show Real.exp (-2) / K * (w (t (φ k)) j / ∑ l, w (t (φ k)) l) ≤
          w (t (φ k) + 1) j / ∑ l, w (t (φ k) + 1) l
        have p1 := hS (t (φ k)) (ht0 (φ k))
        have p2 := hS (t (φ k) + 1) (ht1 (φ k))
        have h2 := hw.lower hT (ht0 (φ k)) (le_add_of_nonneg_right zero_le_one) j
        have h3 : -2 * (t (φ k) + 1 - t (φ k)) = (-2 : ℝ) := by ring
        rw [h3] at h2
        have h4 := hgrow (t (φ k)) (ht0 (φ k))
        have h5 := mul_nonneg (Real.exp_pos (-2)).le (hw.pos (t (φ k)) (ht0 (φ k)) j).le
        rw [div_mul_div_comm]
        exact (div_le_div_of_nonneg_left h5 p2 h4).trans (div_le_div_of_nonneg_right h2 p2.le)
    rw [hj] at h1
    have h2 := hv0 j
    by_contra h3
    have h4 := mul_pos hc (lt_of_le_of_ne h2 (Ne.symm h3))
    linarith
  -- so by minimality `v` and `v'` have the same zeros
  have hsame : (Finset.univ.filter fun j => v' j = 0) = Finset.univ.filter fun j => v j = 0 := by
    refine Finset.eq_of_subset_of_card_le (fun j hj => ?_) ?_
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ j, hzero j (Finset.mem_filter.1 hj).2⟩
    · rw [hvm]
      exact hmin v' hv'
  have hi' : v' i = 0 := by
    have h1 : i ∈ Finset.univ.filter fun j => v j = 0 :=
      Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩
    rw [← hsame] at h1
    exact (Finset.mem_filter.1 h1).2
  -- near `v` the normalized solution dominates `v / 2`, and `T` of it tends to zero at `i`
  have h1 : ∀ᶠ k in atTop, ∀ j, 1 / 2 * v j ≤ w (t (φ k)) j / ∑ l, w (t (φ k)) l := by
    refine eventually_all.2 fun j => ?_
    rcases (hv0 j).eq_or_lt with h2 | h2
    · refine Eventually.of_forall fun k => ?_
      rw [← h2, mul_zero]
      exact (div_pos (hw.pos _ (ht0 (φ k)) j) (hS _ (ht0 (φ k)))).le
    · have h3 : 1 / 2 * v j < v j := by linarith
      exact ((hlimφ j).eventually_const_lt h3).mono fun k hk => hk.le
  have h2 : ∀ᶠ k in atTop, 1 / 2 * T v i ≤
      K / θ * (w (t (φ k) + 1) i / ∑ l, w (t (φ k) + 1) l) := h1.mono fun k hk => by
    have p1 := hS (t (φ k)) (ht0 (φ k))
    have p2 := hS (t (φ k) + 1) (ht1 (φ k))
    obtain ⟨S, hSdef⟩ : ∃ S : ℝ, S = ∑ l, w (t (φ k)) l := ⟨_, rfl⟩
    obtain ⟨S', hS'def⟩ : ∃ S' : ℝ, S' = ∑ l, w (t (φ k) + 1) l := ⟨_, rfl⟩
    rw [← hSdef] at p1 hk
    rw [← hS'def] at p2
    have hpt : ∀ j, 0 ≤ w (t (φ k)) j := fun j => (hw.pos _ (ht0 (φ k)) j).le
    -- `T(v) / 2 = T(v / 2) ≤ T(w / S) = T(w) / S`
    have h3 := hT.mono (fun j => 1 / 2 * v j) (fun j => S⁻¹ * w (t (φ k)) j)
      (fun j => mul_nonneg one_half_pos.le (hv0 j)) (fun j => by
        have h4 : w (t (φ k)) j / S = S⁻¹ * w (t (φ k)) j := by rw [div_eq_mul_inv, mul_comm]
        show 1 / 2 * v j ≤ S⁻¹ * w (t (φ k)) j
        rw [← h4]
        exact hk j) i
    rw [hT.smul (1 / 2) v one_half_pos.le hv0 i,
      hT.smul S⁻¹ (w (t (φ k))) (inv_nonneg.2 p1.le) hpt i] at h3
    have h4 := htrans (t (φ k)) (ht0 (φ k)) i
    have h5 := hgrow (t (φ k)) (ht0 (φ k))
    rw [← hSdef, ← hS'def] at h5
    -- `T(w) / S ≤ w(t + 1) / (θ S) ≤ (K / θ) w(t + 1) / S'`
    have h6 : S⁻¹ ≤ K * S'⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ p2, inv_mul_le_iff₀ p1, mul_comm S K]
      exact h5
    have h7 : T (w (t (φ k))) i ≤ θ⁻¹ * w (t (φ k) + 1) i := by
      rw [inv_mul_eq_div, le_div_iff₀ hθ, mul_comm]
      exact h4
    have h8 := (hw.pos (t (φ k) + 1) (ht1 (φ k)) i).le
    rw [← hS'def]
    calc 1 / 2 * T v i ≤ S⁻¹ * T (w (t (φ k))) i := h3
      _ ≤ S⁻¹ * (θ⁻¹ * w (t (φ k) + 1) i) :=
          mul_le_mul_of_nonneg_left h7 (inv_nonneg.2 p1.le)
      _ ≤ K * S'⁻¹ * (θ⁻¹ * w (t (φ k) + 1) i) :=
          mul_le_mul_of_nonneg_right h6 (mul_nonneg (inv_nonneg.2 hθ.le) h8)
      _ = K / θ * (w (t (φ k) + 1) i / S') := by ring
  have h3 : Tendsto (fun k => K / θ * (w (t (φ k) + 1) i / ∑ l, w (t (φ k) + 1) l)) atTop
      (𝓝 (K / θ * v' i)) := (hlim' i).const_mul (K / θ)
  rw [hi', mul_zero] at h3
  have h4 : 1 / 2 * T v i ≤ 0 := ge_of_tendsto h3 h2
  have h5 := hT.nonneg hv0 i
  linarith

end collapse

end LLYFlow
