/-
  Growth of the solutions of `w' = minMap B w`, for the proof of Theorem 6.7. After a shift of the
  diagonal the threshold of `B` is `0`: every `μ > 0` is good, and `0` is not. The canonical
  solution is the polynomial solution of `x' = minMap B x` that belongs to the resolvent equation
  `μ y = minMap B y + 1`.

  C2, the upper bound. Every subsolution is at most a multiple of `x (t₀ + t) + e^{-δ t}`, where `x`
  is the canonical solution.

  C3, the lower bound. Every positive solution is at least a multiple of every polynomial solution.
  So the coordinate `i` of a positive solution grows like `t ^ d`, where `d` is the degree of `x i`,
  or it decays exponentially if `x i = 0`. No polynomial solution has a larger degree than `x` in
  any coordinate.
-/
module

public import LLYFlow.PolySolution

@[expose] public section

set_option linter.unusedSectionVars false

open Filter Topology
open scoped Polynomial

namespace LLYFlow

section polynomials

/-- The derivative of `t ↦ p (s + t)`. -/
theorem hasDerivAt_eval_add (p : ℝ[X]) (s t : ℝ) :
    HasDerivAt (fun t => p.eval (s + t)) (p.derivative.eval (s + t)) t := by
  have h1 := (p.hasDerivAt (s + t)).comp t ((hasDerivAt_id' t).const_add s)
  rw [mul_one] at h1
  exact h1

/-- Let `p` be a polynomial of degree `d` with a positive leading coefficient. For large `t` the
value `p (s + t)` lies between two positive multiples of `t ^ d`. -/
theorem exists_eval_add_bounds {p : ℝ[X]} (hp : 0 < p.leadingCoeff) (s : ℝ) :
    ∃ m M : ℝ, 0 < m ∧ 0 < M ∧ ∀ᶠ t in atTop,
      m * t ^ p.natDegree ≤ p.eval (s + t) ∧ p.eval (s + t) ≤ M * t ^ p.natDegree := by
  -- the polynomial `q t = p (s + t)` has the same degree and the same leading coefficient
  obtain ⟨q, hq⟩ : ∃ q : ℝ[X], q = p.comp (Polynomial.X + Polynomial.C s) := ⟨_, rfl⟩
  have hdeg : q.natDegree = p.natDegree := by
    rw [hq, Polynomial.natDegree_comp, Polynomial.natDegree_X_add_C, mul_one]
  have hlead : q.leadingCoeff = p.leadingCoeff := by
    rw [hq, Polynomial.leadingCoeff_comp (by rw [Polynomial.natDegree_X_add_C]; exact one_ne_zero),
      Polynomial.leadingCoeff_X_add_C, one_pow, mul_one]
  have heval : ∀ t : ℝ, q.eval t = p.eval (s + t) := fun t => by
    rw [hq, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
      add_comm]
  have hq0 : q ≠ 0 := Polynomial.leadingCoeff_ne_zero.1 (by rw [hlead]; exact hp.ne')
  -- so the quotient `p (s + t) / t ^ d` converges to the leading coefficient
  have h1 := Polynomial.div_tendsto_atTop_leadingCoeff_div_of_degree_eq q
    (Polynomial.X ^ p.natDegree) (by
      rw [Polynomial.degree_X_pow, Polynomial.degree_eq_natDegree hq0, hdeg])
  rw [Polynomial.leadingCoeff_X_pow, div_one, hlead] at h1
  have h2 : p.leadingCoeff < 2 * p.leadingCoeff := by linarith
  refine ⟨p.leadingCoeff / 2, 2 * p.leadingCoeff, half_pos hp, by linarith, ?_⟩
  filter_upwards [h1.eventually_const_lt (half_lt_self hp), h1.eventually_lt_const h2,
    eventually_gt_atTop 0] with t h3 h4 ht
  rw [Polynomial.eval_pow, Polynomial.eval_X, heval] at h3 h4
  have h5 : 0 < t ^ p.natDegree := pow_pos ht _
  exact ⟨((lt_div_iff₀ h5).1 h3).le, ((div_lt_iff₀ h5).1 h4).le⟩

/-- For large `t` the value `p (s + t) + e^{-δ t}` is at most a multiple of `t ^ d`. -/
theorem exists_eval_add_exp_le {p : ℝ[X]} (hp : 0 < p.leadingCoeff) {δ : ℝ} (hδ : 0 < δ) (s : ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ t in atTop,
      p.eval (s + t) + Real.exp (-δ * t) ≤ M * t ^ p.natDegree := by
  obtain ⟨m, M, -, hM, h1⟩ := exists_eval_add_bounds hp s
  refine ⟨M + 1, by linarith, ?_⟩
  filter_upwards [h1, eventually_ge_atTop 1] with t h2 ht
  have h3 : -δ * t ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hδ.le) (by linarith)
  have h4 : Real.exp (-δ * t) ≤ t ^ p.natDegree := (Real.exp_le_one_iff.2 h3).trans (one_le_pow₀ ht)
  have h5 := h2.2
  linarith

end polynomials

section rows

variable {α ι : Type*} [Fintype ι] {R : ι → Finset α} {c : α → ι → ℝ} {β : α → ℝ[X]}
  {x : ι → ℝ[X]}

/-- Where a polynomial solution is not `0`, its leading coefficient is positive. -/
theorem IsPolySolution.leadingCoeff_pos (hx : IsPolySolution R c β x) {i : ι} (hi : x i ≠ 0) :
    0 < (x i).leadingCoeff :=
  (eventually_eval_nonneg_iff.1 (hx.nonneg.mono fun _ ht => ht i)).lt_of_ne
    (Ne.symm (Polynomial.leadingCoeff_ne_zero.2 hi))

/-- For large times a polynomial solution is nonnegative, and where it is not `0` it is at least a
positive constant. -/
theorem IsPolySolution.exists_const_le (hx : IsPolySolution R c β x) :
    ∃ m t₀ : ℝ, 0 < m ∧ 0 ≤ t₀ ∧ ∀ t : ℝ, t₀ ≤ t → ∀ i,
      0 ≤ (x i).eval t ∧ (x i ≠ 0 → m ≤ (x i).eval t) := by
  have h1 : ∀ᶠ m in 𝓝[>] (0 : ℝ), ∀ i, ∀ᶠ t in atTop, x i ≠ 0 → m ≤ (x i).eval t := by
    refine eventually_all.2 fun i => ?_
    by_cases hi : x i = 0
    · exact Eventually.of_forall fun m => Eventually.of_forall fun t h => absurd hi h
    obtain ⟨m, M, hm, -, h2⟩ := exists_eval_add_bounds (hx.leadingCoeff_pos hi) 0
    filter_upwards [Ioo_mem_nhdsGT hm] with m' hm'
    filter_upwards [h2, eventually_ge_atTop 1] with t h3 ht _
    have h4 := le_mul_of_one_le_right hm.le (one_le_pow₀ (n := (x i).natDegree) ht)
    rw [zero_add] at h3
    exact hm'.2.le.trans (h4.trans h3.1)
  obtain ⟨m, h2, hm⟩ := (h1.and self_mem_nhdsWithin).exists
  obtain ⟨t₀, h3⟩ := eventually_atTop.1
    (hx.nonneg.and ((eventually_all.2 h2).and (eventually_ge_atTop 0)))
  exact ⟨m, t₀, hm, (h3 t₀ le_rfl).2.2, fun t ht i => ⟨(h3 t ht).1 i, (h3 t ht).2.1 i⟩⟩

/-- C2, first step. There is a vector `r` that is positive where `x i = 0` and `0` elsewhere. For
every `i` with `x i = 0` one row has no weight where `x` is not `0`, and its value at `r` is
negative. -/
theorem exists_decay_vector (h : IsCoopRows R c) (hμ : ∀ μ : ℝ, 0 < μ → IsGood R c μ)
    (hx : IsPolySolution R c (fun _ => 0) x)
    (hp : IsPrincipalPart R c (fun _ => 0) (fun _ => 1) x) :
    ∃ r : ι → ℝ, (∀ i, x i = 0 → 0 < r i) ∧ (∀ i, x i ≠ 0 → r i = 0) ∧
      ∀ i, x i = 0 → ∃ a ∈ R i, (∀ j, x j ≠ 0 → c a j = 0) ∧ ∑ j, c a j * r j < 0 := by
  classical
  obtain ⟨K, hK⟩ := hp
  have hlead : ∀ j, x j ≠ 0 → 0 < (x j).leadingCoeff := fun j hj =>
    (eventually_eval_nonneg_iff.1 (hx.nonneg.mono fun t ht => ht j)).lt_of_ne
      (Ne.symm (Polynomial.leadingCoeff_ne_zero.2 hj))
  have h1 : ∀ᶠ μ in 𝓝[>] (0 : ℝ), μ * K < 1 := by
    have h2 : Tendsto (fun μ : ℝ => μ * K) (𝓝[>] 0) (𝓝 (0 * K)) :=
      ((continuous_id.mul continuous_const).tendsto 0).mono_left nhdsWithin_le_nhds
    rw [zero_mul] at h2
    exact h2.eventually_lt_const one_pos
  have h2 : ∀ᶠ μ in 𝓝[>] (0 : ℝ), ∀ i, ∀ a ∈ R i, ∀ j, x j ≠ 0 → 0 < c a j →
      |c a i| * K + c a j * K < c a j * laplace μ (x j) := by
    refine eventually_all.2 fun i => (eventually_all_finset (R i)).2 fun a _ =>
      eventually_all.2 fun j => ?_
    by_cases hj : x j ≠ 0 ∧ 0 < c a j
    · filter_upwards [((tendsto_laplace_atTop (hlead j hj.1)).const_mul_atTop
        hj.2).eventually_gt_atTop (|c a i| * K + c a j * K)] with μ h3 _ _
      exact h3
    · exact Eventually.of_forall fun μ h3 h4 => absurd ⟨h3, h4⟩ hj
  obtain ⟨μ, ⟨⟨h3, h4⟩, h5⟩, hμ0⟩ := (((h1.and h2).and hK).and self_mem_nhdsWithin).exists
  obtain ⟨y, hy⟩ := exists_resolvent (β := fun _ => 0) h (hμ μ hμ0) (fun _ _ _ => le_rfl)
    (b := fun _ => 1) fun _ => one_pos
  have h6 := h5 y (by simpa only [map_zero] using hy)
  refine ⟨fun j => if x j = 0 then y j else 0, fun i hi => ?_, fun i hi => ite_eq_right hi,
    fun i hi => ?_⟩
  · show 0 < if x i = 0 then y i else 0
    rw [ite_eq_left hi]
    exact hy.pos i
  · obtain ⟨a, ha, h7⟩ := exists_forced_eq h (fun _ => 0) y i
    have h8 := hy.eq i
    have h9 : y i ≤ K := by
      have := h6 i
      rwa [hi, map_zero, sub_zero, abs_of_pos (hy.pos i)] at this
    have h10 : ∑ j, c a j * y j < 0 := by
      have := mul_le_mul_of_nonneg_left h9 (le_of_lt hμ0)
      rw [h7, add_zero] at h8
      linarith
    have h11 : ∀ j, x j ≠ 0 → c a j = 0 := fun j hj => by
      by_contra hne
      have hji : j ≠ i := fun h => hj (h ▸ hi)
      have h12 : 0 < c a j := (h.offdiag i a ha j hji).lt_of_ne (Ne.symm hne)
      have h13 := h4 i a ha j hj h12
      have h14 := mul_le_mul_of_nonneg_left (abs_le.1 (h6 j)).1 h12.le
      have h15 : c a j * y j + c a i * y i ≤ ∑ l, c a l * y l := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hji, Finset.mem_univ j⟩)]
        have : 0 ≤ ∑ l ∈ (Finset.univ.erase i).erase j, c a l * y l :=
          Finset.sum_nonneg fun l hl => mul_nonneg
            (h.offdiag i a ha l (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hl))) (hy.pos l).le
        linarith
      have h16 : -(|c a i| * K) ≤ c a i * y i := by
        have h17 := mul_le_mul_of_nonneg_left h9 (abs_nonneg (c a i))
        have h18 := mul_le_mul_of_nonneg_right (neg_abs_le (c a i)) (hy.pos i).le
        linarith
      nlinarith
    refine ⟨a, ha, h11, ?_⟩
    have h12 : ∑ j, c a j * (if x j = 0 then y j else 0) = ∑ j, c a j * y j :=
      Finset.sum_congr rfl fun j _ => by
        by_cases hj : x j = 0
        · rw [ite_eq_left hj]
        · rw [h11 j hj, zero_mul, zero_mul]
    exact h12.symm ▸ h10

/-- C2, second step: a supersolution that is positive at the time `0`. For the vector `r` of
`exists_decay_vector` it is `W t i = K (2 - e^{-δ t}) x i (t₀ + t) + e^{-δ t} r i`, where `δ` is
small, and `t₀` and `K` are large. -/
theorem exists_supersolution (h : IsCoopRows R c) (hμ : ∀ μ : ℝ, 0 < μ → IsGood R c μ)
    (hx : IsPolySolution R c (fun _ => 0) x)
    (hp : IsPrincipalPart R c (fun _ => 0) (fun _ => 1) x) :
    ∃ (t₀ δ M : ℝ) (W W' : ℝ → ι → ℝ), 0 ≤ t₀ ∧ 0 < δ ∧ 0 < M ∧ (∀ i, 0 < W 0 i) ∧
      ∀ t : ℝ, 0 ≤ t → ∀ i, HasDerivAt (fun s => W s i) (W' t i) t ∧
        forced R c (fun _ => 0) (W t) i ≤ W' t i ∧
        W t i ≤ M * ((x i).eval (t₀ + t) + Real.exp (-δ * t)) := by
  obtain ⟨r, hr, hr0, hdecay⟩ := exists_decay_vector h hμ hx hp
  obtain ⟨m, t₀, hm, ht₀, hxm⟩ := hx.exists_const_le
  -- for every `i` a row of the equation for `x i`, with a negative value at `r` if `x i = 0`
  have hrows : ∀ i, ∃ a ∈ R i, (∀ t : ℝ, (x i).derivative.eval t = ∑ j, c a j * (x j).eval t) ∧
      (x i = 0 → ∑ j, c a j * r j < 0) := fun i => by
    by_cases hi : x i = 0
    · obtain ⟨a, ha, h1, h2⟩ := hdecay i hi
      refine ⟨a, ha, fun t => ?_, fun _ => h2⟩
      rw [hi, Polynomial.derivative_zero, Polynomial.eval_zero]
      refine (Finset.sum_eq_zero fun j _ => ?_).symm
      by_cases hj : x j = 0
      · rw [hj, Polynomial.eval_zero, mul_zero]
      · rw [h1 j hj, zero_mul]
    · obtain ⟨a, ha, h1⟩ := hx.exists_row h i
      refine ⟨a, ha, fun t => ?_, fun h2 => absurd h2 hi⟩
      rw [h1, add_zero, Polynomial.eval_finsetSum]
      simp only [Polynomial.eval_mul, Polynomial.eval_C]
  choose a ha hder hneg using hrows
  -- the choice of `δ`
  obtain ⟨δ, hδ, hδ0⟩ : ∃ δ : ℝ, (∀ i, x i = 0 → δ * r i < -∑ j, c (a i) j * r j) ∧ 0 < δ := by
    have h1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i, x i = 0 → δ * r i < -∑ j, c (a i) j * r j := by
      refine eventually_all.2 fun i => ?_
      by_cases hi : x i = 0
      · have h2 : Tendsto (fun δ : ℝ => δ * r i) (𝓝[>] 0) (𝓝 (0 * r i)) :=
          ((continuous_id.mul continuous_const).tendsto 0).mono_left nhdsWithin_le_nhds
        rw [zero_mul] at h2
        exact (h2.eventually_lt_const (neg_pos.2 (hneg i hi))).mono fun _ h3 _ => h3
      · exact Eventually.of_forall fun _ h2 => absurd h2 hi
    exact (h1.and self_mem_nhdsWithin).exists
  -- the choice of `K`
  obtain ⟨K, hK, hK0⟩ : ∃ K : ℝ, (∀ i, ∑ j, c (a i) j * r j ≤ K * (δ * m)) ∧ 0 < K :=
    ((eventually_all.2 fun i => (tendsto_id.atTop_mul_const
      (mul_pos hδ0 hm)).eventually_ge_atTop (∑ j, c (a i) j * r j)).and
      (eventually_gt_atTop 0)).exists
  -- both choices together: the derivative of `e^{-δ t}` pays for the terms with `r`
  have hkey : ∀ t : ℝ, 0 ≤ t → ∀ i,
      ∑ j, c (a i) j * r j ≤ K * δ * (x i).eval (t₀ + t) - δ * r i := fun t ht i => by
    by_cases hi : x i = 0
    · have h1 := hδ i hi
      rw [hi, Polynomial.eval_zero, mul_zero]
      linarith
    · have h1 := (hxm (t₀ + t) (le_add_of_nonneg_right ht) i).2 hi
      have h2 := mul_le_mul_of_nonneg_left h1 (mul_pos hK0 hδ0).le
      have h3 := hK i
      rw [hr0 i hi, mul_zero, sub_zero]
      linarith
  obtain ⟨M, hM, hMr⟩ : ∃ M : ℝ, 2 * K ≤ M ∧ ∀ i, r i ≤ M :=
    ((eventually_ge_atTop (2 * K)).and (eventually_all.2 fun i => eventually_ge_atTop (r i))).exists
  obtain ⟨W, hW⟩ : ∃ W : ℝ → ι → ℝ, ∀ t i, W t i =
      K * (2 - Real.exp (-δ * t)) * (x i).eval (t₀ + t) + Real.exp (-δ * t) * r i :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨W', hW'⟩ : ∃ W' : ℝ → ι → ℝ, ∀ t i, W' t i =
      K * (2 - Real.exp (-δ * t)) * (x i).derivative.eval (t₀ + t) +
        Real.exp (-δ * t) * (K * δ * (x i).eval (t₀ + t) - δ * r i) :=
    ⟨_, fun _ _ => rfl⟩
  refine ⟨t₀, δ, M, W, W', ht₀, hδ0, by linarith, fun i => ?_, fun t ht i => ⟨?_, ?_, ?_⟩⟩
  · -- all coordinates are positive at the time `0`
    rw [hW, mul_zero, Real.exp_zero, add_zero, one_mul]
    by_cases hi : x i = 0
    · rw [hi, Polynomial.eval_zero, mul_zero, zero_add]
      exact hr i hi
    · rw [hr0 i hi, add_zero]
      exact mul_pos (mul_pos hK0 (by norm_num)) (hm.trans_le ((hxm t₀ le_rfl i).2 hi))
  · -- the derivative
    have h1 : HasDerivAt (fun s => Real.exp (-δ * s)) (Real.exp (-δ * t) * (-δ * 1)) t :=
      ((hasDerivAt_id' t).const_mul (-δ)).exp
    have h2 := (((h1.const_sub 2).const_mul K).fun_mul (hasDerivAt_eval_add (x i) t₀ t)).fun_add
      (h1.mul_const (r i))
    simp only [hW]
    refine h2.congr_deriv ?_
    rw [hW']
    ring
  · -- the row `a i` shows that it is a supersolution
    refine (forced_le (ha i) (W t)).trans ?_
    have h1 : ∑ j, c (a i) j * W t j = K * (2 - Real.exp (-δ * t)) *
        ∑ j, c (a i) j * (x j).eval (t₀ + t) + Real.exp (-δ * t) * ∑ j, c (a i) j * r j := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hW]
      ring
    have h2 := mul_le_mul_of_nonneg_left (hkey t ht i) (Real.exp_pos (-δ * t)).le
    rw [h1, ← hder i, add_zero, hW']
    linarith
  · -- the upper bound
    have h1 := (hxm (t₀ + t) (le_add_of_nonneg_right ht) i).1
    have h2 := (Real.exp_pos (-δ * t)).le
    have h3 := mul_le_mul_of_nonneg_left (hMr i) h2
    have h4 := mul_le_mul_of_nonneg_right hM h1
    have h5 := mul_nonneg (mul_nonneg hK0.le h2) h1
    rw [hW]
    linarith

end rows

variable {ι : Type*} [Fintype ι] {B : ι → Finset (ι → ℝ)} {x X : ι → ℝ[X]}

/-- Comparison on `[0, ∞)`: a subsolution is at most a multiple of every supersolution that is
positive at the time `0`. -/
theorem exists_le_mul_supersolution (hB : IsCoop B) {y y' z z' : ℝ → ι → ℝ}
    (hy : ∀ t : ℝ, 0 ≤ t → ∀ i, HasDerivWithinAt (fun s => y s i) (y' t i) (Set.Ici 0) t)
    (hy' : ∀ t : ℝ, 0 ≤ t → ∀ i, y' t i ≤ minMap B (y t) i)
    (hz : ∀ t : ℝ, 0 ≤ t → ∀ i, HasDerivWithinAt (fun s => z s i) (z' t i) (Set.Ici 0) t)
    (hz' : ∀ t : ℝ, 0 ≤ t → ∀ i, minMap B (z t) i ≤ z' t i) (h0 : ∀ i, 0 < z 0 i) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t → ∀ i, y t i ≤ C * z t i := by
  obtain ⟨C, hC, hC0⟩ : ∃ C : ℝ, (∀ i, y 0 i ≤ C * z 0 i) ∧ 0 < C :=
    ((eventually_all.2 fun i => (tendsto_id.atTop_mul_const (h0 i)).eventually_ge_atTop (y 0 i)).and
      (eventually_gt_atTop 0)).exists
  refine ⟨C, hC0, fun t ht => ?_⟩
  refine forced_comparison hB.rows (β := fun _ _ => 0) (s := 0) (t := t) (y' := y')
    (z := fun s i => C * z s i) (z' := fun s i => C * z' s i)
    (fun s hs i => (hy s hs.1 i).mono Set.Icc_subset_Ici_self)
    (fun s hs i => ((hz s hs.1 i).const_mul C).mono Set.Icc_subset_Ici_self)
    (fun s hs i => ?_) (fun s hs i => ?_) hC t ⟨ht, le_rfl⟩
  · rw [← minMap_eq_forced hB]
    exact hy' s hs.1 i
  · -- `minMap B` is homogeneous
    have h1 := forced_smul (β := fun _ => 0) hB.rows hC0.le (z s) i
    simp only [mul_zero] at h1
    rw [h1, ← minMap_eq_forced hB]
    exact mul_le_mul_of_nonneg_left (hz' s hs.1 i) hC0.le

/-- A polynomial solution, started at a large time `T`, is a nonnegative solution of
`x' = minMap B x` on `[0, ∞)`. -/
theorem IsPolySolution.exists_shift (hB : IsCoop B)
    (hX : IsPolySolution B (fun a => a) (fun _ => 0) X) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ t : ℝ, 0 ≤ t → ∀ i, 0 ≤ (X i).eval (T + t) ∧
      HasDerivWithinAt (fun s => (X i).eval (T + s)) (minMap B (fun j => (X j).eval (T + t)) i)
        (Set.Ici 0) t := by
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hX.nonneg.and (hX.deriv.and (eventually_ge_atTop 0)))
  refine ⟨T, (hT T le_rfl).2.2, fun t ht i => ?_⟩
  obtain ⟨h1, h2, -⟩ := hT (T + t) (le_add_of_nonneg_right ht)
  have h3 := h2 i
  simp only [Polynomial.eval_zero] at h3
  refine ⟨h1 i, ?_⟩
  rw [minMap_eq_forced hB, ← h3]
  exact (hasDerivAt_eval_add (X i) T t).hasDerivWithinAt

/-- The threshold of `B` is `0`, and `x` is the canonical polynomial solution of `x' = minMap B x`:
the one that belongs to the resolvent equation `μ y = minMap B y + 1`. -/
structure IsCanonical (B : ι → Finset (ι → ℝ)) (x : ι → ℝ[X]) : Prop where
  coop : IsCoop B
  good : ∀ μ : ℝ, 0 < μ → IsGood B (fun a => a) μ
  not_good : ¬IsGood B (fun a => a) 0
  sol : IsPolySolution B (fun a => a) (fun _ => 0) x
  principal : IsPrincipalPart B (fun a => a) (fun _ => 0) (fun _ => 1) x

/-- After a shift of the diagonal there is a canonical solution. -/
theorem IsCoop.exists_canonical [Nonempty ι] (hB : IsCoop B) :
    ∃ (r : ℝ) (x : ι → ℝ[X]), IsCanonical (LLYFlow.shiftRows B r) x := by
  obtain ⟨r, hr, hr0⟩ := exists_threshold hB.rows
  have hgood : ∀ μ : ℝ, 0 < μ → IsGood (LLYFlow.shiftRows B r) (fun a => a) μ := fun μ hμ =>
    (isGood_shiftRows hB r μ).2 (hr _ (lt_add_of_pos_left r hμ))
  have hnot : ¬IsGood (LLYFlow.shiftRows B r) (fun a => a) 0 := fun h1 => by
    have h2 := (isGood_shiftRows hB r 0).1 h1
    rw [zero_add] at h2
    exact hr0 h2
  obtain ⟨x, hx, hp⟩ := exists_polySolution (β := fun _ => 0) (b := fun _ => 1)
    (hB.shiftRows r).rows hgood
    (fun _ _ _ => Eventually.of_forall fun _ => Polynomial.eval_zero.ge) fun _ => one_pos
  exact ⟨r, x, hB.shiftRows r, hgood, hnot, hx, hp⟩

/-- There is at most one canonical solution. -/
theorem IsCanonical.unique (hx : IsCanonical B x) (hX : IsCanonical B X) : x = X :=
  hx.principal.unique hx.coop.rows hx.good
    (fun _ _ _ => Eventually.of_forall fun _ => Polynomial.eval_zero.ge) (fun _ => one_pos)
    hX.principal

/-- C2: a subsolution grows at most like the canonical solution. The time `t₀` and the rate `δ` do
not depend on the subsolution. -/
theorem IsCanonical.upper (hx : IsCanonical B x) :
    ∃ t₀ δ : ℝ, 0 ≤ t₀ ∧ 0 < δ ∧ ∀ y y' : ℝ → ι → ℝ,
      (∀ t : ℝ, 0 ≤ t → ∀ i, HasDerivWithinAt (fun s => y s i) (y' t i) (Set.Ici 0) t) →
      (∀ t : ℝ, 0 ≤ t → ∀ i, y' t i ≤ minMap B (y t) i) →
      ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t → ∀ i,
        y t i ≤ C * ((x i).eval (t₀ + t) + Real.exp (-δ * t)) := by
  obtain ⟨t₀, δ, M, W, W', ht₀, hδ, hM, hW0, hW⟩ :=
    exists_supersolution hx.coop.rows hx.good hx.sol hx.principal
  refine ⟨t₀, δ, ht₀, hδ, fun y y' hy hy' => ?_⟩
  obtain ⟨C, hC, h1⟩ := exists_le_mul_supersolution hx.coop hy hy' (z := W) (z' := W')
    (fun t ht i => (hW t ht i).1.hasDerivWithinAt)
    (fun t ht i => by
      rw [minMap_eq_forced hx.coop]
      exact (hW t ht i).2.1) hW0
  refine ⟨C * M, mul_pos hC hM, fun t ht i => ?_⟩
  rw [mul_assoc]
  exact (h1 t ht i).trans (mul_le_mul_of_nonneg_left (hW t ht i).2.2 hC.le)

/-- C3, the lower bound: a positive solution grows at least like every polynomial solution. The time
`T` does not depend on the positive solution. -/
theorem IsPolySolution.le_mul_flow (hB : IsCoop B)
    (hX : IsPolySolution B (fun a => a) (fun _ => 0) X) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ w : ℝ → ι → ℝ, IsMinFlow B w → ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t → ∀ i,
      0 ≤ (X i).eval (T + t) ∧ (X i).eval (T + t) ≤ C * w t i := by
  obtain ⟨T, hT, h1⟩ := hX.exists_shift hB
  refine ⟨T, hT, fun w hw => ?_⟩
  obtain ⟨C, hC, h2⟩ := exists_le_mul_supersolution hB (y := fun t i => (X i).eval (T + t))
    (fun t ht i => (h1 t ht i).2) (fun _ _ _ => le_rfl) hw.deriv (fun _ _ _ => le_rfl)
    (hw.pos 0 le_rfl)
  exact ⟨C, hC, fun t ht i => ⟨(h1 t ht i).1, h2 t ht i⟩⟩

/-- C3: the order of growth of a positive solution in every coordinate. -/
theorem IsCanonical.growth (hx : IsCanonical B x) {w : ℝ → ι → ℝ} (hw : IsMinFlow B w) :
    ∃ c C δ T : ℝ, 0 < c ∧ 0 < C ∧ 0 < δ ∧ 1 ≤ T ∧ ∀ t : ℝ, T ≤ t → ∀ i,
      (x i ≠ 0 → c * t ^ (x i).natDegree ≤ w t i ∧ w t i ≤ C * t ^ (x i).natDegree) ∧
      (x i = 0 → w t i ≤ C * Real.exp (-δ * t)) := by
  obtain ⟨t₀, δ, -, hδ, h1⟩ := hx.upper
  obtain ⟨C₁, hC₁, h2⟩ := h1 w (fun t => minMap B (w t)) hw.deriv fun _ _ _ => le_rfl
  obtain ⟨T, -, h3⟩ := hx.sol.le_mul_flow hx.coop
  obtain ⟨C₂, hC₂, h4⟩ := h3 w hw
  -- the lower bound holds for every small `c`
  have hlow : ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ i, ∀ᶠ t in atTop,
      x i ≠ 0 → c * t ^ (x i).natDegree ≤ w t i := by
    refine eventually_all.2 fun i => ?_
    by_cases hi : x i = 0
    · exact Eventually.of_forall fun c => Eventually.of_forall fun t h => absurd hi h
    obtain ⟨m, M, hm, -, h5⟩ := exists_eval_add_bounds (hx.sol.leadingCoeff_pos hi) T
    filter_upwards [Ioo_mem_nhdsGT (div_pos hm hC₂)] with c hc
    filter_upwards [h5, eventually_ge_atTop 0] with t h6 ht _
    have h7 := mul_le_mul_of_nonneg_right ((lt_div_iff₀ hC₂).1 hc.2).le
      (pow_nonneg ht (x i).natDegree)
    have h8 := (h4 t ht i).2
    have h9 := h6.1
    refine le_of_mul_le_mul_left ?_ hC₂
    linarith
  -- the upper bounds hold for every large `C`
  have hupp : ∀ᶠ C in atTop, ∀ i, ∀ᶠ t in atTop, (x i ≠ 0 → w t i ≤ C * t ^ (x i).natDegree) ∧
      (x i = 0 → w t i ≤ C * Real.exp (-δ * t)) := by
    refine eventually_all.2 fun i => ?_
    by_cases hi : x i = 0
    · filter_upwards [eventually_ge_atTop C₁] with C hC
      filter_upwards [eventually_ge_atTop 0] with t ht
      have h5 := h2 t ht i
      rw [hi, Polynomial.eval_zero, zero_add] at h5
      exact ⟨fun h => absurd hi h, fun _ =>
        h5.trans (mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le)⟩
    · obtain ⟨M, -, h5⟩ := exists_eval_add_exp_le (hx.sol.leadingCoeff_pos hi) hδ t₀
      filter_upwards [eventually_ge_atTop (C₁ * M)] with C hC
      filter_upwards [h5, eventually_ge_atTop 0] with t h6 ht
      have h7 := mul_le_mul_of_nonneg_left h6 hC₁.le
      have h8 := mul_le_mul_of_nonneg_right hC (pow_nonneg ht (x i).natDegree)
      have h9 := h2 t ht i
      exact ⟨fun _ => by linarith, fun h => absurd h hi⟩
  obtain ⟨c, h5, hc⟩ := (hlow.and self_mem_nhdsWithin).exists
  obtain ⟨C, h6, hC⟩ := (hupp.and (eventually_gt_atTop 0)).exists
  obtain ⟨T', hT'⟩ := eventually_atTop.1
    ((eventually_all.2 h5).and ((eventually_all.2 h6).and (eventually_ge_atTop 1)))
  refine ⟨c, C, δ, T', hc, hC, hδ, (hT' T' le_rfl).2.2, fun t ht i => ?_⟩
  obtain ⟨h7, h8, -⟩ := hT' t ht
  exact ⟨fun hi => ⟨h7 i hi, (h8 i).1 hi⟩, (h8 i).2⟩

/-- The canonical solution has the largest degree in every coordinate. -/
theorem IsCanonical.natDegree_le (hx : IsCanonical B x)
    (hX : IsPolySolution B (fun a => a) (fun _ => 0) X) (i : ι) :
    (x i = 0 → X i = 0) ∧ (X i).natDegree ≤ (x i).natDegree := by
  obtain ⟨t₀, δ, -, hδ, h1⟩ := hx.upper
  obtain ⟨T, -, h2⟩ := hX.exists_shift hx.coop
  obtain ⟨C, hC, h3⟩ := h1 (fun t i => (X i).eval (T + t)) _ (fun t ht i => (h2 t ht i).2)
    fun _ _ _ => le_rfl
  by_cases hXi : X i = 0
  · rw [hXi, Polynomial.natDegree_zero]
    exact ⟨fun _ => rfl, Nat.zero_le _⟩
  obtain ⟨m, M, hm, -, h4⟩ := exists_eval_add_bounds (hX.leadingCoeff_pos hXi) T
  -- if `x i = 0`, then `X i` would decay
  have hxi : x i ≠ 0 := fun hi => by
    have h5 : Tendsto (fun t : ℝ => C * Real.exp (-δ * t)) atTop (𝓝 (C * 0)) :=
      (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hδ))).const_mul C
    rw [mul_zero] at h5
    obtain ⟨t, ⟨h6, h7⟩, ht⟩ :=
      ((h4.and (h5.eventually_lt_const hm)).and (eventually_ge_atTop 1)).exists
    have h8 := h3 t (zero_le_one.trans ht) i
    rw [hi, Polynomial.eval_zero, zero_add] at h8
    have h9 := le_mul_of_one_le_right hm.le (one_le_pow₀ (n := (X i).natDegree) ht)
    exact absurd ((h9.trans h6.1).trans h8) (not_le.2 h7)
  refine ⟨fun hi => absurd hi hxi, ?_⟩
  -- if the degree of `X i` were larger, then `X i` would grow faster than the bound
  by_contra hlt
  obtain ⟨M', -, h5⟩ := exists_eval_add_exp_le (hx.sol.leadingCoeff_pos hxi) hδ t₀
  obtain ⟨t, ⟨h6, h7⟩, ht, h8⟩ := ((h4.and h5).and
    ((eventually_ge_atTop 1).and (eventually_gt_atTop (C * M' / m)))).exists
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have h9 := h3 t ht0.le i
  have h10 := mul_le_mul_of_nonneg_left h7 hC.le
  have h11 := mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ ht (Nat.succ_le_of_lt (not_le.1 hlt))) hm.le
  have h12 := mul_lt_mul_of_pos_right ((div_lt_iff₀ hm).1 h8) (pow_pos ht0 (x i).natDegree)
  have h13 := h6.1
  rw [Nat.succ_eq_add_one, pow_succ] at h11
  linarith

end LLYFlow
