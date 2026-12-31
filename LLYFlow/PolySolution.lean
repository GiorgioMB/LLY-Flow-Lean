/-
  Polynomial solutions of `x' = forced R c (β t) x`, for the proof of Theorem 6.7. The threshold of
  the rows is at most `0`: every `μ > 0` is good.

  B1, signs. For small `μ > 0` the Laplace transform of a polynomial has the sign of the leading
  coefficient, and so has the polynomial itself for large `t`.

  B2, the linear case. For every matrix `A`, every vector `β` of polynomials and every vector `b`
  there is a polynomial solution of `x' = A x + β` whose Laplace transform differs from the
  solutions of `μ y = A y + laplace μ β + b` by a vector that stays bounded for `μ → 0`.

  B3 and B5, the minimum. Let the forcing `β` be nonnegative for large times, and let `b > 0`. Then
  `x' = forced R c (β t) x` has a polynomial solution `x ≥ 0` for large times. Its Laplace transform
  is the principal part at `μ = 0` of the solution of the resolvent equation, and this determines
  `x`.

  B4, the case without forcing. If `0` is not good, then `x` is not `0`. The degrees are smaller
  than the number of coordinates. The coefficients of the highest power form a vector `v ≥ 0` with
  `forced R c 0 v = 0`.
-/
module

public import LLYFlow.Resolvent

@[expose] public section

set_option linter.unusedSectionVars false

open Filter Topology
open scoped Polynomial

namespace LLYFlow

section laplace

/-- The Laplace transform of a polynomial: `laplace μ p = ∑ j, p_j * (j! / μ ^ (j + 1))`. -/
noncomputable def laplace (μ : ℝ) : ℝ[X] →ₗ[ℝ] ℝ :=
  Polynomial.lsum fun j => LinearMap.mulRight ℝ ((j.factorial : ℝ) / μ ^ (j + 1))

theorem laplace_monomial (μ : ℝ) (j : ℕ) (a : ℝ) :
    laplace μ (Polynomial.monomial j a) = a * ((j.factorial : ℝ) / μ ^ (j + 1)) := by
  simp only [laplace, Polynomial.lsum_apply, LinearMap.mulRight_apply]
  exact Polynomial.sum_monomial_index a (fun j a => a * ((j.factorial : ℝ) / μ ^ (j + 1)))
    (zero_mul _)

theorem laplace_derivative {μ : ℝ} (hμ : μ ≠ 0) (p : ℝ[X]) :
    laplace μ p.derivative = μ * laplace μ p - p.eval 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.derivative_add, map_add, map_add, hp, hq, Polynomial.eval_add]
    ring
  | monomial n a =>
    rw [Polynomial.derivative_monomial, laplace_monomial, laplace_monomial,
      Polynomial.eval_monomial]
    rcases n with _ | n
    · simp only [Nat.cast_zero, mul_zero, zero_mul, Nat.factorial_zero, Nat.cast_one, pow_zero,
        zero_add, pow_one, mul_one]
      field_simp
      ring
    · rw [zero_pow (Nat.succ_ne_zero n), mul_zero, sub_zero, Nat.add_sub_cancel, Nat.factorial_succ]
      push_cast
      field_simp
      ring

/-- `μ ^ (k + 1) * laplace μ p` is a polynomial in `μ` if `k` is at least the degree of `p`. -/
theorem exists_eval_eq_laplace {p : ℝ[X]} {k : ℕ} (hp : p.natDegree ≤ k) :
    ∃ q : ℝ[X], q.eval 0 = p.coeff k * k.factorial ∧
      ∀ μ : ℝ, μ ≠ 0 → q.eval μ = μ ^ (k + 1) * laplace μ p := by
  refine ⟨∑ j ∈ Finset.range (k + 1), Polynomial.monomial (k - j) (p.coeff j * j.factorial), ?_, ?_⟩
  · rw [Polynomial.eval_finsetSum, Finset.sum_range_succ, Finset.sum_eq_zero, zero_add]
    · rw [Nat.sub_self, Polynomial.eval_monomial, pow_zero, mul_one]
    · intro j hj
      rw [Polynomial.eval_monomial, zero_pow (Nat.sub_ne_zero_of_lt (Finset.mem_range.1 hj)),
        mul_zero]
  · intro μ hμ
    conv_rhs => rw [p.as_sum_range' (k + 1) (Nat.lt_succ_of_le hp), map_sum, Finset.mul_sum]
    rw [Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Polynomial.eval_monomial, laplace_monomial]
    have h1 : k + 1 = (k - j) + (j + 1) := by
      have := Finset.mem_range.1 hj
      omega
    have h2 : μ ^ (j + 1) ≠ 0 := pow_ne_zero _ hμ
    rw [h1, pow_add]
    field_simp

/-- The growth of the transform for `μ → 0`. -/
theorem tendsto_pow_mul_laplace {p : ℝ[X]} {k : ℕ} (hp : p.natDegree ≤ k) :
    Tendsto (fun μ => μ ^ (k + 1) * laplace μ p) (𝓝[>] 0) (𝓝 (p.coeff k * k.factorial)) := by
  obtain ⟨q, hq0, hq⟩ := exists_eval_eq_laplace hp
  rw [← hq0]
  refine ((q.continuous.tendsto 0).mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with μ hμ
  exact hq μ (ne_of_gt hμ)

theorem tendsto_laplace_atTop {p : ℝ[X]} (hp : 0 < p.leadingCoeff) :
    Tendsto (fun μ => laplace μ p) (𝓝[>] 0) atTop := by
  have h1 := tendsto_pow_mul_laplace (le_refl p.natDegree)
  have h2 : Tendsto (fun μ : ℝ => (μ⁻¹) ^ (p.natDegree + 1)) (𝓝[>] 0) atTop :=
    (tendsto_pow_atTop (Nat.succ_ne_zero _)).comp tendsto_inv_nhdsGT_zero
  have h3 : 0 < p.coeff p.natDegree * (p.natDegree.factorial : ℝ) :=
    mul_pos hp (Nat.cast_pos.2 (Nat.factorial_pos _))
  refine (h1.pos_mul_atTop h3 h2).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with μ hμ
  have hμ0 : μ ≠ 0 := ne_of_gt hμ
  rw [inv_pow]
  field_simp

/-- A polynomial with a positive leading coefficient is positive for large times. -/
theorem eventually_eval_pos {p : ℝ[X]} (hp : 0 < p.leadingCoeff) : ∀ᶠ t in atTop, 0 < p.eval t := by
  rcases lt_or_ge 0 p.degree with h | h
  · exact (p.tendsto_atTop_of_leadingCoeff_nonneg h hp.le).eventually_gt_atTop 0
  · rw [Polynomial.eq_C_of_degree_le_zero h, Polynomial.leadingCoeff_C] at hp
    rw [Polynomial.eq_C_of_degree_le_zero h]
    exact Eventually.of_forall fun t => by rwa [Polynomial.eval_C]

/-- A polynomial is nonnegative for large times if and only if its leading coefficient is. -/
theorem eventually_eval_nonneg_iff {p : ℝ[X]} :
    (∀ᶠ t in atTop, 0 ≤ p.eval t) ↔ 0 ≤ p.leadingCoeff := by
  constructor
  · intro h
    by_contra hlt
    have h1 : 0 < (-p).leadingCoeff := by
      rw [Polynomial.leadingCoeff_neg]
      exact neg_pos.2 (not_le.1 hlt)
    obtain ⟨t, h2, h3⟩ := (h.and (eventually_eval_pos h1)).exists
    rw [Polynomial.eval_neg] at h3
    linarith
  · intro h
    rcases h.eq_or_lt with h1 | h1
    · rw [Polynomial.leadingCoeff_eq_zero.1 h1.symm]
      exact Eventually.of_forall fun t => by rw [Polynomial.eval_zero]
    · exact (eventually_eval_pos h1).mono fun t ht => ht.le

/-- B1 for the transform: if it is bounded below at a sequence `μ → 0`, then the leading coefficient
is nonnegative. -/
theorem leadingCoeff_nonneg_of_laplace {p : ℝ[X]} {K : ℝ}
    (h : ∃ᶠ μ in 𝓝[>] (0 : ℝ), K ≤ laplace μ p) : 0 ≤ p.leadingCoeff := by
  by_contra hlt
  have h1 : 0 < (-p).leadingCoeff := by
    rw [Polynomial.leadingCoeff_neg]
    exact neg_pos.2 (not_le.1 hlt)
  obtain ⟨μ, h2, h3⟩ :=
    (h.and_eventually ((tendsto_laplace_atTop h1).eventually_gt_atTop (-K))).exists
  rw [map_neg] at h3
  linarith

/-- If the transform is bounded at a sequence `μ → 0`, then the polynomial is `0`. -/
theorem eq_zero_of_laplace {p : ℝ[X]} {K : ℝ}
    (h : ∃ᶠ μ in 𝓝[>] (0 : ℝ), |laplace μ p| ≤ K) : p = 0 := by
  have h1 : 0 ≤ p.leadingCoeff :=
    leadingCoeff_nonneg_of_laplace (K := -K) (h.mono fun μ hμ => (abs_le.1 hμ).1)
  have h2 : 0 ≤ (-p).leadingCoeff :=
    leadingCoeff_nonneg_of_laplace (K := -K) (h.mono fun μ hμ => by
      rw [map_neg]
      exact neg_le_neg (abs_le.1 hμ).2)
  rw [Polynomial.leadingCoeff_neg] at h2
  exact Polynomial.leadingCoeff_eq_zero.1 (le_antisymm (neg_nonneg.1 h2) h1)

/-- A nonzero polynomial is a power of `X` times a polynomial that does not vanish at `0`. -/
theorem exists_eq_X_pow_mul {p : ℝ[X]} (hp : p ≠ 0) :
    ∃ (k : ℕ) (q : ℝ[X]), p = Polynomial.X ^ k * q ∧ q.coeff 0 ≠ 0 := by
  obtain ⟨q, h1, h2⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp 0
  rw [Polynomial.C_0, sub_zero] at h1 h2
  exact ⟨_, q, h1, fun h => h2 (Polynomial.X_dvd_iff.2 h)⟩

/-- For small `μ > 0` a nonzero polynomial has no zero and a constant sign. -/
theorem eventually_eval_pos_or_neg {p : ℝ[X]} (hp : p ≠ 0) :
    (∀ᶠ μ in 𝓝[>] (0 : ℝ), 0 < p.eval μ) ∨ ∀ᶠ μ in 𝓝[>] (0 : ℝ), p.eval μ < 0 := by
  obtain ⟨k, q, h1, h2⟩ := exists_eq_X_pow_mul hp
  have h3 : Tendsto (fun μ => q.eval μ) (𝓝[>] 0) (𝓝 (q.eval 0)) :=
    (q.continuous.tendsto 0).mono_left nhdsWithin_le_nhds
  rw [Polynomial.coeff_zero_eq_eval_zero] at h2
  rcases lt_or_gt_of_ne h2 with h4 | h4
  · right
    filter_upwards [h3.eventually_lt_const h4, self_mem_nhdsWithin] with μ h5 hμ
    rw [h1, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
    exact mul_neg_of_pos_of_neg (pow_pos hμ k) h5
  · left
    filter_upwards [h3.eventually_const_lt h4, self_mem_nhdsWithin] with μ h5 hμ
    rw [h1, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
    exact mul_pos (pow_pos hμ k) h5

/-- For small `μ > 0` a nonzero polynomial does not vanish. -/
theorem eventually_eval_ne_zero {p : ℝ[X]} (hp : p ≠ 0) :
    ∀ᶠ μ in 𝓝[>] (0 : ℝ), p.eval μ ≠ 0 :=
  (eventually_eval_pos_or_neg hp).elim (fun h => h.mono fun _ h1 => h1.ne')
    fun h => h.mono fun _ h1 => h1.ne

/-- B1: a polynomial that is nonnegative at a sequence `μ → 0` is nonnegative for all small `μ`. -/
theorem eventually_eval_nonneg {p : ℝ[X]} (h : ∃ᶠ μ in 𝓝[>] (0 : ℝ), 0 ≤ p.eval μ) :
    ∀ᶠ μ in 𝓝[>] (0 : ℝ), 0 ≤ p.eval μ := by
  by_cases hp : p = 0
  · exact Eventually.of_forall fun μ => by rw [hp, Polynomial.eval_zero]
  rcases eventually_eval_pos_or_neg hp with h1 | h1
  · exact h1.mono fun μ hμ => hμ.le
  · obtain ⟨μ, h2, h3⟩ := (h.and_eventually h1).exists
    exact absurd h2 (not_le.2 h3)

end laplace

variable {α ι : Type*} [Fintype ι] {R : ι → Finset α} {c : α → ι → ℝ} {β : α → ℝ[X]}
  {b : ι → ℝ} {x : ι → ℝ[X]}

/-- A matrix `M` is nilpotent on the range of `P` and invertible on the range of `1 - P`, with the
inverse `S`. -/
theorem exists_nilpotent_part [DecidableEq ι] (M : Matrix ι ι ℝ) :
    ∃ (P S : Matrix ι ι ℝ) (k : ℕ), k ≤ Fintype.card ι ∧ M * S = 1 - P ∧ S * M = 1 - P ∧
      M ^ k * P = 0 ∧ P * S = 0 ∧ P * M = M * P ∧ P * P = P := by
  -- the characteristic polynomial is `X ^ k * E`, and `X ^ (k + 1)` and `E` are coprime
  obtain ⟨k, E, hE, hE0⟩ := exists_eq_X_pow_mul M.charpoly_monic.ne_zero
  have hEne : E ≠ 0 := fun h => hE0 (by rw [h, Polynomial.coeff_zero])
  have hk : k ≤ Fintype.card ι := by
    rw [← M.charpoly_natDegree_eq_dim, hE,
      Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) hEne,
      Polynomial.natDegree_X_pow]
    exact Nat.le_add_right _ _
  obtain ⟨U, V, hUV⟩ : IsCoprime (Polynomial.X ^ (k + 1) : ℝ[X]) E :=
    IsCoprime.pow_left (Polynomial.irreducible_X.coprime_iff_not_dvd.2 fun h =>
      hE0 (Polynomial.X_dvd_iff.1 h))
  have h0 : Polynomial.aeval M (Polynomial.X ^ k * E) = 0 := by
    rw [← hE]
    exact M.aeval_self_charpoly
  have hMS : M * Polynomial.aeval M (U * Polynomial.X ^ k) = 1 - Polynomial.aeval M (V * E) := by
    have h1 : (Polynomial.X * (U * Polynomial.X ^ k) : ℝ[X]) = 1 - V * E := by
      rw [← hUV]
      ring
    have h2 := congrArg (Polynomial.aeval M) h1
    rwa [map_mul, Polynomial.aeval_X, map_sub, map_one] at h2
  have hSM : Polynomial.aeval M (U * Polynomial.X ^ k) * M = 1 - Polynomial.aeval M (V * E) := by
    have h1 : (U * Polynomial.X ^ k * Polynomial.X : ℝ[X]) = 1 - V * E := by
      rw [← hUV]
      ring
    have h2 := congrArg (Polynomial.aeval M) h1
    rwa [map_mul, Polynomial.aeval_X, map_sub, map_one] at h2
  have hPS : Polynomial.aeval M (V * E) * Polynomial.aeval M (U * Polynomial.X ^ k) = 0 := by
    have h1 : (V * E * (U * Polynomial.X ^ k) : ℝ[X]) = V * U * (Polynomial.X ^ k * E) := by ring
    rw [← map_mul, h1, map_mul, h0, mul_zero]
  have hPM : Polynomial.aeval M (V * E) * M = M * Polynomial.aeval M (V * E) := by
    have h1 := congrArg (Polynomial.aeval M) (mul_comm (V * E) Polynomial.X)
    rwa [map_mul _ (V * E) Polynomial.X, map_mul _ Polynomial.X (V * E), Polynomial.aeval_X] at h1
  refine ⟨_, _, k, hk, hMS, hSM, ?_, hPS, hPM, ?_⟩
  · have h1 : (Polynomial.X ^ k * (V * E) : ℝ[X]) = V * (Polynomial.X ^ k * E) := by ring
    have h2 := congrArg (Polynomial.aeval M) h1
    rwa [map_mul _ (Polynomial.X ^ k) (V * E), map_pow, Polynomial.aeval_X,
      map_mul _ V (Polynomial.X ^ k * E), h0, mul_zero] at h2
  · have h1 : Polynomial.aeval M (V * E) * (M * Polynomial.aeval M (U * Polynomial.X ^ k)) = 0 := by
      rw [← mul_assoc, hPM, mul_assoc, hPS, mul_zero]
    rw [hMS, mul_sub, mul_one] at h1
    exact (sub_eq_zero.1 h1).symm

/-- The solution of `v (j + 1) = M v j + B j` on the invertible part. The sequence `B` is `0` from
`N` on. -/
theorem exists_invertible_part [DecidableEq ι] {M P S : Matrix ι ι ℝ} (hMS : M * S = 1 - P)
    (hPS : P * S = 0) (N : ℕ) : ∀ B : ℕ → ι → ℝ, (∀ j, N ≤ j → B j = 0) →
      ∃ r : ℕ → ι → ℝ, (∀ j, r (j + 1) = M.mulVec (r j) + (B j - P.mulVec (B j))) ∧
        (∀ j, N ≤ j → r j = 0) ∧ P.mulVec (r 0) = 0 := by
  induction N with
  | zero =>
    intro B hB
    refine ⟨fun _ => 0, fun j => ?_, fun _ _ => rfl, Matrix.mulVec_zero _⟩
    rw [hB j (Nat.zero_le j), Matrix.mulVec_zero, Matrix.mulVec_zero, sub_zero, add_zero]
  | succ N ih =>
    intro B hB
    obtain ⟨r, h1, h2, h3⟩ := ih (fun j => B (j + 1)) fun j hj => hB _ (Nat.succ_le_succ hj)
    refine ⟨fun j => Nat.casesOn j (S.mulVec (r 0 - B 0)) r, fun j => ?_, fun j hj => ?_, ?_⟩
    · cases j with
      | zero =>
        show r 0 = M.mulVec (S.mulVec (r 0 - B 0)) + (B 0 - P.mulVec (B 0))
        rw [Matrix.mulVec_mulVec, hMS, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_sub, h3]
        abel
      | succ j => exact h1 j
    · cases j with
      | zero => exact absurd hj (Nat.not_succ_le_zero N)
      | succ j => exact h2 j (Nat.le_of_succ_le_succ hj)
    · show P.mulVec (S.mulVec (r 0 - B 0)) = 0
      rw [Matrix.mulVec_mulVec, hPS, Matrix.zero_mulVec]

/-- The solution of `v (j + 1) = M v j + P B j` with the initial value `P b`, on the nilpotent
part. -/
theorem exists_nilpotent_solution [DecidableEq ι] {M P : Matrix ι ι ℝ} {k N : ℕ}
    (hMP : M ^ k * P = 0) (hPM : P * M = M * P) (hPP : P * P = P) (b : ι → ℝ) {B : ℕ → ι → ℝ}
    (hB : ∀ j, N ≤ j → B j = 0) :
    ∃ v : ℕ → ι → ℝ, v 0 = P.mulVec b ∧ (∀ j, v (j + 1) = M.mulVec (v j) + P.mulVec (B j)) ∧
      ∀ j, N + k ≤ j → v j = 0 := by
  obtain ⟨v, h0, h1⟩ : ∃ v : ℕ → ι → ℝ, v 0 = P.mulVec b ∧
      ∀ j, v (j + 1) = M.mulVec (v j) + P.mulVec (B j) :=
    ⟨fun j => Nat.rec (P.mulVec b) (fun j u => M.mulVec u + P.mulVec (B j)) j, rfl, fun _ => rfl⟩
  have h2 : ∀ j, P.mulVec (v j) = v j := fun j => by
    induction j with
    | zero => rw [h0, Matrix.mulVec_mulVec, hPP]
    | succ j ih =>
      rw [h1, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hPM, hPP,
        ← Matrix.mulVec_mulVec, ih]
  have h3 : ∀ i, v (N + i) = (M ^ i).mulVec (v N) := fun i => by
    induction i with
    | zero => rw [pow_zero, Matrix.one_mulVec, Nat.add_zero]
    | succ i ih =>
      rw [← Nat.add_assoc, h1, ih, hB _ (Nat.le_add_right N i), Matrix.mulVec_zero, add_zero,
        Matrix.mulVec_mulVec, ← pow_succ']
  refine ⟨v, h0, h1, fun j hj => ?_⟩
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [Nat.add_assoc, h3, ← h2 N, Matrix.mulVec_mulVec, pow_add, (Commute.pow_pow_self M k i).eq,
    mul_assoc, hMP, mul_zero, Matrix.zero_mulVec]

/-- A solution of `μ z = M z + q` with `P q = 0` stays bounded for `μ → 0`. -/
theorem exists_bound_of_mulVec_eq_zero [DecidableEq ι] {M P S : Matrix ι ι ℝ} {k : ℕ}
    (hSM : S * M = 1 - P) (hMP : M ^ k * P = 0) (hPM : P * M = M * P) {q : ι → ℝ}
    (hq : P.mulVec q = 0) :
    ∃ K : ℝ, ∀ᶠ μ in 𝓝[>] (0 : ℝ), ∀ z : ι → ℝ, μ • z = M.mulVec z + q → ∀ i, |z i| ≤ K := by
  -- a bound for `S`
  obtain ⟨s, hs0, hs⟩ : ∃ s : ℝ, 0 < s ∧ ∀ z : ι → ℝ, ‖S.mulVec z‖ ≤ s * ‖z‖ := by
    refine ⟨∑ i, ∑ j, |S i j| + 1, by positivity, fun z => ?_⟩
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    have h1 : ‖S.mulVec z i‖ ≤ ∑ j, |S i j| * ‖z‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm z j) (abs_nonneg _)
    have h2 : ∑ j, |S i j| ≤ ∑ i, ∑ j, |S i j| :=
      Finset.single_le_sum (f := fun i => ∑ j, |S i j|)
        (fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _) (Finset.mem_univ i)
    rw [← Finset.sum_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg z))
  refine ⟨2 * ‖S.mulVec q‖, ?_⟩
  have h1 : ∀ᶠ μ in 𝓝[>] (0 : ℝ), μ < 1 / (2 * s) :=
    (eventually_lt_nhds (by positivity)).filter_mono nhdsWithin_le_nhds
  filter_upwards [h1, self_mem_nhdsWithin] with μ hμs hμ z hz i
  have hμ0 : (0 : ℝ) < μ := hμ
  -- the nilpotent part of `z` is `0`
  have h2 : ∀ n : ℕ, μ ^ n • P.mulVec z = (M ^ n * P).mulVec z := fun n => by
    induction n with
    | zero => rw [pow_zero, one_smul, pow_zero, one_mul]
    | succ n ih =>
      have h3 : μ • P.mulVec z = M.mulVec (P.mulVec z) := by
        rw [← Matrix.mulVec_smul, hz, Matrix.mulVec_add, hq, add_zero, Matrix.mulVec_mulVec, hPM,
          ← Matrix.mulVec_mulVec]
      rw [pow_succ, mul_smul, h3, ← Matrix.mulVec_smul, ih, Matrix.mulVec_mulVec, ← mul_assoc,
        ← pow_succ']
  have h3 : P.mulVec z = 0 := by
    have h4 := h2 k
    rw [hMP, Matrix.zero_mulVec] at h4
    exact (smul_eq_zero.1 h4).resolve_left (pow_ne_zero _ hμ0.ne')
  -- so `z = S (μ z - q)`
  have h4 : z = μ • S.mulVec z - S.mulVec q := by
    have h5 : S.mulVec (M.mulVec z) = z := by
      rw [Matrix.mulVec_mulVec, hSM, Matrix.sub_mulVec, Matrix.one_mulVec, h3, sub_zero]
    have h6 : M.mulVec z = μ • z - q := by rw [hz, add_sub_cancel_right]
    rw [← Matrix.mulVec_smul, ← Matrix.mulVec_sub, ← h6, h5]
  have h5 : ‖z‖ ≤ μ * (s * ‖z‖) + ‖S.mulVec q‖ := by
    calc ‖z‖ = ‖μ • S.mulVec z - S.mulVec q‖ := by rw [← h4]
      _ ≤ ‖μ • S.mulVec z‖ + ‖S.mulVec q‖ := norm_sub_le _ _
      _ ≤ μ * (s * ‖z‖) + ‖S.mulVec q‖ := by
        rw [norm_smul, Real.norm_of_nonneg hμ0.le]
        exact add_le_add_left (mul_le_mul_of_nonneg_left (hs z) hμ0.le) _
  have h6 : μ * s ≤ 1 / 2 := by
    have h7 := mul_lt_mul_of_pos_right hμs hs0
    have h8 : 1 / (2 * s) * s = 1 / 2 := by field_simp
    linarith
  have h7 := mul_le_mul_of_nonneg_right h6 (norm_nonneg z)
  have h8 : |z i| ≤ ‖z‖ := norm_le_pi_norm z i
  nlinarith

/-- B2: the linear case. No signs are assumed. -/
theorem exists_linear_polySolution (A : ι → ι → ℝ) (β : ι → ℝ[X]) (b : ι → ℝ) :
    ∃ x : ι → ℝ[X],
      (∀ i, (x i).derivative = ∑ j, Polynomial.C (A i j) * x j + β i) ∧
      ((∀ i, β i = 0) → ∀ i, (x i).natDegree < Fintype.card ι) ∧
      ∃ K : ℝ, ∀ᶠ μ in 𝓝[>] (0 : ℝ), ∀ y : ι → ℝ,
        (∀ i, μ * y i = ∑ j, A i j * y j + laplace μ (β i) + b i) →
          ∀ i, |y i - laplace μ (x i)| ≤ K := by
  classical
  obtain ⟨P, S, k, hk, hMS, hSM, hMP, hPS, hPM, hPP⟩ := exists_nilpotent_part (Matrix.of A)
  have hA : ∀ (u : ι → ℝ) (i : ι), (Matrix.of A).mulVec u i = ∑ j, A i j * u j := fun _ _ => rfl
  -- the derivatives `B j` of `β` at `0`; they vanish from `N` on
  obtain ⟨B, hBdef⟩ : ∃ B : ℕ → ι → ℝ, ∀ j i, B j i = (j.factorial : ℝ) * (β i).coeff j :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨N, hN, hN0⟩ : ∃ N : ℕ, (∀ j, N ≤ j → B j = 0) ∧ ((∀ i, β i = 0) → N = 0) := by
    by_cases h0 : ∀ i, β i = 0
    · refine ⟨0, fun j _ => funext fun i => ?_, fun _ => rfl⟩
      rw [hBdef, h0 i, Polynomial.coeff_zero, mul_zero]
      rfl
    · refine ⟨∑ i, (β i).natDegree + 1, fun j hj => funext fun i => ?_, fun h => absurd h h0⟩
      have h1 : (β i).natDegree ≤ ∑ i, (β i).natDegree :=
        Finset.single_le_sum (f := fun i => (β i).natDegree) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ i)
      rw [hBdef, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
      rfl
  obtain ⟨r, hr1, hr2, hr3⟩ := exists_invertible_part hMS hPS N B hN
  obtain ⟨n, hn0, hn1, hn2⟩ := exists_nilpotent_solution hMP hPM hPP b hN
  -- the derivatives `v j` of the solution at `0`
  obtain ⟨v, hv⟩ : ∃ v : ℕ → ι → ℝ, ∀ j, v j = n j + r j := ⟨_, fun _ => rfl⟩
  have hv1 : ∀ j i, v (j + 1) i = ∑ l, A i l * v j l + B j i := fun j i => by
    have h1 : v (j + 1) = (Matrix.of A).mulVec (v j) + B j := by
      rw [hv, hv, hn1, hr1, Matrix.mulVec_add]
      abel
    rw [h1, ← hA]
    rfl
  have hv2 : ∀ j, N + k ≤ j → v j = 0 := fun j hj => by
    rw [hv, hn2 j hj, hr2 j (le_trans (Nat.le_add_right N k) hj), add_zero]
  obtain ⟨x, hx⟩ : ∃ x : ι → ℝ[X], ∀ i j, (x i).coeff j = v j i / (j.factorial : ℝ) := by
    refine ⟨fun i => ∑ j ∈ Finset.range (N + k), Polynomial.monomial j (v j i / (j.factorial : ℝ)),
      fun i j => ?_⟩
    rw [Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
    split_ifs with h1
    · rfl
    · rw [hv2 j (not_lt.1 h1)]
      exact (zero_div _).symm
  have hder : ∀ i, (x i).derivative = ∑ j, Polynomial.C (A i j) * x j + β i := fun i => by
    ext j
    have h1 : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero j)
    have h2 : ((j : ℝ) + 1) ≠ 0 := by positivity
    rw [Polynomial.coeff_derivative, hx, hv1, hBdef, Polynomial.coeff_add,
      Polynomial.finsetSum_coeff, Nat.factorial_succ]
    simp only [Polynomial.coeff_C_mul, hx]
    push_cast
    have h3 : ∑ l, A i l * (v j l / (j.factorial : ℝ)) =
        (∑ l, A i l * v j l) / (j.factorial : ℝ) := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun l _ => (mul_div_assoc _ _ _).symm
    rw [h3]
    field_simp
  refine ⟨x, hder, fun h0 i => ?_, ?_⟩
  · -- without forcing `v j = 0` for `j ≥ k`
    have h1 : 0 < Fintype.card ι := Fintype.card_pos_iff.2 ⟨i⟩
    by_contra hlt
    have h2 : (x i).coeff (x i).natDegree = 0 := by
      rw [hx, hv2 _ (by rw [hN0 h0]; omega)]
      exact zero_div _
    rw [Polynomial.leadingCoeff_eq_zero.1 h2, Polynomial.natDegree_zero] at hlt
    exact hlt h1
  · obtain ⟨K, hK⟩ := exists_bound_of_mulVec_eq_zero (q := b - v 0) hSM hMP hPM (by
      rw [hv, hn0, Matrix.mulVec_sub, Matrix.mulVec_add, hr3, Matrix.mulVec_mulVec, hPP, add_zero,
        sub_self])
    refine ⟨K, ?_⟩
    filter_upwards [hK, self_mem_nhdsWithin] with μ h1 hμ y hy
    refine h1 (fun i => y i - laplace μ (x i)) (funext fun i => ?_)
    have h2 := laplace_derivative (ne_of_gt hμ) (x i)
    rw [hder i, map_add, map_sum, ← Polynomial.coeff_zero_eq_eval_zero, hx, Nat.factorial_zero,
      Nat.cast_one, div_one] at h2
    have h3 : ∀ j, laplace μ (Polynomial.C (A i j) * x j) = A i j * laplace μ (x j) := fun j => by
      rw [← Polynomial.smul_eq_C_mul, map_smul, smul_eq_mul]
    simp only [h3] at h2
    show μ * (y i - laplace μ (x i)) =
      ∑ j, A i j * (y j - laplace μ (x j)) + (b i - v 0 i)
    have h4 : ∑ j, A i j * (y j - laplace μ (x j)) =
        ∑ j, A i j * y j - ∑ j, A i j * laplace μ (x j) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => mul_sub _ _ _
    rw [h4, mul_sub, hy i]
    linarith

/-- For small `μ > 0` the function `f` is a quotient of two polynomials. -/
def IsRational (f : ℝ → ℝ) : Prop :=
  ∃ p q : ℝ[X], q ≠ 0 ∧ ∀ᶠ μ in 𝓝[>] (0 : ℝ), q.eval μ * f μ = p.eval μ

theorem IsRational.add {f g : ℝ → ℝ} (hf : IsRational f) (hg : IsRational g) :
    IsRational fun μ => f μ + g μ := by
  obtain ⟨p, q, hq, h1⟩ := hf
  obtain ⟨p', q', hq', h2⟩ := hg
  refine ⟨p * q' + p' * q, q * q', mul_ne_zero hq hq', ?_⟩
  filter_upwards [h1, h2] with μ h3 h4
  rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_mul, ← h3,
    ← h4]
  ring

theorem IsRational.mul {f g : ℝ → ℝ} (hf : IsRational f) (hg : IsRational g) :
    IsRational fun μ => f μ * g μ := by
  obtain ⟨p, q, hq, h1⟩ := hf
  obtain ⟨p', q', hq', h2⟩ := hg
  refine ⟨p * p', q * q', mul_ne_zero hq hq', ?_⟩
  filter_upwards [h1, h2] with μ h3 h4
  rw [Polynomial.eval_mul, Polynomial.eval_mul, ← h3, ← h4]
  ring

theorem isRational_eval (p : ℝ[X]) : IsRational fun μ => p.eval μ :=
  ⟨p, 1, one_ne_zero, Eventually.of_forall fun μ => by rw [Polynomial.eval_one, one_mul]⟩

theorem isRational_const (a : ℝ) : IsRational fun _ => a := by
  simpa only [Polynomial.eval_C] using isRational_eval (Polynomial.C a)

theorem IsRational.sum {κ : Type*} (s : Finset κ) {f : κ → ℝ → ℝ} (hf : ∀ j, IsRational (f j)) :
    IsRational fun μ => ∑ j ∈ s, f j μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, 1, one_ne_zero, Eventually.of_forall fun μ => ?_⟩
    simp only [Finset.sum_empty, mul_zero, Polynomial.eval_zero]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a).add ih

theorem isRational_laplace (p : ℝ[X]) : IsRational fun μ => laplace μ p := by
  obtain ⟨q, -, hq⟩ := exists_eval_eq_laplace (le_refl p.natDegree)
  refine ⟨q, Polynomial.X ^ (p.natDegree + 1), pow_ne_zero _ Polynomial.X_ne_zero, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with μ hμ
  rw [Polynomial.eval_pow, Polynomial.eval_X, hq μ (ne_of_gt hμ)]

/-- A rational function that is nonnegative at a sequence `μ → 0` is nonnegative for small `μ`. -/
theorem IsRational.eventually_nonneg {f : ℝ → ℝ} (hf : IsRational f)
    (h : ∃ᶠ μ in 𝓝[>] (0 : ℝ), 0 ≤ f μ) : ∀ᶠ μ in 𝓝[>] (0 : ℝ), 0 ≤ f μ := by
  obtain ⟨p, q, hq, h1⟩ := hf
  have h2 : ∀ᶠ μ in 𝓝[>] (0 : ℝ), (q * p).eval μ = q.eval μ ^ 2 * f μ := by
    filter_upwards [h1] with μ h3
    rw [Polynomial.eval_mul, ← h3]
    ring
  have h3 : ∃ᶠ μ in 𝓝[>] (0 : ℝ), 0 ≤ (q * p).eval μ :=
    (h.and_eventually h2).mono fun μ hμ => by
      rw [hμ.2]
      exact mul_nonneg (sq_nonneg _) hμ.1
  filter_upwards [h2, eventually_eval_nonneg h3, eventually_eval_ne_zero hq] with μ h5 h6 h7
  rw [h5] at h6
  exact (mul_nonneg_iff_of_pos_left (by positivity)).1 h6

/-- For small `μ` the equation `μ y = A y + laplace μ β + b` has exactly one solution, and the
solution is a rational function of `μ`. -/
theorem exists_rational_solution (A : ι → ι → ℝ) (β : ι → ℝ[X]) (b : ι → ℝ) :
    ∃ u : ℝ → ι → ℝ, (∀ i, IsRational fun μ => u μ i) ∧ ∀ᶠ μ in 𝓝[>] (0 : ℝ), ∀ y : ι → ℝ,
      (∀ i, μ * y i = ∑ j, A i j * y j + laplace μ (β i) + b i) ↔ y = u μ := by
  classical
  -- `G` is the adjugate of `μ - A`, and `D` is its determinant
  obtain ⟨M, hM⟩ : ∃ M : Matrix ι ι ℝ, M = Matrix.of A := ⟨_, rfl⟩
  have hG : ∀ (μ : ℝ) (i j : ι), (M.charmatrix.adjugate i j).eval μ =
      (Matrix.scalar ι μ - M).adjugate i j := fun μ i j => by
    have h1 := RingHom.map_adjugate (Polynomial.evalRingHom μ) M.charmatrix
    have h2 : (Polynomial.evalRingHom μ).mapMatrix M.charmatrix = Matrix.scalar ι μ - M := by
      ext i j
      rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.charmatrix_apply, Matrix.sub_apply,
        Matrix.scalar_apply, Polynomial.coe_evalRingHom, Polynomial.eval_sub, Polynomial.eval_C]
      rcases eq_or_ne i j with rfl | hij
      · rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, Polynomial.eval_X]
      · rw [Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ hij, Polynomial.eval_zero]
    rw [h2] at h1
    rw [← h1]
    rfl
  have hD : ∀ μ : ℝ, M.charpoly.eval μ = (Matrix.scalar ι μ - M).det := M.eval_charpoly
  have heq : ∀ (μ : ℝ) (y : ι → ℝ), (∀ i, μ * y i = ∑ j, A i j * y j + laplace μ (β i) + b i) ↔
      (Matrix.scalar ι μ - M).mulVec y = fun i => laplace μ (β i) + b i := fun μ y => by
    have h1 : ∀ i, (Matrix.scalar ι μ - M).mulVec y i = μ * y i - ∑ j, A i j * y j := fun i => by
      rw [Matrix.sub_mulVec, Pi.sub_apply, Matrix.scalar_apply, Matrix.mulVec_diagonal, hM]
      rfl
    constructor
    · intro h
      funext i
      rw [h1, h i]
      ring
    · intro h i
      have h2 := congrFun h i
      rw [h1] at h2
      linarith
  refine ⟨fun μ i => (M.charpoly.eval μ)⁻¹ *
    ∑ j, (M.charmatrix.adjugate i j).eval μ * (laplace μ (β j) + b j), fun i => ?_, ?_⟩
  · -- the solution is rational
    have h1 : IsRational fun μ => (M.charpoly.eval μ)⁻¹ := by
      refine ⟨1, M.charpoly, M.charpoly_monic.ne_zero, ?_⟩
      filter_upwards [eventually_eval_ne_zero M.charpoly_monic.ne_zero] with μ hμ
      rw [mul_inv_cancel₀ hμ, Polynomial.eval_one]
    exact h1.mul (IsRational.sum _ fun j => (isRational_eval _).mul
      ((isRational_laplace (β j)).add (isRational_const (b j))))
  · filter_upwards [eventually_eval_ne_zero M.charpoly_monic.ne_zero] with μ hμ y
    have h1 : ∀ i, ∑ j, (M.charmatrix.adjugate i j).eval μ * (laplace μ (β j) + b j) =
        (Matrix.scalar ι μ - M).adjugate.mulVec (fun i => laplace μ (β i) + b i) i := fun i =>
      Finset.sum_congr rfl fun j _ => by rw [hG]
    rw [heq]
    simp only [h1]
    constructor
    · intro h
      funext i
      rw [← h, Matrix.mulVec_mulVec, Matrix.adjugate_mul, ← hD, Matrix.smul_mulVec,
        Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ hμ]
    · intro h
      have h2 : y = (M.charpoly.eval μ)⁻¹ •
          (Matrix.scalar ι μ - M).adjugate.mulVec (fun i => laplace μ (β i) + b i) := h
      rw [h2, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_adjugate, ← hD,
        Matrix.smul_mulVec, Matrix.one_mulVec, inv_smul_smul₀ hμ]

/-- `x` is a vector of polynomials. For large times it is nonnegative and solves
`x' = forced R c (β t) x`. -/
structure IsPolySolution (R : ι → Finset α) (c : α → ι → ℝ) (β : α → ℝ[X]) (x : ι → ℝ[X]) :
    Prop where
  nonneg : ∀ᶠ t in atTop, ∀ i, 0 ≤ (x i).eval t
  deriv : ∀ᶠ t in atTop, ∀ i,
    (x i).derivative.eval t = forced R c (fun a => (β a).eval t) (fun j => (x j).eval t) i

/-- The Laplace transform of `x` is the principal part at `μ = 0` of the positive solution `y` of
`μ y = forced y + b`: the difference stays bounded for `μ → 0`. The forcing in this equation is the
Laplace transform of `β`. -/
def IsPrincipalPart (R : ι → Finset α) (c : α → ι → ℝ) (β : α → ℝ[X]) (b : ι → ℝ)
    (x : ι → ℝ[X]) : Prop :=
  ∃ K : ℝ, ∀ᶠ μ in 𝓝[>] (0 : ℝ), ∀ y : ι → ℝ,
    IsResolvent R c (fun a => laplace μ (β a)) b μ y → ∀ i, |y i - laplace μ (x i)| ≤ K

/-- For small `μ` the transform of the forcing is nonnegative. -/
theorem eventually_laplace_nonneg (hβ : ∀ i, ∀ a ∈ R i, ∀ᶠ t in atTop, 0 ≤ (β a).eval t) :
    ∀ᶠ μ in 𝓝[>] (0 : ℝ), ∀ i, ∀ a ∈ R i, 0 ≤ laplace μ (β a) := by
  refine eventually_all.2 fun i => (eventually_all_finset (R i)).2 fun a ha => ?_
  rcases (eventually_eval_nonneg_iff.1 (hβ i a ha)).eq_or_lt with h1 | h1
  · rw [Polynomial.leadingCoeff_eq_zero.1 h1.symm]
    exact Eventually.of_forall fun μ => (map_zero _).ge
  · exact (tendsto_laplace_atTop h1).eventually_ge_atTop 0

/-- For small `μ` the resolvent equation has a positive solution. -/
theorem eventually_exists_resolvent (h : IsCoopRows R c) (hμ : ∀ μ : ℝ, 0 < μ → IsGood R c μ)
    (hβ : ∀ i, ∀ a ∈ R i, ∀ᶠ t in atTop, 0 ≤ (β a).eval t) (hb : ∀ i, 0 < b i) :
    ∀ᶠ μ in 𝓝[>] (0 : ℝ), ∃ y : ι → ℝ, IsResolvent R c (fun a => laplace μ (β a)) b μ y := by
  filter_upwards [eventually_laplace_nonneg hβ, self_mem_nhdsWithin] with μ h1 hμ0
  exact exists_resolvent h (hμ μ hμ0) h1 hb

/-- One choice of rows is minimal at the solution of the resolvent equation for all small `μ`. -/
theorem exists_minimal_choice (h : IsCoopRows R c) (hμ : ∀ μ : ℝ, 0 < μ → IsGood R c μ)
    (hβ : ∀ i, ∀ a ∈ R i, ∀ᶠ t in atTop, 0 ≤ (β a).eval t) (hb : ∀ i, 0 < b i) :
    ∃ σ : ι → α, (∀ i, σ i ∈ R i) ∧ ∀ᶠ μ in 𝓝[>] (0 : ℝ), ∀ y : ι → ℝ,
      IsResolvent R c (fun a => laplace μ (β a)) b μ y →
        ∀ i, μ * y i = ∑ j, c (σ i) j * y j + laplace μ (β (σ i)) + b i := by
  -- one choice is minimal at a sequence `μ → 0`, because there are finitely many
  obtain ⟨σ, hσ⟩ : ∃ σ : ∀ i, {a // a ∈ R i}, ∃ᶠ μ in 𝓝[>] (0 : ℝ), ∃ y : ι → ℝ,
      IsResolvent R c (fun a => laplace μ (β a)) b μ y ∧
        ∀ i, μ * y i = ∑ j, c (σ i).1 j * y j + laplace μ (β (σ i).1) + b i := by
    by_contra hcon
    have h1 := eventually_all.2 fun σ => not_frequently.1 (not_exists.1 hcon σ)
    obtain ⟨μ, h2, y, hy⟩ := (h1.and (eventually_exists_resolvent h hμ hβ hb)).exists
    choose τ hτ h3 using exists_forced_eq h (fun a => laplace μ (β a)) y
    exact h2 (fun i => ⟨τ i, hτ i⟩) ⟨y, hy, fun i => by rw [hy.eq i, h3 i]⟩
  -- the solution `u` for this choice
  obtain ⟨u, hu, hsol⟩ :=
    exists_rational_solution (fun i => c (σ i).1) (fun i => β (σ i).1) b
  have hfreq : ∃ᶠ μ in 𝓝[>] (0 : ℝ), IsResolvent R c (fun a => laplace μ (β a)) b μ (u μ) ∧
      ∀ i, μ * u μ i = ∑ j, c (σ i).1 j * u μ j + laplace μ (β (σ i).1) + b i :=
    (hσ.and_eventually hsol).mono fun μ hμ' => by
      obtain ⟨⟨y, hy, h1⟩, h2⟩ := hμ'
      rw [← (h2 y).1 h1]
      exact ⟨hy, h1⟩
  -- by B1 it is nonnegative for all small `μ`, and the choice stays minimal
  have h1 : ∀ᶠ μ in 𝓝[>] (0 : ℝ), ∀ i, 0 ≤ u μ i := eventually_all.2 fun i =>
    (hu i).eventually_nonneg (hfreq.mono fun μ hμ' => (hμ'.1.pos i).le)
  have h2 : ∀ᶠ μ in 𝓝[>] (0 : ℝ), ∀ i, ∀ a ∈ R i,
      ∑ j, c (σ i).1 j * u μ j + laplace μ (β (σ i).1) ≤ ∑ j, c a j * u μ j + laplace μ (β a) := by
    refine eventually_all.2 fun i => (eventually_all_finset (R i)).2 fun a ha => ?_
    have hr : ∀ a, IsRational fun μ => ∑ j, c a j * u μ j + laplace μ (β a) := fun a =>
      (IsRational.sum _ fun j => (isRational_const (c a j)).mul (hu j)).add (isRational_laplace _)
    have h3 := (hr a).add ((isRational_const (-1)).mul (hr (σ i).1))
    have h4 := h3.eventually_nonneg (hfreq.mono fun μ hμ' => by
      have h5 := forced_le (c := c) (β := fun a => laplace μ (β a)) ha (u μ)
      have h6 := hμ'.1.eq i
      have h7 := hμ'.2 i
      linarith)
    filter_upwards [h4] with μ h5
    linarith
  refine ⟨fun i => (σ i).1, fun i => (σ i).2, ?_⟩
  filter_upwards [h1, h2, hsol, eventually_laplace_nonneg hβ] with μ h3 h4 h5 h6 y hy
  have h7 := (h5 (u μ)).2 rfl
  -- so `u μ` solves the resolvent equation
  have h8 : ∀ i, forced R c (fun a => laplace μ (β a)) (u μ) i =
      ∑ j, c (σ i).1 j * u μ j + laplace μ (β (σ i).1) := fun i => by
    refine le_antisymm (forced_le (σ i).2 _) ?_
    obtain ⟨a, ha, h9⟩ := exists_forced_eq h (fun a => laplace μ (β a)) (u μ) i
    rw [h9]
    exact h4 i a ha
  have h9 : IsResolvent R c (fun a => laplace μ (β a)) b μ (u μ) := by
    refine ⟨fun i => (h3 i).lt_of_ne fun h10 => ?_, fun i => by rw [h8 i, h7 i]⟩
    have h11 : 0 ≤ ∑ j, c (σ i).1 j * u μ j := Finset.sum_nonneg fun j _ => by
      rcases eq_or_ne j i with hj | hj
      · rw [hj, ← h10, mul_zero]
      · exact mul_nonneg (h.offdiag i _ (σ i).2 j hj) (h3 j)
    have h12 := h7 i
    rw [← h10, mul_zero] at h12
    have h13 := h6 i _ (σ i).2
    have h14 := hb i
    linarith
  rw [hy.unique h h6 hb h9]
  exact h7

/-- The main theorem of this file, together with the bound for the degrees. -/
theorem exists_polySolution_aux (h : IsCoopRows R c) (hμ : ∀ μ : ℝ, 0 < μ → IsGood R c μ)
    (hβ : ∀ i, ∀ a ∈ R i, ∀ᶠ t in atTop, 0 ≤ (β a).eval t) (hb : ∀ i, 0 < b i) :
    ∃ x : ι → ℝ[X], IsPolySolution R c β x ∧ IsPrincipalPart R c β b x ∧
      ((∀ a, β a = 0) → ∀ i, (x i).natDegree < Fintype.card ι) := by
  obtain ⟨σ, hσ, h1⟩ := exists_minimal_choice h hμ hβ hb
  obtain ⟨x, hder, hdeg, K, hK⟩ :=
    exists_linear_polySolution (fun i => c (σ i)) (fun i => β (σ i)) b
  have hprin : ∀ᶠ μ in 𝓝[>] (0 : ℝ), ∀ y : ι → ℝ,
      IsResolvent R c (fun a => laplace μ (β a)) b μ y → ∀ i, |y i - laplace μ (x i)| ≤ K := by
    filter_upwards [h1, hK] with μ h2 h3 y hy
    exact h3 y (h2 y hy)
  have hex := (((eventually_exists_resolvent h hμ hβ hb).and hprin).and h1).frequently
  -- the transform of `x` is bounded below, and so is that of the difference of two rows
  have hnonneg : ∀ i, 0 ≤ (x i).leadingCoeff := fun i =>
    leadingCoeff_nonneg_of_laplace (K := -K) (hex.mono fun μ hμ' => by
      obtain ⟨⟨⟨y, hy⟩, h2⟩, -⟩ := hμ'
      have h3 := (abs_le.1 (h2 y hy i)).2
      have h4 := hy.pos i
      linarith)
  have hrow : ∀ i, ∀ a ∈ R i,
      0 ≤ (∑ j, Polynomial.C (c a j) * x j + β a - (x i).derivative).leadingCoeff := by
    intro i a ha
    refine leadingCoeff_nonneg_of_laplace (K := -∑ j, |c a j - c (σ i) j| * K)
      (hex.mono fun μ hμ' => ?_)
    obtain ⟨⟨⟨y, hy⟩, h2⟩, h3⟩ := hμ'
    have hC : ∀ (r : ℝ) (p : ℝ[X]), laplace μ (Polynomial.C r * p) = r * laplace μ p :=
      fun r p => by rw [← Polynomial.smul_eq_C_mul, map_smul, smul_eq_mul]
    rw [hder i, map_sub, map_add, map_add, map_sum, map_sum]
    simp only [hC]
    have h4 : ∑ j, (c a j - c (σ i) j) * (y j - laplace μ (x j)) ≤
        ∑ j, |c a j - c (σ i) j| * K := Finset.sum_le_sum fun j _ =>
      (le_abs_self _).trans (by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (h2 y hy j) (abs_nonneg _))
    have h5 : ∑ j, (c a j - c (σ i) j) * (y j - laplace μ (x j)) =
        (∑ j, c a j * y j - ∑ j, c (σ i) j * y j) -
          (∑ j, c a j * laplace μ (x j) - ∑ j, c (σ i) j * laplace μ (x j)) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have h6 := forced_le (c := c) (β := fun a => laplace μ (β a)) ha y
    have h7 := hy.eq i
    have h8 := h3 y hy i
    linarith
  refine ⟨x, ⟨eventually_all.2 fun i => eventually_eval_nonneg_iff.2 (hnonneg i), ?_⟩, ⟨K, hprin⟩,
    fun h0 => hdeg fun i => h0 _⟩
  have h2 : ∀ᶠ t in atTop, ∀ i, ∀ a ∈ R i,
      0 ≤ (∑ j, Polynomial.C (c a j) * x j + β a - (x i).derivative).eval t :=
    eventually_all.2 fun i => (eventually_all_finset (R i)).2 fun a ha =>
      eventually_eval_nonneg_iff.2 (hrow i a ha)
  filter_upwards [h2] with t h3 i
  have h4 : ∀ a, (∑ j, Polynomial.C (c a j) * x j + β a).eval t =
      ∑ j, c a j * (x j).eval t + (β a).eval t := fun a => by
    rw [Polynomial.eval_add, Polynomial.eval_finsetSum]
    simp only [Polynomial.eval_mul, Polynomial.eval_C]
  refine le_antisymm ?_ ?_
  · obtain ⟨a, ha, h5⟩ := exists_forced_eq h (fun a => (β a).eval t) (fun j => (x j).eval t) i
    have h6 := h3 i a ha
    rw [Polynomial.eval_sub, h4] at h6
    rw [h5]
    linarith
  · have h5 := forced_le (c := c) (β := fun a => (β a).eval t) (hσ i) fun j => (x j).eval t
    rw [hder i, h4]
    exact h5

/-- B3, B5: the polynomial solution. -/
theorem exists_polySolution (h : IsCoopRows R c) (hμ : ∀ μ : ℝ, 0 < μ → IsGood R c μ)
    (hβ : ∀ i, ∀ a ∈ R i, ∀ᶠ t in atTop, 0 ≤ (β a).eval t) (hb : ∀ i, 0 < b i) :
    ∃ x : ι → ℝ[X], IsPolySolution R c β x ∧ IsPrincipalPart R c β b x := by
  obtain ⟨x, h1, h2, -⟩ := exists_polySolution_aux h hμ hβ hb
  exact ⟨x, h1, h2⟩

/-- The principal part determines the polynomials. -/
theorem IsPrincipalPart.unique (h : IsCoopRows R c) (hμ : ∀ μ : ℝ, 0 < μ → IsGood R c μ)
    (hβ : ∀ i, ∀ a ∈ R i, ∀ᶠ t in atTop, 0 ≤ (β a).eval t) (hb : ∀ i, 0 < b i) {x' : ι → ℝ[X]}
    (hx : IsPrincipalPart R c β b x) (hx' : IsPrincipalPart R c β b x') : x = x' := by
  obtain ⟨K, hK⟩ := hx
  obtain ⟨K', hK'⟩ := hx'
  funext i
  refine sub_eq_zero.1 (eq_zero_of_laplace (K := K + K')
    (((eventually_exists_resolvent h hμ hβ hb).and (hK.and hK')).frequently.mono fun μ hμ' => ?_))
  obtain ⟨⟨y, hy⟩, h1, h2⟩ := hμ'
  have h3 := abs_le.1 (h1 y hy i)
  have h4 := abs_le.1 (h2 y hy i)
  rw [map_sub, abs_le]
  constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]

/-- B4: without forcing the principal part is not `0`, if `0` is not good. -/
theorem IsPrincipalPart.exists_ne_zero (h : IsCoopRows R c) (hμ : ∀ μ : ℝ, 0 < μ → IsGood R c μ)
    (h0 : ¬IsGood R c 0) (hb : ∀ i, 0 < b i) (hx : IsPrincipalPart R c (fun _ => 0) b x) :
    ∃ i, x i ≠ 0 := by
  by_contra hne
  have hcon : ∀ i, x i = 0 := fun i => not_not.1 (not_exists.1 hne i)
  obtain ⟨K, hK⟩ := hx
  -- then the solutions `y` stay bounded, and `forced y = μ y - b < 0` for small `μ`
  have h1 : ∀ᶠ μ in 𝓝[>] (0 : ℝ), ∀ i, μ * K < b i := eventually_all.2 fun i => by
    have h2 : Tendsto (fun μ : ℝ => μ * K) (𝓝[>] 0) (𝓝 (0 * K)) :=
      ((continuous_id.mul continuous_const).tendsto 0).mono_left nhdsWithin_le_nhds
    rw [zero_mul] at h2
    exact h2.eventually_lt_const (hb i)
  obtain ⟨μ, ⟨h2, h3⟩, hμ0⟩ := ((h1.and hK).and self_mem_nhdsWithin).exists
  obtain ⟨y, hy⟩ := exists_resolvent (β := fun _ => 0) h (hμ μ hμ0) (fun _ _ _ => le_rfl) hb
  have h4 := h3 y (by simpa only [map_zero] using hy)
  refine h0 ⟨y, hy.pos, fun i => ?_⟩
  have h5 := h4 i
  rw [hcon i, map_zero, sub_zero, abs_of_pos (hy.pos i)] at h5
  have h6 := mul_le_mul_of_nonneg_left h5 (le_of_lt hμ0)
  have h7 := hy.eq i
  have h8 := h2 i
  linarith

/-- Without forcing the degrees are smaller than the number of coordinates. -/
theorem IsPrincipalPart.natDegree_lt (h : IsCoopRows R c) (hμ : ∀ μ : ℝ, 0 < μ → IsGood R c μ)
    (hb : ∀ i, 0 < b i) (hx : IsPrincipalPart R c (fun _ => 0) b x) (i : ι) :
    (x i).natDegree < Fintype.card ι := by
  have hβ : ∀ i, ∀ a ∈ R i, ∀ᶠ t in atTop, 0 ≤ ((fun _ => 0 : α → ℝ[X]) a).eval t :=
    fun _ _ _ => Eventually.of_forall fun t => by simp only [Polynomial.eval_zero, le_refl]
  obtain ⟨x', -, h2, h3⟩ := exists_polySolution_aux h hμ hβ hb
  rw [hx.unique h hμ hβ hb h2]
  exact h3 (fun _ => rfl) i

/-- In every coordinate one row is minimal for all large times. So a polynomial solution solves a
linear equation. -/
theorem IsPolySolution.exists_row (h : IsCoopRows R c) (hx : IsPolySolution R c β x) (i : ι) :
    ∃ a ∈ R i, (x i).derivative = ∑ j, Polynomial.C (c a j) * x j + β a := by
  -- one row is minimal at a sequence `t → ∞`, because there are finitely many
  obtain ⟨a, ha⟩ : ∃ a : {a // a ∈ R i}, ∃ᶠ t in atTop,
      (x i).derivative.eval t = ∑ j, c a.1 j * (x j).eval t + (β a.1).eval t := by
    by_contra hcon
    have h1 := eventually_all.2 fun a => not_frequently.1 (not_exists.1 hcon a)
    obtain ⟨t, h2, h3⟩ := (h1.and hx.deriv).exists
    obtain ⟨a, ha, h4⟩ := exists_forced_eq h (fun a => (β a).eval t) (fun j => (x j).eval t) i
    exact h2 ⟨a, ha⟩ ((h3 i).trans h4)
  refine ⟨a.1, a.2, ?_⟩
  -- so the difference of the two sides has infinitely many zeros
  by_contra hne
  have h1 := Polynomial.eventually_atTop_not_isRoot _ (sub_ne_zero.2 hne)
  obtain ⟨t, h2, h3⟩ := (ha.and_eventually h1).exists
  refine h3 ?_
  rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_mul, Polynomial.eval_C]
  rw [h2, sub_self]

/-- For a polynomial of degree at most `m` the sign for large `t` gives the sign of the coefficient
of `t ^ m`. -/
theorem coeff_nonneg_of_eventually {p : ℝ[X]} {m : ℕ} (hp : p.natDegree ≤ m)
    (h : ∀ᶠ t in atTop, 0 ≤ p.eval t) : 0 ≤ p.coeff m := by
  rcases hp.lt_or_eq with h1 | h1
  · exact (Polynomial.coeff_eq_zero_of_natDegree_lt h1).ge
  · rw [← h1]
    exact eventually_eval_nonneg_iff.1 h

/-- The coefficients of the highest power of `t` are nonnegative. -/
theorem IsPolySolution.coeff_nonneg (hx : IsPolySolution R c β x) {m : ℕ} {i : ι}
    (hm : (x i).natDegree ≤ m) : 0 ≤ (x i).coeff m := by
  exact coeff_nonneg_of_eventually hm (hx.nonneg.mono fun t ht => ht i)

/-- Without forcing, the vector of the coefficients of the highest power is a zero of
`forced R c 0`. -/
theorem IsPolySolution.forced_coeff (h : IsCoopRows R c) (hx : IsPolySolution R c (fun _ => 0) x)
    {m : ℕ} (hm : ∀ i, (x i).natDegree ≤ m) (i : ι) :
    forced R c (fun _ => 0) (fun j => (x j).coeff m) i = 0 := by
  have hder : (x i).derivative.coeff m = 0 := by
    rw [Polynomial.coeff_derivative, Polynomial.coeff_eq_zero_of_natDegree_lt
      (Nat.lt_succ_of_le (hm i)), zero_mul]
  have hrow : ∀ a, (∑ j, Polynomial.C (c a j) * x j).coeff m = ∑ j, c a j * (x j).coeff m :=
    fun a => by
      rw [Polynomial.finsetSum_coeff]
      simp only [Polynomial.coeff_C_mul]
  refine le_antisymm ?_ ?_
  · obtain ⟨a, ha, h1⟩ := hx.exists_row h i
    have h2 := congrArg (fun p => p.coeff m) h1
    simp only [add_zero, hder, hrow] at h2
    have h3 := forced_le (c := c) (β := fun _ => 0) ha fun j => (x j).coeff m
    rw [← h2, add_zero] at h3
    exact h3
  · obtain ⟨a, ha, h1⟩ := exists_forced_eq h (fun _ => 0) (fun j => (x j).coeff m) i
    have h2 := coeff_nonneg_of_eventually (p := ∑ j, Polynomial.C (c a j) * x j - (x i).derivative)
      (m := m) ?_ ?_
    · rw [Polynomial.coeff_sub, hrow, hder, sub_zero] at h2
      rw [h1, add_zero]
      exact h2
    · refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ =>
          (Polynomial.natDegree_C_mul_le _ _).trans (hm j)
      · exact (Polynomial.natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans (hm i))
    · filter_upwards [hx.deriv] with t h3
      have h4 := forced_le (c := c) (β := fun a => ((fun _ => 0 : α → ℝ[X]) a).eval t) ha
        fun j => (x j).eval t
      rw [← h3 i, Polynomial.eval_zero, add_zero] at h4
      rw [Polynomial.eval_sub, Polynomial.eval_finsetSum]
      simp only [Polynomial.eval_mul, Polynomial.eval_C]
      linarith

end LLYFlow
