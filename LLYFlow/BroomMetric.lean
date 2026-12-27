/-
  Proposition 7.14 for `B_{g,q}`, algebra: a solution of `IsBroomMetric` for every `g ≥ 6` and `q = 2, 3, 4`.

  The equations on the cycle hold for `a j = B (μ^{j-1} + μ^{g-j})` and `lam = (μ - 1)² / (2μ)`, for
  every `μ > 1`. The equations at the hub and the leaves then determine `η` and `ℓ`; the lengths are
  scaled so that everything is a polynomial in `μ`. What remains is the equation for `c_1`. It is
  polynomial in `μ`, negative at `μ = 7/5` and positive at `μ = μb`, for all `g` at once, so it has
  a root in between.
-/
module

public import LLYFlow.BroomCurvature

@[expose] public section

namespace LLYFlow

/-- `2 μ (3 + (q + 1) lam)`. -/
noncomputable def nd (Q μ : ℝ) : ℝ := 6 * μ + (Q + 1) * (μ - 1) ^ 2

/-- The scale `B` of the cycle lengths, with `c = 1/3 + 1/(q+1)` and `r = q/(q+1)`. -/
noncomputable def nb (Q c r μ : ℝ) : ℝ :=
  nd Q μ * ((μ - 1) ^ 2 + 2 * c * μ) - 4 * r * μ ^ 2

/-- The equation for `c_1`, multiplied by `6 μ (μ - 1)`, as a function of `μ` and `Z = μ^{g-2}`. -/
noncomputable def poly (Q c r μ Z : ℝ) : ℝ :=
  (μ - 1) * (-2 * μ * (4 / 3 * μ * nd Q μ * (1 + Z * μ)) +
      nb Q c r μ * (μ * (11 * (1 + Z * μ) + (μ + Z)) + 3 * (μ - 1) ^ 2 * (1 + Z * μ))) -
    4 * μ * nb Q c r μ * (Z * μ ^ 2 - 1)

theorem exists_root (n : ℕ) {Q c r μb : ℝ} (hb : 7 / 5 ≤ μb)
    (h1 : ∀ Z, (7 / 5 : ℝ) ^ 4 ≤ Z → poly Q c r (7 / 5) Z ≤ 0)
    (h2 : ∀ Z, 0 < Z → 0 ≤ poly Q c r μb Z) :
    ∃ μ, 7 / 5 ≤ μ ∧ μ ≤ μb ∧ poly Q c r μ (μ ^ (n + 4)) = 0 := by
  have hcont : Continuous fun μ : ℝ => poly Q c r μ (μ ^ (n + 4)) := by
    unfold poly nb nd
    fun_prop
  have hpow : (7 / 5 : ℝ) ^ 4 ≤ (7 / 5) ^ (n + 4) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hpos : (0 : ℝ) < μb ^ (n + 4) := pow_pos (by linarith) _
  have h0 : (0 : ℝ) ∈ Set.Icc (poly Q c r (7 / 5) ((7 / 5) ^ (n + 4)))
      (poly Q c r μb (μb ^ (n + 4))) := ⟨h1 _ hpow, h2 _ hpos⟩
  obtain ⟨μ, hμ, hz⟩ := intermediate_value_Icc hb hcont.continuousOn h0
  exact ⟨μ, hμ.1, hμ.2, hz⟩

/-- A solution of `IsBroomMetric` with `m + 1 = g = n + 6`, given a root of the polynomial. -/
theorem broomMetric_of_root (n : ℕ) {q : ℕ} {c r μ : ℝ} (hc : c = 1 / 3 + 1 / ((q : ℝ) + 1))
    (hr : r = q / ((q : ℝ) + 1)) (hrc : r < 3 * c) (hμ : 1 < μ)
    (hroot : poly q c r μ (μ ^ (n + 4)) = 0)
    (hunb : 3 * nb q c r μ * (μ - 1) < 8 / 3 * μ * nd q μ) :
    ∃ (a : ℕ → ℝ) (η ℓ lam : ℝ),
      IsBroomMetric (n + 5) q a (fun i => ∑ j ∈ Finset.range i, a (j + 1)) η ℓ lam := by
  have hμ0 : 0 < μ := by linarith
  have hμ1 : 0 < μ - 1 := by linarith
  have hQ : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hQ1 : (0 : ℝ) < (q : ℝ) + 1 := by linarith
  have hc0 : 0 < c := by
    rw [hc]
    have := one_div_pos.2 hQ1
    linarith
  have hnd : 0 < nd q μ := by unfold nd; positivity
  have hB : 0 < nb q c r μ := by
    have h1 : 0 ≤ ((q : ℝ) + 1) * (μ - 1) ^ 2 * ((μ - 1) ^ 2 + 2 * c * μ) + 6 * μ * (μ - 1) ^ 2 := by
      positivity
    have h2 : 0 < 4 * μ ^ 2 * (3 * c - r) :=
      mul_pos (by positivity) (sub_pos.2 hrc)
    have h3 : nb q c r μ = ((q : ℝ) + 1) * (μ - 1) ^ 2 * ((μ - 1) ^ 2 + 2 * c * μ) +
        6 * μ * (μ - 1) ^ 2 + 4 * μ ^ 2 * (3 * c - r) := by
      unfold nb nd; ring
    rw [h3]; linarith
  obtain ⟨B, hBdef⟩ : ∃ B, B = nb q c r μ := ⟨_, rfl⟩
  have hB0 : 0 < B := by rw [hBdef]; exact hB
  obtain ⟨A, hA⟩ : ∃ A, A = 1 + μ ^ (n + 5) := ⟨_, rfl⟩
  have hA0 : 0 < A := by rw [hA]; positivity
  obtain ⟨lam, hlam⟩ : ∃ lam, lam * μ = (μ - 1) ^ 2 / 2 :=
    ⟨(μ - 1) ^ 2 / 2 / μ, div_mul_cancel₀ _ hμ0.ne'⟩
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℝ, ∀ j, a j = B * (μ ^ (j - 1) + μ ^ (n + 6 - j)) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = 8 / 3 * μ ^ 2 * A := ⟨_, rfl⟩
  obtain ⟨η, hη⟩ : ∃ η, η = 4 / 3 * μ * nd q μ * A := ⟨_, rfl⟩
  -- the values of `a` without subtraction in the exponents
  have av : ∀ i k, i + k = n + 5 → a (i + 1) = B * (μ ^ i + μ ^ k) := by
    intro i k h
    have h1 : i + 1 - 1 = i := by omega
    have h2 : n + 6 - (i + 1) = k := by omega
    rw [ha, h1, h2]
  have a1 : a 1 = B * (1 + μ ^ (n + 5)) := by
    have h : a 1 = B * (μ ^ 0 + μ ^ (n + 5)) := av 0 (n + 5) (by omega)
    rw [h, pow_zero]
  have a2 : a 2 = B * (μ + μ ^ (n + 4)) := by
    have h : a 2 = B * (μ ^ 1 + μ ^ (n + 4)) := av 1 (n + 4) (by omega)
    rw [h, pow_one]
  have ag : a (n + 5 + 1) = a 1 := by
    rw [av (n + 5) 0 (by omega), a1, pow_zero]; ring
  have ag' : a (n + 5) = a 2 := by
    have h : a (n + 5) = B * (μ ^ (n + 4) + μ ^ 1) := av (n + 4) 1 (by omega)
    rw [h, a2, pow_one]; ring
  -- the length of the cycle
  obtain ⟨S, hS⟩ : ∃ S : ℕ → ℝ, ∀ i, S i = ∑ j ∈ Finset.range i, a (j + 1) :=
    ⟨_, fun _ => rfl⟩
  have hSg : (μ - 1) * S (n + 5 + 1) = 2 * B * (μ ^ (n + 6) - 1) := by
    have g1 : (∑ j ∈ Finset.range (n + 6), μ ^ j) * (μ - 1) = μ ^ (n + 6) - 1 :=
      geom_sum_mul μ (n + 6)
    have g2 : ∑ j ∈ Finset.range (n + 6), μ ^ (n + 6 - 1 - j) =
        ∑ j ∈ Finset.range (n + 6), μ ^ j :=
      Finset.sum_range_reflect (fun j => μ ^ j) (n + 6)
    have g3 : S (n + 5 + 1) = B * ∑ j ∈ Finset.range (n + 6), μ ^ j +
        B * ∑ j ∈ Finset.range (n + 6), μ ^ (n + 6 - 1 - j) := by
      rw [hS, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j < n + 6 := Finset.mem_range.1 hj
      rw [av j (n + 6 - 1 - j) (by omega)]; ring
    rw [g3, g2]
    linear_combination 2 * B * g1
  have hwin : ∀ j, j + 2 ≤ n + 5 →
      2 * (a (j + 1) + a (j + 2) + a (j + 3)) ≤ S (n + 5 + 1) := by
    intro j hj
    obtain ⟨k, hk⟩ : ∃ k, n + 5 = j + 2 + k := ⟨n + 5 - (j + 2), by omega⟩
    have e1 := av j (k + 2) (by omega)
    have e2 := av (j + 1) (k + 1) (by omega)
    have e3 := av (j + 2) k (by omega)
    have hP : 1 ≤ μ ^ j := one_le_pow₀ hμ.le
    have hR : 1 ≤ μ ^ k := one_le_pow₀ hμ.le
    have hPR : μ ^ 3 ≤ μ ^ j * μ ^ k := by
      rw [← pow_add]; exact pow_le_pow_right₀ hμ.le (by omega)
    have hg : μ ^ (n + 6) = μ ^ j * μ ^ k * μ ^ 3 := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    have h3 : 0 ≤ μ ^ 3 - 1 := sub_nonneg.2 (one_le_pow₀ hμ.le)
    have key : 0 ≤ (μ ^ 3 - 1) * ((μ ^ j - 1) * (μ ^ k - 1)) + (μ ^ j * μ ^ k - μ ^ 3) :=
      add_nonneg (mul_nonneg h3 (mul_nonneg (sub_nonneg.2 hP) (sub_nonneg.2 hR)))
        (sub_nonneg.2 hPR)
    have hBk := mul_nonneg (mul_nonneg zero_le_two hB0.le) key
    refine le_of_mul_le_mul_left ?_ hμ1
    rw [hSg, hg]
    have e : 2 * B * (μ ^ j * μ ^ k * μ ^ 3 - 1) -
        (μ - 1) * (2 * (a (j + 1) + a (j + 2) + a (j + 3))) =
        2 * B * ((μ ^ 3 - 1) * ((μ ^ j - 1) * (μ ^ k - 1)) + (μ ^ j * μ ^ k - μ ^ 3)) := by
      have e1' : a (j + 1) = B * (μ ^ j + μ ^ (k + 2)) := e1
      have e2' : a (j + 2) = B * (μ ^ (j + 1) + μ ^ (k + 1)) := e2
      have e3' : a (j + 3) = B * (μ ^ (j + 2) + μ ^ k) := e3
      rw [e1', e2', e3']; ring
    linarith
  have hwrap : -η / 3 + (a 1 - a 2) / 2 + (2 * (a (n + 5 + 1) + a 1 + a 2) - S (n + 5 + 1)) / 3 =
      -lam * a 1 := by
    have hne : 6 * μ * (μ - 1) ≠ 0 := (mul_pos (by linarith) hμ1).ne'
    refine mul_left_cancel₀ hne ?_
    unfold poly at hroot
    rw [← hBdef] at hroot
    rw [ag, a1, a2, hη, hA]
    linear_combination hroot + (-2 * μ) * hSg +
      (6 * (μ - 1) * (B * (1 + μ ^ (n + 5)))) * hlam
  have hhub : (η - 2 * a 1) / 3 + (η - q * ℓ) / ((q : ℝ) + 1) = -lam * η := by
    have e : (η - q * ℓ) / ((q : ℝ) + 1) = η * (c - 1 / 3) - r * ℓ := by
      rw [hc, hr]; ring
    rw [e, a1, hη, hℓ, hA, hBdef]
    unfold nb
    linear_combination (4 / 3 * (1 + μ ^ (n + 5)) * nd q μ) * hlam
  have hleaf : ℓ + (2 * ℓ - η - q * ℓ) / ((q : ℝ) + 1) = -lam * ℓ := by
    have e : η = ℓ * (3 + ((q : ℝ) + 1) * lam) := by
      rw [hη, hℓ]
      unfold nd
      linear_combination (-(8 / 3) * μ * A * ((q : ℝ) + 1)) * hlam
    have e' : 2 * ℓ - η - q * ℓ = -(ℓ * (1 + lam)) * ((q : ℝ) + 1) := by rw [e]; ring
    rw [e', mul_div_assoc, div_self hQ1.ne', mul_one]; ring
  have hunb' : S (n + 5 + 1) < 2 * (a (n + 5 + 1) + a 1 + a 2) := by
    have h1 : 0 < A * μ * (8 / 3 * μ * nd q μ - 3 * B * (μ - 1)) := by
      refine mul_pos (mul_pos hA0 hμ0) (sub_pos.2 ?_)
      rw [hBdef]; exact hunb
    have h2 : 0 ≤ 3 * B * (μ ^ 2 - 1) := by
      refine mul_nonneg (by linarith) ?_
      nlinarith
    have h3 : 2 * μ * (2 * (a (n + 5 + 1) + a 1 + a 2) - S (n + 5 + 1)) =
        A * μ * (8 / 3 * μ * nd q μ - 3 * B * (μ - 1)) + 3 * B * (μ ^ 2 - 1) := by
      have hη' : η = 4 / 3 * μ * nd q μ * (1 + μ ^ (n + 5)) := by rw [hη, hA]
      rw [ag, a1, a2] at hwrap
      rw [ag, a1, a2, hA]
      linear_combination (6 * μ) * hwrap + (2 * μ) * hη' -
        (6 * (B * (1 + μ ^ (n + 5)))) * hlam
    have h4 : 0 < 2 * μ * (2 * (a (n + 5 + 1) + a 1 + a 2) - S (n + 5 + 1)) := by
      rw [h3]; linarith
    by_contra hcon
    have h5 : 0 ≤ S (n + 5 + 1) - 2 * (a (n + 5 + 1) + a 1 + a 2) := sub_nonneg.2 (not_lt.1 hcon)
    have h6 := mul_nonneg (mul_nonneg zero_le_two hμ0.le) h5
    linarith
  refine ⟨a, η, ℓ, lam, ?_⟩
  have hSf : (fun i => ∑ j ∈ Finset.range i, a (j + 1)) = S := funext fun i => (hS i).symm
  rw [hSf]
  exact
    { pos := fun j => by
        rw [ha]; exact mul_pos hB0 (add_pos (pow_pos hμ0 _) (pow_pos hμ0 _))
      hub_pos := by
        rw [hη]; exact mul_pos (mul_pos (mul_pos (by norm_num) hμ0) hnd) hA0
      leaf_pos := by
        rw [hℓ]; exact mul_pos (mul_pos (by norm_num) (pow_pos hμ0 2)) hA0
      S_zero := by rw [hS]; exact Finset.sum_range_zero _
      S_succ := fun i => by rw [hS (i + 1), hS i]; exact Finset.sum_range_succ _ _
      symm₁ := ag
      symm₂ := ag'
      window := hwin
      unbalanced := hunb'
      cycle_eq := by
        intro j hj
        obtain ⟨k, hk⟩ : ∃ k, n + 5 = j + 2 + k := ⟨n + 5 - (j + 2), by omega⟩
        have e1 : a (j + 1) = B * (μ ^ j + μ ^ (k + 2)) := av j (k + 2) (by omega)
        have e2 : a (j + 2) = B * (μ ^ (j + 1) + μ ^ (k + 1)) := av (j + 1) (k + 1) (by omega)
        have e3 : a (j + 3) = B * (μ ^ (j + 2) + μ ^ k) := av (j + 2) k (by omega)
        rw [e1, e2, e3]
        linear_combination (B * (μ ^ j + μ ^ k)) * hlam
      wrap_eq := hwrap
      hub_eq := hhub
      leaf_eq := hleaf }

/-- A solution of `IsBroomMetric` for `g = n + 6`, given the signs of the polynomial. -/
theorem broomMetric_of_signs (n : ℕ) {q : ℕ} {c r μb : ℝ} (hc : c = 1 / 3 + 1 / ((q : ℝ) + 1))
    (hr : r = q / ((q : ℝ) + 1)) (hrc : r < 3 * c) (hb : 7 / 5 ≤ μb)
    (h1 : ∀ Z, (7 / 5 : ℝ) ^ 4 ≤ Z → poly q c r (7 / 5) Z ≤ 0)
    (h2 : ∀ Z, 0 < Z → 0 ≤ poly q c r μb Z)
    (h3 : ∀ μ, 7 / 5 ≤ μ → μ ≤ μb → 3 * nb q c r μ * (μ - 1) < 8 / 3 * μ * nd q μ) :
    ∃ (a : ℕ → ℝ) (η ℓ lam : ℝ),
      IsBroomMetric (n + 5) q a (fun i => ∑ j ∈ Finset.range i, a (j + 1)) η ℓ lam := by
  obtain ⟨μ, hμ1, hμ2, hroot⟩ := exists_root n hb h1 h2
  exact broomMetric_of_root n hc hr hrc (by linarith) hroot (h3 μ hμ1 hμ2)

/-- Powers of `t ∈ [0, T]` are at most linear. -/
theorem pow_bounds {t T : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ T) :
    t ^ 2 ≤ T * t ∧ t ^ 3 ≤ T ^ 2 * t ∧ t ^ 4 ≤ T ^ 3 * t ∧ t ^ 5 ≤ T ^ 4 * t := by
  have hT : 0 ≤ T := h0.trans h1
  have key : ∀ k : ℕ, t ^ (k + 1) ≤ T ^ k * t := fun k => by
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 h1 k) h0
  refine ⟨?_, key 2, key 3, key 4⟩
  have h : t ^ 2 ≤ T ^ 1 * t := key 1
  rw [pow_one] at h
  exact h

theorem exists_broomMetric (n : ℕ) {q : ℕ} (hq : q = 2 ∨ q = 3 ∨ q = 4) :
    ∃ (a : ℕ → ℝ) (η ℓ lam : ℝ),
      IsBroomMetric (n + 5) q a (fun i => ∑ j ∈ Finset.range i, a (j + 1)) η ℓ lam := by
  rcases hq with rfl | rfl | rfl
  · refine broomMetric_of_signs n (c := 2 / 3) (r := 2 / 3) (μb := 17 / 10) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_
    · intro Z hZ
      norm_num at hZ
      unfold poly nb nd
      push_cast
      nlinarith [hZ]
    · intro Z hZ
      unfold poly nb nd
      push_cast
      nlinarith [hZ]
    · intro μ h1 h2
      obtain ⟨t, rfl⟩ : ∃ t, μ = t + 1 := ⟨μ - 1, by ring⟩
      have ht0 : 0 ≤ t := by linarith
      have ht1 : t ≤ 7 / 10 := by linarith
      obtain ⟨p2, p3, p4, p5⟩ := pow_bounds ht0 ht1
      norm_num at p3 p4 p5
      unfold nb nd
      push_cast
      nlinarith [p2, p3, p4, p5, ht0, ht1]
  · refine broomMetric_of_signs n (c := 7 / 12) (r := 3 / 4) (μb := 17 / 10) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_
    · intro Z hZ
      norm_num at hZ
      unfold poly nb nd
      push_cast
      nlinarith [hZ]
    · intro Z hZ
      unfold poly nb nd
      push_cast
      nlinarith [hZ]
    · intro μ h1 h2
      obtain ⟨t, rfl⟩ : ∃ t, μ = t + 1 := ⟨μ - 1, by ring⟩
      have ht0 : 0 ≤ t := by linarith
      have ht1 : t ≤ 7 / 10 := by linarith
      obtain ⟨p2, p3, p4, p5⟩ := pow_bounds ht0 ht1
      norm_num at p3 p4 p5
      unfold nb nd
      push_cast
      nlinarith [p2, p3, p4, p5, ht0, ht1, sq_nonneg t]
  · refine broomMetric_of_signs n (c := 8 / 15) (r := 4 / 5) (μb := 43 / 25) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_
    · intro Z hZ
      norm_num at hZ
      unfold poly nb nd
      push_cast
      nlinarith [hZ]
    · intro Z hZ
      unfold poly nb nd
      push_cast
      nlinarith [hZ]
    · intro μ h1 h2
      obtain ⟨t, rfl⟩ : ∃ t, μ = t + 1 := ⟨μ - 1, by ring⟩
      have ht0 : 0 ≤ t := by linarith
      have ht1 : t ≤ 18 / 25 := by linarith
      obtain ⟨p2, p3, p4, p5⟩ := pow_bounds ht0 ht1
      norm_num at p3 p4 p5
      unfold nb nd
      push_cast
      nlinarith [p2, p3, p4, p5, ht0, ht1, sq_nonneg t]

end LLYFlow
