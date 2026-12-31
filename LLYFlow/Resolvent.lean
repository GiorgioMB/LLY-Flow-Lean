/-
  The equation `μ y = forced R c β y + b` for positive `b`, for the proof of Theorem 6.7. All
  inequalities between vectors are meant for every coordinate.

  A1 and A2, the linear case. Let the matrix `A` be nonnegative off the diagonal, and let
  `A y < μ y` for some `y > 0`. Then `A u ≤ μ u` implies `u ≥ 0`. So `u ↦ μ u - A u` is injective,
  and the equation `μ u = A u + b` has a solution.

  A3 to A5, the minimum. The number `μ` is good if `forced R c 0 y < μ y` for some `y > 0`. For a
  good `μ` and a nonnegative forcing there is exactly one positive solution, and every subsolution
  lies below it.

  A6, the threshold. The good numbers are the numbers above a threshold `r`. The map
  `w ↦ minMap B w - r w` is again a minimum of linear functions. Its threshold is `0`, and its flow
  is the flow of `minMap B` times `e^{-r t}`.

  No Perron–Frobenius theorem is used.
-/
module

public import LLYFlow.Forced

@[expose] public section

set_option linter.unusedSectionVars false

namespace LLYFlow

variable {α ι : Type*} [Fintype ι] {R : ι → Finset α} {c : α → ι → ℝ} {β : α → ℝ}

/-- A1: a matrix that is nonnegative off the diagonal and has `A y < μ y` for some `y > 0`. -/
theorem nonneg_of_mul_le {A : ι → ι → ℝ} (hA : ∀ i j, j ≠ i → 0 ≤ A i j) {μ : ℝ} {y : ι → ℝ}
    (hy : ∀ i, 0 < y i) (hAy : ∀ i, ∑ j, A i j * y j < μ * y i) {u : ι → ℝ}
    (hu : ∀ i, ∑ j, A i j * u j ≤ μ * u i) (i : ι) : 0 ≤ u i := by
  by_contra hlt
  have hne : Nonempty ι := ⟨i⟩
  have hi : u i < 0 := not_le.1 hlt
  -- `u / y` is smallest at `k`, with the value `-m < 0`; so `u + m y ≥ 0`, with equality at `k`
  obtain ⟨k, hk⟩ := Finite.exists_min fun j => u j / y j
  obtain ⟨m, hm⟩ : ∃ m : ℝ, u k / y k = -m := ⟨-(u k / y k), (neg_neg _).symm⟩
  have hk' : ∀ j, -m ≤ u j / y j := fun j => by
    rw [← hm]
    exact hk j
  have hm0 : 0 < m := by
    have h1 := (hk' i).trans_lt (div_neg_of_neg_of_pos hi (hy i))
    linarith
  have h1 : ∀ j, 0 ≤ u j + m * y j := fun j => by
    have h2 := (le_div_iff₀ (hy j)).1 (hk' j)
    linarith
  have h2 : u k + m * y k = 0 := by
    have h3 := (div_eq_iff (hy k).ne').1 hm
    linarith
  -- so the coordinate `k` of `A (u + m y)` is not negative, but the hypotheses make it negative
  have h3 : 0 ≤ ∑ j, A k j * (u j + m * y j) := Finset.sum_nonneg fun j _ => by
    rcases eq_or_ne j k with hj | hj
    · rw [hj, h2, mul_zero]
    · exact mul_nonneg (hA k j hj) (h1 j)
  have h4 : ∑ j, A k j * (u j + m * y j) = ∑ j, A k j * u j + m * ∑ j, A k j * y j := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h5 := mul_lt_mul_of_pos_left (hAy k) hm0
  have h6 := hu k
  have h7 : μ * u k + m * (μ * y k) = 0 := by
    have h8 : μ * u k + m * (μ * y k) = μ * (u k + m * y k) := by ring
    rw [h8, h2, mul_zero]
  rw [h4] at h3
  linarith

/-- A2: the linear equation `μ u = A u + b` has a solution. -/
theorem exists_linear_solution {A : ι → ι → ℝ} (hA : ∀ i j, j ≠ i → 0 ≤ A i j) {μ : ℝ} {y : ι → ℝ}
    (hy : ∀ i, 0 < y i) (hAy : ∀ i, ∑ j, A i j * y j < μ * y i) (b : ι → ℝ) :
    ∃ u : ι → ℝ, ∀ i, μ * u i = ∑ j, A i j * u j + b i := by
  -- the linear map `u ↦ μ u - A u`
  obtain ⟨T, hT⟩ : ∃ T : (ι → ℝ) →ₗ[ℝ] (ι → ℝ), ∀ u i, T u i = μ * u i - ∑ j, A i j * u j :=
    ⟨{  toFun := fun u i => μ * u i - ∑ j, A i j * u j
        map_add' := fun u v => funext fun i => by
          simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
          ring
        map_smul' := fun a u => funext fun i => by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sub, Finset.mul_sum]
          exact congrArg₂ (· - ·) (by ring) (Finset.sum_congr rfl fun j _ => by ring) },
      fun _ _ => rfl⟩
  -- it is injective by A1, applied to `u` and to `-u`
  have hinj : Function.Injective T := by
    refine (injective_iff_map_eq_zero T).2 fun u hu => ?_
    have h1 : ∀ i, μ * u i = ∑ j, A i j * u j := fun i => by
      have h2 := congrFun hu i
      rw [hT] at h2
      exact sub_eq_zero.1 h2
    have h2 := nonneg_of_mul_le hA hy hAy (u := u) fun i => (h1 i).ge
    have h3 := nonneg_of_mul_le hA hy hAy (u := fun i => -u i) fun i => by
      simp only [mul_neg, Finset.sum_neg_distrib]
      exact neg_le_neg (h1 i).le
    exact funext fun i => le_antisymm (neg_nonneg.1 (h3 i)) (h2 i)
  -- so it is surjective
  obtain ⟨u, hu⟩ := LinearMap.injective_iff_surjective.1 hinj b
  refine ⟨u, fun i => ?_⟩
  have h1 := congrFun hu i
  rw [hT] at h1
  linarith

/-- A2 for a positive right side: there is a positive solution. -/
theorem exists_pos_linear_solution {A : ι → ι → ℝ} (hA : ∀ i j, j ≠ i → 0 ≤ A i j) {μ : ℝ}
    {y : ι → ℝ} (hy : ∀ i, 0 < y i) (hAy : ∀ i, ∑ j, A i j * y j < μ * y i) {b : ι → ℝ}
    (hb : ∀ i, 0 < b i) :
    ∃ u : ι → ℝ, (∀ i, 0 < u i) ∧ ∀ i, μ * u i = ∑ j, A i j * u j + b i := by
  obtain ⟨u, hu⟩ := exists_linear_solution hA hy hAy b
  have h0 : ∀ i, 0 ≤ u i := nonneg_of_mul_le hA hy hAy fun i => by
    have h1 := hu i
    have h2 := hb i
    linarith
  refine ⟨u, fun i => (h0 i).lt_of_ne fun h1 => ?_, hu⟩
  -- if `u i = 0`, then the right side is positive and the left side is `0`
  have h2 : 0 ≤ ∑ j, A i j * u j := Finset.sum_nonneg fun j _ => by
    rcases eq_or_ne j i with hj | hj
    · rw [hj, ← h1, mul_zero]
    · exact mul_nonneg (hA i j hj) (h0 j)
  have h3 := hu i
  rw [← h1, mul_zero] at h3
  have h4 := hb i
  linarith

/-- `μ` is above the threshold of the rows. -/
def IsGood (R : ι → Finset α) (c : α → ι → ℝ) (μ : ℝ) : Prop :=
  ∃ y : ι → ℝ, (∀ i, 0 < y i) ∧ ∀ i, forced R c (fun _ => 0) y i < μ * y i

/-- `y` is a positive solution of `μ y = forced y + b`. -/
structure IsResolvent (R : ι → Finset α) (c : α → ι → ℝ) (β : α → ℝ) (b : ι → ℝ) (μ : ℝ)
    (y : ι → ℝ) : Prop where
  pos : ∀ i, 0 < y i
  eq : ∀ i, μ * y i = forced R c β y i + b i

/-- A3, A4: for a good `μ` and a nonnegative forcing there is a positive solution. -/
theorem exists_resolvent (h : IsCoopRows R c) {μ : ℝ} (hμ : IsGood R c μ)
    (hβ : ∀ i, ∀ a ∈ R i, 0 ≤ β a) {b : ι → ℝ} (hb : ∀ i, 0 < b i) :
    ∃ y : ι → ℝ, IsResolvent R c β b μ y := by
  -- `good` consists of the choices `σ` of one row for every `i` whose matrix satisfies the
  -- hypothesis of A1; for each of them let `sol σ` be the solution of the linear equation
  obtain ⟨good, hgood⟩ : ∃ s : Set (∀ i, {a // a ∈ R i}), ∀ σ, σ ∈ s ↔
      ∃ y : ι → ℝ, (∀ i, 0 < y i) ∧ ∀ i, ∑ j, c (σ i).1 j * y j < μ * y i :=
    ⟨{σ | _}, fun _ => Iff.rfl⟩
  have hex : ∀ σ, σ ∈ good → ∃ y : ι → ℝ, (∀ i, 0 < y i) ∧
      ∀ i, μ * y i = ∑ j, c (σ i).1 j * y j + (β (σ i).1 + b i) := fun σ hσ => by
    obtain ⟨y, hy, hAy⟩ := (hgood σ).1 hσ
    exact exists_pos_linear_solution (A := fun i => c (σ i).1)
      (fun i j hj => h.offdiag i _ (σ i).2 j hj) hy hAy
      fun i => add_pos_of_nonneg_of_pos (hβ i _ (σ i).2) (hb i)
  choose! sol hpos hsol using hex
  -- `μ` is good, so there is such a choice
  have hne : good.Nonempty := by
    obtain ⟨y, hy, hlt⟩ := hμ
    choose σ hσ h1 using exists_forced_eq h (fun _ => 0) y
    refine ⟨fun i => ⟨σ i, hσ i⟩, (hgood _).2 ⟨y, hy, fun i => ?_⟩⟩
    have h2 := hlt i
    rw [h1 i, add_zero] at h2
    exact h2
  -- take the `σ` whose solution has the smallest sum, and the rows `τ` that are minimal for it
  obtain ⟨σ, hσ, hmin⟩ :=
    Set.exists_min_image good (fun σ => ∑ i, sol σ i) (Set.toFinite _) hne
  choose τ hτ h1 using exists_forced_eq h β (sol σ)
  have h2 : ∀ i, ∑ j, c (τ i) j * sol σ j + β (τ i) + b i ≤ μ * sol σ i := fun i => by
    have h3 := forced_le (c := c) (β := β) (σ i).2 (sol σ)
    rw [h1 i] at h3
    have h4 := hsol σ hσ i
    linarith
  -- `τ` is good too; let `z` be its solution
  have hAτ : ∀ i, ∑ j, c (τ i) j * sol σ j < μ * sol σ i := fun i => by
    have h3 := h2 i
    have h4 := hβ i _ (hτ i)
    have h5 := hb i
    linarith
  have hτ' : (fun i => ⟨τ i, hτ i⟩ : ∀ i, {a // a ∈ R i}) ∈ good :=
    (hgood _).2 ⟨sol σ, hpos σ hσ, hAτ⟩
  obtain ⟨z, hz⟩ : ∃ z, z = sol fun i => ⟨τ i, hτ i⟩ := ⟨_, rfl⟩
  have hzτ : ∀ i, μ * z i = ∑ j, c (τ i) j * z j + (β (τ i) + b i) := by
    rw [hz]
    exact hsol _ hτ'
  -- `z ≤ sol σ` by A1, and the sum of `z` is not smaller, so `z = sol σ`
  have h3 : ∀ i, z i ≤ sol σ i := fun i => by
    refine sub_nonneg.1 (nonneg_of_mul_le (A := fun i => c (τ i)) (u := fun j => sol σ j - z j)
      (fun i j hj => h.offdiag i _ (hτ i) j hj) (hpos σ hσ) hAτ (fun k => ?_) i)
    have h4 : ∑ j, c (τ k) j * (sol σ j - z j) =
        ∑ j, c (τ k) j * sol σ j - ∑ j, c (τ k) j * z j := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => mul_sub _ _ _
    have h5 := h2 k
    have h6 := hzτ k
    show ∑ j, c (τ k) j * (sol σ j - z j) ≤ μ * (sol σ k - z k)
    rw [h4, mul_sub]
    linarith
  have h4 : ∑ i, sol σ i ≤ ∑ i, z i := by
    rw [hz]
    exact hmin _ hτ'
  have h5 : z = sol σ := funext fun i =>
    (Finset.sum_eq_sum_iff_of_le fun i _ => h3 i).1
      (le_antisymm (Finset.sum_le_sum fun i _ => h3 i) h4) i (Finset.mem_univ i)
  refine ⟨sol σ, hpos σ hσ, fun i => ?_⟩
  have h6 := hzτ i
  rw [h5] at h6
  rw [h1 i, h6]
  ring

/-- A5: a subsolution lies below the solution. -/
theorem IsResolvent.ge_of_sub (h : IsCoopRows R c) {μ : ℝ} (hβ : ∀ i, ∀ a ∈ R i, 0 ≤ β a)
    {b y : ι → ℝ} (hb : ∀ i, 0 < b i) (hy : IsResolvent R c β b μ y) {u : ι → ℝ}
    (hu : ∀ i, μ * u i ≤ forced R c β u i + b i) (i : ι) : u i ≤ y i := by
  -- the rows `σ` that are minimal for `y`; A1 for their matrix, applied to `y - u`
  choose σ hσ h1 using exists_forced_eq h β y
  have h2 : ∀ k, μ * y k = ∑ j, c (σ k) j * y j + β (σ k) + b k := fun k => by
    rw [← h1 k]
    exact hy.eq k
  refine sub_nonneg.1 (nonneg_of_mul_le (A := fun k => c (σ k)) (μ := μ) (u := fun j => y j - u j)
    (fun k j hj => h.offdiag k _ (hσ k) j hj) hy.pos (fun k => ?_) (fun k => ?_) i)
  · have h3 := h2 k
    have h4 := hβ k _ (hσ k)
    have h5 := hb k
    show ∑ j, c (σ k) j * y j < μ * y k
    linarith
  · have h3 : ∑ j, c (σ k) j * (y j - u j) = ∑ j, c (σ k) j * y j - ∑ j, c (σ k) j * u j := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => mul_sub _ _ _
    have h4 := forced_le (c := c) (β := β) (hσ k) u
    have h5 := hu k
    have h6 := h2 k
    show ∑ j, c (σ k) j * (y j - u j) ≤ μ * (y k - u k)
    rw [h3, mul_sub]
    linarith

/-- A5: the solution is unique. -/
theorem IsResolvent.unique (h : IsCoopRows R c) {μ : ℝ} (hβ : ∀ i, ∀ a ∈ R i, 0 ≤ β a)
    {b y z : ι → ℝ} (hb : ∀ i, 0 < b i) (hy : IsResolvent R c β b μ y)
    (hz : IsResolvent R c β b μ z) : y = z :=
  funext fun i => le_antisymm (hz.ge_of_sub h hβ hb (fun j => (hy.eq j).le) i)
    (hy.ge_of_sub h hβ hb (fun j => (hz.eq j).le) i)

/-- A6: the threshold. -/
theorem exists_threshold [Nonempty ι] (h : IsCoopRows R c) :
    ∃ r : ℝ, (∀ μ : ℝ, r < μ → IsGood R c μ) ∧ ¬IsGood R c r := by
  -- every number above a good one is good
  have hup : ∀ μ ν : ℝ, IsGood R c μ → μ ≤ ν → IsGood R c ν := fun μ ν hμ hμν => by
    obtain ⟨y, hy, h1⟩ := hμ
    exact ⟨y, hy, fun i => (h1 i).trans_le (mul_le_mul_of_nonneg_right hμν (hy i).le)⟩
  -- below every good number there is another one
  have hopen : ∀ μ : ℝ, IsGood R c μ → ∃ ν : ℝ, ν < μ ∧ IsGood R c ν := fun μ hμ => by
    obtain ⟨y, hy, h1⟩ := hμ
    obtain ⟨k, hk⟩ := Finite.exists_max fun i => forced R c (fun _ => 0) y i / y i
    obtain ⟨ν, h2, h3⟩ := exists_between ((div_lt_iff₀ (hy k)).2 (h1 k))
    exact ⟨ν, h3, y, hy, fun i => (div_lt_iff₀ (hy i)).1 ((hk i).trans_lt h2)⟩
  -- there is a good number: use the vector of ones
  have hne : ∃ μ : ℝ, IsGood R c μ := by
    obtain ⟨L, hL⟩ := exists_rowSum_le R c
    refine ⟨L + 1, fun _ => 1, fun _ => one_pos, fun i => ?_⟩
    obtain ⟨a, ha⟩ := h.nonempty i
    have h1 := forced_le (c := c) (β := fun _ => 0) ha fun _ => 1
    have h2 := hL i a ha
    simp only [mul_one, add_zero] at h1 ⊢
    linarith
  -- a good number is larger than one of the coefficients on the diagonal
  have hbdd : BddBelow {μ : ℝ | IsGood R c μ} := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    refine ⟨-∑ a ∈ R i, |c a i|, fun μ hμ => ?_⟩
    obtain ⟨y, hy, h1⟩ := hμ
    obtain ⟨a, ha, h2⟩ := exists_forced_eq h (fun _ => 0) y i
    have h3 : c a i * y i ≤ ∑ j, c a j * y j := by
      classical
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun j hj =>
        mul_nonneg (h.offdiag i a ha j (Finset.ne_of_mem_erase hj)) (hy j).le)
    have h4 := h1 i
    rw [h2, add_zero] at h4
    have h5 : c a i < μ := lt_of_mul_lt_mul_right (h3.trans_lt h4) (hy i).le
    have h6 : |c a i| ≤ ∑ a ∈ R i, |c a i| :=
      Finset.single_le_sum (f := fun a => |c a i|) (fun a _ => abs_nonneg _) ha
    have h7 := neg_abs_le (c a i)
    linarith
  -- the threshold is the infimum of the good numbers
  refine ⟨sInf {μ : ℝ | IsGood R c μ}, fun μ hμ => ?_, fun hr => ?_⟩
  · obtain ⟨ν, hν, h1⟩ := exists_lt_of_csInf_lt (s := {μ : ℝ | IsGood R c μ}) hne hμ
    exact hup ν μ hν h1.le
  · obtain ⟨ν, h1, hν⟩ := hopen _ hr
    exact absurd (csInf_le hbdd hν) (not_le.2 h1)

open Classical in
/-- The rows of `w ↦ minMap B w - r w`. -/
noncomputable def shiftRows (B : ι → Finset (ι → ℝ)) (r : ℝ) (i : ι) : Finset (ι → ℝ) :=
  (B i).image fun a j => a j - if j = i then r else 0

theorem IsCoop.shiftRows {B : ι → Finset (ι → ℝ)} (hB : IsCoop B) (r : ℝ) :
    IsCoop (shiftRows B r) := by
  classical
  refine ⟨fun i => (hB.nonempty i).image _, fun i a ha j hj => ?_⟩
  obtain ⟨a', ha', rfl⟩ := Finset.mem_image.1 ha
  show 0 ≤ a' j - if j = i then r else 0
  rw [ite_eq_right hj, sub_zero]
  exact hB.offdiag i a' ha' j hj

theorem minMap_shiftRows {B : ι → Finset (ι → ℝ)} (hB : IsCoop B) (r : ℝ) (w : ι → ℝ) (i : ι) :
    minMap (shiftRows B r) w i = minMap B w i - r * w i := by
  classical
  have h0 : ∀ a : ι → ℝ, ∑ j, (a j - if j = i then r else 0) * w j = ∑ j, a j * w j - r * w i :=
    fun a => by
      simp only [sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
  refine le_antisymm ?_ ?_
  · obtain ⟨a, ha, h1⟩ := exists_minMap_eq (hB.nonempty i) w
    rw [h1, ← h0]
    exact minMap_le (B := shiftRows B r) (Finset.mem_image_of_mem _ ha) w
  · obtain ⟨a', ha', h1⟩ := exists_minMap_eq ((hB.shiftRows r).nonempty i) w
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 ha'
    have h2 := minMap_le ha w
    rw [h1, h0]
    linarith

/-- A6: the shift by `r` moves the threshold by `r`. If `r` is the threshold of `B`, then the new
threshold is `0`. -/
theorem isGood_shiftRows {B : ι → Finset (ι → ℝ)} (hB : IsCoop B) (r μ : ℝ) :
    IsGood (shiftRows B r) (fun a => a) μ ↔ IsGood B (fun a => a) (μ + r) := by
  have h0 : ∀ (y : ι → ℝ) (i : ι), forced (shiftRows B r) (fun a => a) (fun _ => 0) y i =
      forced B (fun a => a) (fun _ => 0) y i - r * y i := fun y i => by
    rw [← minMap_eq_forced (hB.shiftRows r), ← minMap_eq_forced hB, minMap_shiftRows hB]
  constructor
  · rintro ⟨y, hy, h1⟩
    refine ⟨y, hy, fun i => ?_⟩
    have h2 := h1 i
    rw [h0] at h2
    linarith
  · rintro ⟨y, hy, h1⟩
    refine ⟨y, hy, fun i => ?_⟩
    have h2 := h1 i
    rw [h0]
    linarith

/-- The factor `e^{-r t}` turns a solution for `B` into a solution for the shifted rows. -/
theorem IsMinFlow.shiftRows {B : ι → Finset (ι → ℝ)} (hB : IsCoop B) {w : ℝ → ι → ℝ}
    (hw : IsMinFlow B w) (r : ℝ) :
    IsMinFlow (shiftRows B r) fun t i => Real.exp (-(r * t)) * w t i := by
  refine ⟨fun t ht i => mul_pos (Real.exp_pos _) (hw.pos t ht i), fun t ht i => ?_⟩
  have h1 : HasDerivWithinAt (fun s => Real.exp (-(r * s)) * w s i)
      (Real.exp (-(r * t)) * -(r * 1) * w t i + Real.exp (-(r * t)) * minMap B (w t) i)
      (Set.Ici 0) t :=
    ((hasDerivAt_id' t).const_mul r).fun_neg.exp.hasDerivWithinAt.fun_mul (hw.deriv t ht i)
  -- `minMap B` is homogeneous, so this is the value of the shifted rows
  have h2 : Real.exp (-(r * t)) * -(r * 1) * w t i + Real.exp (-(r * t)) * minMap B (w t) i =
      minMap (LLYFlow.shiftRows B r) (fun j => Real.exp (-(r * t)) * w t j) i := by
    have h3 := forced_smul (β := fun _ => 0) hB.rows (Real.exp_pos (-(r * t))).le (w t) i
    simp only [mul_zero] at h3
    rw [minMap_shiftRows hB, minMap_eq_forced hB, minMap_eq_forced hB, h3]
    ring
  rw [h2] at h1
  exact h1

end LLYFlow
