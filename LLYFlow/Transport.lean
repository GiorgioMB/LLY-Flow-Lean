/-
  Couplings, the transport cost and `W₁`. The definitions and the first four lemmas are those of
  BF-OR-Lean. New here: `W₁` is monotone in the cost and satisfies the triangle inequality, which is
  proved by gluing couplings. No duality is used.
-/
module

public import Mathlib

@[expose] public section

set_option linter.unusedSectionVars false

namespace LLYFlow

variable {V : Type*} [Fintype V]

/-- `π` is a coupling of `μ` and `ν`: nonnegative, with row sums `μ` and column sums `ν`. -/
def IsCoupling (μ ν : V → ℝ) (π : V → V → ℝ) : Prop :=
  (∀ x y, 0 ≤ π x y) ∧ (∀ x, ∑ y, π x y = μ x) ∧ (∀ y, ∑ x, π x y = ν y)

/-- The transport cost `∑ d(x, y) π(x, y)` of `π`. -/
def cost (d : V → V → ℝ) (π : V → V → ℝ) : ℝ := ∑ x, ∑ y, d x y * π x y

/-- `W₁(μ, ν)`: the infimum of the cost over the couplings of `μ` and `ν`. -/
noncomputable def W1 (d : V → V → ℝ) (μ ν : V → ℝ) : ℝ :=
  sInf (cost d '' {π | IsCoupling μ ν π})

/-- A probability vector. -/
structure IsProb (μ : V → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ μ x
  sum_eq_one : ∑ x, μ x = 1

section basic

variable {d d' : V → V → ℝ} {μ ν : V → ℝ} {π : V → V → ℝ}

theorem cost_nonneg (hd : ∀ x y, 0 ≤ d x y) (hπ : ∀ x y, 0 ≤ π x y) : 0 ≤ cost d π :=
  Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => mul_nonneg (hd x y) (hπ x y)

theorem bddBelow_costs (hd : ∀ x y, 0 ≤ d x y) :
    BddBelow (cost d '' {π | IsCoupling μ ν π}) :=
  ⟨0, by rintro _ ⟨π, hπ, rfl⟩; exact cost_nonneg hd hπ.1⟩

/-- `W₁` is at most the cost of any coupling. -/
theorem W1_le_cost (hd : ∀ x y, 0 ≤ d x y) (hπ : IsCoupling μ ν π) : W1 d μ ν ≤ cost d π :=
  csInf_le (bddBelow_costs hd) ⟨π, hπ, rfl⟩

/-- A lower bound on the cost of every coupling is a lower bound on `W₁`. -/
theorem le_W1 {b : ℝ} (hne : ∃ π, IsCoupling μ ν π)
    (h : ∀ π, IsCoupling μ ν π → b ≤ cost d π) : b ≤ W1 d μ ν := by
  obtain ⟨π₀, h₀⟩ := hne
  exact le_csInf ⟨_, π₀, h₀, rfl⟩ (by rintro _ ⟨π, hπ, rfl⟩; exact h π hπ)

/-- The product coupling. -/
theorem exists_coupling (hμ : IsProb μ) (hν : IsProb ν) : ∃ π, IsCoupling μ ν π := by
  refine ⟨fun x y => μ x * ν y,
    fun x y => mul_nonneg (hμ.nonneg x) (hν.nonneg y), fun x => ?_, fun y => ?_⟩
  · show ∑ y, μ x * ν y = μ x
    rw [← Finset.mul_sum, hν.sum_eq_one, mul_one]
  · show ∑ x, μ x * ν y = ν y
    rw [← Finset.sum_mul, hμ.sum_eq_one, one_mul]

/-- `W₁` is monotone in the cost. -/
theorem W1_mono (hd : ∀ x y, 0 ≤ d x y) (h : ∀ x y, d x y ≤ d' x y)
    (hne : ∃ π, IsCoupling μ ν π) : W1 d μ ν ≤ W1 d' μ ν := by
  refine le_W1 hne fun π hπ => (W1_le_cost hd hπ).trans ?_
  unfold cost
  exact Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
    mul_le_mul_of_nonneg_right (h x y) (hπ.1 x y)

theorem IsCoupling.eq_zero_of_row (h : IsCoupling μ ν π) {x : V} (hx : μ x = 0) (y : V) :
    π x y = 0 := by
  have hs : ∑ y, π x y = 0 := by rw [h.2.1 x, hx]
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => h.1 x y)).1 hs y (Finset.mem_univ y)

theorem IsCoupling.eq_zero_of_col (h : IsCoupling μ ν π) {y : V} (hy : ν y = 0) (x : V) :
    π x y = 0 := by
  have hs : ∑ x, π x y = 0 := by rw [h.2.2 y, hy]
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => h.1 x y)).1 hs x (Finset.mem_univ x)

end basic

section gluing

variable {d : V → V → ℝ} {μ₁ μ₂ μ₃ : V → ℝ} {π σ : V → V → ℝ}

/-- The gluing of `π` and `σ` along their common marginal `μ₂`. -/
noncomputable def glued (μ₂ : V → ℝ) (π σ : V → V → ℝ) (x z : V) : ℝ :=
  ∑ y, π x y * σ y z / μ₂ y

theorem glue_term_nonneg (h₁ : IsCoupling μ₁ μ₂ π) (h₂ : IsCoupling μ₂ μ₃ σ) (x y z : V) :
    0 ≤ π x y * σ y z / μ₂ y := by
  have hμ : 0 ≤ μ₂ y := by
    rw [← h₂.2.1 y]
    exact Finset.sum_nonneg fun z _ => h₂.1 y z
  exact div_nonneg (mul_nonneg (h₁.1 x y) (h₂.1 y z)) hμ

theorem sum_glue_right (h₁ : IsCoupling μ₁ μ₂ π) (h₂ : IsCoupling μ₂ μ₃ σ) (x y : V) :
    ∑ z, π x y * σ y z / μ₂ y = π x y := by
  rw [← Finset.sum_div, ← Finset.mul_sum, h₂.2.1 y]
  by_cases hy : μ₂ y = 0
  · rw [h₁.eq_zero_of_col hy x, zero_mul, zero_div]
  · exact mul_div_cancel_right₀ _ hy

theorem sum_glue_left (h₁ : IsCoupling μ₁ μ₂ π) (h₂ : IsCoupling μ₂ μ₃ σ) (y z : V) :
    ∑ x, π x y * σ y z / μ₂ y = σ y z := by
  rw [← Finset.sum_div, ← Finset.sum_mul, h₁.2.2 y]
  by_cases hy : μ₂ y = 0
  · rw [h₂.eq_zero_of_row hy z, mul_zero, zero_div]
  · exact mul_div_cancel_left₀ _ hy

theorem isCoupling_glued (h₁ : IsCoupling μ₁ μ₂ π) (h₂ : IsCoupling μ₂ μ₃ σ) :
    IsCoupling μ₁ μ₃ (glued μ₂ π σ) := by
  refine ⟨fun x z => ?_, fun x => ?_, fun z => ?_⟩
  · show 0 ≤ ∑ y, π x y * σ y z / μ₂ y
    exact Finset.sum_nonneg fun y _ => glue_term_nonneg h₁ h₂ x y z
  · calc ∑ z, glued μ₂ π σ x z = ∑ z, ∑ y, π x y * σ y z / μ₂ y := rfl
      _ = ∑ y, ∑ z, π x y * σ y z / μ₂ y := Finset.sum_comm
      _ = ∑ y, π x y := Finset.sum_congr rfl fun y _ => sum_glue_right h₁ h₂ x y
      _ = μ₁ x := h₁.2.1 x
  · calc ∑ x, glued μ₂ π σ x z = ∑ x, ∑ y, π x y * σ y z / μ₂ y := rfl
      _ = ∑ y, ∑ x, π x y * σ y z / μ₂ y := Finset.sum_comm
      _ = ∑ y, σ y z := Finset.sum_congr rfl fun y _ => sum_glue_left h₁ h₂ y z
      _ = μ₃ z := h₂.2.2 z

theorem cost_glued_le (hd : ∀ x y z, d x z ≤ d x y + d y z)
    (h₁ : IsCoupling μ₁ μ₂ π) (h₂ : IsCoupling μ₂ μ₃ σ) :
    cost d (glued μ₂ π σ) ≤ cost d π + cost d σ := by
  have e1 : ∑ x, ∑ z, ∑ y, d x y * (π x y * σ y z / μ₂ y) = cost d π := by
    unfold cost
    refine Finset.sum_congr rfl fun x _ => ?_
    calc ∑ z, ∑ y, d x y * (π x y * σ y z / μ₂ y)
        = ∑ y, ∑ z, d x y * (π x y * σ y z / μ₂ y) := Finset.sum_comm
      _ = ∑ y, d x y * π x y := Finset.sum_congr rfl fun y _ => by
          rw [← Finset.mul_sum, sum_glue_right h₁ h₂ x y]
  have e2 : ∑ x, ∑ z, ∑ y, d y z * (π x y * σ y z / μ₂ y) = cost d σ := by
    unfold cost
    calc ∑ x, ∑ z, ∑ y, d y z * (π x y * σ y z / μ₂ y)
        = ∑ x, ∑ y, ∑ z, d y z * (π x y * σ y z / μ₂ y) :=
          Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ y, ∑ x, ∑ z, d y z * (π x y * σ y z / μ₂ y) := Finset.sum_comm
      _ = ∑ y, ∑ z, ∑ x, d y z * (π x y * σ y z / μ₂ y) :=
          Finset.sum_congr rfl fun y _ => Finset.sum_comm
      _ = ∑ y, ∑ z, d y z * σ y z :=
          Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => by
            rw [← Finset.mul_sum, sum_glue_left h₁ h₂ y z]
  calc cost d (glued μ₂ π σ)
      = ∑ x, ∑ z, ∑ y, d x z * (π x y * σ y z / μ₂ y) := by
        unfold cost glued
        exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => Finset.mul_sum _ _ _
    _ ≤ ∑ x, ∑ z, ∑ y,
          (d x y * (π x y * σ y z / μ₂ y) + d y z * (π x y * σ y z / μ₂ y)) := by
        refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun z _ =>
          Finset.sum_le_sum fun y _ => ?_
        rw [← add_mul]
        exact mul_le_mul_of_nonneg_right (hd x y z) (glue_term_nonneg h₁ h₂ x y z)
    _ = ∑ x, ∑ z, ∑ y, d x y * (π x y * σ y z / μ₂ y)
          + ∑ x, ∑ z, ∑ y, d y z * (π x y * σ y z / μ₂ y) := by
        simp only [Finset.sum_add_distrib]
    _ = cost d π + cost d σ := by rw [e1, e2]

/-- The triangle inequality for `W₁`. -/
theorem W1_triangle (hd0 : ∀ x y, 0 ≤ d x y) (hd : ∀ x y z, d x z ≤ d x y + d y z)
    (h₁₂ : ∃ π, IsCoupling μ₁ μ₂ π) (h₂₃ : ∃ σ, IsCoupling μ₂ μ₃ σ) :
    W1 d μ₁ μ₃ ≤ W1 d μ₁ μ₂ + W1 d μ₂ μ₃ := by
  have h : ∀ σ, IsCoupling μ₂ μ₃ σ → W1 d μ₁ μ₃ - W1 d μ₁ μ₂ ≤ cost d σ := by
    intro σ hσ
    have h' : W1 d μ₁ μ₃ - cost d σ ≤ W1 d μ₁ μ₂ := by
      refine le_W1 h₁₂ fun π hπ => ?_
      have h1 := W1_le_cost hd0 (isCoupling_glued hπ hσ)
      have h2 := cost_glued_le hd hπ hσ
      linarith
    linarith
  have h' := le_W1 h₂₃ h
  linarith

end gluing

end LLYFlow
