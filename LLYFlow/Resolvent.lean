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
  `w ↦ minMap B w - r w` is again a minimum of linear functions, and its flow is the flow of
  `minMap B` times `e^{-r t}`.

  No Perron–Frobenius theorem is used. The proofs are still missing.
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
  sorry

/-- A2: the linear equation `μ u = A u + b` has a solution. -/
theorem exists_linear_solution {A : ι → ι → ℝ} (hA : ∀ i j, j ≠ i → 0 ≤ A i j) {μ : ℝ} {y : ι → ℝ}
    (hy : ∀ i, 0 < y i) (hAy : ∀ i, ∑ j, A i j * y j < μ * y i) (b : ι → ℝ) :
    ∃ u : ι → ℝ, ∀ i, μ * u i = ∑ j, A i j * u j + b i := by
  sorry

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
  sorry

/-- A5: a subsolution lies below the solution. -/
theorem IsResolvent.ge_of_sub (h : IsCoopRows R c) {μ : ℝ} (hβ : ∀ i, ∀ a ∈ R i, 0 ≤ β a)
    {b y : ι → ℝ} (hb : ∀ i, 0 < b i) (hy : IsResolvent R c β b μ y) {u : ι → ℝ}
    (hu : ∀ i, μ * u i ≤ forced R c β u i + b i) (i : ι) : u i ≤ y i := by
  sorry

/-- A5: the solution is unique. -/
theorem IsResolvent.unique (h : IsCoopRows R c) {μ : ℝ} (hβ : ∀ i, ∀ a ∈ R i, 0 ≤ β a)
    {b y z : ι → ℝ} (hb : ∀ i, 0 < b i) (hy : IsResolvent R c β b μ y)
    (hz : IsResolvent R c β b μ z) : y = z := by
  sorry

/-- A6: the threshold. -/
theorem exists_threshold [Nonempty ι] (h : IsCoopRows R c) :
    ∃ r : ℝ, (∀ μ : ℝ, r < μ → IsGood R c μ) ∧ ¬IsGood R c r := by
  sorry

open Classical in
/-- The rows of `w ↦ minMap B w - r w`. -/
noncomputable def shiftRows (B : ι → Finset (ι → ℝ)) (r : ℝ) (i : ι) : Finset (ι → ℝ) :=
  (B i).image fun a j => a j - if j = i then r else 0

theorem IsCoop.shiftRows {B : ι → Finset (ι → ℝ)} (hB : IsCoop B) (r : ℝ) :
    IsCoop (shiftRows B r) := by
  sorry

theorem minMap_shiftRows {B : ι → Finset (ι → ℝ)} (hB : IsCoop B) (r : ℝ) (w : ι → ℝ) (i : ι) :
    minMap (shiftRows B r) w i = minMap B w i - r * w i := by
  sorry

/-- The factor `e^{-r t}` turns a solution for `B` into a solution for the shifted rows. -/
theorem IsMinFlow.shiftRows {B : ι → Finset (ι → ℝ)} (hB : IsCoop B) {w : ℝ → ι → ℝ}
    (hw : IsMinFlow B w) (r : ℝ) :
    IsMinFlow (shiftRows B r) fun t i => Real.exp (-(r * t)) * w t i := by
  sorry

end LLYFlow
