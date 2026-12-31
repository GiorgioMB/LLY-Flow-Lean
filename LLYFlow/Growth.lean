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

section rows

variable {α ι : Type*} [Fintype ι] {R : ι → Finset α} {c : α → ι → ℝ} {x : ι → ℝ[X]}

/-- C2, first step. There is a vector `r` that is positive where `x i = 0` and `0` elsewhere. For
every `i` with `x i = 0` one row has no weight where `x` is not `0`, and its value at `r` is
negative. -/
theorem exists_decay_vector (h : IsCoopRows R c) (hμ : ∀ μ : ℝ, 0 < μ → IsGood R c μ)
    (hx : IsPolySolution R c (fun _ => 0) x)
    (hp : IsPrincipalPart R c (fun _ => 0) (fun _ => 1) x) :
    ∃ r : ι → ℝ, (∀ i, x i = 0 → 0 < r i) ∧ (∀ i, x i ≠ 0 → r i = 0) ∧
      ∀ i, x i = 0 → ∃ a ∈ R i, (∀ j, x j ≠ 0 → c a j = 0) ∧ ∑ j, c a j * r j < 0 := by
  sorry

end rows

variable {ι : Type*} [Fintype ι] {B : ι → Finset (ι → ℝ)} {x X : ι → ℝ[X]}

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
  sorry

/-- There is at most one canonical solution. -/
theorem IsCanonical.unique (hx : IsCanonical B x) (hX : IsCanonical B X) : x = X := by
  sorry

/-- C2: a subsolution grows at most like the canonical solution. The time `t₀` and the rate `δ` do
not depend on the subsolution. -/
theorem IsCanonical.upper (hx : IsCanonical B x) :
    ∃ t₀ δ : ℝ, 0 ≤ t₀ ∧ 0 < δ ∧ ∀ y y' : ℝ → ι → ℝ,
      (∀ t : ℝ, 0 ≤ t → ∀ i, HasDerivWithinAt (fun s => y s i) (y' t i) (Set.Ici 0) t) →
      (∀ t : ℝ, 0 ≤ t → ∀ i, y' t i ≤ minMap B (y t) i) →
      ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t → ∀ i,
        y t i ≤ C * ((x i).eval (t₀ + t) + Real.exp (-δ * t)) := by
  sorry

/-- C3, the lower bound: a positive solution grows at least like every polynomial solution. The time
`T` does not depend on the positive solution. -/
theorem IsPolySolution.le_mul_flow (hB : IsCoop B)
    (hX : IsPolySolution B (fun a => a) (fun _ => 0) X) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ w : ℝ → ι → ℝ, IsMinFlow B w → ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t → ∀ i,
      0 ≤ (X i).eval (T + t) ∧ (X i).eval (T + t) ≤ C * w t i := by
  sorry

/-- C3: the order of growth of a positive solution in every coordinate. -/
theorem IsCanonical.growth (hx : IsCanonical B x) {w : ℝ → ι → ℝ} (hw : IsMinFlow B w) :
    ∃ c C δ T : ℝ, 0 < c ∧ 0 < C ∧ 0 < δ ∧ 1 ≤ T ∧ ∀ t : ℝ, T ≤ t → ∀ i,
      (x i ≠ 0 → c * t ^ (x i).natDegree ≤ w t i ∧ w t i ≤ C * t ^ (x i).natDegree) ∧
      (x i = 0 → w t i ≤ C * Real.exp (-δ * t)) := by
  sorry

/-- The canonical solution has the largest degree in every coordinate. -/
theorem IsCanonical.natDegree_le (hx : IsCanonical B x)
    (hX : IsPolySolution B (fun a => a) (fun _ => 0) X) (i : ι) :
    (x i = 0 → X i = 0) ∧ (X i).natDegree ≤ (x i).natDegree := by
  sorry

end LLYFlow
