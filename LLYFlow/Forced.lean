/-
  Minima of finitely many affine functions, for the proof of Theorem 6.7. Every coordinate of
  `y ↦ forced R c β y` is the minimum of the functions `c_a · y + β_a` over a finite set of rows
  `a`, and the coefficients `c_a` off the diagonal are nonnegative. Without the forcing `β` this is
  the map `minMap` of `MinFlow.lean`. The forcing describes the influence of coordinates that are
  already known.

  The main statement is the comparison principle: a subsolution of `y' = forced R c (β r) y` that
  starts below a supersolution stays below it. The solutions may have any sign, and the forcing may
  depend on the time in any way.

  The proofs are still missing.
-/
module

public import LLYFlow.MinFlow

@[expose] public section

set_option linter.unusedSectionVars false

namespace LLYFlow

/-- `forced R c β y i` is the minimum of the affine functions `∑ j, c a j * y j + β a` over the rows
`a ∈ R i`. The rows are elements of any type `α`; `c a` are the coefficients of `a` and `β a` is its
forcing. -/
noncomputable def forced {α ι : Type*} [Fintype ι] (R : ι → Finset α) (c : α → ι → ℝ) (β : α → ℝ)
    (y : ι → ℝ) (i : ι) : ℝ :=
  ⨅ a : {a // a ∈ R i}, (∑ j, c a.1 j * y j + β a.1)

/-- There is a row for every `i`, and the coefficients off the diagonal are nonnegative. -/
structure IsCoopRows {α ι : Type*} (R : ι → Finset α) (c : α → ι → ℝ) : Prop where
  nonempty : ∀ i, (R i).Nonempty
  offdiag : ∀ i, ∀ a ∈ R i, ∀ j, j ≠ i → 0 ≤ c a j

variable {α ι : Type*} [Fintype ι] {R : ι → Finset α} {c : α → ι → ℝ} {β β' : α → ℝ}

/-- `minMap` is the case without forcing. -/
theorem minMap_eq_forced {B : ι → Finset (ι → ℝ)} (hB : IsCoop B) (w : ι → ℝ) (i : ι) :
    minMap B w i = forced B (fun a => a) (fun _ => 0) w i := by
  sorry

theorem IsCoop.rows {B : ι → Finset (ι → ℝ)} (hB : IsCoop B) : IsCoopRows B fun a => a := by
  sorry

/-- `forced R c β y i` is at most the value of each of the affine functions. -/
theorem forced_le {i : ι} {a : α} (ha : a ∈ R i) (y : ι → ℝ) :
    forced R c β y i ≤ ∑ j, c a j * y j + β a := by
  sorry

/-- The minimum is attained. -/
theorem exists_forced_eq (h : IsCoopRows R c) (β : α → ℝ) (y : ι → ℝ) (i : ι) :
    ∃ a ∈ R i, forced R c β y i = ∑ j, c a j * y j + β a := by
  sorry

/-- `forced` is homogeneous in `(y, β)`. -/
theorem forced_smul (h : IsCoopRows R c) {r : ℝ} (hr : 0 ≤ r) (y : ι → ℝ) (i : ι) :
    forced R c (fun a => r * β a) (fun j => r * y j) i = r * forced R c β y i := by
  sorry

/-- `forced` is superadditive in `(y, β)`. -/
theorem forced_add_le (h : IsCoopRows R c) (y z : ι → ℝ) (i : ι) :
    forced R c β y i + forced R c β' z i ≤
      forced R c (fun a => β a + β' a) (fun j => y j + z j) i := by
  sorry

/-- `forced` is monotone and Lipschitz in `β`. -/
theorem forced_le_add (h : IsCoopRows R c) {δ : ℝ} {i : ι} (hβ : ∀ a ∈ R i, β' a ≤ β a + δ)
    (y : ι → ℝ) : forced R c β' y i ≤ forced R c β y i + δ := by
  sorry

/-- **Comparison principle.** The forcing `β r` may depend on the time `r` in any way. -/
theorem forced_comparison (h : IsCoopRows R c) {β : ℝ → α → ℝ} {s t : ℝ}
    {y y' z z' : ℝ → ι → ℝ}
    (hy : ∀ r ∈ Set.Icc s t, ∀ i, HasDerivWithinAt (fun r => y r i) (y' r i) (Set.Icc s t) r)
    (hz : ∀ r ∈ Set.Icc s t, ∀ i, HasDerivWithinAt (fun r => z r i) (z' r i) (Set.Icc s t) r)
    (hy' : ∀ r ∈ Set.Icc s t, ∀ i, y' r i ≤ forced R c (β r) (y r) i)
    (hz' : ∀ r ∈ Set.Icc s t, ∀ i, forced R c (β r) (z r) i ≤ z' r i)
    (h0 : ∀ i, y s i ≤ z s i) : ∀ r ∈ Set.Icc s t, ∀ i, y r i ≤ z r i := by
  sorry

end LLYFlow
