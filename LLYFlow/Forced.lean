/-
  Minima of finitely many affine functions, for the proof of Theorem 6.7. Every coordinate of
  `y ↦ forced R c β y` is the minimum of the functions `c_a · y + β_a` over a finite set of rows
  `a`, and the coefficients `c_a` off the diagonal are nonnegative. Without the forcing `β` this is
  the map `minMap` of `MinFlow.lean`. The forcing describes the influence of coordinates that are
  already known.

  The main statement is the comparison principle: a subsolution of `y' = forced R c (β r) y` that
  starts below a supersolution stays below it. The solutions may have any sign, and the forcing may
  depend on the time in any way.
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

set_option linter.unusedVariables false in
/-- `minMap` is the case without forcing. -/
theorem minMap_eq_forced {B : ι → Finset (ι → ℝ)} (hB : IsCoop B) (w : ι → ℝ) (i : ι) :
    minMap B w i = forced B (fun a => a) (fun _ => 0) w i := by
  simp only [minMap, forced, add_zero]

theorem IsCoop.rows {B : ι → Finset (ι → ℝ)} (hB : IsCoop B) : IsCoopRows B fun a => a :=
  ⟨hB.nonempty, hB.offdiag⟩

/-- `forced R c β y i` is at most the value of each of the affine functions. -/
theorem forced_le {i : ι} {a : α} (ha : a ∈ R i) (y : ι → ℝ) :
    forced R c β y i ≤ ∑ j, c a j * y j + β a :=
  Finite.ciInf_le (fun b : {b // b ∈ R i} => ∑ j, c b.1 j * y j + β b.1) ⟨a, ha⟩

/-- The minimum is attained. -/
theorem exists_forced_eq (h : IsCoopRows R c) (β : α → ℝ) (y : ι → ℝ) (i : ι) :
    ∃ a ∈ R i, forced R c β y i = ∑ j, c a j * y j + β a := by
  have hne : Nonempty {a // a ∈ R i} := (h.nonempty i).to_subtype
  obtain ⟨a, ha⟩ : ∃ a : {a // a ∈ R i}, ∑ j, c a.1 j * y j + β a.1 = forced R c β y i :=
    exists_eq_ciInf_of_finite
  exact ⟨a.1, a.2, ha.symm⟩

/-- `forced` is homogeneous in `(y, β)`. -/
theorem forced_smul (h : IsCoopRows R c) {r : ℝ} (hr : 0 ≤ r) (y : ι → ℝ) (i : ι) :
    forced R c (fun a => r * β a) (fun j => r * y j) i = r * forced R c β y i := by
  have h0 : ∀ a, ∑ j, c a j * (r * y j) + r * β a = r * (∑ j, c a j * y j + β a) := fun a => by
    rw [mul_add, Finset.mul_sum]
    exact congrArg (· + r * β a) (Finset.sum_congr rfl fun j _ => by ring)
  refine le_antisymm ?_ ?_
  · obtain ⟨a, ha, h1⟩ := exists_forced_eq h β y i
    rw [h1, ← h0]
    exact forced_le (β := fun a => r * β a) ha fun j => r * y j
  · obtain ⟨a, ha, h1⟩ := exists_forced_eq h (fun a => r * β a) (fun j => r * y j) i
    rw [h1, h0]
    exact mul_le_mul_of_nonneg_left (forced_le ha y) hr

/-- `forced` is superadditive in `(y, β)`. -/
theorem forced_add_le (h : IsCoopRows R c) (y z : ι → ℝ) (i : ι) :
    forced R c β y i + forced R c β' z i ≤
      forced R c (fun a => β a + β' a) (fun j => y j + z j) i := by
  -- the row that is minimal for the sum
  obtain ⟨a, ha, h1⟩ := exists_forced_eq h (fun a => β a + β' a) (fun j => y j + z j) i
  have h2 := forced_le (c := c) (β := β) ha y
  have h3 := forced_le (c := c) (β := β') ha z
  have h4 : ∑ j, c a j * (y j + z j) = ∑ j, c a j * y j + ∑ j, c a j * z j := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => mul_add _ _ _
  rw [h1, h4]
  linarith

/-- `forced` is monotone and Lipschitz in `β`. -/
theorem forced_le_add (h : IsCoopRows R c) {δ : ℝ} {i : ι} (hβ : ∀ a ∈ R i, β' a ≤ β a + δ)
    (y : ι → ℝ) : forced R c β' y i ≤ forced R c β y i + δ := by
  obtain ⟨a, ha, h1⟩ := exists_forced_eq h β y i
  have h2 := forced_le (c := c) (β := β') ha y
  have h3 := hβ a ha
  rw [h1]
  linarith

/-- The sums of the coefficients of all rows have a common upper bound. -/
theorem exists_rowSum_le (R : ι → Finset α) (c : α → ι → ℝ) :
    ∃ L : ℝ, ∀ i, ∀ a ∈ R i, ∑ j, c a j ≤ L := by
  refine ⟨∑ i, ∑ a ∈ R i, |∑ j, c a j|, fun i a ha => ?_⟩
  have h1 : |∑ j, c a j| ≤ ∑ a ∈ R i, |∑ j, c a j| :=
    Finset.single_le_sum (f := fun a => |∑ j, c a j|) (fun a _ => abs_nonneg _) ha
  have h2 : ∑ a ∈ R i, |∑ j, c a j| ≤ ∑ i, ∑ a ∈ R i, |∑ j, c a j| :=
    Finset.single_le_sum (f := fun i => ∑ a ∈ R i, |∑ j, c a j|)
      (fun i _ => Finset.sum_nonneg fun a _ => abs_nonneg _) (Finset.mem_univ i)
  exact (le_abs_self _).trans (h1.trans h2)

/-- Let `M ≥ 0`, and let `y ≤ z + M` with equality at `i`. Then the coordinate `i` of `forced` at
`y` is at most the one at `z` plus `L * M`, where `L` bounds the sums of the coefficients. -/
theorem forced_le_add_mul (h : IsCoopRows R c) {L M : ℝ} (hL : ∀ i, ∀ a ∈ R i, ∑ j, c a j ≤ L)
    (hM : 0 ≤ M) {y z : ι → ℝ} (hyz : ∀ j, y j ≤ z j + M) {i : ι} (hi : y i = z i + M) :
    forced R c β y i ≤ forced R c β z i + L * M := by
  -- the row that is minimal for `z`
  obtain ⟨a, ha, h1⟩ := exists_forced_eq h β z i
  have h2 := forced_le (c := c) (β := β) ha y
  have h3 : ∑ j, c a j * y j ≤ ∑ j, (c a j * z j + c a j * M) :=
    Finset.sum_le_sum fun j _ => by
      rw [← mul_add]
      rcases eq_or_ne j i with hj | hj
      · rw [hj, hi]
      · exact mul_le_mul_of_nonneg_left (hyz j) (h.offdiag i a ha j hj)
  rw [Finset.sum_add_distrib, ← Finset.sum_mul] at h3
  have h4 := mul_le_mul_of_nonneg_right (hL i a ha) hM
  rw [h1]
  linarith

/-- **Comparison principle.** The forcing `β r` may depend on the time `r` in any way. -/
theorem forced_comparison (h : IsCoopRows R c) {β : ℝ → α → ℝ} {s t : ℝ}
    {y y' z z' : ℝ → ι → ℝ}
    (hy : ∀ r ∈ Set.Icc s t, ∀ i, HasDerivWithinAt (fun r => y r i) (y' r i) (Set.Icc s t) r)
    (hz : ∀ r ∈ Set.Icc s t, ∀ i, HasDerivWithinAt (fun r => z r i) (z' r i) (Set.Icc s t) r)
    (hy' : ∀ r ∈ Set.Icc s t, ∀ i, y' r i ≤ forced R c (β r) (y r) i)
    (hz' : ∀ r ∈ Set.Icc s t, ∀ i, forced R c (β r) (z r) i ≤ z' r i)
    (h0 : ∀ i, y s i ≤ z s i) : ∀ r ∈ Set.Icc s t, ∀ i, y r i ≤ z r i := by
  intro t₁ ht₁ i₀
  obtain ⟨L, hL⟩ := exists_rowSum_le R c
  have hsub : Set.Icc s t₁ ⊆ Set.Icc s t := Set.Icc_subset_Icc_right ht₁.2
  -- the functions `e^{-L (r - s)} (y r i - z r i)` and the constant `0`
  obtain ⟨F, hF0, hF1⟩ : ∃ F : Option ι → ℝ → ℝ, (∀ r, F none r = 0) ∧
      ∀ i r, F (some i) r = Real.exp (-L * (r - s)) * (y r i - z r i) :=
    ⟨fun o r => o.elim 0 fun i => Real.exp (-L * (r - s)) * (y r i - z r i),
      fun _ => rfl, fun _ _ => rfl⟩
  -- the largest of them, at every time
  choose k hk using fun r : ℝ => Finite.exists_max fun o : Option ι => F o r
  have hk' : ∀ (r : ℝ) (o : Option ι), F o r ≤ F (k r) r := hk
  -- it does not increase
  have hmax : F (k t₁) t₁ ≤ F (k s) s := by
    refine max_le_of_deriv_nonpos (F := F) (M := fun r => F (k r) r) ht₁.1
      (fun r _ o => hk' r o) (fun r _ => ⟨k r, rfl⟩) fun r hr o => ?_
    cases o with
    | none =>
      have h1 : F none = fun _ => 0 := funext hF0
      rw [h1]
      exact ⟨0, hasDerivWithinAt_const r _ 0, fun _ => le_rfl⟩
    | some i =>
      have h1 : F (some i) = fun r => Real.exp (-L * (r - s)) * (y r i - z r i) := funext (hF1 i)
      have hd : HasDerivWithinAt (F (some i))
          (Real.exp (-L * (r - s)) * (-L * 1) * (y r i - z r i) +
            Real.exp (-L * (r - s)) * (y' r i - z' r i)) (Set.Icc s t₁) r := by
        rw [h1]
        exact (((hasDerivAt_id' r).sub_const s).const_mul (-L)).exp.hasDerivWithinAt.fun_mul
          (((hy r (hsub hr) i).fun_sub (hz r (hsub hr) i)).mono hsub)
      refine ⟨_, hd, fun hq => ?_⟩
      -- `i` attains the maximum: `y - z` is largest at `i`, and it is `≥ 0` there
      have hq' : F (some i) r = F (k r) r := hq
      have hE : 0 < Real.exp (-L * (r - s)) := Real.exp_pos _
      have h2 : 0 ≤ y r i - z r i := by
        have h3 := hk' r none
        rw [← hq', hF0, hF1] at h3
        exact (mul_nonneg_iff_of_pos_left hE).1 h3
      have h4 : ∀ j, y r j ≤ z r j + (y r i - z r i) := fun j => by
        have h5 := hk' r (some j)
        rw [← hq', hF1, hF1] at h5
        have h6 := le_of_mul_le_mul_left h5 hE
        linarith
      have h5 := forced_le_add_mul (β := β r) h hL h2 h4 (i := i) (by ring)
      have h6 := hy' r (hsub hr) i
      have h7 := hz' r (hsub hr) i
      have h8 : y' r i - z' r i ≤ L * (y r i - z r i) := by linarith
      have h9 := mul_le_mul_of_nonneg_left h8 hE.le
      linarith
  -- and it is `≤ 0` at the beginning
  have h1 : ∀ o, F o s ≤ 0 := fun o => by
    cases o with
    | none => exact (hF0 s).le
    | some i =>
      rw [hF1]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.2 (h0 i))
  have h2 := (hk' t₁ (some i₀)).trans (hmax.trans (h1 (k s)))
  rw [hF1] at h2
  exact sub_nonpos.1 (nonpos_of_mul_nonpos_right h2 (Real.exp_pos _))

end LLYFlow
