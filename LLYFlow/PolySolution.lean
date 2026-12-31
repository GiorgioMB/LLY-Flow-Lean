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

  The proofs are still missing.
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
  sorry

theorem laplace_derivative {μ : ℝ} (hμ : μ ≠ 0) (p : ℝ[X]) :
    laplace μ p.derivative = μ * laplace μ p - p.eval 0 := by
  sorry

/-- The growth of the transform for `μ → 0`. -/
theorem tendsto_pow_mul_laplace {p : ℝ[X]} {k : ℕ} (hp : p.natDegree ≤ k) :
    Tendsto (fun μ => μ ^ (k + 1) * laplace μ p) (𝓝[>] 0) (𝓝 (p.coeff k * k.factorial)) := by
  sorry

theorem tendsto_laplace_atTop {p : ℝ[X]} (hp : 0 < p.leadingCoeff) :
    Tendsto (fun μ => laplace μ p) (𝓝[>] 0) atTop := by
  sorry

/-- A polynomial is nonnegative for large times if and only if its leading coefficient is. -/
theorem eventually_eval_nonneg_iff {p : ℝ[X]} :
    (∀ᶠ t in atTop, 0 ≤ p.eval t) ↔ 0 ≤ p.leadingCoeff := by
  sorry

/-- B1 for the transform: if it is bounded below at a sequence `μ → 0`, then the leading coefficient
is nonnegative. -/
theorem leadingCoeff_nonneg_of_laplace {p : ℝ[X]} {K : ℝ}
    (h : ∃ᶠ μ in 𝓝[>] (0 : ℝ), K ≤ laplace μ p) : 0 ≤ p.leadingCoeff := by
  sorry

/-- If the transform is bounded at a sequence `μ → 0`, then the polynomial is `0`. -/
theorem eq_zero_of_laplace {p : ℝ[X]} {K : ℝ}
    (h : ∃ᶠ μ in 𝓝[>] (0 : ℝ), |laplace μ p| ≤ K) : p = 0 := by
  sorry

/-- B1: a polynomial that is nonnegative at a sequence `μ → 0` is nonnegative for all small `μ`. -/
theorem eventually_eval_nonneg {p : ℝ[X]} (h : ∃ᶠ μ in 𝓝[>] (0 : ℝ), 0 ≤ p.eval μ) :
    ∀ᶠ μ in 𝓝[>] (0 : ℝ), 0 ≤ p.eval μ := by
  sorry

end laplace

variable {α ι : Type*} [Fintype ι] {R : ι → Finset α} {c : α → ι → ℝ} {β : α → ℝ[X]}
  {b : ι → ℝ} {x : ι → ℝ[X]}

/-- B2: the linear case. No signs are assumed. -/
theorem exists_linear_polySolution (A : ι → ι → ℝ) (β : ι → ℝ[X]) (b : ι → ℝ) :
    ∃ x : ι → ℝ[X],
      (∀ i, (x i).derivative = ∑ j, Polynomial.C (A i j) * x j + β i) ∧
      ((∀ i, β i = 0) → ∀ i, (x i).natDegree < Fintype.card ι) ∧
      ∃ K : ℝ, ∀ᶠ μ in 𝓝[>] (0 : ℝ), ∀ y : ι → ℝ,
        (∀ i, μ * y i = ∑ j, A i j * y j + laplace μ (β i) + b i) →
          ∀ i, |y i - laplace μ (x i)| ≤ K := by
  sorry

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

/-- For small `μ` the resolvent equation has a positive solution. -/
theorem eventually_exists_resolvent (h : IsCoopRows R c) (hμ : ∀ μ : ℝ, 0 < μ → IsGood R c μ)
    (hβ : ∀ i, ∀ a ∈ R i, ∀ᶠ t in atTop, 0 ≤ (β a).eval t) (hb : ∀ i, 0 < b i) :
    ∀ᶠ μ in 𝓝[>] (0 : ℝ), ∃ y : ι → ℝ, IsResolvent R c (fun a => laplace μ (β a)) b μ y := by
  sorry

/-- B3, B5: the polynomial solution. -/
theorem exists_polySolution (h : IsCoopRows R c) (hμ : ∀ μ : ℝ, 0 < μ → IsGood R c μ)
    (hβ : ∀ i, ∀ a ∈ R i, ∀ᶠ t in atTop, 0 ≤ (β a).eval t) (hb : ∀ i, 0 < b i) :
    ∃ x : ι → ℝ[X], IsPolySolution R c β x ∧ IsPrincipalPart R c β b x := by
  sorry

/-- The principal part determines the polynomials. -/
theorem IsPrincipalPart.unique (h : IsCoopRows R c) (hμ : ∀ μ : ℝ, 0 < μ → IsGood R c μ)
    (hβ : ∀ i, ∀ a ∈ R i, ∀ᶠ t in atTop, 0 ≤ (β a).eval t) (hb : ∀ i, 0 < b i) {x' : ι → ℝ[X]}
    (hx : IsPrincipalPart R c β b x) (hx' : IsPrincipalPart R c β b x') : x = x' := by
  sorry

/-- B4: without forcing the principal part is not `0`, if `0` is not good. -/
theorem IsPrincipalPart.exists_ne_zero (h : IsCoopRows R c) (hμ : ∀ μ : ℝ, 0 < μ → IsGood R c μ)
    (h0 : ¬IsGood R c 0) (hb : ∀ i, 0 < b i) (hx : IsPrincipalPart R c (fun _ => 0) b x) :
    ∃ i, x i ≠ 0 := by
  sorry

/-- Without forcing the degrees are smaller than the number of coordinates. -/
theorem IsPrincipalPart.natDegree_lt (h : IsCoopRows R c) (hμ : ∀ μ : ℝ, 0 < μ → IsGood R c μ)
    (hb : ∀ i, 0 < b i) (hx : IsPrincipalPart R c (fun _ => 0) b x) (i : ι) :
    (x i).natDegree < Fintype.card ι := by
  sorry

/-- In every coordinate one row is minimal for all large times. So a polynomial solution solves a
linear equation. -/
theorem IsPolySolution.exists_row (h : IsCoopRows R c) (hx : IsPolySolution R c β x) (i : ι) :
    ∃ a ∈ R i, (x i).derivative = ∑ j, Polynomial.C (c a j) * x j + β a := by
  sorry

/-- The coefficients of the highest power of `t` are nonnegative. -/
theorem IsPolySolution.coeff_nonneg (hx : IsPolySolution R c β x) {m : ℕ} {i : ι}
    (hm : (x i).natDegree ≤ m) : 0 ≤ (x i).coeff m := by
  sorry

/-- Without forcing, the vector of the coefficients of the highest power is a zero of
`forced R c 0`. -/
theorem IsPolySolution.forced_coeff (h : IsCoopRows R c) (hx : IsPolySolution R c (fun _ => 0) x)
    {m : ℕ} (hm : ∀ i, (x i).natDegree ≤ m) (i : ι) :
    forced R c (fun _ => 0) (fun j => (x j).coeff m) i = 0 := by
  sorry

end LLYFlow
