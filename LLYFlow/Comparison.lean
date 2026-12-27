/-
  Lemma 6.4 (one-sided comparison). `E` is the edge set, `A` an irreducible matrix with nonnegative
  off-diagonal entries, `wstar` its Perron vector and `κ = -λ₁(A)`. The positive left eigenvector `π`
  is a hypothesis; the paper takes it from the Perron–Frobenius theorem.
-/
module

public import Mathlib

@[expose] public section

namespace LLYFlow

variable {E : Type*} [Fintype E]

/-- The linear algebra of **Lemma 6.4**: if `A v ≥ -κ v`, then `v` is a multiple of `wstar`. -/
theorem one_sided_linear [Nonempty E] {A : E → E → ℝ} {κ : ℝ} {wstar π v : E → ℝ}
    (hoff : ∀ e f, e ≠ f → 0 ≤ A e f)
    (hirr : ∀ e f, Relation.ReflTransGen (fun a b => a ≠ b ∧ 0 < A a b) e f)
    (hpos : ∀ e, 0 < wstar e) (hstar : ∀ e, ∑ f, A e f * wstar f = -κ * wstar e)
    (hπ : ∀ e, 0 < π e) (hleft : ∀ f, ∑ e, π e * A e f = -κ * π f)
    (hv : ∀ e, -κ * v e ≤ ∑ f, A e f * v f) :
    ∃ c : ℝ, ∀ e, v e = c * wstar e := by
  -- pairing with `π` turns the inequality into an equality
  have hsum : ∑ e, π e * (∑ f, A e f * v f + κ * v e) = 0 := by
    have e1 : ∑ e, π e * ∑ f, A e f * v f = ∑ f, -κ * π f * v f := by
      calc ∑ e, π e * ∑ f, A e f * v f = ∑ e, ∑ f, π e * A e f * v f :=
            Finset.sum_congr rfl fun e _ => by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun f _ => by ring
        _ = ∑ f, ∑ e, π e * A e f * v f := Finset.sum_comm
        _ = ∑ f, -κ * π f * v f :=
            Finset.sum_congr rfl fun f _ => by rw [← Finset.sum_mul, hleft f]
    calc ∑ e, π e * (∑ f, A e f * v f + κ * v e)
        = ∑ e, π e * ∑ f, A e f * v f + ∑ e, κ * π e * v e := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun e _ => by ring
      _ = 0 := by
          rw [e1, ← Finset.sum_add_distrib]
          exact Finset.sum_eq_zero fun f _ => by ring
  have hterm : ∀ e, 0 ≤ π e * (∑ f, A e f * v f + κ * v e) := fun e =>
    mul_nonneg (hπ e).le (by have := hv e; linarith)
  have heq : ∀ e, ∑ f, A e f * v f = -κ * v e := fun e => by
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun e _ => hterm e)).1 hsum e (Finset.mem_univ e)
    have h1 := (mul_eq_zero.1 h0).resolve_left (hπ e).ne'
    linarith
  -- subtract the largest multiple of `wstar` below `v`
  obtain ⟨e₀, he₀⟩ := Finite.exists_min (fun e => v e / wstar e)
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = v e₀ / wstar e₀ := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : E → ℝ, ∀ e, u e = v e - c * wstar e := ⟨_, fun _ => rfl⟩
  have hu0 : ∀ e, 0 ≤ u e := fun e => by
    have h1 : c ≤ v e / wstar e := by rw [hc]; exact he₀ e
    have h2 := (le_div_iff₀ (hpos e)).1 h1
    rw [hu]; linarith
  have hue₀ : u e₀ = 0 := by
    rw [hu, hc, div_mul_cancel₀ _ (hpos e₀).ne', sub_self]
  have hAu : ∀ e, ∑ f, A e f * u f = -κ * u e := fun e => by
    calc ∑ f, A e f * u f = ∑ f, (A e f * v f - c * (A e f * wstar f)) :=
          Finset.sum_congr rfl fun f _ => by rw [hu]; ring
      _ = ∑ f, A e f * v f - c * ∑ f, A e f * wstar f := by
          rw [Finset.sum_sub_distrib, Finset.mul_sum]
      _ = -κ * u e := by rw [heq e, hstar e, hu]; ring
  -- zeros of `u` propagate along the arcs of `A`
  have hprop : ∀ e f, u e = 0 → e ≠ f → 0 < A e f → u f = 0 := fun e f hz hef hA => by
    have hs : ∑ g, A e g * u g = 0 := by rw [hAu e, hz, mul_zero]
    have hn : ∀ g, 0 ≤ A e g * u g := fun g => by
      by_cases hg : e = g
      · have h0 : A e g * u g = 0 := by rw [← hg, hz, mul_zero]
        exact h0.ge
      · exact mul_nonneg (hoff e g hg) (hu0 g)
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun g _ => hn g)).1 hs f (Finset.mem_univ f)
    exact (mul_eq_zero.1 h1).resolve_left hA.ne'
  have hall : ∀ e, u e = 0 := fun e => by
    have hreach := hirr e₀ e
    induction hreach with
    | refl => exact hue₀
    | tail _ hbc ih => exact hprop _ _ ih hbc.1 hbc.2
  refine ⟨c, fun e => ?_⟩
  have h1 := hall e
  rw [hu] at h1
  linarith

/-- **Lemma 6.4.** Let `K w ≥ -A w` on the cone `C`, and let `K wstar = -A wstar` at the Perron vector
`wstar`. Then `wstar` is an Einstein metric with constant `κ`, and every Einstein metric `v` in `C`
with the same constant is a multiple of `wstar`. (By Theorem 4.2 (iv) all Einstein metrics in the
geodesic cone have the same constant.) -/
theorem one_sided_paper [Nonempty E] {C : Set (E → ℝ)} {K : (E → ℝ) → E → ℝ} {A : E → E → ℝ}
    {κ : ℝ} {wstar π : E → ℝ} (hK : ∀ w ∈ C, ∀ e, -∑ f, A e f * w f ≤ K w e)
    (hKstar : ∀ e, K wstar e = -∑ f, A e f * wstar f)
    (hoff : ∀ e f, e ≠ f → 0 ≤ A e f)
    (hirr : ∀ e f, Relation.ReflTransGen (fun a b => a ≠ b ∧ 0 < A a b) e f)
    (hpos : ∀ e, 0 < wstar e) (hstar : ∀ e, ∑ f, A e f * wstar f = -κ * wstar e)
    (hπ : ∀ e, 0 < π e) (hleft : ∀ f, ∑ e, π e * A e f = -κ * π f) :
    (∀ e, K wstar e = κ * wstar e) ∧
      ∀ v ∈ C, (∀ e, K v e = κ * v e) → ∃ c : ℝ, ∀ e, v e = c * wstar e := by
  refine ⟨fun e => by rw [hKstar e, hstar e]; ring, fun v hvC hv => ?_⟩
  refine one_sided_linear hoff hirr hpos hstar hπ hleft fun e => ?_
  have h1 := hK v hvC e
  rw [hv e] at h1
  linarith

end LLYFlow
