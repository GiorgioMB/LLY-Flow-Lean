/-
  Lemma 1 of the supplement: the certificates checked by `verify_certificates.py` prove what it claims. For an
  edge `x y`, `c` is the objective of the limit-free formula, `l a b` are the multipliers, `L a b` is
  the length of the chosen walk `P_ab`, and `m` is the coefficient `μ_y`.
-/
module

public import LLYFlow.LimitFree

@[expose] public section

set_option linter.unusedSectionVars false

namespace LLYFlow

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable {w d p : V → V → ℝ} {x y : V} {k m : ℝ} {c : V → ℝ} {l L : V → V → ℝ}

/-- **Lemma 1 of the supplement**, lower bound. It holds for every weighting, not only near the certified metric. -/
theorem certificate_lower_paper (hd : IsDist G w d) (hk : IsCurv d p x y k)
    (hc : ∀ f : V → ℝ, lap p f x - lap p f y = ∑ s, c s * f s)
    (hl : ∀ a b, 0 ≤ l a b) (hL : ∀ a b, l a b ≠ 0 → ∃ q : G.Walk a b, len w q = L a b)
    (hbal : ∀ s, s ≠ x → s ≠ y → c s + ∑ b, l s b - ∑ a, l a s = 0)
    (hm : m = c y + ∑ b, l y b - ∑ a, l a y) :
    m * d x y - ∑ a, ∑ b, l a b * L a b ≤ k := by
  obtain ⟨⟨f, ⟨hf, hfx, hfy⟩, hkf⟩, -⟩ := hk
  have hkf' : ∑ s, c s * f s = k := by rw [← hc f]; exact hkf
  have hs : ∀ s, c s * f s =
      (if s = y then m * f y else 0) + ((∑ a, l a s) * f s - (∑ b, l s b) * f s) := fun s => by
    by_cases hsy : s = y
    · rw [ite_eq_left hsy, hsy, hm]; ring
    · rw [ite_eq_right hsy]
      by_cases hsx : s = x
      · rw [hsx, hfx]; ring
      · have h1 := hbal s hsx hsy
        have hcs : c s = ∑ a, l a s - ∑ b, l s b := by linarith
        rw [hcs]; ring
  have hite : ∑ s, (if s = y then m * f y else 0) = m * f y := by simp
  have e1 : ∑ s, (∑ a, l a s) * f s = ∑ a, ∑ b, l a b * f b := by
    calc ∑ s, (∑ a, l a s) * f s = ∑ s, ∑ a, l a s * f s :=
          Finset.sum_congr rfl fun s _ => Finset.sum_mul _ _ _
      _ = ∑ a, ∑ b, l a b * f b := Finset.sum_comm
  have e2 : ∑ s, (∑ b, l s b) * f s = ∑ a, ∑ b, l a b * f a :=
    Finset.sum_congr rfl fun s _ => Finset.sum_mul _ _ _
  have h1 : k = m * f y + (∑ a, ∑ b, l a b * f b - ∑ a, ∑ b, l a b * f a) := by
    rw [← hkf', Finset.sum_congr rfl fun s _ => hs s, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, hite, e1, e2]
  have h2 : ∑ a, ∑ b, l a b * f a - ∑ a, ∑ b, l a b * f b ≤ ∑ a, ∑ b, l a b * L a b := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun b _ => ?_
    by_cases hab : l a b = 0
    · rw [hab]; simp
    · obtain ⟨q, hq⟩ := hL a b hab
      have h3 : f a - f b ≤ L a b := by
        rw [← hq]; exact (hf.le a b).trans (hd.le_len q)
      have h4 := mul_le_mul_of_nonneg_left h3 (hl a b)
      rw [mul_sub] at h4
      exact h4
  rw [← hfy]
  linarith

/-- **Lemma 1 of the supplement.** If moreover a potential `f` is admissible at `w` and has the value of the lower
bound, then this value is `𝒦(x, y)`. -/
theorem certificate_paper (hd : IsDist G w d) (hk : IsCurv d p x y k)
    (hc : ∀ f : V → ℝ, lap p f x - lap p f y = ∑ s, c s * f s)
    (hl : ∀ a b, 0 ≤ l a b) (hL : ∀ a b, l a b ≠ 0 → ∃ q : G.Walk a b, len w q = L a b)
    (hbal : ∀ s, s ≠ x → s ≠ y → c s + ∑ b, l s b - ∑ a, l a s = 0)
    (hm : m = c y + ∑ b, l y b - ∑ a, l a y) {f : V → ℝ} (hf : Admissible d x y f)
    (hval : ∑ s, c s * f s = m * d x y - ∑ a, ∑ b, l a b * L a b) :
    k = ∑ s, c s * f s := by
  refine le_antisymm ?_ ?_
  · rw [← hc f]; exact hk.2 ⟨f, hf, rfl⟩
  · rw [hval]; exact certificate_lower_paper hd hk hc hl hL hbal hm

end LLYFlow
