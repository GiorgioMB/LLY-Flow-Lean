/-
  Kantorovich duality on a finite space whose cost is a pseudometric, and Lemma 2.1 for the
  Wasserstein distance: `W₁ = d - h 𝒦` for the measures of idleness `1 - h ≥ 1/2`. So the curvature
  `lly`, which is defined by the limit-free formula (2.4), is the Lin–Lu–Yau curvature.

  The marginals and the cost of all plans of total mass one form a compact convex set. If no
  coupling of `μ` and `ν` has cost at most `m`, this set is separated from the points `(μ, ν, t)`,
  `t ≤ m`, by a linear functional `(α, β, -s)`. Then `F(y) = min_x (s d(x, y) - α(x))` is a
  potential with Lipschitz constant `s`, and it violates the dual bound.
-/
module

public import LLYFlow.Flow

@[expose] public section

set_option linter.unusedSectionVars false

open Filter Topology

namespace LLYFlow

variable {V : Type*} [Fintype V]

section duality

variable {d : V → V → ℝ} {μ ν : V → ℝ} {m : ℝ}

/-- The row sums, the column sums and the cost of a function on the pairs. -/
def margins (d : V → V → ℝ) (π : V × V → ℝ) : V ⊕ V ⊕ Unit → ℝ
  | Sum.inl x => ∑ y, π (x, y)
  | Sum.inr (Sum.inl y) => ∑ x, π (x, y)
  | Sum.inr (Sum.inr _) => ∑ x, ∑ y, d x y * π (x, y)

theorem isLinearMap_margins (d : V → V → ℝ) : IsLinearMap ℝ (margins d) where
  map_add π σ := by
    funext i
    rcases i with x | y | t
    · show ∑ y, (π (x, y) + σ (x, y)) = ∑ y, π (x, y) + ∑ y, σ (x, y)
      rw [Finset.sum_add_distrib]
    · show ∑ x, (π (x, y) + σ (x, y)) = ∑ x, π (x, y) + ∑ x, σ (x, y)
      rw [Finset.sum_add_distrib]
    · show ∑ x, ∑ y, d x y * (π (x, y) + σ (x, y)) =
        ∑ x, ∑ y, d x y * π (x, y) + ∑ x, ∑ y, d x y * σ (x, y)
      simp only [mul_add, Finset.sum_add_distrib]
  map_smul c π := by
    funext i
    rcases i with x | y | t
    · show ∑ y, c * π (x, y) = c * ∑ y, π (x, y)
      rw [Finset.mul_sum]
    · show ∑ x, c * π (x, y) = c * ∑ x, π (x, y)
      rw [Finset.mul_sum]
    · show ∑ x, ∑ y, d x y * (c * π (x, y)) = c * ∑ x, ∑ y, d x y * π (x, y)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => by ring

theorem continuous_margins (d : V → V → ℝ) : Continuous (margins d) := by
  refine continuous_pi fun i => ?_
  rcases i with x | y | t
  · show Continuous fun π : V × V → ℝ => ∑ y, π (x, y)
    fun_prop
  · show Continuous fun π : V × V → ℝ => ∑ x, π (x, y)
    fun_prop
  · show Continuous fun π : V × V → ℝ => ∑ x, ∑ y, d x y * π (x, y)
    fun_prop

/-- The nonnegative functions on the pairs with sum one. -/
def plans (V : Type*) [Fintype V] : Set (V × V → ℝ) :=
  (⋂ q, {π | 0 ≤ π q}) ∩ {π | ∑ q, π q = 1}

theorem plans_nonneg {π : V × V → ℝ} (h : π ∈ plans V) (q : V × V) : 0 ≤ π q :=
  Set.mem_iInter.1 h.1 q

theorem plans_sum {π : V × V → ℝ} (h : π ∈ plans V) : ∑ q, π q = 1 := h.2

theorem mem_plans {π : V × V → ℝ} (h0 : ∀ q, 0 ≤ π q) (h1 : ∑ q, π q = 1) : π ∈ plans V :=
  ⟨Set.mem_iInter.2 h0, h1⟩

theorem isCompact_plans : IsCompact (plans V) := by
  have hc : IsClosed (plans V) :=
    IsClosed.inter (isClosed_iInter fun q => isClosed_le continuous_const (continuous_apply q))
      (isClosed_eq (by fun_prop) continuous_const)
  have hbox : IsCompact (Set.univ.pi fun _ : V × V => Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  refine IsCompact.of_isClosed_subset hbox hc fun π hπ => Set.mem_univ_pi.2 fun q => ?_
  refine ⟨plans_nonneg hπ q, ?_⟩
  rw [← plans_sum hπ]
  exact Finset.single_le_sum (fun r _ => plans_nonneg hπ r) (Finset.mem_univ q)

theorem convex_plans : Convex ℝ (plans V) := by
  intro π hπ σ hσ a b ha hb hab
  refine mem_plans (fun q => ?_) ?_
  · show 0 ≤ a * π q + b * σ q
    exact add_nonneg (mul_nonneg ha (plans_nonneg hπ q)) (mul_nonneg hb (plans_nonneg hσ q))
  · show ∑ q, (a * π q + b * σ q) = 1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, plans_sum hπ, plans_sum hσ,
      mul_one, mul_one, hab]

/-- The marginals `μ` and `ν`, with a cost of at most `m`. -/
def targets (μ ν : V → ℝ) (m : ℝ) : Set (V ⊕ V ⊕ Unit → ℝ) :=
  (⋂ x, {b | b (Sum.inl x) = μ x}) ∩
    ((⋂ y, {b | b (Sum.inr (Sum.inl y)) = ν y}) ∩ {b | b (Sum.inr (Sum.inr ())) ≤ m})

theorem isClosed_targets : IsClosed (targets μ ν m) :=
  IsClosed.inter (isClosed_iInter fun _ => isClosed_eq (continuous_apply _) continuous_const)
    (IsClosed.inter (isClosed_iInter fun _ => isClosed_eq (continuous_apply _) continuous_const)
      (isClosed_le (continuous_apply _) continuous_const))

theorem convex_targets : Convex ℝ (targets μ ν m) := by
  intro b hb c hc s t hs ht hst
  have b1 : ∀ x, b (Sum.inl x) = μ x := Set.mem_iInter.1 hb.1
  have c1 : ∀ x, c (Sum.inl x) = μ x := Set.mem_iInter.1 hc.1
  have b2 : ∀ y, b (Sum.inr (Sum.inl y)) = ν y := Set.mem_iInter.1 hb.2.1
  have c2 : ∀ y, c (Sum.inr (Sum.inl y)) = ν y := Set.mem_iInter.1 hc.2.1
  have b3 : b (Sum.inr (Sum.inr ())) ≤ m := hb.2.2
  have c3 : c (Sum.inr (Sum.inr ())) ≤ m := hc.2.2
  refine ⟨Set.mem_iInter.2 fun x => ?_, Set.mem_iInter.2 fun y => ?_, ?_⟩
  · show s * b (Sum.inl x) + t * c (Sum.inl x) = μ x
    rw [b1 x, c1 x, ← add_mul, hst, one_mul]
  · show s * b (Sum.inr (Sum.inl y)) + t * c (Sum.inr (Sum.inl y)) = ν y
    rw [b2 y, c2 y, ← add_mul, hst, one_mul]
  · show s * b (Sum.inr (Sum.inr ())) + t * c (Sum.inr (Sum.inr ())) ≤ m
    have h1 := mul_le_mul_of_nonneg_left b3 hs
    have h2 := mul_le_mul_of_nonneg_left c3 ht
    have h3 : s * m + t * m = m := by rw [← add_mul, hst, one_mul]
    linarith

/-- A linear functional of the marginals and the cost, as an integral over the pairs. -/
theorem sum_margins (d : V → V → ℝ) (α β : V → ℝ) (g : ℝ) (π : V × V → ℝ) :
    ∑ x, (∑ y, π (x, y)) * α x + (∑ y, (∑ x, π (x, y)) * β y +
      (∑ x, ∑ y, d x y * π (x, y)) * g) =
      ∑ q : V × V, π q * (α q.1 + β q.2 + d q.1 q.2 * g) := by
  have e1 : ∑ x, (∑ y, π (x, y)) * α x = ∑ x, ∑ y, π (x, y) * α x :=
    Finset.sum_congr rfl fun x _ => by rw [Finset.sum_mul]
  have e2 : ∑ y, (∑ x, π (x, y)) * β y = ∑ x, ∑ y, π (x, y) * β y := by
    have e : ∑ y, (∑ x, π (x, y)) * β y = ∑ y, ∑ x, π (x, y) * β y :=
      Finset.sum_congr rfl fun y _ => by rw [Finset.sum_mul]
    rw [e, Finset.sum_comm]
  have e3 : (∑ x, ∑ y, d x y * π (x, y)) * g = ∑ x, ∑ y, d x y * π (x, y) * g := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ => by rw [Finset.sum_mul]
  rw [e1, e2, e3, Fintype.sum_prod_type, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  show π (x, y) * α x + (π (x, y) * β y + d x y * π (x, y) * g) =
    π (x, y) * (α x + β y + d x y * g)
  ring

/-- **Kantorovich duality**, the nontrivial part. If every `1`-Lipschitz function `f` satisfies
`∫ f dν - ∫ f dμ ≤ m`, then some coupling of `μ` and `ν` has cost at most `m`. -/
theorem exists_coupling_le (hself : ∀ x, d x x = 0) (hsymm : ∀ x y, d x y = d y x)
    (htri : ∀ x y z, d x z ≤ d x y + d y z) (hμ : IsProb μ) (hν : IsProb ν)
    (hm : ∀ f : V → ℝ, Lip d f → ∑ x, f x * ν x - ∑ x, f x * μ x ≤ m) :
    ∃ π : V → V → ℝ, IsCoupling μ ν π ∧ cost d π ≤ m := by
  classical
  by_contra hcon
  have hdis : Disjoint (margins d '' plans V) (targets μ ν m) := by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨π, hπ, rfl⟩ hb
    exact hcon ⟨fun x y => π (x, y), ⟨fun x y => plans_nonneg hπ (x, y),
      fun x => Set.mem_iInter.1 hb.1 x, fun y => Set.mem_iInter.1 hb.2.1 y⟩, hb.2.2⟩
  obtain ⟨f, u, v, h1, huv, h2⟩ := geometric_hahn_banach_compact_closed
    (convex_plans.is_linear_image (isLinearMap_margins d))
    (isCompact_plans.image (continuous_margins d)) convex_targets isClosed_targets hdis
  -- the functional in coordinates
  obtain ⟨c, hc⟩ : ∃ c : V ⊕ V ⊕ Unit → ℝ, ∀ a : V ⊕ V ⊕ Unit → ℝ, f a = ∑ i, a i * c i := by
    refine ⟨fun i => f fun j => if i = j then 1 else 0, fun a => ?_⟩
    have h := LinearMap.pi_apply_eq_sum_univ (f : (V ⊕ V ⊕ Unit → ℝ) →ₗ[ℝ] ℝ) a
    simp only [smul_eq_mul] at h
    exact h
  obtain ⟨α, hα⟩ : ∃ α : V → ℝ, ∀ x, α x = c (Sum.inl x) := ⟨_, fun _ => rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : V → ℝ, ∀ y, β y = c (Sum.inr (Sum.inl y)) := ⟨_, fun _ => rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = c (Sum.inr (Sum.inr ())) := ⟨_, rfl⟩
  have hexp : ∀ a : V ⊕ V ⊕ Unit → ℝ, f a = ∑ x, a (Sum.inl x) * α x +
      (∑ y, a (Sum.inr (Sum.inl y)) * β y + a (Sum.inr (Sum.inr ())) * g) := fun a => by
    have h := hc a
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at h
    have h3 : ∑ t : Unit, a (Sum.inr (Sum.inr t)) * c (Sum.inr (Sum.inr t)) =
        a (Sum.inr (Sum.inr ())) * c (Sum.inr (Sum.inr ())) := by simp
    rw [h3, ← hg] at h
    simp only [← hα, ← hβ] at h
    exact h
  -- the two sides of the separation
  have hplan : ∀ π ∈ plans V, ∑ q : V × V, π q * (α q.1 + β q.2 + d q.1 q.2 * g) < u :=
    fun π hπ => by
      have h := h1 (margins d π) ⟨π, hπ, rfl⟩
      rw [hexp (margins d π)] at h
      rw [← sum_margins d α β g π]
      exact h
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = ∑ x, μ x * α x := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = ∑ y, ν y * β y := ⟨_, rfl⟩
  have htar : ∀ t : ℝ, t ≤ m → v < A + (B + t * g) := fun t ht => by
    have hmem : (Sum.elim μ (Sum.elim ν fun _ => t) : V ⊕ V ⊕ Unit → ℝ) ∈ targets μ ν m := by
      refine ⟨Set.mem_iInter.2 fun x => ?_, Set.mem_iInter.2 fun y => ?_, ?_⟩
      · show μ x = μ x
        rfl
      · show ν y = ν y
        rfl
      · show t ≤ m
        exact ht
    have h := h2 _ hmem
    rw [hexp] at h
    rw [hA, hB]
    exact h
  have hg0 : g ≤ 0 := by
    by_contra hlt
    have hpos : 0 < g := not_le.1 hlt
    have h := htar (min m ((v - A - B) / g)) (min_le_left _ _)
    have h3 := (le_div_iff₀ hpos).1 (min_le_right m ((v - A - B) / g))
    linarith
  -- the functional at a single pair
  have hpt : ∀ x y, α x + β y + d x y * g < u := fun x y => by
    have h : ∑ q : V × V, (if q = (x, y) then (1 : ℝ) else 0) *
        (α q.1 + β q.2 + d q.1 q.2 * g) < u :=
      hplan (fun q => if q = (x, y) then 1 else 0) (mem_plans (fun q => by
        show (0 : ℝ) ≤ if q = (x, y) then 1 else 0
        split_ifs
        · exact zero_le_one
        · exact le_rfl) (by simp))
    have h3 : ∑ q : V × V, (if q = (x, y) then (1 : ℝ) else 0) *
        (α q.1 + β q.2 + d q.1 q.2 * g) = α x + β y + d x y * g := by
      rw [Finset.sum_eq_single (x, y) (fun q _ hq => by rw [ite_eq_right hq, zero_mul])
        fun hq => absurd (Finset.mem_univ _) hq, ite_eq_left rfl, one_mul]
    rw [h3] at h
    exact h
  rcases hg0.eq_or_lt with hg1 | hg1
  · -- without the cost, the product of `μ` and `ν` contradicts the separation
    have h := hplan (fun q => μ q.1 * ν q.2) (mem_plans
      (fun q => mul_nonneg (hμ.nonneg q.1) (hν.nonneg q.2)) (by
        rw [Fintype.sum_prod_type]
        show ∑ x, ∑ y, μ x * ν y = 1
        have h3 : ∀ x, ∑ y, μ x * ν y = μ x := fun x => by
          rw [← Finset.mul_sum, hν.sum_eq_one, mul_one]
        simp only [h3]
        exact hμ.sum_eq_one))
    rw [← sum_margins d α β g (fun q : V × V => μ q.1 * ν q.2)] at h
    have h3 : ∑ x, (∑ y, μ x * ν y) * α x = A := by
      rw [hA]
      exact Finset.sum_congr rfl fun x _ => by
        rw [← Finset.mul_sum, hν.sum_eq_one, mul_one]
    have h4 : ∑ y, (∑ x, μ x * ν y) * β y = B := by
      rw [hB]
      exact Finset.sum_congr rfl fun y _ => by
        rw [← Finset.sum_mul, hμ.sum_eq_one, one_mul]
    have h5 : ∑ x, (∑ y, μ x * ν y) * α x + (∑ y, (∑ x, μ x * ν y) * β y +
        (∑ x, ∑ y, d x y * (μ x * ν y)) * g) < u := h
    have h6 := htar m le_rfl
    rw [h3, h4, hg1, mul_zero] at h5
    rw [hg1, mul_zero] at h6
    linarith
  · -- otherwise the functional gives a potential
    obtain ⟨s, hs⟩ : ∃ s : ℝ, s = -g := ⟨_, rfl⟩
    have hs0 : 0 < s := by linarith
    have hne : Nonempty V := by
      by_contra hV
      have h3 : ∑ x, μ x = 0 := Finset.sum_eq_zero fun x _ => absurd ⟨x⟩ hV
      rw [hμ.sum_eq_one] at h3
      exact one_ne_zero h3
    choose k hk using fun y : V => Finite.exists_min fun x : V => s * d x y - α x
    obtain ⟨F, hF⟩ : ∃ F : V → ℝ, ∀ y, F y = s * d (k y) y - α (k y) := ⟨_, fun _ => rfl⟩
    have hmin : ∀ x y, F y ≤ s * d x y - α x := fun x y => by
      rw [hF y]
      exact hk y x
    have hL : ∀ y z, F y ≤ F z + s * d z y := fun y z => by
      have h3 := hmin (k z) y
      have h4 := mul_le_mul_of_nonneg_left (htri (k z) z y) hs0.le
      rw [hF z]
      linarith
    have hLip : Lip d fun y => F y / s := fun y z => by
      have h3 := hL y z
      have h4 := hL z y
      rw [hsymm z y] at h3
      show |F y / s - F z / s| ≤ d y z
      rw [← sub_div]
      refine abs_le.2 ⟨?_, ?_⟩
      · rw [le_div_iff₀ hs0]
        linarith
      · rw [div_le_iff₀ hs0]
        linarith
    have h3 : ∑ x, F x / s * ν x - ∑ x, F x / s * μ x ≤ m := hm _ hLip
    have h4 : ∀ η : V → ℝ, ∑ x, F x / s * η x = (∑ x, F x * η x) / s := fun η => by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [h4 ν, h4 μ, ← sub_div, div_le_iff₀ hs0] at h3
    have h5 : B ≤ u + ∑ x, F x * ν x := by
      have h6 : ∑ y, ν y * β y ≤ ∑ y, ν y * (u + F y) := Finset.sum_le_sum fun y _ => by
        have h7 := hpt (k y) y
        have h8 : β y ≤ u + F y := by
          rw [hF y, hs]
          linarith
        exact mul_le_mul_of_nonneg_left h8 (hν.nonneg y)
      have h7 : ∑ y, ν y * (u + F y) = u + ∑ x, F x * ν x := by
        have h8 : ∀ y, ν y * (u + F y) = u * ν y + F y * ν y := fun y => by ring
        simp only [h8]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, hν.sum_eq_one, mul_one]
      rw [hB]
      linarith
    have h6 : A ≤ -∑ x, F x * μ x := by
      have h7 : ∑ x, μ x * α x ≤ ∑ x, -(F x * μ x) := Finset.sum_le_sum fun x _ => by
        have h8 := hmin x x
        rw [hself x, mul_zero] at h8
        have h9 := mul_le_mul_of_nonneg_left h8 (hμ.nonneg x)
        linarith
      rw [Finset.sum_neg_distrib] at h7
      rw [hA]
      exact h7
    have h7 := htar m le_rfl
    have h8 : m * g = -(m * s) := by
      rw [hs]
      ring
    rw [h8] at h7
    linarith

end duality

section wasserstein

variable [DecidableEq V] {d p : V → V → ℝ} {x y : V} {h k : ℝ}

/-- **Lemma 2.1**. For `h ≤ 1/2` the Wasserstein distance of the measures of idleness `1 - h` is
`d(x, y) - h 𝒦(x, y)`. -/
theorem idleness_W1_paper (hp : IsKernel p) (hself : ∀ a, d a a = 0)
    (hsymm : ∀ a b, d a b = d b a) (htri : ∀ a b c, d a c ≤ d a b + d b c) (h0 : 0 ≤ h)
    (h1 : 2 * h ≤ 1) (hk : IsCurv d p x y k) :
    W1 d (lazyMeasure p h x) (lazyMeasure p h y) = d x y - h * k := by
  refine le_antisymm ?_ (idleness_le_W1_paper hp hself hsymm htri h0 h1 hk)
  have hd0 : ∀ a b, 0 ≤ d a b := fun a b => by
    have h2 := htri a b a
    rw [hself a, hsymm b a] at h2
    linarith
  have hdual := (idleness_paper hp hself hsymm htri h0 h1 hk).2
  obtain ⟨π, hπ, hc⟩ := exists_coupling_le (m := d x y - h * k) hself hsymm htri
    (isProb_lazy hp h0 (by linarith) x) (isProb_lazy hp h0 (by linarith) y) fun f hf => by
      have h2 : mean p h f y - mean p h f x ≤ d x y - h * k :=
        mem_upperBounds.1 hdual _ ⟨f, hf, rfl⟩
      have h3 : ∀ a, ∑ z, f z * lazyMeasure p h a z = mean p h f a := fun a => by
        rw [← sum_lazy hp h f a]
        exact Finset.sum_congr rfl fun z _ => mul_comm _ _
      rw [h3 y, h3 x]
      exact h2
  exact (W1_le_cost hd0 hπ).trans hc

variable {G : SimpleGraph V} {w : V → V → ℝ}

/-! The distance for lengths that may be zero. The proofs are those of the lemmas with the same
names without `_of_nonneg`, which assume positive lengths. -/

theorem len_nonneg_of_nonneg (hw : ∀ a b, G.Adj a b → 0 ≤ w a b) {x y : V} (q : G.Walk x y) :
    0 ≤ len w q := by
  induction q with
  | nil => rw [len_nil]
  | cons e q ih =>
    rw [len_cons]
    exact add_nonneg (hw _ _ e) ih

theorem pathDist_le_of_nonneg (hw : ∀ a b, G.Adj a b → 0 ≤ w a b) {x y : V} (q : G.Walk x y) :
    pathDist G w x y ≤ len w q := by
  unfold pathDist
  exact ciInf_le ⟨0, by rintro _ ⟨r, rfl⟩; exact len_nonneg_of_nonneg hw r⟩ q

theorem pathDist_le_edge_of_nonneg (hw : ∀ a b, G.Adj a b → 0 ≤ w a b) {x y : V}
    (e : G.Adj x y) : pathDist G w x y ≤ w x y := by
  have h := pathDist_le_of_nonneg hw
    (SimpleGraph.Walk.cons e (SimpleGraph.Walk.nil : G.Walk y y))
  rwa [len_cons, len_nil, add_zero] at h

theorem pathDist_self_of_nonneg (hw : ∀ a b, G.Adj a b → 0 ≤ w a b) (x : V) :
    pathDist G w x x = 0 := by
  have : Nonempty (G.Walk x x) := ⟨SimpleGraph.Walk.nil⟩
  refine le_antisymm ?_ ?_
  · have h := pathDist_le_of_nonneg hw (SimpleGraph.Walk.nil : G.Walk x x)
    rwa [len_nil] at h
  · show 0 ≤ ⨅ q : G.Walk x x, len w q
    exact le_ciInf fun q => len_nonneg_of_nonneg hw q

theorem pathDist_comm_of_nonneg (hconn : G.Preconnected) (hs : ∀ a b, w a b = w b a)
    (hw : ∀ a b, G.Adj a b → 0 ≤ w a b) (x y : V) : pathDist G w x y = pathDist G w y x := by
  have key : ∀ a b, pathDist G w a b ≤ pathDist G w b a := fun a b => by
    have : Nonempty (G.Walk b a) := hconn b a
    show pathDist G w a b ≤ ⨅ q : G.Walk b a, len w q
    refine le_ciInf fun q => ?_
    rw [← len_reverse hs q]
    exact pathDist_le_of_nonneg hw q.reverse
  exact le_antisymm (key x y) (key y x)

theorem pathDist_triangle_of_nonneg (hconn : G.Preconnected)
    (hw : ∀ a b, G.Adj a b → 0 ≤ w a b) (x y z : V) :
    pathDist G w x z ≤ pathDist G w x y + pathDist G w y z := by
  have h1 : ∀ q₁ : G.Walk x y, pathDist G w x z - len w q₁ ≤ pathDist G w y z := fun q₁ => by
    have : Nonempty (G.Walk y z) := hconn y z
    show pathDist G w x z - len w q₁ ≤ ⨅ q : G.Walk y z, len w q
    refine le_ciInf fun q₂ => ?_
    have h2 := pathDist_le_of_nonneg hw (q₁.append q₂)
    rw [len_append] at h2
    linarith
  have h3 : pathDist G w x z - pathDist G w y z ≤ pathDist G w x y := by
    have : Nonempty (G.Walk x y) := hconn x y
    show pathDist G w x z - pathDist G w y z ≤ ⨅ q : G.Walk x y, len w q
    refine le_ciInf fun q₁ => ?_
    have h2 := h1 q₁
    linarith
  linarith

theorem Lip.edge_of_nonneg (hw : ∀ a b, G.Adj a b → 0 ≤ w a b) {f : V → ℝ}
    (hf : Lip (pathDist G w) f) {x y : V} (e : G.Adj x y) : |f x - f y| ≤ w x y :=
  (hf x y).trans (pathDist_le_edge_of_nonneg hw e)

/-- The transport map is the transport distance: `T_w(x, y) = W₁(μ_x, μ_y)` for the measures of
idleness `1/2`. The lengths may be zero, as in Lemma 6.1. -/
theorem transMap_eq_W1_paper (hp : IsKernel p) (hconn : G.Preconnected)
    (hs : ∀ a b, w a b = w b a) (hw : ∀ a b, G.Adj a b → 0 ≤ w a b) (x y : V) :
    transMap G p w x y =
      W1 (pathDist G w) (lazyMeasure p (1 / 2) x) (lazyMeasure p (1 / 2) y) := by
  have hself := pathDist_self_of_nonneg hw
  have hcomm := pathDist_comm_of_nonneg hconn hs hw
  have htri := pathDist_triangle_of_nonneg hconn hw
  have h0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have h1 : 2 * (1 / 2 : ℝ) ≤ 1 := by norm_num
  obtain ⟨k, hk⟩ := exists_isCurv hself hcomm htri p x y
  have h2 := idleness_paper hp hself hcomm htri h0 h1 hk
  have hset : {f | Lip (pathDist G w) f} = {f | EdgeLip G w f} := Set.ext fun f =>
    ⟨fun hf a b e => Lip.edge_of_nonneg hw hf e, fun hf => EdgeLip.lip hconn hf⟩
  rw [hset] at h2
  rw [idleness_W1_paper hp hself hcomm htri h0 h1 hk]
  show sSup ((fun f => mean p (1 / 2) f y - mean p (1 / 2) f x) '' {f | EdgeLip G w f}) = _
  exact h2.csSup_eq

/-- The curvature `lly` is the Lin–Lu–Yau curvature: for every idleness `1 - h` between `1/2` and
`1`, Ollivier's curvature `1 - W₁ / d`, divided by `h`, is equal to it. -/
theorem lly_eq_ollivier_paper (hG : G.Connected) (hp : IsKernel p) (hs : ∀ a b, w a b = w b a)
    (hw : ∀ a b, G.Adj a b → 0 < w a b) (hxy : x ≠ y) (h0 : 0 < h) (h1 : 2 * h ≤ 1) :
    (1 - W1 (pathDist G w) (lazyMeasure p h x) (lazyMeasure p h y) / pathDist G w x y) / h =
      lly G p w x y := by
  have hconn := hG.preconnected
  have hD : 0 < pathDist G w x y := (isDist_pathDist hconn hw).pos hw hxy
  rw [idleness_W1_paper hp (pathDist_self hw) (pathDist_comm hconn hs hw)
    (pathDist_triangle hconn hw) h0.le h1 (isCurv_lly hconn hs hw p x y)]
  have h2 : (pathDist G w x y - h * (lly G p w x y * pathDist G w x y)) / pathDist G w x y =
      1 - h * lly G p w x y := by
    rw [div_eq_iff hD.ne']
    ring
  rw [h2, sub_sub_cancel, mul_div_cancel_left₀ _ h0.ne']

/-- The curvature `lly` is the limit that defines the Lin–Lu–Yau curvature. -/
theorem lly_tendsto_paper (hG : G.Connected) (hp : IsKernel p) (hs : ∀ a b, w a b = w b a)
    (hw : ∀ a b, G.Adj a b → 0 < w a b) (hxy : x ≠ y) :
    Tendsto (fun h : ℝ => (1 - W1 (pathDist G w) (lazyMeasure p h x) (lazyMeasure p h y) /
      pathDist G w x y) / h) (𝓝[>] 0) (𝓝 (lly G p w x y)) := by
  refine tendsto_const_nhds.congr' ?_
  have h2 : ∀ᶠ h : ℝ in 𝓝[>] 0, h < 1 / 2 :=
    (eventually_lt_nhds one_half_pos).filter_mono nhdsWithin_le_nhds
  filter_upwards [h2, self_mem_nhdsWithin] with h hh h0
  exact (lly_eq_ollivier_paper hG hp hs hw hxy (Set.mem_Ioi.1 h0) (by linarith)).symm

end wasserstein

end LLYFlow
