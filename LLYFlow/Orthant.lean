/-
  Global solutions of differential equations in the positive orthant. Let `F` be Lipschitz on every
  box `[m, M]^ι` with `0 < m`, and suppose that up to any given time the solutions of `u' = F(u)`
  that start at `u₀` stay inside such a box. Then there is a solution for all times, and it is
  unique.

  On `[0, T]` the Picard–Lindelöf theorem solves `u' = F(P u)`, where `P` is the projection to the
  box, because `F ∘ P` is bounded and Lipschitz everywhere. The solution stays inside the box: up to
  the first time at which it does not, it solves `u' = F(u)`, and the a priori bounds apply.
-/
module

public import Mathlib

@[expose] public section

set_option linter.unusedSectionVars false

open scoped NNReal

namespace LLYFlow

variable {ι : Type*} {F : (ι → ℝ) → ι → ℝ} {u₀ : ι → ℝ} {m M T : ℝ}

/-- `a` lies in the box `[m, M]^ι`. -/
def InBox (m M : ℝ) (a : ι → ℝ) : Prop := ∀ i, m ≤ a i ∧ a i ≤ M

/-- `F` is Lipschitz for the maximum norm on every box `[m, M]^ι` with `0 < m`. -/
def LipOnBoxes (F : (ι → ℝ) → ι → ℝ) : Prop :=
  ∀ m M : ℝ, 0 < m → ∃ L : ℝ, ∀ a b : ι → ℝ, InBox m M a → InBox m M b →
    ∀ δ : ℝ, (∀ i, |a i - b i| ≤ δ) → ∀ i, |F a i - F b i| ≤ L * δ

/-- `u` is a positive solution of `u' = F(u)` on the time interval `[0, T]`. -/
structure IsSol (F : (ι → ℝ) → ι → ℝ) (u : ℝ → ι → ℝ) (T : ℝ) : Prop where
  pos : ∀ t ∈ Set.Icc 0 T, ∀ i, 0 < u t i
  deriv : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt u (F (u t)) (Set.Icc 0 T) t

/-- A priori bounds: up to any time `T`, the solutions that start at `u₀` stay inside a box. -/
def HasBounds (F : (ι → ℝ) → ι → ℝ) (u₀ : ι → ℝ) : Prop :=
  ∀ T : ℝ, ∃ m M : ℝ, 0 < m ∧ (∀ i, m < u₀ i ∧ u₀ i < M) ∧
    ∀ (u : ℝ → ι → ℝ) (τ : ℝ), 0 < τ → τ ≤ T → u 0 = u₀ → IsSol F u τ →
      ∀ i, m < u τ i ∧ u τ i < M

variable [Fintype ι]

theorem IsSol.mono {u : ℝ → ι → ℝ} {τ : ℝ} (h : IsSol F u T) (hτ : τ ≤ T) : IsSol F u τ where
  pos t ht := h.pos t ⟨ht.1, ht.2.trans hτ⟩
  deriv t ht := (h.deriv t ⟨ht.1, ht.2.trans hτ⟩).mono (Set.Icc_subset_Icc_right hτ)

theorem LipOnBoxes.exists_lipschitz (hF : LipOnBoxes F) (hm : 0 < m) (M : ℝ) :
    ∃ K : ℝ≥0, LipschitzOnWith K F {a | InBox m M a} := by
  obtain ⟨L, hL⟩ := hF m M hm
  refine ⟨Real.toNNReal L, LipschitzOnWith.of_dist_le_mul fun a ha b hb => ?_⟩
  have h0 : (0 : ℝ) ≤ Real.toNNReal L * dist a b := mul_nonneg (NNReal.coe_nonneg _) dist_nonneg
  refine (dist_pi_le_iff h0).2 fun i => ?_
  have h1 : |F a i - F b i| ≤ L * dist a b :=
    hL a b ha hb (dist a b) (fun j => dist_le_pi_dist a b j) i
  exact h1.trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal L) dist_nonneg)

theorem IsSol.inBox {u : ℝ → ι → ℝ} (h : IsSol F u T) (h0 : u 0 = u₀)
    (hu₀ : ∀ i, m < u₀ i ∧ u₀ i < M)
    (hb : ∀ (u : ℝ → ι → ℝ) (τ : ℝ), 0 < τ → τ ≤ T → u 0 = u₀ → IsSol F u τ →
      ∀ i, m < u τ i ∧ u τ i < M) :
    ∀ t ∈ Set.Icc 0 T, InBox m M (u t) := by
  intro t ht i
  rcases ht.1.eq_or_lt with h1 | h1
  · rw [← h1, h0]
    exact ⟨(hu₀ i).1.le, (hu₀ i).2.le⟩
  · have h2 := hb u t h1 ht.2 h0 (h.mono ht.2) i
    exact ⟨h2.1.le, h2.2.le⟩

/-- Two solutions with the same initial value coincide. -/
theorem IsSol.unique {u v : ℝ → ι → ℝ} (hu : IsSol F u T) (hv : IsSol F v T) (hF : LipOnBoxes F)
    (hB : HasBounds F u₀) (hu0 : u 0 = u₀) (hv0 : v 0 = u₀) :
    ∀ t ∈ Set.Icc 0 T, u t = v t := by
  obtain ⟨m, M, hm, hu₀, hb⟩ := hB T
  obtain ⟨K, hK⟩ := hF.exists_lipschitz hm M
  have hd : ∀ w : ℝ → ι → ℝ, IsSol F w T → ∀ t ∈ Set.Ico 0 T,
      HasDerivWithinAt w (F (w t)) (Set.Ici t) t := fun w h t ht =>
    (h.deriv t (Set.Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)
  have hc : ∀ w : ℝ → ι → ℝ, IsSol F w T → ContinuousOn w (Set.Icc 0 T) := fun w h t ht =>
    (h.deriv t ht).continuousWithinAt
  have h := ODE_solution_unique_of_mem_Icc_right (v := fun _ => F)
    (s := fun _ => {a | InBox m M a}) (K := K) (fun _ _ => hK) (hc u hu) (hd u hu)
    (fun t ht => hu.inBox hu0 hu₀ hb t (Set.Ico_subset_Icc_self ht)) (hc v hv) (hd v hv)
    (fun t ht => hv.inBox hv0 hu₀ hb t (Set.Ico_subset_Icc_self ht)) (hu0.trans hv0.symm)
  exact fun t ht => h ht

/-- A solution on `[0, T]`. -/
theorem exists_isSol (hF : LipOnBoxes F) (hB : HasBounds F u₀) (hT : 0 ≤ T) :
    ∃ u : ℝ → ι → ℝ, u 0 = u₀ ∧ IsSol F u T := by
  obtain ⟨m, M', hm, hu₀', hb'⟩ := hB T
  -- enlarge the box so that it is not empty
  obtain ⟨M, hmM, hM⟩ : ∃ M, m ≤ M ∧ M' ≤ M := ⟨max m M', le_max_left _ _, le_max_right _ _⟩
  have hu₀ : ∀ i, m < u₀ i ∧ u₀ i < M := fun i => ⟨(hu₀' i).1, (hu₀' i).2.trans_le hM⟩
  have hM0 : 0 ≤ M := hm.le.trans hmM
  obtain ⟨K, hK⟩ := hF.exists_lipschitz hm M
  -- the projection to the box
  obtain ⟨P, hP⟩ : ∃ P : (ι → ℝ) → ι → ℝ, ∀ a i, P a i = max m (min M (a i)) :=
    ⟨fun a i => max m (min M (a i)), fun _ _ => rfl⟩
  have hPbox : ∀ a, InBox m M (P a) := fun a i => by
    rw [hP]
    exact ⟨le_max_left _ _, max_le hmM (min_le_left _ _)⟩
  have hPid : ∀ a, InBox m M a → P a = a := fun a ha => funext fun i => by
    rw [hP, min_eq_right (ha i).2, max_eq_right (ha i).1]
  have hPdist : ∀ a b, dist (P a) (P b) ≤ dist a b := fun a b =>
    (dist_pi_le_iff (dist_nonneg : 0 ≤ dist a b)).2 fun i => by
      have h1 : |m - m| ≤ dist a b := by rw [sub_self, abs_zero]; exact dist_nonneg
      have h2 : |M - M| ≤ dist a b := by rw [sub_self, abs_zero]; exact dist_nonneg
      have h3 : |a i - b i| ≤ dist a b := dist_le_pi_dist a b i
      show |P a i - P b i| ≤ dist a b
      rw [hP, hP]
      exact (abs_max_sub_max_le_max _ _ _ _).trans
        (max_le h1 ((abs_min_sub_min_le_max _ _ _ _).trans (max_le h2 h3)))
  -- the field `F ∘ P` is Lipschitz and bounded
  have hlip : ∀ a b, dist (F (P a)) (F (P b)) ≤ K * dist a b := fun a b =>
    (hK.dist_le_mul (P a) (hPbox a) (P b) (hPbox b)).trans
      (mul_le_mul_of_nonneg_left (hPdist a b) (NNReal.coe_nonneg K))
  obtain ⟨C, hC⟩ : ∃ C : ℝ≥0, ∀ a, ‖F (P a)‖ ≤ C := by
    refine ⟨Real.toNNReal (‖F (P u₀)‖ + K * M), fun a => ?_⟩
    have h1 : dist (P a) (P u₀) ≤ M := (dist_pi_le_iff hM0).2 fun i => by
      have h2 := hPbox a i
      have h3 := hPbox u₀ i
      show |P a i - P u₀ i| ≤ M
      exact abs_le.2 ⟨by linarith [h2.1, h3.2], by linarith [h2.2, h3.1]⟩
    have h2 : dist (F (P a)) (F (P u₀)) ≤ K * dist (P a) (P u₀) :=
      hK.dist_le_mul (P a) (hPbox a) (P u₀) (hPbox u₀)
    have h3 := mul_le_mul_of_nonneg_left h1 (NNReal.coe_nonneg K)
    have h4 : ‖F (P a)‖ ≤ dist (F (P a)) (F (P u₀)) + ‖F (P u₀)‖ := by
      have h5 : dist (F (P a)) (F (P u₀)) = ‖F (P a) - F (P u₀)‖ := dist_eq_norm _ _
      rw [h5]
      exact norm_le_norm_sub_add _ _
    have h6 : ‖F (P a)‖ ≤ ‖F (P u₀)‖ + K * M := by linarith
    exact h6.trans (Real.le_coe_toNNReal _)
  -- the solution of `u' = F(P u)`
  obtain ⟨T', hT'⟩ : ∃ T' : ℝ≥0, (T' : ℝ) = T := ⟨Real.toNNReal T, Real.coe_toNNReal T hT⟩
  have hmax : max (T - 0) (0 - 0) = T := by rw [sub_zero, sub_zero, max_eq_left hT]
  have hPL : IsPicardLindelof (fun _ : ℝ => fun a => F (P a)) (tmin := 0) (tmax := T)
      ⟨0, le_rfl, hT⟩ u₀ (C * T') 0 C K :=
    IsPicardLindelof.of_time_independent (fun a _ => hC a)
      (LipschitzOnWith.of_dist_le_mul fun a _ b _ => hlip a b) (by
        show (C : ℝ) * max (T - 0) (0 - 0) ≤ ((C * T' : ℝ≥0) : ℝ) - ((0 : ℝ≥0) : ℝ)
        rw [hmax, NNReal.coe_mul, hT', NNReal.coe_zero, sub_zero])
  obtain ⟨u, hu0, hu⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hu0' : u 0 = u₀ := hu0
  have hu' : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt u (F (P (u t))) (Set.Icc 0 T) t := hu
  have hc : ContinuousOn u (Set.Icc 0 T) := fun t ht => (hu' t ht).continuousWithinAt
  -- `S` is the complement of the inside of the box
  have hboxcl : IsClosed {a : ι → ℝ | InBox m M a} := by
    have h : {a : ι → ℝ | InBox m M a} =
        ⋂ i, ({a : ι → ℝ | m ≤ a i} ∩ {a : ι → ℝ | a i ≤ M}) := by
      ext a
      simp only [InBox, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_inter_iff]
    rw [h]
    exact isClosed_iInter fun i => (isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_le (continuous_apply i) continuous_const)
  obtain ⟨S, hS⟩ : ∃ S : Set (ι → ℝ), ∀ a, a ∈ S ↔ ∃ i, a i ≤ m ∨ M ≤ a i :=
    ⟨{a | ∃ i, a i ≤ m ∨ M ≤ a i}, fun _ => Iff.rfl⟩
  have hScl : IsClosed S := by
    have h : S = ⋃ i, ({a : ι → ℝ | a i ≤ m} ∪ {a : ι → ℝ | M ≤ a i}) := by
      ext a
      rw [hS]
      simp only [Set.mem_iUnion, Set.mem_union, Set.mem_ofPred_eq]
    rw [h]
    exact isClosed_iUnion_of_finite fun i =>
      (isClosed_le (continuous_apply i) continuous_const).union
        (isClosed_le continuous_const (continuous_apply i))
  have hgood : ∀ a, a ∉ S → ∀ i, m < a i ∧ a i < M := fun a h i =>
    ⟨not_le.1 fun h' => h ((hS a).2 ⟨i, Or.inl h'⟩),
      not_le.1 fun h' => h ((hS a).2 ⟨i, Or.inr h'⟩)⟩
  have hin : ∀ t ∈ Set.Icc 0 T, u t ∉ S := by
    by_contra hcon
    have hne : (Set.Icc 0 T ∩ u ⁻¹' S).Nonempty := by
      by_contra h
      exact hcon fun t ht hS' => h ⟨t, ht, hS'⟩
    -- the first time at which the solution is not inside the box
    obtain ⟨τ, ⟨hτ, hτS⟩, hτmin⟩ := (isCompact_Icc.of_isClosed_subset
      (hc.preimage_isClosed_of_isClosed isClosed_Icc hScl) Set.inter_subset_left).exists_isLeast hne
    have hτS' : u τ ∈ S := hτS
    have hτ0 : 0 < τ := by
      rcases hτ.1.eq_or_lt with h | h
      · exfalso
        rw [← h, hu0', hS] at hτS'
        obtain ⟨i, h1 | h1⟩ := hτS'
        · exact absurd h1 (not_le.2 (hu₀ i).1)
        · exact absurd h1 (not_le.2 (hu₀ i).2)
      · exact h
    -- up to this time it lies in the closed box, so it solves `u' = F(u)`
    have hbox : ∀ t ∈ Set.Icc 0 τ, InBox m M (u t) := by
      have h1 : Set.Ico 0 τ ⊆ Set.Icc 0 T ∩ u ⁻¹' {a | InBox m M a} := fun t ht => by
        have htT : t ∈ Set.Icc 0 T := ⟨ht.1, ht.2.le.trans hτ.2⟩
        have h2 := hgood (u t) fun h => absurd (hτmin ⟨htT, h⟩) (not_le.2 ht.2)
        exact ⟨htT, fun i => ⟨(h2 i).1.le, (h2 i).2.le⟩⟩
      have h3 := closure_minimal h1 (hc.preimage_isClosed_of_isClosed isClosed_Icc hboxcl)
      rw [closure_Ico hτ0.ne] at h3
      exact fun t ht => (h3 ht).2
    have hsol : IsSol F u τ := by
      refine ⟨fun t ht i => hm.trans_le (hbox t ht i).1, fun t ht => ?_⟩
      have h1 := (hu' t ⟨ht.1, ht.2.trans hτ.2⟩).mono (Set.Icc_subset_Icc_right hτ.2)
      rw [hPid (u t) (hbox t ht)] at h1
      exact h1
    -- the a priori bounds give a contradiction
    have h1 := hb' u τ hτ0 hτ.2 hu0' hsol
    rw [hS] at hτS'
    obtain ⟨i, h2 | h2⟩ := hτS'
    · exact absurd h2 (not_le.2 (h1 i).1)
    · exact absurd h2 (not_le.2 ((h1 i).2.trans_le hM))
  refine ⟨u, hu0', ⟨fun t ht i => hm.trans (hgood (u t) (hin t ht) i).1, fun t ht => ?_⟩⟩
  have h1 := hu' t ht
  have h2 : InBox m M (u t) := fun i =>
    ⟨(hgood (u t) (hin t ht) i).1.le, (hgood (u t) (hin t ht) i).2.le⟩
  rw [hPid (u t) h2] at h1
  exact h1

/-- A solution for all times. -/
theorem exists_global (hF : LipOnBoxes F) (hB : HasBounds F u₀) :
    ∃ u : ℝ → ι → ℝ, u 0 = u₀ ∧ ∀ T : ℝ, 0 ≤ T → IsSol F u T := by
  choose α hα0 hα using fun n : ℕ => exists_isSol hF hB (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  have hglue : ∀ (n k : ℕ) (t : ℝ), n ≤ k → t ∈ Set.Icc (0 : ℝ) n → α n t = α k t :=
    fun n k t hnk ht =>
      (hα n).unique ((hα k).mono (Nat.cast_le.2 hnk)) hF hB (hα0 n) (hα0 k) t ht
  refine ⟨fun t => α ⌈t⌉₊ t, hα0 _, fun T _ => ?_⟩
  have h1 : ∀ t ∈ Set.Icc 0 T, α ⌈t⌉₊ t = α ⌈T⌉₊ t := fun t ht =>
    hglue _ _ t (Nat.ceil_mono ht.2) ⟨ht.1, Nat.le_ceil t⟩
  have h2 : IsSol F (α ⌈T⌉₊) T := (hα ⌈T⌉₊).mono (Nat.le_ceil T)
  refine ⟨fun t ht i => ?_, fun t ht => ?_⟩
  · show 0 < α ⌈t⌉₊ t i
    rw [h1 t ht]
    exact h2.pos t ht i
  · show HasDerivWithinAt (fun s => α ⌈s⌉₊ s) (F (α ⌈t⌉₊ t)) (Set.Icc 0 T) t
    rw [h1 t ht]
    exact (h2.deriv t ht).congr h1 (h1 t ht)

end LLYFlow
