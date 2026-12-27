/-
  Nonnegative eigenvectors of monotone, superadditive and homogeneous maps of the orthant. The proof
  uses compactness only, and no fixed-point theorem. For `T + ε`, the largest `s` such that
  `s v ≤ T v + ε` for some `v` in the simplex is an eigenvalue: otherwise one application of the map
  gives a larger `s`. Then `ε` tends to `0`.
-/
module

public import Mathlib

@[expose] public section

open Filter Topology

namespace LLYFlow

variable {ι : Type*}

/-- Monotone, superadditive, homogeneous and upper semicontinuous maps of the nonnegative orthant. -/
structure IsSuperlinear (T : (ι → ℝ) → ι → ℝ) : Prop where
  mono : ∀ u v : ι → ℝ, (∀ i, 0 ≤ u i) → (∀ i, u i ≤ v i) → ∀ i, T u i ≤ T v i
  superadd : ∀ u v : ι → ℝ, (∀ i, 0 ≤ u i) → (∀ i, 0 ≤ v i) →
    ∀ i, T u i + T v i ≤ T (fun j => u j + v j) i
  smul : ∀ (c : ℝ) (u : ι → ℝ), 0 ≤ c → (∀ i, 0 ≤ u i) → ∀ i, T (fun j => c * u j) i = c * T u i
  usc : ∀ (u : ℕ → ι → ℝ) (c : ℕ → ℝ) (v : ι → ℝ) (γ : ℝ) (i : ι), (∀ n j, 0 ≤ u n j) →
    Tendsto u atTop (𝓝 v) → Tendsto c atTop (𝓝 γ) → (∀ n, c n ≤ T (u n) i) → γ ≤ T v i

theorem IsSuperlinear.nonneg {T : (ι → ℝ) → ι → ℝ} (hT : IsSuperlinear T) {u : ι → ℝ}
    (hu : ∀ i, 0 ≤ u i) (i : ι) : 0 ≤ T u i := by
  have h0 : ∀ j, 0 ≤ 0 * u j := fun j => by rw [zero_mul]
  have h1 : ∀ j, 0 * u j ≤ u j := fun j => by rw [zero_mul]; exact hu j
  have h2 := hT.mono (fun j => 0 * u j) u h0 h1 i
  rw [hT.smul 0 u le_rfl hu i, zero_mul] at h2
  exact h2

theorem le_of_forall_lt_one_mul {s t : ℝ} (hs : 0 ≤ s) (h : ∀ c, 0 < c → c < 1 → c * t ≤ s) :
    t ≤ s := by
  by_contra hlt
  have hst : s < t := not_le.1 hlt
  have ht : 0 < 2 * t := by linarith
  have h1 := h ((s + t) / (2 * t)) (div_pos (by linarith) ht) ((div_lt_one ht).2 (by linarith))
  have h2 : 2 * ((s + t) / (2 * t) * t) = s + t := by
    calc 2 * ((s + t) / (2 * t) * t) = (s + t) / (2 * t) * (2 * t) := by ring
      _ = s + t := div_mul_cancel₀ _ ht.ne'
  linarith

/-- Sequences in the simplex have convergent subsequences. -/
theorem simplex_subseq [Fintype ι] {w : ℕ → ι → ℝ} (h0 : ∀ n i, 0 ≤ w n i)
    (h1 : ∀ n, ∑ i, w n i = 1) :
    ∃ v : ι → ℝ, (∀ i, 0 ≤ v i) ∧ ∑ i, v i = 1 ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun n => w (φ n)) atTop (𝓝 v) := by
  have hbox : IsCompact (Set.univ.pi fun _ : ι => Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hmem : ∀ n, w n ∈ Set.univ.pi fun _ : ι => Set.Icc (0 : ℝ) 1 := fun n =>
    Set.mem_univ_pi.2 fun i => ⟨h0 n i, by
      have h := Finset.single_le_sum (fun j _ => h0 n j) (Finset.mem_univ i)
      rwa [h1 n] at h⟩
  obtain ⟨v, hv, φ, hφ, hlim⟩ := hbox.tendsto_subseq hmem
  have hlim' : Tendsto (fun n => w (φ n)) atTop (𝓝 v) := hlim
  refine ⟨v, fun i => (Set.mem_univ_pi.1 hv i).1, ?_, φ, hφ, hlim'⟩
  have h2 : Tendsto (fun n => ∑ i, w (φ n) i) atTop (𝓝 (∑ i, v i)) :=
    tendsto_finsetSum _ fun i _ => tendsto_pi_nhds.1 hlim' i
  have h3 : Tendsto (fun n => ∑ i, w (φ n) i) atTop (𝓝 1) := by
    simp only [h1]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique h2 h3

/-- The perturbed map `T + ε` has an eigenvector in the simplex. -/
theorem exists_perturbed [Fintype ι] [Nonempty ι] {T : (ι → ℝ) → ι → ℝ} (hT : IsSuperlinear T)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (v : ι → ℝ) (s : ℝ), (∀ i, 0 ≤ v i) ∧ ∑ i, v i = 1 ∧ ∀ i, T v i + ε = s * v i := by
  obtain ⟨A, hA⟩ : ∃ A : Set ℝ, ∀ ρ, ρ ∈ A ↔ ∃ w : ι → ℝ,
      (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∀ i, ρ * w i ≤ T w i + ε :=
    ⟨{ρ | ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∀ i, ρ * w i ≤ T w i + ε},
      fun _ => Iff.rfl⟩
  -- `A` is nonempty and bounded above
  have hcard : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  have h0A : (0 : ℝ) ∈ A := by
    have hc : ∀ _i : ι, 0 ≤ (Fintype.card ι : ℝ)⁻¹ := fun _ => (inv_pos.2 hcard).le
    refine (hA 0).2 ⟨fun _ => (Fintype.card ι : ℝ)⁻¹, hc, ?_, fun i => ?_⟩
    · show ∑ _i : ι, (Fintype.card ι : ℝ)⁻¹ = 1
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hcard.ne']
    · have h := hT.nonneg (u := fun _ => (Fintype.card ι : ℝ)⁻¹) hc i
      rw [zero_mul]
      linarith
  have hone : ∀ w : ι → ℝ, (∀ i, 0 ≤ w i) → ∑ i, w i = 1 → ∀ i, w i ≤ 1 := fun w h0 h1 i => by
    have h := Finset.single_le_sum (fun j _ => h0 j) (Finset.mem_univ i)
    rwa [h1] at h
  have hbdd : BddAbove A := by
    refine ⟨∑ i, (T (fun _ => 1) i + ε), fun ρ hρ => ?_⟩
    obtain ⟨w, h0, h1, h2⟩ := (hA ρ).1 hρ
    calc ρ = ∑ i, ρ * w i := by rw [← Finset.mul_sum, h1, mul_one]
      _ ≤ ∑ i, (T (fun _ => 1) i + ε) := Finset.sum_le_sum fun i _ => by
          have h3 := hT.mono w (fun _ => 1) h0 (hone w h0 h1) i
          have h4 := h2 i
          linarith
  -- the supremum `s` is attained at some `v`
  obtain ⟨s, hs⟩ : ∃ s, s = sSup A := ⟨_, rfl⟩
  obtain ⟨r, -, hr, hrA⟩ := exists_seq_tendsto_sSup ⟨0, h0A⟩ hbdd
  rw [← hs] at hr
  have hs0 : 0 ≤ s := by rw [hs]; exact le_csSup hbdd h0A
  choose w hw0 hw1 hw2 using fun n => (hA (r n)).1 (hrA n)
  obtain ⟨v, hv0, hv1, φ, hφ, hlim⟩ := simplex_subseq hw0 hw1
  have hvT : ∀ i, s * v i ≤ T v i + ε := fun i => by
    have hc : Tendsto (fun n => r (φ n) * w (φ n) i - ε) atTop (𝓝 (s * v i - ε)) :=
      ((hr.comp hφ.tendsto_atTop).mul (tendsto_pi_nhds.1 hlim i)).sub_const ε
    have hle : ∀ n, r (φ n) * w (φ n) i - ε ≤ T (w (φ n)) i := fun n => by
      have h1 := hw2 (φ n) i
      linarith
    have h := hT.usc (fun n => w (φ n)) _ v _ i (fun n => hw0 (φ n)) hlim hc hle
    linarith
  refine ⟨v, s, hv0, hv1, fun i => ?_⟩
  by_contra hne
  -- otherwise `z = T v + ε` gives a larger value than `s`
  obtain ⟨z, hz⟩ : ∃ z : ι → ℝ, ∀ j, z j = T v j + ε := ⟨_, fun _ => rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : ι → ℝ, ∀ j, u j = T v j + ε - s * v j := ⟨_, fun _ => rfl⟩
  have hu0 : ∀ j, 0 ≤ u j := fun j => by
    have h := hvT j
    rw [hu]; linarith
  have hui : 0 < u i := lt_of_le_of_ne (hu0 i) fun h => hne (by rw [hu] at h; linarith)
  have hz0 : ∀ j, 0 < z j := fun j => by
    have h := hT.nonneg hv0 j
    rw [hz]; linarith
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = ∑ j, u j := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ j, z j := ⟨_, rfl⟩
  have hσ0 : 0 < σ := by
    rw [hσ]; exact Finset.sum_pos' (fun j _ => hu0 j) ⟨i, Finset.mem_univ i, hui⟩
  have hS0 : 0 < S := by
    rw [hS]; exact Finset.sum_pos (fun j _ => hz0 j) Finset.univ_nonempty
  have hSσ : S = s + σ := by
    calc S = ∑ j, (s * v j + u j) := by
          rw [hS]; exact Finset.sum_congr rfl fun j _ => by rw [hz, hu]; ring
      _ = s + σ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, hv1, mul_one, ← hσ]
  have hTz : ∀ j, s * (z j - ε) ≤ T z j := fun j => by
    have h1 : T (fun k => s * v k) j + T u j ≤ T (fun k => s * v k + u k) j :=
      hT.superadd (fun k => s * v k) u (fun k => mul_nonneg hs0 (hv0 k)) hu0 j
    have h2 := hT.smul s v hs0 hv0 j
    have h3 := hT.nonneg hu0 j
    have h4 : (fun k => s * v k + u k) = z := funext fun k => by rw [hz, hu]; ring
    have h5 : z j - ε = T v j := by rw [hz]; ring
    rw [h4, h2] at h1
    rw [h5]; linarith
  have hmem : s + ε * σ / S ∈ A := by
    obtain ⟨a, ha⟩ : ∃ a, a = S⁻¹ := ⟨_, rfl⟩
    have ha0 : 0 < a := by rw [ha]; exact inv_pos.2 hS0
    have haS : a * S = 1 := by rw [ha]; exact inv_mul_cancel₀ hS0.ne'
    have haz : ∀ j, 0 ≤ a * z j := fun j => mul_nonneg ha0.le (hz0 j).le
    refine (hA _).2 ⟨fun j => a * z j, haz, ?_, fun j => ?_⟩
    · show ∑ j, a * z j = 1
      rw [← Finset.mul_sum, ← hS, haS]
    · show (s + ε * σ / S) * (a * z j) ≤ T (fun k => a * z k) j + ε
      have h1 : z j ≤ S := by
        rw [hS]; exact Finset.single_le_sum (fun k _ => (hz0 k).le) (Finset.mem_univ j)
      have h2 : a * z j ≤ 1 := by rw [← haS]; exact mul_le_mul_of_nonneg_left h1 ha0.le
      have h3 := mul_le_mul_of_nonneg_left (hTz j) ha0.le
      have h4 := mul_le_mul_of_nonneg_left h2 (mul_pos (mul_pos hε hσ0) ha0).le
      have h5 : a * (s + σ) = 1 := by rw [← hSσ, haS]
      have h6 : (s + ε * σ / S) * (a * z j) = s * a * z j + ε * σ * a * (a * z j) := by
        rw [div_eq_mul_inv, ← ha]; ring
      have h7 : s * a * ε + ε * σ * a = ε := by
        calc s * a * ε + ε * σ * a = ε * (a * (s + σ)) := by ring
          _ = ε := by rw [h5, mul_one]
      have h8 : a * (s * (z j - ε)) = s * a * z j - s * a * ε := by ring
      rw [hT.smul a z ha0.le (fun k => (hz0 k).le) j, h6]
      rw [h8] at h3
      linarith
  have h1 : s + ε * σ / S ≤ s := by
    have h := le_csSup hbdd hmem
    rwa [← hs] at h
  have h2 : 0 < ε * σ / S := div_pos (mul_pos hε hσ0) hS0
  linarith

/-- A map as in `IsSuperlinear` has an eigenvector in the simplex. It satisfies every condition `C`
that is closed under limits and holds for all `a T(u) + b` with `a, b ≥ 0`. -/
theorem exists_eigenvector [Fintype ι] [Nonempty ι] {T : (ι → ℝ) → ι → ℝ} (hT : IsSuperlinear T)
    {C : (ι → ℝ) → Prop}
    (hC : ∀ u : ι → ℝ, (∀ i, 0 ≤ u i) → ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → C fun i => a * T u i + b)
    (hClim : ∀ (u : ℕ → ι → ℝ) (v : ι → ℝ), (∀ n, C (u n)) → Tendsto u atTop (𝓝 v) → C v) :
    ∃ (v : ι → ℝ) (ρ : ℝ), (∀ i, 0 ≤ v i) ∧ ∑ i, v i = 1 ∧ C v ∧ ∀ i, T v i = ρ * v i := by
  obtain ⟨ε, hε⟩ : ∃ ε : ℕ → ℝ, ∀ n, ε n = 1 / ((n : ℝ) + 1) := ⟨_, fun _ => rfl⟩
  have hn : ∀ n : ℕ, (0 : ℝ) < (n : ℝ) + 1 := fun n => by positivity
  have hε0 : ∀ n, 0 < ε n := fun n => by rw [hε]; exact one_div_pos.2 (hn n)
  have hε1 : ∀ n, ε n ≤ 1 := fun n => by
    rw [hε, div_le_one (hn n)]
    have h : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have hεlim : Tendsto ε atTop (𝓝 0) := by
    have h : ε = fun n : ℕ => 1 / ((n : ℝ) + 1) := funext hε
    rw [h]; exact tendsto_one_div_add_atTop_nhds_zero_nat
  choose w ρ hw0 hw1 hw using fun n => exists_perturbed hT (hε0 n)
  have hρ : ∀ n, ρ n = ∑ i, (T (w n) i + ε n) := fun n => by
    calc ρ n = ∑ i, ρ n * w n i := by rw [← Finset.mul_sum, hw1 n, mul_one]
      _ = ∑ i, (T (w n) i + ε n) := Finset.sum_congr rfl fun i _ => (hw n i).symm
  have hρ0 : ∀ n, 0 < ρ n := fun n => by
    rw [hρ n]
    exact Finset.sum_pos (fun i _ => add_pos_of_nonneg_of_pos (hT.nonneg (hw0 n) i) (hε0 n))
      Finset.univ_nonempty
  have hρB : ∀ n, ρ n ≤ ∑ i, (T (fun _ => 1) i + 1) := fun n => by
    rw [hρ n]
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 : ∀ j, w n j ≤ 1 := fun j => by
      have h := Finset.single_le_sum (fun k _ => hw0 n k) (Finset.mem_univ j)
      rwa [hw1 n] at h
    have h2 := hT.mono (w n) (fun _ => 1) (hw0 n) h1 i
    have h3 := hε1 n
    linarith
  have hwC : ∀ n, C (w n) := fun n => by
    have h1 := hC (w n) (hw0 n) (ρ n)⁻¹ ((ρ n)⁻¹ * ε n) (inv_nonneg.2 (hρ0 n).le)
      (mul_nonneg (inv_nonneg.2 (hρ0 n).le) (hε0 n).le)
    have h2 : (fun i => (ρ n)⁻¹ * T (w n) i + (ρ n)⁻¹ * ε n) = w n := funext fun i => by
      rw [← mul_add, hw n i, inv_mul_cancel_left₀ (hρ0 n).ne']
    rwa [h2] at h1
  -- a subsequence along which `w n` and `ρ n` converge
  obtain ⟨v, hv0, hv1, φ, hφ, hvlim⟩ := simplex_subseq hw0 hw1
  obtain ⟨r, hr, ψ, hψ, hrlim⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := ∑ i, (T (fun _ => 1) i + 1))).tendsto_subseq
      (x := fun n => ρ (φ n)) fun n => ⟨(hρ0 (φ n)).le, hρB (φ n)⟩
  have hv : Tendsto (fun n => w (φ (ψ n))) atTop (𝓝 v) := hvlim.comp hψ.tendsto_atTop
  have hr' : Tendsto (fun n => ρ (φ (ψ n))) atTop (𝓝 r) := hrlim
  have he : Tendsto (fun n => ε (φ (ψ n))) atTop (𝓝 0) :=
    hεlim.comp (hφ.tendsto_atTop.comp hψ.tendsto_atTop)
  have hvi : ∀ i, Tendsto (fun n => w (φ (ψ n)) i) atTop (𝓝 (v i)) := fun i =>
    tendsto_pi_nhds.1 hv i
  refine ⟨v, r, hv0, hv1, hClim (fun n => w (φ (ψ n))) v (fun n => hwC (φ (ψ n))) hv, fun i =>
    le_antisymm ?_ ?_⟩
  · -- lower semicontinuity: near `v` the vectors dominate `c v` for every `c < 1`
    refine le_of_forall_lt_one_mul (mul_nonneg hr.1 (hv0 i)) fun c hc0 hc1 => ?_
    have h1 : ∀ᶠ n in atTop, ∀ j, c * v j ≤ w (φ (ψ n)) j := by
      rw [eventually_all]
      intro j
      rcases (hv0 j).eq_or_lt with h | h
      · refine Eventually.of_forall fun n => ?_
        rw [← h, mul_zero]
        exact hw0 (φ (ψ n)) j
      · have h2 : c * v j < v j := by
          have h3 := mul_lt_mul_of_pos_right hc1 h
          rwa [one_mul] at h3
        exact ((hvi j).eventually_const_lt h2).mono fun n hn => hn.le
    have h2 : ∀ᶠ n in atTop, c * T v i ≤ ρ (φ (ψ n)) * w (φ (ψ n)) i := h1.mono fun n hn => by
      have h3 := hT.mono (fun j => c * v j) (w (φ (ψ n))) (fun j => mul_nonneg hc0.le (hv0 j)) hn i
      rw [hT.smul c v hc0.le hv0 i] at h3
      have h4 := hw (φ (ψ n)) i
      have h5 := hε0 (φ (ψ n))
      linarith
    exact ge_of_tendsto (hr'.mul (hvi i)) h2
  · have h1 : Tendsto (fun n => ρ (φ (ψ n)) * w (φ (ψ n)) i - ε (φ (ψ n))) atTop
        (𝓝 (r * v i - 0)) := (hr'.mul (hvi i)).sub he
    have h2 : ∀ n, ρ (φ (ψ n)) * w (φ (ψ n)) i - ε (φ (ψ n)) ≤ T (w (φ (ψ n))) i := fun n => by
      have h := hw (φ (ψ n)) i
      linarith
    have h3 := hT.usc (fun n => w (φ (ψ n))) _ v _ i (fun n => hw0 (φ (ψ n))) hv h1 h2
    rwa [sub_zero] at h3

end LLYFlow
