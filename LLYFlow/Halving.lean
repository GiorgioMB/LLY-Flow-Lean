/-
  Exponential convergence of the flow `w' = 2 (T(w) - w)` to an eigenvector `u` of `T` (Proposition
  6.5 (ii)), for a monotone, superadditive and homogeneous map `T` that is linear along the segments
  from `u` to the points near `u`.

  By this linearity a small deviation from `u` evolves like a large one, on a smaller scale. For the
  deviations of a fixed size there is a time after which the oscillation of `w / u` has become half
  as large, by compactness. So the oscillation is halved again and again, after the same time.
-/
module

public import LLYFlow.ConeFlow

@[expose] public section

set_option linter.unusedSectionVars false

open Filter Topology

namespace LLYFlow

variable {ι : Type*} {T : (ι → ℝ) → ι → ℝ} {u : ι → ℝ} {κ r : ℝ} {σ : ι → ι}

/-- At the time `t`, the quotient of `w` and the solution `e^{-κ t} u` takes values in `[m, M]`. -/
def Pinched (κ : ℝ) (u : ι → ℝ) (w : ℝ → ι → ℝ) (t m M : ℝ) : Prop :=
  ∀ i, m * (Real.exp (-κ * t) * u i) ≤ w t i ∧ w t i ≤ M * (Real.exp (-κ * t) * u i)

/-- `w(t)` is invariant under `σ` at all times. -/
def Invariant (σ : ι → ι) (w : ℝ → ι → ℝ) : Prop := ∀ t : ℝ, 0 ≤ t → ∀ i, w t (σ i) = w t i

/-- What is used about `T` near the eigenvector `u`: solutions start in the box `[u, (1 + r) u]` and
converge to multiples of `u` after rescaling, and `T` is linear on the segments from `u` to the
points of the box. All of this is required only for functions that are invariant under `σ`. For a
graph the coordinates are the oriented edges, and `σ` reverses the orientation. -/
structure IsLocal (T : (ι → ℝ) → ι → ℝ) (u : ι → ℝ) (κ r : ℝ) (σ : ι → ι) : Prop where
  superlinear : IsSuperlinear T
  symm : ∀ i, u (σ i) = u i
  pos : ∀ i, 0 < u i
  rpos : 0 < r
  exp : IsTraj T fun t i => Real.exp (-κ * t) * u i
  start : ∀ v : ι → ℝ, (∀ i, v (σ i) = v i) → (∀ i, u i ≤ v i ∧ v i ≤ (1 + r) * u i) →
    ∃ W : ℝ → ι → ℝ, IsTraj T W ∧ Invariant σ W ∧ W 0 = v
  cone : ∀ v : ι → ℝ, (∀ i, v (σ i) = v i) → (∀ i, u i ≤ v i ∧ v i ≤ (1 + r) * u i) →
    ∀ s : ℝ, 0 ≤ s → s ≤ 1 → ∀ i,
      T (fun j => (1 - s) * u j + s * v j) i = (1 - s) * T u i + s * T v i
  conv : ∀ W : ℝ → ι → ℝ, IsTraj T W → Invariant σ W → Pinched κ u W 0 1 (1 + r) →
    ∃ c : ℝ, ∀ i, Tendsto (fun t => Real.exp (κ * t) * W t i) atTop (𝓝 (c * u i))

section pinched

variable {w v : ℝ → ι → ℝ} {s t m M : ℝ}

theorem pinched_zero : Pinched κ u w 0 m M ↔ ∀ i, m * u i ≤ w 0 i ∧ w 0 i ≤ M * u i := by
  unfold Pinched
  rw [mul_zero, Real.exp_zero]
  simp only [one_mul]

/-- The bounds persist. -/
theorem Pinched.later [Finite ι] (hP : Pinched κ u w s m M) (h : IsLocal T u κ r σ)
    (hw : IsTraj T w) (hm : 0 < m) (hs : 0 ≤ s) (hst : s ≤ t) : Pinched κ u w t m M := fun i => by
  refine ⟨?_, ?_⟩
  · have h1 := h.exp.le_mul h.superlinear hw hs hst (b := m⁻¹) (fun j => by
      have h2 := (hP j).1
      show Real.exp (-κ * s) * u j ≤ m⁻¹ * w s j
      rw [inv_mul_eq_div, le_div_iff₀ hm, mul_comm]
      exact h2) i
    have h3 : Real.exp (-κ * t) * u i ≤ m⁻¹ * w t i := h1
    rw [inv_mul_eq_div, le_div_iff₀ hm, mul_comm] at h3
    exact h3
  · exact hw.le_mul h.superlinear h.exp hs hst (fun j => (hP j).2) i

theorem IsTraj.eq_of_start [Finite ι] (hT : IsSuperlinear T) (hw : IsTraj T w) (hv : IsTraj T v)
    (h0 : ∀ i, w 0 i = v 0 i) (ht : 0 ≤ t) (i : ι) : w t i = v t i := by
  have h1 := hw.le_mul hT hv le_rfl ht (b := 1) (fun j => by rw [one_mul, h0 j]) i
  have h2 := hv.le_mul hT hw le_rfl ht (b := 1) (fun j => by rw [one_mul, h0 j]) i
  rw [one_mul] at h1 h2
  exact le_antisymm h1 h2

/-- The bounds for `w / (e^{-κ t} u)`, in terms of `e^{κ t} w`. -/
theorem Pinched.rescaled (hP : Pinched κ u w t m M) (i : ι) :
    m * u i ≤ Real.exp (κ * t) * w t i ∧ Real.exp (κ * t) * w t i ≤ M * u i := by
  have h1 : Real.exp (κ * t) * Real.exp (-κ * t) = 1 := by
    have h2 : κ * t + -κ * t = 0 := by ring
    rw [← Real.exp_add, h2, Real.exp_zero]
  have h3 : ∀ a : ℝ, Real.exp (κ * t) * (a * (Real.exp (-κ * t) * u i)) = a * u i := fun a => by
    calc Real.exp (κ * t) * (a * (Real.exp (-κ * t) * u i))
        = Real.exp (κ * t) * Real.exp (-κ * t) * (a * u i) := by ring
      _ = a * u i := by rw [h1, one_mul]
  have h4 := mul_le_mul_of_nonneg_left (hP i).1 (Real.exp_pos (κ * t)).le
  have h5 := mul_le_mul_of_nonneg_left (hP i).2 (Real.exp_pos (κ * t)).le
  rw [h3] at h4 h5
  exact ⟨h4, h5⟩

/-- Shifting the time and rescaling. -/
theorem pinched_shift {a : ℝ} :
    Pinched κ u (fun t i => Real.exp (κ * a) * w (t + a) i) t m M ↔ Pinched κ u w (t + a) m M := by
  have hE : 0 < Real.exp (κ * a) := Real.exp_pos _
  have h1 : Real.exp (-κ * t) = Real.exp (κ * a) * Real.exp (-κ * (t + a)) := by
    have h2 : -κ * t = κ * a + -κ * (t + a) := by ring
    rw [← Real.exp_add, ← h2]
  have h3 : ∀ (b : ℝ) (i : ι), b * (Real.exp (-κ * t) * u i) =
      Real.exp (κ * a) * (b * (Real.exp (-κ * (t + a)) * u i)) := fun b i => by
    rw [h1]
    ring
  refine forall_congr' fun i => ?_
  show m * (Real.exp (-κ * t) * u i) ≤ Real.exp (κ * a) * w (t + a) i ∧
    Real.exp (κ * a) * w (t + a) i ≤ M * (Real.exp (-κ * t) * u i) ↔ _
  rw [h3, h3]
  exact ⟨fun h => ⟨le_of_mul_le_mul_left h.1 hE, le_of_mul_le_mul_left h.2 hE⟩,
    fun h => ⟨mul_le_mul_of_nonneg_left h.1 hE.le, mul_le_mul_of_nonneg_left h.2 hE.le⟩⟩

end pinched

section halving

variable {w : ℝ → ι → ℝ} {m θ : ℝ}

/-- Solutions near `u` can be interpolated with `e^{-κ t} u`. -/
theorem IsLocal.combine [Finite ι] (h : IsLocal T u κ r σ) {X : ℝ → ι → ℝ} (hX : IsTraj T X)
    (hXs : Invariant σ X) (hP : Pinched κ u X 0 1 (1 + r)) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    IsTraj T fun t i => (1 - s) * (Real.exp (-κ * t) * u i) + s * X t i where
  pos t ht i := add_pos_of_nonneg_of_pos
    (mul_nonneg (sub_nonneg.2 hs1) (h.exp.pos t ht i).le) (mul_pos hs0 (hX.pos t ht i))
  deriv t ht i := by
    have hT := h.superlinear
    have h1 : HasDerivWithinAt (fun z => (1 - s) * (Real.exp (-κ * z) * u i) + s * X z i)
        ((1 - s) * (2 * (T (fun j => Real.exp (-κ * t) * u j) i - Real.exp (-κ * t) * u i)) +
          s * (2 * (T (X t) i - X t i))) (Set.Ici 0) t :=
      ((h.exp.deriv t ht i).const_mul (1 - s)).fun_add ((hX.deriv t ht i).const_mul s)
    have hPt := hP.later h hX one_pos le_rfl ht
    obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Real.exp (-κ * t) := ⟨_, rfl⟩
    have hE0 : 0 < E := by
      rw [hE]
      exact Real.exp_pos _
    obtain ⟨v, hv⟩ : ∃ v : ι → ℝ, ∀ j, v j = X t j / E := ⟨_, fun _ => rfl⟩
    have hEv : ∀ j, E * v j = X t j := fun j => by
      rw [hv j, mul_comm, div_mul_cancel₀ _ hE0.ne']
    have hvb : ∀ j, u j ≤ v j ∧ v j ≤ (1 + r) * u j := fun j => by
      have h2 := hPt j
      rw [← hE] at h2
      rw [hv j, le_div_iff₀ hE0, div_le_iff₀ hE0]
      exact ⟨by linarith [h2.1], by linarith [h2.2]⟩
    have hv0 : ∀ j, 0 ≤ v j := fun j => (h.pos j).le.trans (hvb j).1
    have hu0 : ∀ j, 0 ≤ u j := fun j => (h.pos j).le
    have hvs : ∀ j, v (σ j) = v j := fun j => by rw [hv (σ j), hv j, hXs t ht j]
    have h2 := h.cone v hvs hvb s hs0.le hs1 i
    have h3 : T (fun j => (1 - s) * (E * u j) + s * X t j) i =
        (1 - s) * T (fun j => E * u j) i + s * T (X t) i := by
      have e1 : (fun j => (1 - s) * (E * u j) + s * X t j) =
          fun j => E * ((1 - s) * u j + s * v j) := funext fun j => by
        rw [← hEv j]
        ring
      have e2 : T (X t) i = E * T v i := by
        have e3 : X t = fun j => E * v j := funext fun j => (hEv j).symm
        rw [e3]
        exact hT.smul E v hE0.le hv0 i
      rw [e1, e2, hT.smul E (fun j => (1 - s) * u j + s * v j) hE0.le
        (fun j => add_nonneg (mul_nonneg (sub_nonneg.2 hs1) (hu0 j)) (mul_nonneg hs0.le (hv0 j))) i,
        h2, hT.smul E u hE0.le hu0 i]
      ring
    rw [← hE] at h1
    have h4 : (1 - s) * (2 * (T (fun j => E * u j) i - E * u i)) +
        s * (2 * (T (X t) i - X t i)) =
        2 * (T (fun j => (1 - s) * (E * u j) + s * X t j) i -
          ((1 - s) * (E * u i) + s * X t i)) := by
      rw [h3]
      ring
    rw [h4, hE] at h1
    exact h1

/-- There is a time after which the oscillation of all solutions that start in the box
`[u, (1 + r) u]` is at most `r / 2`. -/
theorem IsLocal.exists_time [Finite ι] (h : IsLocal T u κ r σ) :
    ∃ n : ℕ, ∀ W : ℝ → ι → ℝ, IsTraj T W → Invariant σ W → Pinched κ u W 0 1 (1 + r) →
      ∃ m : ℝ, 1 ≤ m ∧ Pinched κ u W n m (m + r / 2) := by
  by_contra hcon
  have h1 : ∀ n : ℕ, ∃ W : ℝ → ι → ℝ, IsTraj T W ∧ Invariant σ W ∧ Pinched κ u W 0 1 (1 + r) ∧
      ¬∃ m : ℝ, 1 ≤ m ∧ Pinched κ u W n m (m + r / 2) := fun n => by
    by_contra h2
    refine hcon ⟨n, fun W hW hWs hP => ?_⟩
    by_contra h3
    exact h2 ⟨W, hW, hWs, hP, h3⟩
  choose W hW hWs hP hno using h1
  have hr := h.rpos
  -- the starting points accumulate at a point `v` of the box
  have hbox : IsCompact (Set.univ.pi fun i => Set.Icc (u i) ((1 + r) * u i)) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨v, hv, φ, hφ, hlim⟩ := hbox.tendsto_subseq (x := fun n => W n 0) fun n =>
    Set.mem_univ_pi.2 fun i => by
      have h2 := pinched_zero.1 (hP n) i
      rw [one_mul] at h2
      exact h2
  have hv' : ∀ i, u i ≤ v i ∧ v i ≤ (1 + r) * u i := fun i => Set.mem_univ_pi.1 hv i
  have hv0 : ∀ i, 0 < v i := fun i => (h.pos i).trans_le (hv' i).1
  have hvs : ∀ i, v (σ i) = v i := fun i =>
    tendsto_nhds_unique (tendsto_pi_nhds.1 hlim (σ i))
      ((tendsto_pi_nhds.1 hlim i).congr fun n => (hWs (φ n) 0 le_rfl i).symm)
  obtain ⟨X, hX, hXs, hX0⟩ := h.start v hvs hv'
  have hXP : Pinched κ u X 0 1 (1 + r) := pinched_zero.2 fun i => by
    rw [hX0, one_mul]
    exact hv' i
  obtain ⟨c, hc⟩ := h.conv X hX hXs hXP
  obtain ⟨δ, hδ0, hδ1, hδ2⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ 2 * δ * (2 + r) ≤ r / 2 := by
    have h4 : 0 < 4 * (2 + r) := by linarith
    refine ⟨min (1 / 2) (r / (4 * (2 + r))), lt_min (by norm_num) (div_pos hr h4),
      min_le_left _ _, ?_⟩
    have h2 := (le_div_iff₀ h4).1 (min_le_right (1 / 2) (r / (4 * (2 + r))))
    linarith
  -- `X` is close to a multiple of `e^{-κ t} u` at some time `t₁`
  have hXev : ∀ᶠ t in atTop, ∀ i, c * u i - δ * u i < Real.exp (κ * t) * X t i ∧
      Real.exp (κ * t) * X t i < c * u i + δ * u i := eventually_all.2 fun i => by
    have h2 := mul_pos hδ0 (h.pos i)
    exact ((hc i).eventually_const_lt (by linarith)).and ((hc i).eventually_lt_const (by linarith))
  obtain ⟨t₁, ht₁, hXt⟩ := ((eventually_ge_atTop (0 : ℝ)).and hXev).exists
  have hEE : Real.exp (-κ * t₁) * Real.exp (κ * t₁) = 1 := by
    have h2 : -κ * t₁ + κ * t₁ = 0 := by ring
    rw [← Real.exp_add, h2, Real.exp_zero]
  have hXp : Pinched κ u X t₁ (c - δ) (c + δ) := fun i => by
    have h2 := mul_le_mul_of_nonneg_left (hXt i).1.le (Real.exp_pos (-κ * t₁)).le
    have h3 := mul_le_mul_of_nonneg_left (hXt i).2.le (Real.exp_pos (-κ * t₁)).le
    rw [← mul_assoc, hEE, one_mul] at h2 h3
    exact ⟨by linarith, by linarith⟩
  -- so are the solutions `W n` for large `n`
  have hWev : ∀ᶠ n in atTop, ∀ i, (1 - δ) * v i < W (φ n) 0 i ∧ W (φ n) 0 i < (1 + δ) * v i :=
    eventually_all.2 fun i => by
      have h2 := mul_pos hδ0 (hv0 i)
      have h3 : Tendsto (fun n => W (φ n) 0 i) atTop (𝓝 (v i)) := tendsto_pi_nhds.1 hlim i
      exact (h3.eventually_const_lt (by linarith)).and (h3.eventually_lt_const (by linarith))
  have hnev : ∀ᶠ n in atTop, t₁ ≤ ((φ n : ℕ) : ℝ) :=
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hφ.tendsto_atTop).eventually_ge_atTop t₁
  obtain ⟨n, hn1, hn2⟩ := (hWev.and hnev).exists
  have hd : 0 < 1 - δ := by linarith
  refine hno (φ n) ?_
  have hWt := (hP (φ n)).later h (hW (φ n)) one_pos le_rfl ht₁
  -- the bounds at the time `t₁`
  have hup : ∀ i, W (φ n) t₁ i ≤ (1 + δ) * X t₁ i := fun i =>
    (hW (φ n)).le_mul h.superlinear hX le_rfl ht₁ (fun j => by
      rw [hX0]
      exact (hn1 j).2.le) i
  have hlow : ∀ i, (1 - δ) * X t₁ i ≤ W (φ n) t₁ i := fun i => by
    have h2 := hX.le_mul h.superlinear (hW (φ n)) le_rfl ht₁ (b := (1 - δ)⁻¹) (fun j => by
      rw [hX0, inv_mul_eq_div, le_div_iff₀ hd, mul_comm]
      exact (hn1 j).1.le) i
    rw [inv_mul_eq_div, le_div_iff₀ hd, mul_comm] at h2
    exact h2
  obtain ⟨m', hm'⟩ : ∃ m' : ℝ, m' = (1 - δ) * (c - δ) := ⟨_, rfl⟩
  have hne : Nonempty ι ∨ IsEmpty ι := (isEmpty_or_nonempty ι).symm
  rcases hne with hne | hne
  · obtain ⟨i₀⟩ := hne
    -- the limit `c` is at most `1 + r`
    have hc1 : c ≤ 1 + r := by
      have h2 : c * u i₀ ≤ (1 + r) * u i₀ :=
        le_of_tendsto (hc i₀) ((eventually_ge_atTop (0 : ℝ)).mono fun t ht =>
          ((hXP.later h hX one_pos le_rfl ht).rescaled i₀).2)
      exact le_of_mul_le_mul_right h2 (h.pos i₀)
    have hbound : (1 + δ) * (c + δ) ≤ m' + r / 2 := by
      have h2 := mul_le_mul_of_nonneg_left hc1 hδ0.le
      have h3 : (1 + δ) * (c + δ) = (1 - δ) * (c - δ) + 2 * δ * (1 + c) := by ring
      rw [hm', h3]
      linarith
    have hEu : ∀ i, 0 < Real.exp (-κ * t₁) * u i := fun i => mul_pos (Real.exp_pos _) (h.pos i)
    have hpin : Pinched κ u (W (φ n)) t₁ (max 1 m') (max 1 m' + r / 2) := fun i => by
      have h2 := mul_le_mul_of_nonneg_left (hXp i).1 hd.le
      have h3 := mul_le_mul_of_nonneg_left (hXp i).2 (show 0 ≤ 1 + δ by linarith)
      have h4 := (h2.trans (hlow i))
      have h5 := (hup i).trans h3
      refine ⟨?_, ?_⟩
      · rcases le_total m' 1 with h6 | h6
        · rw [max_eq_left h6]
          exact (hWt i).1
        · rw [max_eq_right h6, hm', mul_assoc]
          exact h4
      · have h6 : (1 + δ) * (c + δ) ≤ max 1 m' + r / 2 :=
          hbound.trans (by linarith [le_max_right 1 m'])
        have h7 := mul_le_mul_of_nonneg_right h6 (hEu i).le
        rw [mul_assoc] at h7
        exact h5.trans h7
    exact ⟨max 1 m', le_max_left _ _, hpin.later h (hW (φ n))
      (zero_lt_one.trans_le (le_max_left _ _)) ht₁ hn2⟩
  · exact ⟨1, le_rfl, fun i => hne.elim i⟩

/-- The oscillation is halved after the time `n` of `exists_time`. -/
theorem IsLocal.halve [Finite ι] (h : IsLocal T u κ r σ) {n : ℕ}
    (hn : ∀ W : ℝ → ι → ℝ, IsTraj T W → Invariant σ W → Pinched κ u W 0 1 (1 + r) →
      ∃ m : ℝ, 1 ≤ m ∧ Pinched κ u W n m (m + r / 2))
    (hw : IsTraj T w) (hws : Invariant σ w) (hm : 0 < m) (hθ0 : 0 ≤ θ) (hθ : θ ≤ r)
    (hP : Pinched κ u w 0 m (m * (1 + θ))) :
    ∃ m' : ℝ, m ≤ m' ∧ Pinched κ u w n m' (m' * (1 + θ / 2)) := by
  have hr := h.rpos
  rcases hθ0.eq_or_lt with h0 | h0
  · refine ⟨m, le_rfl, ?_⟩
    have h1 := hP.later h hw hm le_rfl (Nat.cast_nonneg n)
    rw [← h0] at h1 ⊢
    rw [zero_div]
    exact h1
  · have hP0 := pinched_zero.1 hP
    obtain ⟨s, hs⟩ : ∃ s : ℝ, s = θ / r := ⟨_, rfl⟩
    have hs0 : 0 < s := by
      rw [hs]
      exact div_pos h0 hr
    have hs1 : s ≤ 1 := by
      rw [hs, div_le_one hr]
      exact hθ
    have hsr : s * r = θ := by
      rw [hs]
      exact div_mul_cancel₀ _ hr.ne'
    -- the deviation of the starting point, enlarged by the factor `1 / s`
    obtain ⟨v, hv⟩ : ∃ v : ι → ℝ, ∀ i, v i = u i + (w 0 i / m - u i) / s := ⟨_, fun _ => rfl⟩
    have hdev : ∀ i, 0 ≤ w 0 i / m - u i ∧ w 0 i / m - u i ≤ θ * u i := fun i => by
      have h2 := hP0 i
      have h3 : u i ≤ w 0 i / m := by
        rw [le_div_iff₀ hm]
        linarith [h2.1]
      have h4 : w 0 i / m ≤ (1 + θ) * u i := by
        rw [div_le_iff₀ hm]
        linarith [h2.2]
      exact ⟨by linarith, by linarith⟩
    have hvb : ∀ i, u i ≤ v i ∧ v i ≤ (1 + r) * u i := fun i => by
      have h2 : 0 ≤ (w 0 i / m - u i) / s := div_nonneg (hdev i).1 hs0.le
      have h3 : (w 0 i / m - u i) / s ≤ r * u i := by
        rw [div_le_iff₀ hs0]
        calc w 0 i / m - u i ≤ θ * u i := (hdev i).2
          _ = r * u i * s := by
              rw [← hsr]
              ring
      rw [hv i]
      exact ⟨by linarith, by linarith⟩
    have hvs : ∀ i, v (σ i) = v i := fun i => by
      rw [hv (σ i), hv i, h.symm i, hws 0 le_rfl i]
    obtain ⟨X, hX, hXs, hX0⟩ := h.start v hvs hvb
    have hXP : Pinched κ u X 0 1 (1 + r) := pinched_zero.2 fun i => by
      rw [hX0, one_mul]
      exact hvb i
    obtain ⟨m₁, hm₁, hP₁⟩ := hn X hX hXs hXP
    -- `w` is the interpolated solution
    have hY := (h.combine hX hXs hXP hs0 hs1).smul h.superlinear hm
    have hwY : ∀ i, w n i = m * ((1 - s) * (Real.exp (-κ * n) * u i) + s * X n i) := fun i =>
      hw.eq_of_start h.superlinear hY (fun j => by
        show w 0 j = m * ((1 - s) * (Real.exp (-κ * 0) * u j) + s * X 0 j)
        obtain ⟨q, hq⟩ : ∃ q : ℝ, q = w 0 j / m := ⟨_, rfl⟩
        have h3 : m * q = w 0 j := by rw [hq, mul_comm, div_mul_cancel₀ _ hm.ne']
        have h2 : s * (u j + (q - u j) / s) = s * u j + (q - u j) := by
          rw [mul_add, mul_comm s ((q - u j) / s), div_mul_cancel₀ _ hs0.ne']
        rw [hX0, hv j, ← hq, h2, mul_zero, Real.exp_zero, one_mul]
        linarith) (Nat.cast_nonneg n) i
    have hge : 1 ≤ 1 - s + s * m₁ := by
      have h2 := mul_le_mul_of_nonneg_left hm₁ hs0.le
      linarith
    refine ⟨m * (1 - s + s * m₁), le_mul_of_one_le_right hm.le hge, fun i => ?_⟩
    obtain ⟨e, he⟩ : ∃ e : ℝ, e = Real.exp (-κ * n) * u i := ⟨_, rfl⟩
    have he0 : 0 < e := by
      rw [he]
      exact mul_pos (Real.exp_pos _) (h.pos i)
    have h2 := hP₁ i
    rw [hwY i]
    rw [← he] at h2 ⊢
    have h3 := mul_le_mul_of_nonneg_left h2.1 hs0.le
    have h4 := mul_le_mul_of_nonneg_left h2.2 hs0.le
    refine ⟨?_, ?_⟩
    · calc m * (1 - s + s * m₁) * e = m * ((1 - s) * e + s * (m₁ * e)) := by ring
        _ ≤ m * ((1 - s) * e + s * X n i) :=
            mul_le_mul_of_nonneg_left (by linarith) hm.le
    · have h5 : s * ((m₁ + r / 2) * e) = s * m₁ * e + θ / 2 * e := by
        rw [← hsr]
        ring
      have h6 : θ / 2 * e ≤ (1 - s + s * m₁) * (θ / 2 * e) :=
        le_mul_of_one_le_left (mul_nonneg (by linarith) he0.le) hge
      calc m * ((1 - s) * e + s * X n i)
          ≤ m * ((1 - s + s * m₁) * e + (1 - s + s * m₁) * (θ / 2 * e)) :=
            mul_le_mul_of_nonneg_left (by linarith) hm.le
        _ = m * (1 - s + s * m₁) * (1 + θ / 2) * e := by ring

end halving

section exponential

variable {w : ℝ → ι → ℝ} {m : ℝ}

/-- After `k` steps the oscillation is `2^{-k}` times as large. -/
theorem IsLocal.iterate [Finite ι] (h : IsLocal T u κ r σ) {n : ℕ}
    (hn : ∀ W : ℝ → ι → ℝ, IsTraj T W → Invariant σ W → Pinched κ u W 0 1 (1 + r) →
      ∃ m : ℝ, 1 ≤ m ∧ Pinched κ u W n m (m + r / 2))
    (hw : IsTraj T w) (hws : Invariant σ w) (hm : 0 < m) (hP : Pinched κ u w 0 m (m * (1 + r)))
    (k : ℕ) :
    ∃ m' : ℝ, 0 < m' ∧ Pinched κ u w ((k : ℝ) * n) m' (m' * (1 + r / 2 ^ k)) := by
  induction k with
  | zero =>
    refine ⟨m, hm, ?_⟩
    rw [Nat.cast_zero, zero_mul, pow_zero, div_one]
    exact hP
  | succ k ih =>
    obtain ⟨m', hm', hP'⟩ := ih
    have hkn : 0 ≤ (k : ℝ) * n := mul_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg n)
    have hw' := (hw.shift hkn).smul h.superlinear (Real.exp_pos (κ * ((k : ℝ) * n)))
    have hws' : Invariant σ
        fun t i => Real.exp (κ * ((k : ℝ) * n)) * w (t + (k : ℝ) * n) i := fun t ht i => by
      show Real.exp (κ * ((k : ℝ) * n)) * w (t + (k : ℝ) * n) (σ i) =
        Real.exp (κ * ((k : ℝ) * n)) * w (t + (k : ℝ) * n) i
      rw [hws _ (add_nonneg ht hkn) i]
    have hθ0 : 0 ≤ r / 2 ^ k := div_nonneg h.rpos.le (pow_nonneg zero_le_two k)
    have hθ : r / 2 ^ k ≤ r := div_le_self h.rpos.le (one_le_pow₀ one_le_two)
    have h0 : Pinched κ u (fun t i => Real.exp (κ * ((k : ℝ) * n)) * w (t + (k : ℝ) * n) i) 0 m'
        (m' * (1 + r / 2 ^ k)) := by
      rw [pinched_shift (w := w) (a := (k : ℝ) * n), zero_add]
      exact hP'
    obtain ⟨m₂, hm₂, hP₂⟩ := h.halve hn hw' hws' hm' hθ0 hθ h0
    refine ⟨m₂, hm'.trans_le hm₂, ?_⟩
    have h1 : Pinched κ u (fun t i => Real.exp (κ * ((k : ℝ) * n)) * w (t + (k : ℝ) * n) i) n m₂
        (m₂ * (1 + r / 2 ^ k / 2)) := hP₂
    rw [pinched_shift (w := w) (a := (k : ℝ) * n)] at h1
    have h2 : ((k + 1 : ℕ) : ℝ) * n = (n : ℝ) + (k : ℝ) * n := by
      push_cast
      ring
    have h3 : r / 2 ^ (k + 1) = r / 2 ^ k / 2 := by rw [pow_succ, div_div]
    rw [h2, h3]
    exact h1

/-- **Proposition 6.5 (ii)** for monotone maps: exponential convergence to a multiple of `u`. There
is one rate `γ` for all solutions that start near the ray through `u`. -/
theorem IsLocal.exponential [Finite ι] [Nonempty ι] (h : IsLocal T u κ r σ) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ w : ℝ → ι → ℝ, IsTraj T w → Invariant σ w → ∀ m : ℝ, 0 < m →
      Pinched κ u w 0 m (m * (1 + r)) → ∀ c : ℝ,
      (∀ i, Tendsto (fun t => Real.exp (κ * t) * w t i) atTop (𝓝 (c * u i))) →
      ∀ t : ℝ, 0 ≤ t → ∀ i,
        |Real.exp (κ * t) * w t i - c * u i| ≤ 2 * c * r * u i * Real.exp (-γ * t) := by
  obtain ⟨n₀, hn₀⟩ := h.exists_time
  have hr := h.rpos
  -- a positive time also works
  obtain ⟨n, hn1, hn⟩ : ∃ n : ℕ, 1 ≤ n ∧ ∀ W : ℝ → ι → ℝ, IsTraj T W → Invariant σ W →
      Pinched κ u W 0 1 (1 + r) → ∃ m : ℝ, 1 ≤ m ∧ Pinched κ u W n m (m + r / 2) := by
    refine ⟨n₀ + 1, Nat.le_add_left 1 n₀, fun W hW hWs hP => ?_⟩
    obtain ⟨m, hm, hPm⟩ := hn₀ W hW hWs hP
    exact ⟨m, hm, hPm.later h hW (zero_lt_one.trans_le hm) (Nat.cast_nonneg n₀)
      (Nat.cast_le.2 (Nat.le_succ n₀))⟩
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn1
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨Real.log 2 / n, div_pos hlog hn0, fun w hw hws m hm hP c hc t ht i => ?_⟩
  -- the number of steps up to the time `t`
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k = ⌊t / n⌋₊ := ⟨_, rfl⟩
  have hk1 : (k : ℝ) * n ≤ t := by
    rw [hk]
    exact (le_div_iff₀ hn0).1 (Nat.floor_le (div_nonneg ht hn0.le))
  have hk2 : t < ((k : ℝ) + 1) * n := by
    have h1 := Nat.lt_floor_add_one (t / n)
    rw [← hk] at h1
    exact (div_lt_iff₀ hn0).1 h1
  have hkn : 0 ≤ (k : ℝ) * n := mul_nonneg (Nat.cast_nonneg k) hn0.le
  obtain ⟨m', hm', hP'⟩ := h.iterate hn hw hws hm hP k
  -- the limit lies between the bounds
  have hu := h.pos i
  have hge : m' * u i ≤ c * u i := ge_of_tendsto (hc i) ((eventually_ge_atTop ((k : ℝ) * n)).mono
    fun s hs => ((hP'.later h hw hm' hkn hs).rescaled i).1)
  have hle : c * u i ≤ m' * (1 + r / 2 ^ k) * u i := le_of_tendsto (hc i)
    ((eventually_ge_atTop ((k : ℝ) * n)).mono
      fun s hs => ((hP'.later h hw hm' hkn hs).rescaled i).2)
  obtain ⟨h1, h2⟩ := (hP'.later h hw hm' hkn hk1).rescaled i
  -- `2^{-k}` is at most `2 e^{-γ t}`
  have hpow : 1 / 2 ^ k ≤ 2 * Real.exp (-(Real.log 2 / n) * t) := by
    have h3 : Real.exp (Real.log 2 / n * t) ≤ 2 ^ (k + 1) := by
      have h4 : Real.log 2 / n * t ≤ ((k + 1 : ℕ) : ℝ) * Real.log 2 := by
        have h5 : t / n ≤ (k : ℝ) + 1 := (div_le_iff₀ hn0).2 hk2.le
        have h6 := mul_le_mul_of_nonneg_left h5 hlog.le
        have h7 : Real.log 2 / n * t = Real.log 2 * (t / n) := by ring
        rw [h7]
        push_cast
        linarith
      calc Real.exp (Real.log 2 / n * t) ≤ Real.exp (((k + 1 : ℕ) : ℝ) * Real.log 2) :=
            Real.exp_le_exp.2 h4
        _ = 2 ^ (k + 1) := by rw [Real.exp_nat_mul, Real.exp_log two_pos]
    have h4 : Real.exp (Real.log 2 / n * t) * Real.exp (-(Real.log 2 / n) * t) = 1 := by
      have h5 : Real.log 2 / n * t + -(Real.log 2 / n) * t = 0 := by ring
      rw [← Real.exp_add, h5, Real.exp_zero]
    have h5 := mul_le_mul_of_nonneg_right h3 (Real.exp_pos (-(Real.log 2 / n) * t)).le
    rw [h4, pow_succ] at h5
    have h6 : (0 : ℝ) < 2 ^ k := pow_pos two_pos k
    rw [div_le_iff₀ h6]
    linarith
  have hcu : 0 ≤ c * u i := (mul_pos hm' hu).le.trans hge
  -- the error is at most the oscillation
  have h3 : m' * (r / 2 ^ k) * u i ≤ 2 * c * r * u i * Real.exp (-(Real.log 2 / n) * t) := by
    calc m' * (r / 2 ^ k) * u i = m' * u i * (r * (1 / 2 ^ k)) := by ring
      _ ≤ c * u i * (r * (1 / 2 ^ k)) := mul_le_mul_of_nonneg_right hge
          (mul_nonneg hr.le (div_nonneg zero_le_one (pow_nonneg zero_le_two k)))
      _ ≤ c * u i * (r * (2 * Real.exp (-(Real.log 2 / n) * t))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hr.le) hcu
      _ = 2 * c * r * u i * Real.exp (-(Real.log 2 / n) * t) := by ring
  have h4 : m' * (1 + r / 2 ^ k) * u i = m' * u i + m' * (r / 2 ^ k) * u i := by ring
  rw [h4] at hle h2
  exact abs_le.2 ⟨by linarith, by linarith⟩

end exponential

end LLYFlow
