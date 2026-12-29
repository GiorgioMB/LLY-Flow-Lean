/-
  Ollivier's curvature at a fixed idleness `1 - h` between `1/2` and `1` (Remark 4.6).

  By Lemma 2.1 it is `h` times the Lin–Lu–Yau curvature, for all lengths. So its flow is the flow
  (1.1) with the time multiplied by `h`, and the metrics of constant curvature are the Einstein
  metrics. This transfers Theorems B, C and D. Theorem A for Ollivier's curvature, at every
  idleness, is in `FlowOllivier.lean`.
-/
module

public import LLYFlow.Exponential

@[expose] public section

set_option linter.unusedSectionVars false

open Filter Topology

namespace LLYFlow

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- If `w` solves the flow of the curvature `κ₁`, then `t ↦ w(c t)` solves the flow of `κ₂`, where
`κ₂(t) = c κ₁(c t)`. -/
theorem IsFlow.scale_time {κ₁ κ₂ w : ℝ → V → V → ℝ} {c : ℝ} (hw : IsFlow G κ₁ w (Set.Ici 0))
    (hc : 0 < c) (hκ : ∀ t : ℝ, 0 ≤ t → ∀ x y, G.Adj x y → κ₂ t x y = c * κ₁ (c * t) x y) :
    IsFlow G κ₂ (fun t => w (c * t)) (Set.Ici 0) where
  symm t ht := hw.symm (c * t) (Set.mem_Ici.2 (mul_nonneg hc.le (Set.mem_Ici.1 ht)))
  pos t ht := hw.pos (c * t) (Set.mem_Ici.2 (mul_nonneg hc.le (Set.mem_Ici.1 ht)))
  deriv t ht x y e := by
    have h1 : HasDerivWithinAt (fun s : ℝ => c * s) (c * 1) (Set.Ici 0) t :=
      ((hasDerivAt_id' t).const_mul c).hasDerivWithinAt
    have h3 : HasDerivWithinAt (fun s => w s x y) (-κ₁ (c * t) x y * w (c * t) x y)
        (Set.Ici 0) (c * t) :=
      hw.deriv (c * t) (Set.mem_Ici.2 (mul_nonneg hc.le (Set.mem_Ici.1 ht))) x y e
    have h2 := h3.comp t h1 fun s hs => Set.mem_Ici.2 (mul_nonneg hc.le (Set.mem_Ici.1 hs))
    have h4 : -κ₁ (c * t) x y * w (c * t) x y * (c * 1) = -κ₂ t x y * w (c * t) x y := by
      rw [hκ t (Set.mem_Ici.1 ht) x y e]
      ring
    rw [h4] at h2
    exact h2

variable [DecidableEq V] {p : V → V → ℝ} {w u v : ℝ → V → V → ℝ} {h : ℝ}

/-- Ollivier's curvature `1 - W₁ / d` with idleness `1 - h`, for the lengths `w`. -/
noncomputable def ollivier (G : SimpleGraph V) (p : V → V → ℝ) (h : ℝ) (w : V → V → ℝ)
    (x y : V) : ℝ := curvature (pathDist G w) (lazyMeasure p h) x y

/-- `w` solves the flow of Ollivier's curvature with idleness `1 - h` on `[0, ∞)`. -/
abbrev IsOllivierSolution (G : SimpleGraph V) (p : V → V → ℝ) (h : ℝ)
    (w : ℝ → V → V → ℝ) : Prop :=
  IsFlow G (fun t => ollivier G p h (w t)) w (Set.Ici 0)

/-- For idleness at least `1/2`, Ollivier's curvature is `h` times the Lin–Lu–Yau curvature. -/
theorem ollivier_eq_paper (hG : G.Connected) (hp : IsKernel p) (h0 : 0 < h) (h1 : 2 * h ≤ 1)
    {w : V → V → ℝ} (hw : IsLength G w) {x y : V} (hxy : x ≠ y) :
    ollivier G p h w x y = h * lly G p w x y := by
  have h2 := lly_eq_ollivier_paper hG hp hw.symm hw.pos hxy h0 h1
  have h3 : ollivier G p h w x y =
      1 - W1 (pathDist G w) (lazyMeasure p h x) (lazyMeasure p h y) / pathDist G w x y := rfl
  rw [h3, ← h2, mul_comm, div_mul_cancel₀ _ h0.ne']

/-- **Remark 4.6**: a solution of the flow (1.1), with the time multiplied by `h`, solves the flow
of Ollivier's curvature. -/
theorem ollivier_of_solution_paper (hG : G.Connected) (hp : IsKernel p) (h0 : 0 < h)
    (h1 : 2 * h ≤ 1) (hw : IsSolution G p w) : IsOllivierSolution G p h fun t => w (h * t) :=
  hw.scale_time h0 fun t ht _ _ e =>
    have hm : h * t ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.2 (mul_nonneg h0.le ht)
    ollivier_eq_paper hG hp h0 h1 ⟨hw.symm _ hm, hw.pos _ hm⟩ e.ne

/-- **Remark 4.6**, the converse. -/
theorem solution_of_ollivier_paper (hG : G.Connected) (hp : IsKernel p) (h0 : 0 < h)
    (h1 : 2 * h ≤ 1) (hw : IsOllivierSolution G p h w) : IsSolution G p fun t => w (h⁻¹ * t) :=
  hw.scale_time (inv_pos.2 h0) fun t ht x y e => by
    have hm : h⁻¹ * t ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.2 (mul_nonneg (inv_pos.2 h0).le ht)
    show lly G p (w (h⁻¹ * t)) x y = h⁻¹ * ollivier G p h (w (h⁻¹ * t)) x y
    rw [ollivier_eq_paper hG hp h0 h1 ⟨hw.symm _ hm, hw.pos _ hm⟩ e.ne, ← mul_assoc,
      inv_mul_cancel₀ h0.ne', one_mul]

/-- The metrics of constant Ollivier curvature are the Einstein metrics. -/
theorem ollivier_einstein_paper (hG : G.Connected) (hp : IsKernel p) (h0 : 0 < h)
    (h1 : 2 * h ≤ 1) {v : V → V → ℝ} (hv : IsLength G v) {κ : ℝ} :
    (∀ x y, G.Adj x y → ollivier G p h v x y = h * κ) ↔ IsEinsteinMetric G p v κ := by
  refine ⟨fun h2 => ⟨hv.symm, hv.pos, fun x y e => ?_⟩, fun h2 x y e => ?_⟩
  · have h3 := h2 x y e
    rw [ollivier_eq_paper hG hp h0 h1 hv e.ne] at h3
    exact mul_left_cancel₀ h0.ne' h3
  · rw [ollivier_eq_paper hG hp h0 h1 hv e.ne, h2.curv x y e]

/-- The time change, evaluated. -/
theorem time_change (h0 : 0 < h) (w : ℝ → V → V → ℝ) (t : ℝ) : w (h⁻¹ * (h * t)) = w t := by
  rw [← mul_assoc, inv_mul_cancel₀ h0.ne', one_mul]

theorem geodesic_zero (h : ℝ) (h2 : IsGeodesic G (w 0)) : IsGeodesic G (w (h⁻¹ * 0)) := by
  rw [mul_zero]
  exact h2

/-- **Theorem B** for Ollivier's curvature: the order is preserved. -/
theorem ollivier_order_paper (hG : G.Connected) (hp : IsKernel p) (h0 : 0 < h) (h1 : 2 * h ≤ 1)
    (hu : IsOllivierSolution G p h u) (hv : IsOllivierSolution G p h v)
    (hu0 : IsGeodesic G (u 0)) (hv0 : IsGeodesic G (v 0)) {s t b : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (hb : ∀ x y, G.Adj x y → u s x y ≤ b * v s x y) {x y : V} (e : G.Adj x y) :
    u t x y ≤ b * v t x y := by
  have h2 := flow_order_paper hG hp (solution_of_ollivier_paper hG hp h0 h1 hu)
    (solution_of_ollivier_paper hG hp h0 h1 hv) (geodesic_zero h hu0) (geodesic_zero h hv0)
    (mul_nonneg h0.le hs) (mul_le_mul_of_nonneg_left hst h0.le) (b := b) (fun x y e => by
      show u (h⁻¹ * (h * s)) x y ≤ b * v (h⁻¹ * (h * s)) x y
      rw [time_change h0 u, time_change h0 v]
      exact hb x y e) e
  have h3 : u (h⁻¹ * (h * t)) x y ≤ b * v (h⁻¹ * (h * t)) x y := h2
  rw [time_change h0 u, time_change h0 v] at h3
  exact h3

/-- **Theorem B** for Ollivier's curvature: Hilbert's metric does not increase. -/
theorem ollivier_hilbert_paper (hG : G.Connected) (hp : IsKernel p) (hE : ∃ x y, G.Adj x y)
    (h0 : 0 < h) (h1 : 2 * h ≤ 1) (hu : IsOllivierSolution G p h u)
    (hv : IsOllivierSolution G p h v) (hu0 : IsGeodesic G (u 0)) (hv0 : IsGeodesic G (v 0)) :
    AntitoneOn (fun t => hilbertDist G (u t) (v t)) (Set.Ici 0) := fun s hs t ht hst => by
  have h2 := hilbert_antitone_paper hG hp hE (solution_of_ollivier_paper hG hp h0 h1 hu)
    (solution_of_ollivier_paper hG hp h0 h1 hv) (geodesic_zero h hu0) (geodesic_zero h hv0)
    (Set.mem_Ici.2 (mul_nonneg h0.le (Set.mem_Ici.1 hs)))
    (Set.mem_Ici.2 (mul_nonneg h0.le (Set.mem_Ici.1 ht))) (mul_le_mul_of_nonneg_left hst h0.le)
  have h3 : hilbertDist G (u (h⁻¹ * (h * t))) (v (h⁻¹ * (h * t))) ≤
      hilbertDist G (u (h⁻¹ * (h * s))) (v (h⁻¹ * (h * s))) := h2
  rw [time_change h0 u t, time_change h0 v t, time_change h0 u s, time_change h0 v s] at h3
  exact h3

/-- **Theorem C (i)** for Ollivier's curvature: convergence, if there is an Einstein metric. -/
theorem ollivier_converges_paper (hG : G.Connected) (hp : IsKernel p) (hE : ∃ x y, G.Adj x y)
    (h0 : 0 < h) (h1 : 2 * h ≤ 1) (hw : IsOllivierSolution G p h w) {v : V → V → ℝ} {κ : ℝ}
    (hv : IsEinsteinMetric G p v κ) :
    ∃ q : V → V → ℝ, IsEinsteinMetric G p q κ ∧ ∀ x y, G.Adj x y →
      Tendsto (fun t => Real.exp (h * κ * t) * w t x y) atTop (𝓝 (q x y)) := by
  obtain ⟨q, hq, hlim, -⟩ :=
    flow_converges_paper hG hp hE (solution_of_ollivier_paper hG hp h0 h1 hw) hv
  refine ⟨q, hq, fun x y e => ?_⟩
  have h2 := (hlim x y e).comp (tendsto_id.const_mul_atTop h0)
  refine h2.congr fun t => ?_
  show Real.exp (κ * (h * t)) * w (h⁻¹ * (h * t)) x y = Real.exp (h * κ * t) * w t x y
  have h3 : κ * (h * t) = h * κ * t := by ring
  rw [time_change h0 w, h3]

/-- **Theorem C (ii)** for Ollivier's curvature: degeneration, if there is no Einstein metric. -/
theorem ollivier_degenerates_paper (hG : G.Connected) (hp : IsKernel p) (hE : ∃ x y, G.Adj x y)
    (h0 : 0 < h) (h1 : 2 * h ≤ 1) (hw : IsOllivierSolution G p h w)
    (hno : ¬∃ (v : V → V → ℝ) (κ : ℝ), IsEinsteinMetric G p v κ) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ t : ℝ, T ≤ t → ∃ x y, G.Adj x y ∧ w t x y < ε * edgeSum G (w t) := by
  obtain ⟨T, hT, hdeg⟩ :=
    flow_degenerates_paper hG hp hE (solution_of_ollivier_paper hG hp h0 h1 hw) hno hε
  refine ⟨h⁻¹ * T, mul_nonneg (inv_pos.2 h0).le hT, fun t ht => ?_⟩
  have h2 : T ≤ h * t := by
    have h3 := mul_le_mul_of_nonneg_left ht h0.le
    rw [← mul_assoc, mul_inv_cancel₀ h0.ne', one_mul] at h3
    exact h3
  obtain ⟨x, y, e, hlt⟩ := hdeg (h * t) h2
  have h3 : w (h⁻¹ * (h * t)) x y < ε * edgeSum G (w (h⁻¹ * (h * t))) := hlt
  rw [time_change h0 w] at h3
  exact ⟨x, y, e, h3⟩

/-- **Theorem D (iii)** for Ollivier's curvature: exponential convergence to a unique Einstein
metric in the interior of the geodesic cone. -/
theorem ollivier_rate_paper (hG : G.Connected) (hp : IsKernel p) (hE : ∃ x y, G.Adj x y)
    (h0 : 0 < h) (h1 : 2 * h ≤ 1) {v : V → V → ℝ} {κ : ℝ} (hv : IsEinstein G p v κ)
    (huniq : ∀ (v' : V → V → ℝ) (κ' : ℝ), IsEinstein G p v' κ' →
      ∃ c : ℝ, 0 < c ∧ ∀ x y, G.Adj x y → v' x y = c * v x y)
    (hint : ∀ x y, G.Adj x y → ∀ q : G.Walk x y, q.IsPath → q.length ≠ 1 → v x y < len v q) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ w : ℝ → V → V → ℝ, IsOllivierSolution G p h w →
      ∃ c T C : ℝ, 0 < c ∧ 0 ≤ T ∧ ∀ t : ℝ, T ≤ t → ∀ x y, G.Adj x y →
        |Real.exp (h * κ * t) * w t x y - c * v x y| ≤ C * Real.exp (-γ * t) := by
  obtain ⟨γ, hγ, hrate⟩ := attraction_rate_paper hG hp hE hv huniq hint
  refine ⟨h * γ, mul_pos h0 hγ, fun w hw => ?_⟩
  obtain ⟨c, T, C, hc, hT, hbd⟩ := hrate _ (solution_of_ollivier_paper hG hp h0 h1 hw)
  refine ⟨c, h⁻¹ * T, C, hc, mul_nonneg (inv_pos.2 h0).le hT, fun t ht x y e => ?_⟩
  have h2 : T ≤ h * t := by
    have h3 := mul_le_mul_of_nonneg_left ht h0.le
    rw [← mul_assoc, mul_inv_cancel₀ h0.ne', one_mul] at h3
    exact h3
  have h3 : |Real.exp (κ * (h * t)) * w (h⁻¹ * (h * t)) x y - c * v x y| ≤
      C * Real.exp (-γ * (h * t)) := hbd (h * t) h2 x y e
  have h4 : κ * (h * t) = h * κ * t := by ring
  have h5 : -γ * (h * t) = -(h * γ) * t := by ring
  rw [time_change h0 w, h4, h5] at h3
  exact h3

/-- **Theorem B** for Ollivier's curvature: the flow is positively homogeneous. -/
theorem ollivier_homogeneous_paper (hG : G.Connected) (hp : IsKernel p) (h0 : 0 < h)
    (h1 : 2 * h ≤ 1) (hw : IsOllivierSolution G p h w) {c : ℝ} (hc : 0 < c) :
    IsOllivierSolution G p h fun t a b => c * w t a b := by
  have h2 := ollivier_of_solution_paper hG hp h0 h1
    (flow_homogeneous_paper hG hp (solution_of_ollivier_paper hG hp h0 h1 hw) hc)
  have h3 : (fun t a b => c * w (h⁻¹ * (h * t)) a b) = fun t a b => c * w t a b :=
    funext fun t => by rw [time_change h0 w t]
  have h4 : IsOllivierSolution G p h fun t a b => c * w (h⁻¹ * (h * t)) a b := h2
  rw [h3] at h4
  exact h4

/-- **Theorem B** for Ollivier's curvature: strict inequalities are preserved, with a rate. -/
theorem ollivier_strict_paper (hG : G.Connected) (hp : IsKernel p) (h0 : 0 < h)
    (h1 : 2 * h ≤ 1) (hu : IsOllivierSolution G p h u) (hv : IsOllivierSolution G p h v)
    (hu0 : IsGeodesic G (u 0)) (hv0 : IsGeodesic G (v 0)) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (hb : ∀ x y, G.Adj x y → u s x y ≤ v s x y) {x y : V} (e : G.Adj x y) :
    Real.exp (-2 * h * (t - s)) * (v s x y - u s x y) ≤ v t x y - u t x y := by
  have h2 := flow_strict_paper hG hp (solution_of_ollivier_paper hG hp h0 h1 hu)
    (solution_of_ollivier_paper hG hp h0 h1 hv) (geodesic_zero h hu0) (geodesic_zero h hv0)
    (mul_nonneg h0.le hs) (mul_le_mul_of_nonneg_left hst h0.le) (fun x y e => by
      show u (h⁻¹ * (h * s)) x y ≤ v (h⁻¹ * (h * s)) x y
      rw [time_change h0 u, time_change h0 v]
      exact hb x y e) e
  have h3 : Real.exp (-2 * (h * t - h * s)) *
      (v (h⁻¹ * (h * s)) x y - u (h⁻¹ * (h * s)) x y) ≤
      v (h⁻¹ * (h * t)) x y - u (h⁻¹ * (h * t)) x y := h2
  have h4 : -2 * (h * t - h * s) = -2 * h * (t - s) := by ring
  rw [h4, time_change h0 v s, time_change h0 u s, time_change h0 v t, time_change h0 u t] at h3
  exact h3

/-- **Theorem B** for Ollivier's curvature: Thompson's metric does not increase. -/
theorem ollivier_thompson_paper (hG : G.Connected) (hp : IsKernel p) (hE : ∃ x y, G.Adj x y)
    (h0 : 0 < h) (h1 : 2 * h ≤ 1) (hu : IsOllivierSolution G p h u)
    (hv : IsOllivierSolution G p h v) (hu0 : IsGeodesic G (u 0)) (hv0 : IsGeodesic G (v 0)) :
    AntitoneOn (fun t => thompsonDist G (u t) (v t)) (Set.Ici 0) := fun s hs t ht hst => by
  have h2 := thompson_antitone_paper hG hp hE (solution_of_ollivier_paper hG hp h0 h1 hu)
    (solution_of_ollivier_paper hG hp h0 h1 hv) (geodesic_zero h hu0) (geodesic_zero h hv0)
    (Set.mem_Ici.2 (mul_nonneg h0.le (Set.mem_Ici.1 hs)))
    (Set.mem_Ici.2 (mul_nonneg h0.le (Set.mem_Ici.1 ht))) (mul_le_mul_of_nonneg_left hst h0.le)
  have h3 : thompsonDist G (u (h⁻¹ * (h * t))) (v (h⁻¹ * (h * t))) ≤
      thompsonDist G (u (h⁻¹ * (h * s))) (v (h⁻¹ * (h * s))) := h2
  rw [time_change h0 u t, time_change h0 v t, time_change h0 u s, time_change h0 v s] at h3
  exact h3

/-- **Theorem B** for Ollivier's curvature: the distance to an Einstein metric in Hilbert's metric
does not increase. -/
theorem ollivier_hilbert_einstein_paper (hG : G.Connected) (hp : IsKernel p)
    (hE : ∃ x y, G.Adj x y) (h0 : 0 < h) (h1 : 2 * h ≤ 1) (hu : IsOllivierSolution G p h u)
    (hu0 : IsGeodesic G (u 0)) {v : V → V → ℝ} {κ : ℝ} (hv : IsEinstein G p v κ) :
    AntitoneOn (fun t => hilbertDist G (u t) v) (Set.Ici 0) := fun s hs t ht hst => by
  have h2 := hilbert_einstein_paper hG hp hE (solution_of_ollivier_paper hG hp h0 h1 hu)
    (geodesic_zero h hu0) hv (Set.mem_Ici.2 (mul_nonneg h0.le (Set.mem_Ici.1 hs)))
    (Set.mem_Ici.2 (mul_nonneg h0.le (Set.mem_Ici.1 ht))) (mul_le_mul_of_nonneg_left hst h0.le)
  have h3 : hilbertDist G (u (h⁻¹ * (h * t))) v ≤ hilbertDist G (u (h⁻¹ * (h * s))) v := h2
  rw [time_change h0 u t, time_change h0 u s] at h3
  exact h3

/-- **Theorem C (i)** for Ollivier's curvature: for geodesic initial lengths the limit is geodesic.
-/
theorem ollivier_geodesic_converges_paper (hG : G.Connected) (hp : IsKernel p)
    (hE : ∃ x y, G.Adj x y) (h0 : 0 < h) (h1 : 2 * h ≤ 1) (hw : IsOllivierSolution G p h w)
    (hw0 : IsGeodesic G (w 0)) {v : V → V → ℝ} {κ : ℝ} (hv : IsEinstein G p v κ) :
    ∃ q : V → V → ℝ, IsEinstein G p q κ ∧ ∀ x y, G.Adj x y →
      Tendsto (fun t => Real.exp (h * κ * t) * w t x y) atTop (𝓝 (q x y)) := by
  obtain ⟨q, hq, hlim⟩ := geodesic_converges hG hp hE
    (solution_of_ollivier_paper hG hp h0 h1 hw) (geodesic_zero h hw0) hv
  refine ⟨q, hq, fun x y e => ?_⟩
  have h2 := (hlim x y e).comp (tendsto_id.const_mul_atTop h0)
  refine h2.congr fun t => ?_
  show Real.exp (κ * (h * t)) * w (h⁻¹ * (h * t)) x y = Real.exp (h * κ * t) * w t x y
  have h3 : κ * (h * t) = h * κ * t := by ring
  rw [time_change h0 w, h3]

/-- **Theorem C (i)** for Ollivier's curvature: the curvature of every edge converges to the
constant. -/
theorem ollivier_curvature_converges_paper (hG : G.Connected) (hp : IsKernel p)
    (hE : ∃ x y, G.Adj x y) (h0 : 0 < h) (h1 : 2 * h ≤ 1) (hw : IsOllivierSolution G p h w)
    {v : V → V → ℝ} {κ : ℝ} (hv : IsEinsteinMetric G p v κ) {x y : V} (e : G.Adj x y) :
    Tendsto (fun t => ollivier G p h (w t) x y) atTop (𝓝 (h * κ)) := by
  obtain ⟨_, _, _, hlim⟩ :=
    flow_converges_paper hG hp hE (solution_of_ollivier_paper hG hp h0 h1 hw) hv
  have h2 := ((hlim x y e).comp (tendsto_id.const_mul_atTop h0)).const_mul h
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  have hm : t ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.2 ht
  show h * lly G p (w (h⁻¹ * (h * t))) x y = ollivier G p h (w t) x y
  rw [time_change h0 w t, ollivier_eq_paper hG hp h0 h1 ⟨hw.symm t hm, hw.pos t hm⟩ e.ne]

/-- **Theorem D (i)** for Ollivier's curvature: without an Einstein metric, the edges within the
classes of a nontrivial connected lumpable partition collapse along a sequence of times. -/
theorem ollivier_collapse_paper (hG : G.Connected) (hp : IsKernel p) (hE : ∃ x y, G.Adj x y)
    (h0 : 0 < h) (h1 : 2 * h ≤ 1) (hw : IsOllivierSolution G p h w)
    (hno : ¬∃ (v : V → V → ℝ) (κ : ℝ), IsEinsteinMetric G p v κ) :
    ∃ s : Setoid V, IsNontrivialLumpable G p s ∧ ∃ t : ℕ → ℝ, (∀ k, 0 ≤ t k) ∧
      Tendsto t atTop atTop ∧ ∀ x y, G.Adj x y →
        (Tendsto (fun k => w (t k) x y / edgeSum G (w (t k))) atTop (𝓝 0) ↔ s x y) := by
  obtain ⟨s, hs, t, ht0, ht, hcol⟩ :=
    collapse_paper hG hp hE (solution_of_ollivier_paper hG hp h0 h1 hw) hno
  exact ⟨s, hs, fun k => h⁻¹ * t k, fun k => mul_nonneg (inv_pos.2 h0).le (ht0 k),
    ht.const_mul_atTop (inv_pos.2 h0), hcol⟩

/-- **Theorem D (iii)** for Ollivier's curvature: if the Einstein metric is unique up to scaling and
lies in the interior of the geodesic cone, all solutions are geodesic from some time on. -/
theorem ollivier_attraction_paper (hG : G.Connected) (hp : IsKernel p) (hE : ∃ x y, G.Adj x y)
    (h0 : 0 < h) (h1 : 2 * h ≤ 1) {v : V → V → ℝ} {κ : ℝ} (hv : IsEinstein G p v κ)
    (huniq : ∀ (v' : V → V → ℝ) (κ' : ℝ), IsEinstein G p v' κ' →
      ∃ c : ℝ, 0 < c ∧ ∀ x y, G.Adj x y → v' x y = c * v x y)
    (hint : ∀ x y, G.Adj x y → ∀ q : G.Walk x y, q.IsPath → q.length ≠ 1 → v x y < len v q)
    (hw : IsOllivierSolution G p h w) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ t : ℝ, T ≤ t → IsGeodesic G (w t) := by
  obtain ⟨⟨T, hT, hgeo⟩, -⟩ :=
    attraction_paper hG hp hE hv huniq hint (solution_of_ollivier_paper hG hp h0 h1 hw)
  refine ⟨h⁻¹ * T, mul_nonneg (inv_pos.2 h0).le hT, fun t ht => ?_⟩
  have h2 : T ≤ h * t := by
    have h3 := mul_le_mul_of_nonneg_left ht h0.le
    rw [← mul_assoc, mul_inv_cancel₀ h0.ne', one_mul] at h3
    exact h3
  have h3 : IsGeodesic G (w (h⁻¹ * (h * t))) := hgeo (h * t) h2
  rw [time_change h0 w] at h3
  exact h3

end LLYFlow
