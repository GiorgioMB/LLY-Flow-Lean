/-
  Proposition 3.3: under one step `w ↦ (1 - h κ) w` of the discrete-time flow, the ratio of the
  length of an edge to the distance of its endpoints does not increase. The transition measures `ν`
  are arbitrary; `κ` is Ollivier's curvature for the shortest-path distance of `w`.
-/
module

public import LLYFlow.Transport
public import LLYFlow.Distance

@[expose] public section

set_option linter.unusedSectionVars false

namespace LLYFlow

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- Ollivier's curvature `1 - W₁(ν_x, ν_y) / d(x, y)`. -/
noncomputable def curvature (d ν : V → V → ℝ) (x y : V) : ℝ :=
  1 - W1 d (ν x) (ν y) / d x y

/-- The lengths after one step of size `h`. -/
noncomputable def step (h : ℝ) (d ν w : V → V → ℝ) (x y : V) : ℝ :=
  (1 - h * curvature d ν x y) * w x y

/-- The function `ρ = (1 - h) d + h W₁` of the proof. -/
noncomputable def mix (h : ℝ) (d ν : V → V → ℝ) (x y : V) : ℝ :=
  (1 - h) * d x y + h * W1 d (ν x) (ν y)

variable {w d d' ν : V → V → ℝ} {h : ℝ}

theorem mix_triangle (hd0 : ∀ x y, 0 ≤ d x y) (hd : ∀ x y z, d x z ≤ d x y + d y z)
    (hν : ∀ x, IsProb (ν x)) (h0 : 0 ≤ h) (h1 : h ≤ 1) (x y z : V) :
    mix h d ν x z ≤ mix h d ν x y + mix h d ν y z := by
  have a1 : (1 - h) * d x z ≤ (1 - h) * (d x y + d y z) :=
    mul_le_mul_of_nonneg_left (hd x y z) (sub_nonneg.2 h1)
  have a2 : h * W1 d (ν x) (ν z) ≤ h * (W1 d (ν x) (ν y) + W1 d (ν y) (ν z)) :=
    mul_le_mul_of_nonneg_left
      (W1_triangle hd0 hd (exists_coupling (hν x) (hν y)) (exists_coupling (hν y) (hν z))) h0
  rw [mul_add] at a1 a2
  unfold mix
  linarith

theorem step_mul_dist {x y : V} (hxy : d x y ≠ 0) :
    (1 - h * curvature d ν x y) * d x y = mix h d ν x y := by
  have hq : W1 d (ν x) (ν y) / d x y * d x y = W1 d (ν x) (ν y) := div_mul_cancel₀ _ hxy
  unfold curvature mix
  linear_combination h * hq

theorem mix_le_step (hw : ∀ x y, G.Adj x y → 0 < w x y) (hd : IsDist G w d) {x y : V}
    (e : G.Adj x y) (hpos : 0 < step h d ν w x y) : mix h d ν x y ≤ step h d ν w x y := by
  have hD : 0 < d x y := hd.pos hw e.ne
  have hW : 0 < w x y := hw x y e
  have h3 : 0 < (1 - h * curvature d ν x y) * w x y := hpos
  have hc : 0 ≤ 1 - h * curvature d ν x y := by
    by_contra hn
    have h2 : (1 - h * curvature d ν x y) * w x y ≤ 0 * w x y :=
      mul_le_mul_of_nonneg_right (not_le.1 hn).le hW.le
    rw [zero_mul] at h2
    exact absurd h3 (not_lt.2 h2)
  calc mix h d ν x y = (1 - h * curvature d ν x y) * d x y := (step_mul_dist hD.ne').symm
    _ ≤ (1 - h * curvature d ν x y) * w x y := mul_le_mul_of_nonneg_left (hd.le_edge e) hc
    _ = step h d ν w x y := rfl

/-- **Proposition 3.3**, without division. -/
theorem discrete_time_mul (hw : ∀ x y, G.Adj x y → 0 < w x y) (hd : IsDist G w d)
    (hν : ∀ x, IsProb (ν x)) (h0 : 0 < h) (h1 : h ≤ 1)
    (hpos : ∀ x y, G.Adj x y → 0 < step h d ν w x y) (hd' : IsDist G (step h d ν w) d')
    {x y : V} (e : G.Adj x y) : step h d ν w x y * d x y ≤ w x y * d' x y := by
  have hD : 0 < d x y := hd.pos hw e.ne
  have hρ : mix h d ν x y ≤ d' x y := by
    obtain ⟨p, hp⟩ := hd'.attained x y
    rcases rho_le_len (mix_triangle (hd.nonneg hw) hd.triangle hν h0.le h1)
      (fun a b eab => mix_le_step hw hd eab (hpos a b eab)) p with ⟨hxy, _⟩ | hle
    · exact absurd hxy e.ne
    · rwa [hp] at hle
  calc step h d ν w x y * d x y
      = w x y * ((1 - h * curvature d ν x y) * d x y) := by unfold step; ring
    _ = w x y * mix h d ν x y := by rw [step_mul_dist hD.ne']
    _ ≤ w x y * d' x y := mul_le_mul_of_nonneg_left hρ (hw x y e).le

/-- **Proposition 3.3.** The ratio of the length of an edge to the distance of its endpoints does not
increase under one step of the discrete-time flow, for arbitrary transition measures `ν`. -/
theorem discrete_time_paper (hw : ∀ x y, G.Adj x y → 0 < w x y) (hd : IsDist G w d)
    (hν : ∀ x, IsProb (ν x)) (h0 : 0 < h) (h1 : h ≤ 1)
    (hpos : ∀ x y, G.Adj x y → 0 < step h d ν w x y) (hd' : IsDist G (step h d ν w) d')
    {x y : V} (e : G.Adj x y) : step h d ν w x y / d' x y ≤ w x y / d x y := by
  have hD : 0 < d x y := hd.pos hw e.ne
  have hD' : 0 < d' x y := hd'.pos hpos e.ne
  have key := discrete_time_mul hw hd hν h0 h1 hpos hd' e
  have hq : step h d ν w x y / d' x y * d' x y = step h d ν w x y := div_mul_cancel₀ _ hD'.ne'
  refine (le_div_iff₀ hD).2 (le_of_mul_le_mul_right ?_ hD')
  calc step h d ν w x y / d' x y * d x y * d' x y
      = step h d ν w x y / d' x y * d' x y * d x y := by ring
    _ = step h d ν w x y * d x y := by rw [hq]
    _ ≤ w x y * d' x y := key

/-- **Proposition 3.3**, last assertion: an edge that is a shortest path remains one. -/
theorem discrete_geodesic_paper (hw : ∀ x y, G.Adj x y → 0 < w x y) (hd : IsDist G w d)
    (hν : ∀ x, IsProb (ν x)) (h0 : 0 < h) (h1 : h ≤ 1)
    (hpos : ∀ x y, G.Adj x y → 0 < step h d ν w x y) (hd' : IsDist G (step h d ν w) d')
    {x y : V} (e : G.Adj x y) (hgeo : w x y = d x y) : step h d ν w x y = d' x y := by
  have hD : 0 < d x y := hd.pos hw e.ne
  have key := discrete_time_mul hw hd hν h0 h1 hpos hd' e
  rw [hgeo, mul_comm (d x y) (d' x y)] at key
  exact le_antisymm (le_of_mul_le_mul_right key hD) (hd'.le_edge e)

end LLYFlow
