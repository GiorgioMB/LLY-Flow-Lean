/-
  Theorem B: the order structure of the flow (1.1) in the geodesic cone, for the Lin–Lu–Yau
  curvature of a fixed random walk.

  In the geodesic cone the flow is `w' = 2 (T(w) - w)` with the transport map `T` of Lemma 2.3, and
  `T` is monotone, superadditive and homogeneous. So the statements follow from `ConeFlow.lean`.
-/
module

public import LLYFlow.ConeFlow
public import LLYFlow.Existence
public import LLYFlow.FlowExistence
public import LLYFlow.TreeFormula
public import LLYFlow.UnicyclicExistence
public import LLYFlow.Uniqueness

@[expose] public section

set_option linter.unusedSectionVars false

open Filter Topology

namespace LLYFlow

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {p : V → V → ℝ}

section scaling

variable {w : V → V → ℝ} {c : ℝ}

theorem pathDist_smul (hconn : G.Preconnected) (hw : ∀ x y, G.Adj x y → 0 < w x y) (hc : 0 < c)
    (x y : V) : pathDist G (fun a b => c * w a b) x y = c * pathDist G w x y := by
  have hcw : ∀ x y, G.Adj x y → 0 < c * w x y := fun x y e => mul_pos hc (hw x y e)
  refine le_antisymm (pathDist_le_mul hconn hcw hw (fun _ _ _ => le_rfl) x y) ?_
  have h1 : pathDist G w x y ≤ c⁻¹ * pathDist G (fun a b => c * w a b) x y :=
    pathDist_le_mul hconn hw hcw (fun a b _ => (inv_mul_cancel_left₀ hc.ne' (w a b)).ge) x y
  have h2 := mul_le_mul_of_nonneg_left h1 hc.le
  rw [mul_inv_cancel_left₀ hc.ne'] at h2
  exact h2

theorem IsLength.smul (h : IsLength G w) (hc : 0 < c) : IsLength G fun a b => c * w a b where
  symm a b := by
    show c * w a b = c * w b a
    rw [h.symm a b]
  pos a b e := mul_pos hc (h.pos a b e)

theorem IsGeodesic.smul (h : IsGeodesic G w) (hconn : G.Preconnected) (hc : 0 < c) :
    IsGeodesic G fun a b => c * w a b where
  symm a b := by
    show c * w a b = c * w b a
    rw [h.symm a b]
  pos a b e := mul_pos hc (h.pos a b e)
  edge a b e := by
    show pathDist G (fun a b => c * w a b) a b = c * w a b
    rw [pathDist_smul hconn h.pos hc a b, h.edge a b e]

/-- The curvature does not change if all lengths are multiplied by the same factor. -/
theorem lly_smul (hp : IsKernel p) (hconn : G.Preconnected) (hw : IsLength G w) (hc : 0 < c)
    {x y : V} (hxy : x ≠ y) : lly G p (fun a b => c * w a b) x y = lly G p w x y := by
  have hd : 0 < pathDist G w x y := (isDist_pathDist hconn hw.pos).pos hw.pos hxy
  have h1 := lly_mul_dist hp hconn (hw.smul hc) x y
  have h2 := lly_mul_dist hp hconn hw x y
  rw [pathDist_smul hconn hw.pos hc x y,
    transMap_smul hp hconn (fun a b e => (hw.pos a b e).le) hc.le x y] at h1
  refine mul_right_cancel₀ (mul_pos hc hd).ne' ?_
  calc lly G p (fun a b => c * w a b) x y * (c * pathDist G w x y)
      = 2 * (c * pathDist G w x y - c * transMap G p w x y) := h1
    _ = c * (2 * (pathDist G w x y - transMap G p w x y)) := by ring
    _ = lly G p w x y * (c * pathDist G w x y) := by
        rw [← h2]
        ring

end scaling

section solutions

/-- `w` solves the flow (1.1) on `[0, ∞)`, for the Lin–Lu–Yau curvature of the random walk `p`. -/
abbrev IsSolution (G : SimpleGraph V) (p : V → V → ℝ) (w : ℝ → V → V → ℝ) : Prop :=
  IsFlow G (fun t => lly G p (w t)) w (Set.Ici 0)

variable {w : ℝ → V → V → ℝ} {t : ℝ}

theorem exists_solution (hG : G.Connected) (hp : IsKernel p) {w₀ : V → V → ℝ}
    (h₀ : IsLength G w₀) : ∃ w : ℝ → V → V → ℝ, w 0 = w₀ ∧ IsSolution G p w := by
  obtain ⟨w, h1, h2, -⟩ := flow_exists_unique_paper (p := fun _ => p) hG hp.isLipWalk h₀
  exact ⟨w, h1, h2⟩

/-- **Theorem A**: a solution that starts in the geodesic cone stays there. -/
theorem IsSolution.geodesic (hG : G.Connected) (h : IsSolution G p w)
    (h0 : IsGeodesic G (w 0)) (ht : 0 ≤ t) : IsGeodesic G (w t) :=
  ⟨h.symm t ht, h.pos t ht, fun x y e =>
    (no_surgery_geodesic_paper (p := fun _ => p) hG Set.ordConnected_Ici h e Set.self_mem_Ici ht ht
      (h0.edge x y e).symm).symm⟩

/-- **Theorem B**: the flow is homogeneous. -/
theorem flow_homogeneous_paper (hG : G.Connected) (hp : IsKernel p) (h : IsSolution G p w)
    {c : ℝ} (hc : 0 < c) : IsSolution G p fun t a b => c * w t a b where
  symm t ht a b := by
    show c * w t a b = c * w t b a
    rw [h.symm t ht a b]
  pos t ht a b e := mul_pos hc (h.pos t ht a b e)
  deriv t ht a b e := by
    have h1 : HasDerivWithinAt (fun s => c * w s a b) (c * (-lly G p (w t) a b * w t a b))
        (Set.Ici 0) t := (h.deriv t ht a b e).const_mul c
    have h2 : c * (-lly G p (w t) a b * w t a b) =
        -lly G p (fun a b => c * w t a b) a b * (c * w t a b) := by
      rw [lly_smul hp hG.preconnected (h.isLength ht) hc e.ne]
      ring
    rw [h2] at h1
    exact h1

/-- A solution of (1.1) remains one if the time is shifted. -/
theorem IsSolution.shift (h : IsSolution G p w) {τ : ℝ} (hτ : 0 ≤ τ) :
    IsSolution G p fun t => w (t + τ) where
  symm t ht := h.symm (t + τ) (Set.mem_Ici.2 (add_nonneg (Set.mem_Ici.1 ht) hτ))
  pos t ht := h.pos (t + τ) (Set.mem_Ici.2 (add_nonneg (Set.mem_Ici.1 ht) hτ))
  deriv t ht a b e := by
    have h1 : HasDerivWithinAt (fun s : ℝ => s + τ) 1 (Set.Ici 0) t :=
      ((hasDerivAt_id' t).add_const τ).hasDerivWithinAt
    have h3 : HasDerivWithinAt (fun s => w s a b) (-lly G p (w (t + τ)) a b * w (t + τ) a b)
        (Set.Ici 0) (t + τ) :=
      h.deriv (t + τ) (Set.mem_Ici.2 (add_nonneg (Set.mem_Ici.1 ht) hτ)) a b e
    have h2 := h3.comp t h1 fun s hs =>
      Set.mem_Ici.2 (add_nonneg (Set.mem_Ici.1 hs) hτ)
    rw [mul_one] at h2
    exact h2

/-- A geodesic Einstein metric `v` with constant `κ` gives the solution `e^{-κ t} v`. -/
theorem IsEinstein.isSolution (hG : G.Connected) (hp : IsKernel p) {v : V → V → ℝ} {κ : ℝ}
    (h : IsEinstein G p v κ) : IsSolution G p fun t a b => Real.exp (-κ * t) * v a b where
  symm t _ a b := by
    show Real.exp (-κ * t) * v a b = Real.exp (-κ * t) * v b a
    rw [h.symm a b]
  pos t _ a b e := mul_pos (Real.exp_pos _) (h.pos a b e)
  deriv t _ a b e := by
    have h1 : HasDerivWithinAt (fun s => Real.exp (-κ * s) * v a b)
        (Real.exp (-κ * t) * (-κ * 1) * v a b) (Set.Ici 0) t :=
      (((hasDerivAt_id' t).const_mul (-κ)).exp.mul_const (v a b)).hasDerivWithinAt
    have h2 : Real.exp (-κ * t) * (-κ * 1) * v a b =
        -lly G p (fun a b => Real.exp (-κ * t) * v a b) a b * (Real.exp (-κ * t) * v a b) := by
      rw [lly_smul (w := v) hp hG.preconnected ⟨h.symm, h.pos⟩ (Real.exp_pos _) e.ne,
        (h.isEinsteinMetric hG.preconnected).curv a b e]
      ring
    rw [h2] at h1
    exact h1

end solutions

section edges

/-- The lengths `w` as a function on the edges. -/
def edgeFun (G : SimpleGraph V) (w : V → V → ℝ) (e : Edge G) : ℝ := w e.1.1 e.1.2

/-- The transport map of Lemma 2.3 as a map of functions on the edges. -/
noncomputable abbrev edgeMap (G : SimpleGraph V) (p : V → V → ℝ) :
    (Edge G → ℝ) → Edge G → ℝ :=
  fun u e => transMap G p (wt u) e.1.1 e.1.2

theorem isSuperlinear_edgeMap (hp : IsKernel p) (hconn : G.Preconnected) :
    IsSuperlinear (edgeMap G p) :=
  isSuperlinear_transMap hp hconn

theorem wt_edgeFun (w : V → V → ℝ) {a b : V} (e : G.Adj a b) : wt (edgeFun G w) a b = w a b :=
  wt_adj (edgeFun G w) e

theorem edgeMap_edgeFun (w : V → V → ℝ) (e : Edge G) :
    edgeMap G p (edgeFun G w) e = transMap G p w e.1.1 e.1.2 :=
  transMap_congr (fun _ _ h => wt_edgeFun w h) e.1.1 e.1.2

/-- In the geodesic cone the flow (1.1) is `w' = 2 (T(w) - w)`. -/
theorem IsSolution.isTraj (hG : G.Connected) (hp : IsKernel p) {w : ℝ → V → V → ℝ}
    (h : IsSolution G p w) (h0 : IsGeodesic G (w 0)) :
    IsTraj (edgeMap G p) fun t => edgeFun G (w t) where
  pos t ht e := h.pos t ht e.1.1 e.1.2 e.2
  deriv t ht e := by
    have hg := h.geodesic hG h0 ht
    have h1 : HasDerivWithinAt (fun s => w s e.1.1 e.1.2)
        (-lly G p (w t) e.1.1 e.1.2 * w t e.1.1 e.1.2) (Set.Ici 0) t :=
      h.deriv t ht e.1.1 e.1.2 e.2
    have h2 := lly_mul_dist (w := w t) hp hG.preconnected ⟨hg.symm, hg.pos⟩ e.1.1 e.1.2
    rw [hg.edge e.1.1 e.1.2 e.2] at h2
    have h3 : -lly G p (w t) e.1.1 e.1.2 * w t e.1.1 e.1.2 =
        2 * (edgeMap G p (edgeFun G (w t)) e - edgeFun G (w t) e) := by
      rw [edgeMap_edgeFun]
      show -lly G p (w t) e.1.1 e.1.2 * w t e.1.1 e.1.2 =
        2 * (transMap G p (w t) e.1.1 e.1.2 - w t e.1.1 e.1.2)
      linarith
    rw [h3] at h1
    exact h1

end edges

section theoremB

variable {u v : ℝ → V → V → ℝ} {s t : ℝ}

/-- **Theorem B**, order. If two geodesic solutions satisfy `u ≤ b v` at some time, then also at all
later times. For `b = 1` this is the preservation of the order. -/
theorem flow_order_paper (hG : G.Connected) (hp : IsKernel p) (hu : IsSolution G p u)
    (hv : IsSolution G p v) (hu0 : IsGeodesic G (u 0)) (hv0 : IsGeodesic G (v 0)) (hs : 0 ≤ s)
    (hst : s ≤ t) {b : ℝ} (h : ∀ x y, G.Adj x y → u s x y ≤ b * v s x y) {x y : V}
    (e : G.Adj x y) : u t x y ≤ b * v t x y :=
  (hu.isTraj hG hp hu0).le_mul (isSuperlinear_edgeMap hp hG.preconnected) (hv.isTraj hG hp hv0) hs
    hst (fun q => h q.1.1 q.1.2 q.2) ⟨(x, y), e⟩

/-- **Theorem B**, the strict order (Theorem 4.2 (ii)). If `u ≤ v` at the time `s`, then
`v(t) - u(t) ≥ e^{-2 (t - s)} (v(s) - u(s))` at all later times. -/
theorem flow_strict_paper (hG : G.Connected) (hp : IsKernel p) (hu : IsSolution G p u)
    (hv : IsSolution G p v) (hu0 : IsGeodesic G (u 0)) (hv0 : IsGeodesic G (v 0)) (hs : 0 ≤ s)
    (hst : s ≤ t) (h : ∀ x y, G.Adj x y → u s x y ≤ v s x y) {x y : V} (e : G.Adj x y) :
    Real.exp (-2 * (t - s)) * (v s x y - u s x y) ≤ v t x y - u t x y :=
  (hu.isTraj hG hp hu0).strict (isSuperlinear_edgeMap hp hG.preconnected) (hv.isTraj hG hp hv0) hs
    hst (fun q => h q.1.1 q.1.2 q.2) ⟨(x, y), e⟩

/-- **Theorem B**: all geodesic Einstein metrics have the same Einstein constant. -/
theorem einstein_constant_paper (hG : G.Connected) (hp : IsKernel p) (hE : ∃ x y, G.Adj x y)
    {v w : V → V → ℝ} {κ₁ κ₂ : ℝ} (hv : IsEinstein G p v κ₁) (hw : IsEinstein G p w κ₂) :
    κ₁ = κ₂ :=
  le_antisymm (constant_le hp hG.preconnected hE hv hw) (constant_le hp hG.preconnected hE hw hv)

end theoremB

section metrics

variable {u v : V → V → ℝ} {x y : V}

/-- The largest ratio `u / v` on the edges. -/
noncomputable def maxRatio (G : SimpleGraph V) (u v : V → V → ℝ) : ℝ :=
  ⨆ e : Edge G, u e.1.1 e.1.2 / v e.1.1 e.1.2

/-- Hilbert's projective metric: the logarithm of the quotient of the largest and the smallest ratio
`u / v`. The smallest ratio `u / v` is the inverse of the largest ratio `v / u`. -/
noncomputable def hilbertDist (G : SimpleGraph V) (u v : V → V → ℝ) : ℝ :=
  Real.log (maxRatio G u v) + Real.log (maxRatio G v u)

/-- Thompson's metric. -/
noncomputable def thompsonDist (G : SimpleGraph V) (u v : V → V → ℝ) : ℝ :=
  max (Real.log (maxRatio G u v)) (Real.log (maxRatio G v u))

theorem div_le_maxRatio (u v : V → V → ℝ) (e : G.Adj x y) : u x y / v x y ≤ maxRatio G u v := by
  unfold maxRatio
  exact le_ciSup (f := fun q : Edge G => u q.1.1 q.1.2 / v q.1.1 q.1.2)
    (Set.finite_range _).bddAbove ⟨(x, y), e⟩

theorem maxRatio_le (hE : ∃ x y, G.Adj x y) {b : ℝ}
    (h : ∀ x y, G.Adj x y → u x y / v x y ≤ b) : maxRatio G u v ≤ b := by
  obtain ⟨x, y, e⟩ := hE
  have hne : Nonempty (Edge G) := ⟨⟨(x, y), e⟩⟩
  unfold maxRatio
  exact ciSup_le fun q => h q.1.1 q.1.2 q.2

theorem maxRatio_pos (hE : ∃ x y, G.Adj x y) (hu : ∀ x y, G.Adj x y → 0 < u x y)
    (hv : ∀ x y, G.Adj x y → 0 < v x y) : 0 < maxRatio G u v := by
  obtain ⟨x, y, e⟩ := hE
  exact (div_pos (hu x y e) (hv x y e)).trans_le (div_le_maxRatio u v e)

theorem maxRatio_smul_left (hE : ∃ x y, G.Adj x y) {c : ℝ} (hc : 0 < c) :
    maxRatio G (fun a b => c * u a b) v = c * maxRatio G u v := by
  refine le_antisymm (maxRatio_le hE fun x y e => ?_) ?_
  · show c * u x y / v x y ≤ c * maxRatio G u v
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (div_le_maxRatio u v e) hc.le
  · have h1 : maxRatio G u v ≤ c⁻¹ * maxRatio G (fun a b => c * u a b) v :=
      maxRatio_le hE fun x y e => by
        have h2 : c * u x y / v x y ≤ maxRatio G (fun a b => c * u a b) v :=
          div_le_maxRatio (fun a b => c * u a b) v e
        have h3 := mul_le_mul_of_nonneg_left h2 (inv_pos.2 hc).le
        have h4 : c⁻¹ * (c * u x y / v x y) = u x y / v x y := by
          rw [mul_div_assoc, inv_mul_cancel_left₀ hc.ne']
        rw [h4] at h3
        exact h3
    have h2 := mul_le_mul_of_nonneg_left h1 hc.le
    rw [mul_inv_cancel_left₀ hc.ne'] at h2
    exact h2

theorem maxRatio_smul_right (hE : ∃ x y, G.Adj x y) {c : ℝ} (hc : 0 < c) :
    maxRatio G u (fun a b => c * v a b) = c⁻¹ * maxRatio G u v := by
  have h1 : maxRatio G u (fun a b => c * v a b) = maxRatio G (fun a b => c⁻¹ * u a b) v := by
    unfold maxRatio
    refine iSup_congr fun q => ?_
    show u q.1.1 q.1.2 / (c * v q.1.1 q.1.2) = c⁻¹ * u q.1.1 q.1.2 / v q.1.1 q.1.2
    ring
  rw [h1, maxRatio_smul_left hE (inv_pos.2 hc)]

/-- Hilbert's metric does not change if one of the arguments is multiplied by a constant. -/
theorem hilbertDist_smul_right (hE : ∃ x y, G.Adj x y) (hu : ∀ x y, G.Adj x y → 0 < u x y)
    (hv : ∀ x y, G.Adj x y → 0 < v x y) {c : ℝ} (hc : 0 < c) :
    hilbertDist G u (fun a b => c * v a b) = hilbertDist G u v := by
  unfold hilbertDist
  rw [maxRatio_smul_right hE hc, maxRatio_smul_left hE hc,
    Real.log_mul (inv_pos.2 hc).ne' (maxRatio_pos hE hu hv).ne',
    Real.log_mul hc.ne' (maxRatio_pos hE hv hu).ne', Real.log_inv]
  ring

/-- The distance of `u` and `v` in Hilbert's metric is at most `d` if and only if any two of the
ratios `u / v` on the edges differ at most by the factor `e^d`. -/
theorem hilbertDist_le_iff (hE : ∃ x y, G.Adj x y) (hu : ∀ x y, G.Adj x y → 0 < u x y)
    (hv : ∀ x y, G.Adj x y → 0 < v x y) {d : ℝ} :
    hilbertDist G u v ≤ d ↔ ∀ x y a b, G.Adj x y → G.Adj a b →
      u x y * v a b ≤ Real.exp d * (u a b * v x y) := by
  have hA := maxRatio_pos hE hu hv
  have hB := maxRatio_pos hE hv hu
  have h0 : hilbertDist G u v = Real.log (maxRatio G u v * maxRatio G v u) :=
    (Real.log_mul hA.ne' hB.ne').symm
  rw [h0, Real.log_le_iff_le_exp (mul_pos hA hB)]
  constructor
  · intro h x y a b e e'
    have h1 := (div_le_iff₀ (hv x y e)).1 (div_le_maxRatio u v e)
    have h2 := (div_le_iff₀ (hu a b e')).1 (div_le_maxRatio v u e')
    have h3 := mul_le_mul h1 h2 (hv a b e').le (mul_pos hA (hv x y e)).le
    have h4 := mul_le_mul_of_nonneg_right h (mul_pos (hu a b e') (hv x y e)).le
    linarith
  · intro h
    have h1 : maxRatio G v u ≤ Real.exp d / maxRatio G u v := maxRatio_le hE fun a b e' => by
      rw [div_le_div_iff₀ (hu a b e') hA, mul_comm, ← le_div_iff₀ (hv a b e')]
      refine maxRatio_le hE fun x y e => ?_
      rw [div_le_div_iff₀ (hv x y e) (hv a b e')]
      have h2 := h x y a b e e'
      linarith
    have h2 := (le_div_iff₀ hA).1 h1
    linarith

end metrics

section theoremB

variable {u v : ℝ → V → V → ℝ} {s t : ℝ}

theorem maxRatio_flow_le (hG : G.Connected) (hp : IsKernel p) (hE : ∃ x y, G.Adj x y)
    (hu : IsSolution G p u) (hv : IsSolution G p v) (hu0 : IsGeodesic G (u 0))
    (hv0 : IsGeodesic G (v 0)) (hs : 0 ≤ s) (hst : s ≤ t) :
    maxRatio G (u t) (v t) ≤ maxRatio G (u s) (v s) :=
  maxRatio_le hE fun x y e => (div_le_iff₀ (hv.pos t (hs.trans hst) x y e)).2
    (flow_order_paper hG hp hu hv hu0 hv0 hs hst
      (fun a b e' => (div_le_iff₀ (hv.pos s hs a b e')).1 (div_le_maxRatio (u s) (v s) e')) e)

theorem log_maxRatio_flow_le (hG : G.Connected) (hp : IsKernel p) (hE : ∃ x y, G.Adj x y)
    (hu : IsSolution G p u) (hv : IsSolution G p v) (hu0 : IsGeodesic G (u 0))
    (hv0 : IsGeodesic G (v 0)) (hs : 0 ≤ s) (hst : s ≤ t) :
    Real.log (maxRatio G (u t) (v t)) ≤ Real.log (maxRatio G (u s) (v s)) :=
  Real.log_le_log (maxRatio_pos hE (hu.pos t (hs.trans hst)) (hv.pos t (hs.trans hst)))
    (maxRatio_flow_le hG hp hE hu hv hu0 hv0 hs hst)

/-- **Theorem B**: the flow does not increase Hilbert's projective metric. -/
theorem hilbert_antitone_paper (hG : G.Connected) (hp : IsKernel p) (hE : ∃ x y, G.Adj x y)
    (hu : IsSolution G p u) (hv : IsSolution G p v) (hu0 : IsGeodesic G (u 0))
    (hv0 : IsGeodesic G (v 0)) :
    AntitoneOn (fun t => hilbertDist G (u t) (v t)) (Set.Ici 0) := by
  intro s hs t _ hst
  have hs0 : 0 ≤ s := hs
  show Real.log (maxRatio G (u t) (v t)) + Real.log (maxRatio G (v t) (u t)) ≤
    Real.log (maxRatio G (u s) (v s)) + Real.log (maxRatio G (v s) (u s))
  exact add_le_add (log_maxRatio_flow_le hG hp hE hu hv hu0 hv0 hs0 hst)
    (log_maxRatio_flow_le hG hp hE hv hu hv0 hu0 hs0 hst)

/-- **Theorem B**: the flow does not increase Thompson's metric. -/
theorem thompson_antitone_paper (hG : G.Connected) (hp : IsKernel p) (hE : ∃ x y, G.Adj x y)
    (hu : IsSolution G p u) (hv : IsSolution G p v) (hu0 : IsGeodesic G (u 0))
    (hv0 : IsGeodesic G (v 0)) :
    AntitoneOn (fun t => thompsonDist G (u t) (v t)) (Set.Ici 0) := by
  intro s hs t _ hst
  have hs0 : 0 ≤ s := hs
  show max (Real.log (maxRatio G (u t) (v t))) (Real.log (maxRatio G (v t) (u t))) ≤
    max (Real.log (maxRatio G (u s) (v s))) (Real.log (maxRatio G (v s) (u s)))
  exact max_le_max (log_maxRatio_flow_le hG hp hE hu hv hu0 hv0 hs0 hst)
    (log_maxRatio_flow_le hG hp hE hv hu hv0 hu0 hs0 hst)

/-- **Theorem B** (Corollary 4.3): the distance of a geodesic solution to a geodesic Einstein metric
in Hilbert's projective metric does not increase. -/
theorem hilbert_einstein_paper (hG : G.Connected) (hp : IsKernel p) (hE : ∃ x y, G.Adj x y)
    (hu : IsSolution G p u) (hu0 : IsGeodesic G (u 0)) {w : V → V → ℝ} {κ : ℝ}
    (hw : IsEinstein G p w κ) : AntitoneOn (fun t => hilbertDist G (u t) w) (Set.Ici 0) := by
  have h0 : IsGeodesic G fun a b => Real.exp (-κ * 0) * w a b :=
    hw.isGeodesic.smul hG.preconnected (Real.exp_pos _)
  have h1 := hilbert_antitone_paper hG hp hE hu (hw.isSolution hG hp) hu0 h0
  intro s hs t ht hst
  have h2 : hilbertDist G (u t) (fun a b => Real.exp (-κ * t) * w a b) ≤
      hilbertDist G (u s) (fun a b => Real.exp (-κ * s) * w a b) := h1 hs ht hst
  rw [hilbertDist_smul_right hE (hu.pos t ht) hw.pos (Real.exp_pos _),
    hilbertDist_smul_right hE (hu.pos s hs) hw.pos (Real.exp_pos _)] at h2
  exact h2

end theoremB

end LLYFlow
