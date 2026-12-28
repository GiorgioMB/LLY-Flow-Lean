/-
  Theorem C in the geodesic cone. If there is a geodesic Einstein metric with the constant `κ`, then
  `e^{κ t} w(t)` converges to one for every geodesic solution `w`. If there is none, the smallest
  length becomes arbitrarily small compared with the total length.

  The arguments are those of `ConeFlow.lean`. This file adds that the limits lie in the geodesic
  cone, so that a solution can be started there. Other initial lengths are treated in
  `Convergence.lean`.
-/
module

public import LLYFlow.FlowNormalized
public import LLYFlow.Order

@[expose] public section

set_option linter.unusedSectionVars false

open Filter Topology

namespace LLYFlow

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {p : V → V → ℝ}

section limits

/-- A limit of geodesic length functions with positive lengths is geodesic. -/
theorem isGeodesic_of_tendsto (hconn : G.Preconnected) {u : ℕ → V → V → ℝ} {q : V → V → ℝ}
    (hu : ∀ k, IsGeodesic G (u k)) (hs : ∀ x y, q x y = q y x) (hq : ∀ x y, G.Adj x y → 0 < q x y)
    (hlim : ∀ x y, G.Adj x y → Tendsto (fun k => u k x y) atTop (𝓝 (q x y))) :
    IsGeodesic G q := by
  refine ⟨hs, hq, fun x y e => le_antisymm (pathDist_le_edge hq e) ?_⟩
  obtain ⟨r, hr⟩ := (isDist_pathDist hconn hq).attained x y
  rw [← hr]
  refine le_of_tendsto_of_tendsto' (hlim x y e) (tendsto_len hlim r) fun k => ?_
  have h1 := pathDist_le (hu k).pos r
  rw [(hu k).edge x y e] at h1
  exact h1

/-- A limit of symmetric functions on the edges is symmetric. -/
theorem wt_comm_of_tendsto {u : ℕ → V → V → ℝ} {v : Edge G → ℝ} (hu : ∀ k x y, u k x y = u k y x)
    (hlim : ∀ e : Edge G, Tendsto (fun k => u k e.1.1 e.1.2) atTop (𝓝 (v e))) (x y : V) :
    wt v x y = wt v y x := by
  by_cases h : G.Adj x y
  · have h1 : Tendsto (fun k => u k x y) atTop (𝓝 (v ⟨(x, y), h⟩)) := hlim ⟨(x, y), h⟩
    have h2 : Tendsto (fun k => u k y x) atTop (𝓝 (v ⟨(y, x), h.symm⟩)) := hlim ⟨(y, x), h.symm⟩
    have h3 : (fun k => u k x y) = fun k => u k y x := funext fun k => hu k x y
    rw [h3] at h1
    rw [wt_adj v h, wt_adj v h.symm]
    exact tendsto_nhds_unique h1 h2
  · rw [wt_not_adj v h, wt_not_adj v fun h' => h h'.symm]

/-- Limits of multiples of geodesic length functions are geodesic, if they are positive. -/
theorem isGeodesic_wt_of_tendsto (hconn : G.Preconnected) {w : ℕ → V → V → ℝ}
    (hw : ∀ k, IsGeodesic G (w k)) {c : ℕ → ℝ} (hc : ∀ k, 0 < c k) {v : Edge G → ℝ}
    (hv : ∀ e, 0 < v e)
    (hlim : ∀ e : Edge G, Tendsto (fun k => c k * w k e.1.1 e.1.2) atTop (𝓝 (v e))) :
    IsGeodesic G (wt v) := by
  have hu : ∀ k, IsGeodesic G fun a b => c k * w k a b := fun k => (hw k).smul hconn (hc k)
  have hs : ∀ x y, wt v x y = wt v y x :=
    wt_comm_of_tendsto (u := fun k a b => c k * w k a b) (fun k => (hu k).symm) hlim
  refine isGeodesic_of_tendsto hconn hu hs (fun x y e => ?_) fun x y e => ?_
  · rw [wt_adj v e]
    exact hv _
  · rw [wt_adj v e]
    exact hlim ⟨(x, y), e⟩

/-- From every geodesic length function there is a solution, in the form of `ConeFlow.lean`. -/
theorem exists_isTraj (hG : G.Connected) (hp : IsKernel p) {q : Edge G → ℝ}
    (hq : IsGeodesic G (wt q)) : ∃ W : ℝ → Edge G → ℝ, IsTraj (edgeMap G p) W ∧ W 0 = q := by
  obtain ⟨w, h0, hw⟩ := exists_solution hG hp (w₀ := wt q) ⟨hq.symm, hq.pos⟩
  have hw0 : IsGeodesic G (w 0) := by
    rw [h0]
    exact hq
  refine ⟨fun t => edgeFun G (w t), hw.isTraj hG hp hw0, ?_⟩
  funext e
  exact (congrFun (congrFun h0 e.1.1) e.1.2).trans (wt_adj q e.2)

/-- The accumulation points of the normalized lengths are geodesic, if they are positive. -/
theorem isGeodesic_limit [Fintype (Edge G)] [Nonempty (Edge G)] (hG : G.Connected)
    {w : ℝ → V → V → ℝ} (hw : IsSolution G p w) (hw0 : IsGeodesic G (w 0)) {q : Edge G → ℝ}
    (hq : ∀ e, 0 < q e) {t : ℕ → ℝ} (ht0 : ∀ k, 0 ≤ t k)
    (hlim : ∀ e, Tendsto (fun k => edgeFun G (w (t k)) e / ∑ j, edgeFun G (w (t k)) j) atTop
      (𝓝 (q e))) : IsGeodesic G (wt q) := by
  have hS : ∀ k, 0 < ∑ j, edgeFun G (w (t k)) j := fun k =>
    Finset.sum_pos (fun j _ => hw.pos (t k) (ht0 k) j.1.1 j.1.2 j.2) Finset.univ_nonempty
  refine isGeodesic_wt_of_tendsto hG.preconnected (w := fun k => w (t k))
    (c := fun k => (∑ j, edgeFun G (w (t k)) j)⁻¹) (fun k => hw.geodesic hG hw0 (ht0 k))
    (fun k => inv_pos.2 (hS k)) hq fun e => ?_
  have h1 : (fun k => (∑ j, edgeFun G (w (t k)) j)⁻¹ * w (t k) e.1.1 e.1.2) =
      fun k => edgeFun G (w (t k)) e / ∑ j, edgeFun G (w (t k)) j := funext fun k => by
    show (∑ j, edgeFun G (w (t k)) j)⁻¹ * w (t k) e.1.1 e.1.2 =
      w (t k) e.1.1 e.1.2 / ∑ j, edgeFun G (w (t k)) j
    rw [div_eq_mul_inv, mul_comm]
  show Tendsto (fun k => (∑ j, edgeFun G (w (t k)) j)⁻¹ * w (t k) e.1.1 e.1.2) atTop (𝓝 (q e))
  rw [h1]
  exact hlim e

/-- A geodesic eigenvector of the transport map is an Einstein metric. -/
theorem isEinstein_of_edgeMap (hp : IsKernel p) (hconn : G.Preconnected) {q : Edge G → ℝ}
    (hq : IsGeodesic G (wt q)) {ρ : ℝ} (hT : ∀ e, edgeMap G p q e = ρ * q e) :
    IsEinstein G p (wt q) (2 * (1 - ρ)) := by
  refine isEinstein_of_transMap hp hconn hq.symm hq.pos (fun x y e r => ?_) fun x y e => ?_
  · have h1 := pathDist_le hq.pos r
    rw [hq.edge x y e] at h1
    exact h1
  · rw [wt_adj q e]
    exact hT ⟨(x, y), e⟩

end limits

section geodesic

variable {w : ℝ → V → V → ℝ}

/-- If the lengths of the edges stay comparable at arbitrarily late times, then there is a geodesic
Einstein metric. -/
theorem exists_isEinstein_of_comparable (hG : G.Connected) (hp : IsKernel p)
    (hE : ∃ x y, G.Adj x y) (hw : IsSolution G p w) (hw0 : IsGeodesic G (w 0)) {δ : ℝ}
    (hδ : 0 < δ) (h : ∀ N : ℝ, ∃ t : ℝ, 0 ≤ t ∧ N ≤ t ∧
      ∀ e f : Edge G, δ * w t f.1.1 f.1.2 ≤ w t e.1.1 e.1.2) :
    ∃ (v : V → V → ℝ) (κ : ℝ), IsEinstein G p v κ := by
  classical
  obtain ⟨x₀, y₀, e₀⟩ := hE
  have hne : Nonempty (Edge G) := ⟨⟨(x₀, y₀), e₀⟩⟩
  have hconn := hG.preconnected
  have hT := isSuperlinear_edgeMap (G := G) hp hconn
  have hwT := hw.isTraj hG hp hw0
  obtain ⟨q, hq, hret, t, ht0, hlim⟩ :=
    exists_returns (w := fun t => edgeFun G (w t)) hwT.pos hδ h
  have hgeo : IsGeodesic G (wt q) := isGeodesic_limit hG hw hw0 hq ht0 hlim
  obtain ⟨W, hW, hW0⟩ := exists_isTraj hG hp hgeo
  have hret' : Returns (fun t => edgeFun G (w t)) (W 0) 1 := by
    rw [hW0]
    exact hret
  obtain ⟨ρ, hρ⟩ := hW.eigen hT (hret'.self hT hwT hW)
  rw [hW0] at hρ
  exact ⟨wt q, 2 * (1 - ρ), isEinstein_of_edgeMap hp hconn hgeo hρ⟩

/-- **Theorem C (ii)** in the geodesic cone. -/
theorem geodesic_degenerates (hG : G.Connected) (hp : IsKernel p) (hE : ∃ x y, G.Adj x y)
    (hw : IsSolution G p w) (hw0 : IsGeodesic G (w 0))
    (hno : ¬∃ (v : V → V → ℝ) (κ : ℝ), IsEinstein G p v κ) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ t : ℝ, T ≤ t → ∃ x y, G.Adj x y ∧ w t x y < ε * edgeSum G (w t) := by
  by_contra hcon
  refine hno (exists_isEinstein_of_comparable hG hp hE hw hw0 (half_pos hε) fun N => ?_)
  obtain ⟨t, ht, h2⟩ : ∃ t : ℝ, max N 0 ≤ t ∧
      ∀ x y, G.Adj x y → ε * edgeSum G (w t) ≤ w t x y := by
    by_contra h
    refine hcon ⟨max N 0, le_max_right _ _, fun t ht => ?_⟩
    by_contra h'
    exact h ⟨t, ht, fun x y e => not_lt.1 fun hlt => h' ⟨x, y, e, hlt⟩⟩
  have ht0 : 0 ≤ t := (le_max_right N 0).trans ht
  refine ⟨t, ht0, (le_max_left N 0).trans ht, fun e f => ?_⟩
  have h3 := h2 e.1.1 e.1.2 e.2
  have h4 := le_two_mul_edgeSum (fun x y h => (hw.pos t ht0 x y h).le) f.2
  have h5 := mul_le_mul_of_nonneg_left h4 (half_pos hε).le
  linarith

/-- **Theorem C (i)** in the geodesic cone. -/
theorem geodesic_converges (hG : G.Connected) (hp : IsKernel p) (hE : ∃ x y, G.Adj x y)
    (hw : IsSolution G p w) (hw0 : IsGeodesic G (w 0)) {v : V → V → ℝ} {κ : ℝ}
    (hv : IsEinstein G p v κ) :
    ∃ q : V → V → ℝ, IsEinstein G p q κ ∧ ∀ x y, G.Adj x y →
      Tendsto (fun t => Real.exp (κ * t) * w t x y) atTop (𝓝 (q x y)) := by
  classical
  obtain ⟨x₀, y₀, e₀⟩ := hE
  have hne : Nonempty (Edge G) := ⟨⟨(x₀, y₀), e₀⟩⟩
  have hconn := hG.preconnected
  have hT := isSuperlinear_edgeMap (G := G) hp hconn
  have hwT := hw.isTraj hG hp hw0
  have hvT : ∀ e : Edge G, edgeMap G p (edgeFun G v) e = (1 - κ / 2) * edgeFun G v e :=
    fun e => by
      rw [edgeMap_edgeFun]
      exact hv.transMap_eq hp hconn e.2
  have h2κ : 2 * (1 - (1 - κ / 2)) = κ := by ring
  obtain ⟨q, hq, hqT, hlim⟩ := hwT.tendsto hT (v := edgeFun G v) (ρ := 1 - κ / 2)
    (fun e => hv.pos e.1.1 e.1.2 e.2) hvT fun q hq ⟨t, ht0, hl⟩ =>
      exists_isTraj hG hp (isGeodesic_limit hG hw hw0 hq ht0 hl)
  rw [h2κ] at hlim
  -- the limit is geodesic, as a limit along the integers
  have hgeo : IsGeodesic G (wt q) := by
    refine isGeodesic_wt_of_tendsto hconn (w := fun k : ℕ => w (k : ℝ))
      (c := fun k : ℕ => Real.exp (κ * (k : ℝ)))
      (fun k => hw.geodesic hG hw0 (Nat.cast_nonneg k)) (fun k => Real.exp_pos _) hq fun e => ?_
    exact (hlim e).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  refine ⟨wt q, ?_, fun x y e => ?_⟩
  · have h1 := isEinstein_of_edgeMap hp hconn hgeo hqT
    rw [h2κ] at h1
    exact h1
  · rw [wt_adj q e]
    exact hlim ⟨(x, y), e⟩

end geodesic

end LLYFlow
