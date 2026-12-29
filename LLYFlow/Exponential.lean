/-
  Theorem D (iii) with the exponential rate (Proposition 6.5 (ii)).

  Let the geodesic Einstein metric `u` be unique up to scaling and lie in the interior of the
  geodesic cone. Near `u` all length functions are geodesic, and the transport map is linear on the
  segments that start at `u`. So the halving argument of `Halving.lean` applies, and it gives one
  rate for all solutions.

  The last section turns limits and rates of `e^{κ t} w(t)` into the form of the paper: limits of
  the normalized lengths, and rates in Hilbert's projective metric.
-/
module

public import LLYFlow.Convergence
public import LLYFlow.FinitePlans
public import LLYFlow.Halving

@[expose] public section

set_option linter.unusedSectionVars false

open Filter Topology

namespace LLYFlow

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {p : V → V → ℝ}

/-- The edge with the opposite orientation. -/
def flipEdge (e : Edge G) : Edge G := ⟨(e.1.2, e.1.1), e.2.symm⟩

/-- The symmetric functions on the edges are the length functions. -/
theorem wt_symm_of_flip {v : Edge G → ℝ} (h : ∀ e, v (flipEdge e) = v e) (a b : V) :
    wt v a b = wt v b a := by
  by_cases e : G.Adj a b
  · rw [wt_adj v e, wt_adj v e.symm]
    exact (h ⟨(a, b), e⟩).symm
  · rw [wt_not_adj v e, wt_not_adj v fun e' => e e'.symm]

/-- Near a length function in the interior of the geodesic cone all length functions are
geodesic. -/
theorem exists_geodesic_radius (hconn : G.Preconnected) {u : V → V → ℝ} (hu : IsLength G u)
    (hint : ∀ x y, G.Adj x y → ∀ q : G.Walk x y, q.IsPath → q.length ≠ 1 → u x y < len u q) :
    ∃ r : ℝ, 0 < r ∧ ∀ v : V → V → ℝ, IsLength G v →
      (∀ a b, G.Adj a b → u a b ≤ v a b ∧ v a b ≤ (1 + r) * u a b) → IsGeodesic G v := by
  classical
  have hfin : ∀ e : Edge G, Finite (G.Path e.1.1 e.1.2) := fun e => finite_path e.1.1 e.1.2
  -- the relative gap between an edge and a competing path
  obtain ⟨g, hg⟩ : ∃ g : (Σ e : Edge G, G.Path e.1.1 e.1.2) → ℝ, ∀ i,
      g i = if i.2.1.length = 1 then 1 else (len u i.2.1 - u i.1.1.1 i.1.1.2) / u i.1.1.1 i.1.1.2 :=
    ⟨_, fun _ => rfl⟩
  have hgpos : ∀ i, 0 < g i := fun i => by
    rw [hg i]
    split_ifs with h
    · exact one_pos
    · exact div_pos (sub_pos.2 (hint _ _ i.1.2 i.2.1 i.2.2 h)) (hu.pos _ _ i.1.2)
  obtain ⟨r, hr0, hr⟩ : ∃ r : ℝ, 0 < r ∧ ∀ i, r ≤ g i := by
    rcases isEmpty_or_nonempty (Σ e : Edge G, G.Path e.1.1 e.1.2) with h | h
    · exact ⟨1, one_pos, fun i => h.elim i⟩
    · obtain ⟨i, hi⟩ := Finite.exists_min g
      exact ⟨g i, hgpos i, hi⟩
  refine ⟨r, hr0, fun v hv hb => ⟨hv.symm, hv.pos, fun x y e => ?_⟩⟩
  refine le_antisymm (pathDist_le_edge hv.pos e) ?_
  obtain ⟨q, hq⟩ := (isDist_pathDist hconn hv.pos).exists_path hv.pos x y
  rw [← hq]
  by_cases h1 : q.1.length = 1
  · exact (len_of_length_eq_one q.1 h1).ge
  · have h2 : r ≤ (len u q.1 - u x y) / u x y := by
      have h3 := hr ⟨⟨(x, y), e⟩, q⟩
      rw [hg ⟨⟨(x, y), e⟩, q⟩, ite_eq_right h1] at h3
      exact h3
    rw [le_div_iff₀ (hu.pos x y e)] at h2
    have h3 : len u q.1 ≤ len v q.1 := len_mono (fun a b e' => (hb a b e').1) q.1
    have h4 := (hb x y e).2
    linarith

/-- The hypotheses of the halving argument at a unique Einstein metric in the interior of the
geodesic cone. -/
theorem exists_isLocal (hG : G.Connected) (hp : IsKernel p) (hE : ∃ x y, G.Adj x y)
    {u : V → V → ℝ} {κ : ℝ} (hu : IsEinstein G p u κ)
    (huniq : ∀ (v : V → V → ℝ) (κ' : ℝ), IsEinstein G p v κ' →
      ∃ c : ℝ, 0 < c ∧ ∀ x y, G.Adj x y → v x y = c * u x y)
    (hint : ∀ x y, G.Adj x y → ∀ q : G.Walk x y, q.IsPath → q.length ≠ 1 → u x y < len u q) :
    ∃ r : ℝ, IsLocal (edgeMap G p) (edgeFun G u) κ r flipEdge := by
  have hconn := hG.preconnected
  have hlen : IsLength G u := ⟨hu.symm, hu.pos⟩
  obtain ⟨r₁, hr₁, hlin⟩ := exists_linear_radius hp hconn hlen
  obtain ⟨r₂, hr₂, hgeo⟩ := exists_geodesic_radius hconn hlen hint
  have hr : 0 < min r₁ r₂ := lt_min hr₁ hr₂
  -- a symmetric function in the box is a geodesic length function
  have hbox : ∀ v : Edge G → ℝ, (∀ e, v (flipEdge e) = v e) →
      (∀ e, edgeFun G u e ≤ v e ∧ v e ≤ (1 + min r₁ r₂) * edgeFun G u e) →
      IsLength G (wt v) ∧ (∀ a b, G.Adj a b → u a b ≤ wt v a b ∧
        wt v a b ≤ (1 + min r₁ r₂) * u a b) ∧ IsGeodesic G (wt v) := fun v hvs hb => by
    have hb' : ∀ a b, G.Adj a b → u a b ≤ wt v a b ∧ wt v a b ≤ (1 + min r₁ r₂) * u a b :=
      fun a b e => by
        rw [wt_adj v e]
        exact hb ⟨(a, b), e⟩
    have hvl : IsLength G (wt v) := ⟨wt_symm_of_flip hvs, fun a b e =>
      (hu.pos a b e).trans_le (hb' a b e).1⟩
    refine ⟨hvl, hb', hgeo (wt v) hvl fun a b e => ⟨(hb' a b e).1, (hb' a b e).2.trans ?_⟩⟩
    exact mul_le_mul_of_nonneg_right (by linarith [min_le_right r₁ r₂]) (hu.pos a b e).le
  -- a solution from every such function, as a function on the edges
  have hstart : ∀ v : Edge G → ℝ, (∀ e, v (flipEdge e) = v e) →
      (∀ e, edgeFun G u e ≤ v e ∧ v e ≤ (1 + min r₁ r₂) * edgeFun G u e) →
      ∃ w : ℝ → V → V → ℝ, IsSolution G p w ∧ IsGeodesic G (w 0) ∧
        (fun e => edgeFun G (w 0) e) = v := fun v hvs hb => by
    obtain ⟨hvl, -, hvg⟩ := hbox v hvs hb
    obtain ⟨w, hw0, hw⟩ := exists_solution hG hp hvl
    refine ⟨w, hw, by rw [hw0]; exact hvg, funext fun e => ?_⟩
    exact (congrFun (congrFun hw0 e.1.1) e.1.2).trans (wt_adj v e.2)
  have hinv : ∀ w : ℝ → V → V → ℝ, IsSolution G p w →
      Invariant flipEdge fun t => edgeFun G (w t) := fun w hw t ht e =>
    hw.symm t (Set.mem_Ici.2 ht) e.1.2 e.1.1
  have hT := isSuperlinear_edgeMap (G := G) hp hconn
  refine ⟨min r₁ r₂, ?_⟩
  refine
    { superlinear := hT
      symm := fun e => hu.symm e.1.2 e.1.1
      pos := fun e => hu.pos e.1.1 e.1.2 e.2
      rpos := hr
      exp := ?_
      start := ?_
      cone := ?_
      conv := ?_ }
  · have h0 : IsGeodesic G fun a b => Real.exp (-κ * 0) * u a b :=
      hu.isGeodesic.smul hconn (Real.exp_pos _)
    exact (hu.isSolution hG hp).isTraj hG hp h0
  · intro v hvs hb
    obtain ⟨w, hw, hg, hv⟩ := hstart v hvs hb
    exact ⟨fun t => edgeFun G (w t), hw.isTraj hG hp hg, hinv w hw, hv⟩
  · intro v hvs hb s hs0 hs1 e
    obtain ⟨hvl, hb', -⟩ := hbox v hvs hb
    have h1 := hlin (wt v) hvl (fun a b e' => ⟨(hb' a b e').1, (hb' a b e').2.trans
      (mul_le_mul_of_nonneg_right (by linarith [min_le_left r₁ r₂]) (hu.pos a b e').le)⟩)
      s hs0 hs1 e.1.1 e.1.2
    have h2 : edgeMap G p (fun j => (1 - s) * edgeFun G u j + s * v j) e =
        transMap G p (fun a b => (1 - s) * u a b + s * wt v a b) e.1.1 e.1.2 :=
      transMap_congr (fun a b e' => by
        rw [wt_adj v e']
        exact wt_adj _ e') e.1.1 e.1.2
    have h3 : edgeMap G p (edgeFun G u) e = transMap G p u e.1.1 e.1.2 := edgeMap_edgeFun u e
    have h4 : edgeMap G p v e = transMap G p (wt v) e.1.1 e.1.2 := rfl
    rw [h2, h1, h3, h4]
  · intro W hW hWs hP
    have hb : ∀ e, edgeFun G u e ≤ W 0 e ∧ W 0 e ≤ (1 + min r₁ r₂) * edgeFun G u e := fun e => by
      have h1 := pinched_zero.1 hP e
      rw [one_mul] at h1
      exact h1
    obtain ⟨w, hw, hg, hv⟩ := hstart (W 0) (hWs 0 le_rfl) hb
    obtain ⟨-, c, -, hc⟩ := attraction_paper hG hp hE hu huniq hint hw
    refine ⟨c, fun e => ?_⟩
    refine (hc e.1.1 e.1.2 e.2).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have h1 := (hw.isTraj hG hp hg).eq_of_start hT hW (fun j => congrFun hv j) ht e
    have h2 : w t e.1.1 e.1.2 = W t e := h1
    rw [h2]

/-- **Theorem D (iii)** (Proposition 6.5 (ii)), with the exponential rate. Suppose that the geodesic
Einstein metrics are the multiples of `u`, and that `u` lies in the interior of the geodesic cone.
Then there is a rate `γ > 0` such that every solution, for all initial lengths, satisfies
`e^{κ t} w(t) = c u + O(e^{-γ t})` for some `c > 0`. -/
theorem attraction_rate_paper (hG : G.Connected) (hp : IsKernel p) (hE : ∃ x y, G.Adj x y)
    {u : V → V → ℝ} {κ : ℝ} (hu : IsEinstein G p u κ)
    (huniq : ∀ (v : V → V → ℝ) (κ' : ℝ), IsEinstein G p v κ' →
      ∃ c : ℝ, 0 < c ∧ ∀ x y, G.Adj x y → v x y = c * u x y)
    (hint : ∀ x y, G.Adj x y → ∀ q : G.Walk x y, q.IsPath → q.length ≠ 1 → u x y < len u q) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ w : ℝ → V → V → ℝ, IsSolution G p w →
      ∃ c T C : ℝ, 0 < c ∧ 0 ≤ T ∧ ∀ t : ℝ, T ≤ t → ∀ x y, G.Adj x y →
        |Real.exp (κ * t) * w t x y - c * u x y| ≤ C * Real.exp (-γ * t) := by
  have hconn := hG.preconnected
  have hne : Nonempty (Edge G) := by
    obtain ⟨x, y, e⟩ := hE
    exact ⟨⟨(x, y), e⟩⟩
  obtain ⟨r, hloc⟩ := exists_isLocal hG hp hE hu huniq hint
  have hr := hloc.rpos
  obtain ⟨γ, hγ, hrate⟩ := hloc.exponential
  refine ⟨γ, hγ, fun w hw => ?_⟩
  obtain ⟨⟨T₁, hT₁, hgeo⟩, c, hc, hlim⟩ := attraction_paper hG hp hE hu huniq hint hw
  -- a bound `m` with `m u ≤ e^{κ t} w(t) ≤ m (1 + r) u` from some time on
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = c / (1 + r / 2) := ⟨_, rfl⟩
  have hr2 : 0 < 1 + r / 2 := by linarith
  have hm0 : 0 < m := by
    rw [hm]
    exact div_pos hc hr2
  have hmc : m * (1 + r / 2) = c := by
    rw [hm]
    exact div_mul_cancel₀ _ hr2.ne'
  have hmr := mul_pos hm0 hr
  have hev : ∀ᶠ t in atTop, ∀ e : Edge G,
      m * u e.1.1 e.1.2 < Real.exp (κ * t) * w t e.1.1 e.1.2 ∧
        Real.exp (κ * t) * w t e.1.1 e.1.2 < m * (1 + r) * u e.1.1 e.1.2 :=
    eventually_all.2 fun e => by
      have hue := hu.pos e.1.1 e.1.2 e.2
      have h1 := mul_lt_mul_of_pos_right (show m < c by linarith) hue
      have h2 := mul_lt_mul_of_pos_right (show c < m * (1 + r) by linarith) hue
      exact ((hlim e.1.1 e.1.2 e.2).eventually_const_lt h1).and
        ((hlim e.1.1 e.1.2 e.2).eventually_lt_const h2)
  obtain ⟨T, hT, hTb⟩ := ((eventually_ge_atTop T₁).and hev).exists
  have hT0 : 0 ≤ T := hT₁.trans hT
  -- the solution from the time `T` on, rescaled
  have hw' := flow_homogeneous_paper hG hp (hw.shift hT0) (Real.exp_pos (κ * T))
  have hg0 : IsGeodesic G fun a b => Real.exp (κ * T) * w (0 + T) a b := by
    rw [zero_add]
    exact (hgeo T hT).smul hconn (Real.exp_pos _)
  have hP : Pinched κ (edgeFun G u)
      (fun t => edgeFun G fun a b => Real.exp (κ * T) * w (t + T) a b) 0 m (m * (1 + r)) :=
    pinched_zero.2 fun e => by
      show m * u e.1.1 e.1.2 ≤ Real.exp (κ * T) * w (0 + T) e.1.1 e.1.2 ∧
        Real.exp (κ * T) * w (0 + T) e.1.1 e.1.2 ≤ m * (1 + r) * u e.1.1 e.1.2
      rw [zero_add]
      exact ⟨(hTb e).1.le, (hTb e).2.le⟩
  have hexp : ∀ t : ℝ, Real.exp (κ * t) * Real.exp (κ * T) = Real.exp (κ * (t + T)) := fun t => by
    rw [← Real.exp_add, mul_add]
  have hlim' : ∀ e : Edge G, Tendsto (fun t => Real.exp (κ * t) *
      edgeFun G (fun a b => Real.exp (κ * T) * w (t + T) a b) e) atTop
        (𝓝 (c * edgeFun G u e)) := fun e => by
    have h1 := (hlim e.1.1 e.1.2 e.2).comp (tendsto_atTop_add_const_right atTop T tendsto_id)
    refine h1.congr fun t => ?_
    show Real.exp (κ * (t + T)) * w (t + T) e.1.1 e.1.2 =
      Real.exp (κ * t) * (Real.exp (κ * T) * w (t + T) e.1.1 e.1.2)
    rw [← mul_assoc, hexp t]
  have hmain := hrate _ (hw'.isTraj hG hp hg0)
    (fun t ht e => (hw'.symm t (Set.mem_Ici.2 ht) e.1.2 e.1.1)) m hm0 hP c hlim'
  -- a bound for the lengths `u`
  obtain ⟨e₁, he₁⟩ := Finite.exists_max fun e : Edge G => u e.1.1 e.1.2
  refine ⟨c, T, 2 * c * r * u e₁.1.1 e₁.1.2 * Real.exp (γ * T), hc, hT0, fun t ht x y e => ?_⟩
  have h1 := hmain (t - T) (sub_nonneg.2 ht) ⟨(x, y), e⟩
  have h2 : |Real.exp (κ * (t - T)) * (Real.exp (κ * T) * w (t - T + T) x y) - c * u x y| ≤
      2 * c * r * u x y * Real.exp (-γ * (t - T)) := h1
  rw [← mul_assoc, hexp (t - T), sub_add_cancel] at h2
  have h3 : Real.exp (-γ * (t - T)) = Real.exp (γ * T) * Real.exp (-γ * t) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [h3] at h2
  refine h2.trans ?_
  have h4 : u x y ≤ u e₁.1.1 e₁.1.2 := he₁ ⟨(x, y), e⟩
  have h5 : 2 * c * r * u x y ≤ 2 * c * r * u e₁.1.1 e₁.1.2 :=
    mul_le_mul_of_nonneg_left h4 (mul_pos (mul_pos two_pos hc) hr).le
  calc 2 * c * r * u x y * (Real.exp (γ * T) * Real.exp (-γ * t))
      ≤ 2 * c * r * u e₁.1.1 e₁.1.2 * (Real.exp (γ * T) * Real.exp (-γ * t)) :=
        mul_le_mul_of_nonneg_right h5 (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le
    _ = 2 * c * r * u e₁.1.1 e₁.1.2 * Real.exp (γ * T) * Real.exp (-γ * t) := by ring

section projective

variable {w : ℝ → V → V → ℝ} {q : V → V → ℝ} {κ : ℝ}

theorem edgeSum_smul (c : ℝ) (f : V → V → ℝ) :
    edgeSum G (fun a b => c * f a b) = c * edgeSum G f := by
  have h1 : ∀ x y, onEdges G (fun a b => c * f a b) x y = c * onEdges G f x y := fun x y => by
    by_cases e : G.Adj x y
    · rw [onEdges_adj e, onEdges_adj e]
    · rw [onEdges_not e, onEdges_not e, mul_zero]
  have h2 : ∑ x, ∑ y, onEdges G (fun a b => c * f a b) x y = c * ∑ x, ∑ y, onEdges G f x y := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => h1 x y
  unfold edgeSum
  rw [h2, mul_div_assoc]

theorem edgeSum_pos (hE : ∃ x y, G.Adj x y) {f : V → V → ℝ} (h : ∀ x y, G.Adj x y → 0 < f x y) :
    0 < edgeSum G f := by
  obtain ⟨x, y, e⟩ := hE
  have h1 : f x y ≤ 2 * edgeSum G f := le_two_mul_edgeSum (fun a b e' => (h a b e').le) e
  have h2 := h x y e
  linarith

theorem tendsto_edgeSum {F : ℝ → V → V → ℝ} {f : V → V → ℝ} {l : Filter ℝ}
    (h : ∀ x y, G.Adj x y → Tendsto (fun t => F t x y) l (𝓝 (f x y))) :
    Tendsto (fun t => edgeSum G (F t)) l (𝓝 (edgeSum G f)) := by
  have h1 : ∀ x y, Tendsto (fun t => onEdges G (F t) x y) l (𝓝 (onEdges G f x y)) :=
    fun x y => by
      by_cases e : G.Adj x y
      · rw [onEdges_adj e]
        exact (h x y e).congr fun t => (onEdges_adj e).symm
      · rw [onEdges_not e]
        exact tendsto_const_nhds.congr fun t => (onEdges_not e).symm
  have h2 : Tendsto (fun t => ∑ x, ∑ y, onEdges G (F t) x y) l (𝓝 (∑ x, ∑ y, onEdges G f x y)) :=
    tendsto_finsetSum _ fun x _ => tendsto_finsetSum _ fun y _ => h1 x y
  exact h2.div_const 2

/-- If `e^{κ t} w(t)` converges to `q` on the edges, then the normalized lengths of `w(t)` converge
to those of `q`. -/
theorem tendsto_normalized (hq : edgeSum G q ≠ 0)
    (h : ∀ x y, G.Adj x y → Tendsto (fun t => Real.exp (κ * t) * w t x y) atTop (𝓝 (q x y)))
    {x y : V} (e : G.Adj x y) :
    Tendsto (fun t => w t x y / edgeSum G (w t)) atTop (𝓝 (q x y / edgeSum G q)) := by
  have h1 : Tendsto (fun t => edgeSum G fun a b => Real.exp (κ * t) * w t a b) atTop
      (𝓝 (edgeSum G q)) := tendsto_edgeSum h
  refine ((h x y e).div h1 hq).congr fun t => ?_
  show Real.exp (κ * t) * w t x y / edgeSum G (fun a b => Real.exp (κ * t) * w t a b) =
    w t x y / edgeSum G (w t)
  rw [edgeSum_smul, mul_div_mul_left _ _ (Real.exp_pos _).ne']

/-- If the lengths `a u` and `v` differ by at most `ε v` on every edge, with `ε ≤ 1/2`, then the
distance of `u` and `v` in Hilbert's projective metric is at most `4 ε`. -/
theorem abs_hilbertDist_le (hE : ∃ x y, G.Adj x y) {u v : V → V → ℝ}
    (hu : ∀ x y, G.Adj x y → 0 < u x y) (hv : ∀ x y, G.Adj x y → 0 < v x y) {a ε : ℝ}
    (ha : 0 < a) (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 2)
    (h : ∀ x y, G.Adj x y → |a * u x y - v x y| ≤ ε * v x y) : |hilbertDist G u v| ≤ 4 * ε := by
  have hA := maxRatio_pos hE hu hv
  have hB := maxRatio_pos hE hv hu
  have hε : 0 < 1 - ε := by linarith
  -- the largest ratios `u / v` and `v / u`
  have h2 : maxRatio G u v ≤ (1 + ε) / a := maxRatio_le hE fun x y e => by
    have h3 := (abs_le.1 (h x y e)).2
    rw [div_le_div_iff₀ (hv x y e) ha]
    linarith
  have h4 : maxRatio G v u ≤ a / (1 - ε) := maxRatio_le hE fun x y e => by
    have h3 := (abs_le.1 (h x y e)).1
    rw [div_le_div_iff₀ (hu x y e) hε]
    linarith
  -- their product lies between `1` and `1 + 4 ε`
  have h5 : 1 ≤ maxRatio G u v * maxRatio G v u := by
    obtain ⟨x, y, e⟩ := hE
    have h6 : u x y / v x y * (v x y / u x y) = 1 := by
      rw [div_mul_div_comm, mul_comm (v x y) (u x y), div_self (mul_pos (hu x y e) (hv x y e)).ne']
    rw [← h6]
    exact mul_le_mul (div_le_maxRatio u v e) (div_le_maxRatio v u e)
      (div_pos (hv x y e) (hu x y e)).le hA.le
  have h7 : maxRatio G u v * maxRatio G v u ≤ 1 + 4 * ε := by
    have h8 := (le_div_iff₀ ha).1 h2
    have h9 := mul_le_mul_of_nonneg_left ((le_div_iff₀ hε).1 h4) hA.le
    have h10 := mul_le_mul_of_nonneg_left h1 h0
    refine le_of_mul_le_mul_right ?_ hε
    linarith
  have h8 : hilbertDist G u v = Real.log (maxRatio G u v * maxRatio G v u) :=
    (Real.log_mul hA.ne' hB.ne').symm
  rw [h8, abs_of_nonneg (Real.log_nonneg h5)]
  exact (Real.log_le_sub_one_of_pos (mul_pos hA hB)).trans (by linarith)

/-- If `e^{κ t} w(t) = c q + O(e^{-γ t})` on the edges, with `c > 0` and `γ > 0`, then the distance
of `w(t)` to `q` in Hilbert's projective metric is `O(e^{-γ t})`. -/
theorem hilbertDist_isBigO (hE : ∃ x y, G.Adj x y)
    (hw : ∀ t : ℝ, 0 ≤ t → ∀ x y, G.Adj x y → 0 < w t x y) (hq : ∀ x y, G.Adj x y → 0 < q x y)
    {γ c T C : ℝ} (hγ : 0 < γ) (hc : 0 < c)
    (h : ∀ t : ℝ, T ≤ t → ∀ x y, G.Adj x y →
      |Real.exp (κ * t) * w t x y - c * q x y| ≤ C * Real.exp (-γ * t)) :
    (fun t => hilbertDist G (w t) q) =O[atTop] fun t => Real.exp (-γ * t) := by
  obtain ⟨m, hm, hmq⟩ := exists_pos_le fun x y e => (hq x y e).le
  have hcq : ∀ x y, G.Adj x y → 0 < c * q x y := fun x y e => mul_pos hc (hq x y e)
  have hcm := mul_pos hc hm
  have hC : 0 ≤ C := by
    obtain ⟨x, y, e⟩ := hE
    exact nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (h T le_rfl x y e)) (Real.exp_pos _)
  -- the error relative to `c q` is at most `K e^{-γ t}`
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = C / (c * m) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by
    rw [hK]
    exact div_nonneg hC hcm.le
  have hKm : K * (c * m) = C := by
    rw [hK]
    exact div_mul_cancel₀ _ hcm.ne'
  have hlim : Tendsto (fun t : ℝ => K * Real.exp (-(γ * t))) atTop (𝓝 0) := by
    have h1 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop hγ)).const_mul K
    rw [mul_zero] at h1
    exact h1
  refine Asymptotics.IsBigO.of_bound (4 * K) ?_
  filter_upwards [eventually_ge_atTop T, eventually_ge_atTop (0 : ℝ),
    hlim.eventually_lt_const (show (0 : ℝ) < 1 / 2 by norm_num)] with t ht ht0 hs
  have hs' : K * Real.exp (-γ * t) ≤ 1 / 2 := by
    rw [neg_mul]
    exact hs.le
  have he := mul_nonneg hK0 (Real.exp_pos (-γ * t)).le
  have h1 := abs_hilbertDist_le hE (hw t ht0) hcq (Real.exp_pos (κ * t)) he hs' fun x y e => by
    have h2 : m ≤ q x y := hmq x y e (hq x y e).ne'
    calc |Real.exp (κ * t) * w t x y - c * q x y| ≤ C * Real.exp (-γ * t) := h t ht x y e
      _ = K * Real.exp (-γ * t) * (c * m) := by
          rw [← hKm]
          ring
      _ ≤ K * Real.exp (-γ * t) * (c * q x y) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hc.le) he
  rw [hilbertDist_smul_right hE (hw t ht0) hq hc] at h1
  show ‖hilbertDist G (w t) q‖ ≤ 4 * K * ‖Real.exp (-γ * t)‖
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos (-γ * t)), mul_assoc]
  exact h1

end projective

end LLYFlow
