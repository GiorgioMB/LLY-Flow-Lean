/-
  The flow in continuous time: Theorem A for a given differentiable solution of `w' = -κ w`. For
  every edge the ratio of its length to the distance of its ends does not increase, so an edge that
  is a shortest path remains one. The random walk may depend on the time and on the lengths in any
  way. Existence and uniqueness of the solution are proved in `FlowExistence.lean`.

  The ratio is the largest of the finitely many functions `w_e / ℓ(q)`, one for each path `q` from
  one end of the edge to the other. By (3.1) the derivative of such a function is at most zero
  whenever it is the largest. The paper concludes because the ratio is differentiable almost
  everywhere. Here its difference quotients to the right are bounded directly.
-/
module

public import LLYFlow.Discrete
public import LLYFlow.Einstein

@[expose] public section

set_option linter.unusedSectionVars false

open Filter Topology

namespace LLYFlow

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

section paths

variable {w d : V → V → ℝ}

theorem finite_path (x y : V) : Finite (G.Path x y) := by
  classical
  exact Finite.of_fintype (G.Path x y)

/-- For every walk there is a path between the same vertices that is not longer. -/
theorem exists_path_le (hw : ∀ x y, G.Adj x y → 0 < w x y) {x y : V} (q : G.Walk x y) :
    ∃ r : G.Path x y, len w r.1 ≤ len w q := by
  classical
  induction q with
  | nil => exact ⟨⟨SimpleGraph.Walk.nil, SimpleGraph.Walk.IsPath.nil⟩, le_rfl⟩
  | @cons x y z e q ih =>
    obtain ⟨r, hr⟩ := ih
    have h1 : 0 < w x y := hw x y e
    by_cases hx : x ∈ r.1.support
    · -- `r` passes through `x`: drop its first part
      have h2 : len w (r.1.takeUntil x hx) + len w (r.1.dropUntil x hx) = len w r.1 := by
        rw [← len_append, SimpleGraph.Walk.take_spec]
      have h3 := len_nonneg hw (r.1.takeUntil x hx)
      refine ⟨⟨r.1.dropUntil x hx, r.2.dropUntil hx⟩, ?_⟩
      show len w (r.1.dropUntil x hx) ≤ len w (SimpleGraph.Walk.cons e q)
      rw [len_cons]
      linarith
    · refine ⟨⟨SimpleGraph.Walk.cons e r.1, r.2.cons hx⟩, ?_⟩
      show len w (SimpleGraph.Walk.cons e r.1) ≤ len w (SimpleGraph.Walk.cons e q)
      rw [len_cons, len_cons]
      linarith

/-- A shortest walk can be chosen to be a path. -/
theorem IsDist.exists_path (h : IsDist G w d) (hw : ∀ x y, G.Adj x y → 0 < w x y) (x y : V) :
    ∃ q : G.Path x y, len w q.1 = d x y := by
  obtain ⟨q, hq⟩ := h.attained x y
  obtain ⟨r, hr⟩ := exists_path_le hw q
  rw [hq] at hr
  exact ⟨r, le_antisymm hr (h.le_len r.1)⟩

/-- Shortest walks exist: `pathDist G w` satisfies the hypothesis `IsDist G w` of other files. -/
theorem isDist_pathDist (hconn : G.Preconnected) (hw : ∀ x y, G.Adj x y → 0 < w x y) :
    IsDist G w (pathDist G w) where
  le_len q := pathDist_le hw q
  attained x y := by
    have h1 : Nonempty (G.Walk x y) := hconn x y
    have h2 : Nonempty (G.Path x y) := (hconn x y).elim_path fun q => ⟨q⟩
    have h3 : Finite (G.Path x y) := finite_path x y
    obtain ⟨q, hq⟩ := Finite.exists_min fun q : G.Path x y => len w q.1
    refine ⟨q.1, le_antisymm ?_ (pathDist_le hw q.1)⟩
    show len w q.1 ≤ ⨅ r : G.Walk x y, len w r
    refine le_ciInf fun r => ?_
    obtain ⟨r', hr'⟩ := exists_path_le hw r
    exact (hq r').trans hr'

end paths

section curvature

variable {p w : V → V → ℝ}

/-- The Lin–Lu–Yau curvature `κ_w(x, y)` of the edge lengths `w` for the random walk `p`: the
minimum `𝒦_w(x, y)` in the limit-free formula (2.4), divided by the distance. -/
noncomputable def lly (G : SimpleGraph V) (p w : V → V → ℝ) (x y : V) : ℝ :=
  sInf ((fun f => lap p f x - lap p f y) '' {f | Admissible (pathDist G w) x y f}) /
    pathDist G w x y

/-- `κ_w(x, y) d_w(x, y) = 𝒦_w(x, y)`. -/
theorem isCurv_lly (hconn : G.Preconnected) (hs : ∀ x y, w x y = w y x)
    (hw : ∀ x y, G.Adj x y → 0 < w x y) (p : V → V → ℝ) (x y : V) :
    IsCurv (pathDist G w) p x y (lly G p w x y * pathDist G w x y) := by
  obtain ⟨k, hk⟩ := exists_isCurv (pathDist_self hw) (pathDist_comm hconn hs hw)
    (pathDist_triangle hconn hw) p x y
  have hk' : IsLeast ((fun f => lap p f x - lap p f y) ''
      {f | Admissible (pathDist G w) x y f}) k := hk
  have hkey : lly G p w x y * pathDist G w x y = k := by
    rcases eq_or_ne x y with hxy | hxy
    · obtain ⟨⟨f, _, hf⟩, -⟩ := hk'
      have hf' : lap p f x - lap p f y = k := hf
      rw [← hf', hxy, pathDist_self hw, mul_zero, sub_self]
    · have h1 : lly G p w x y = k / pathDist G w x y :=
        congrArg (fun r : ℝ => r / pathDist G w x y) hk'.csInf_eq
      rw [h1]
      exact div_mul_cancel₀ _ ((isDist_pathDist hconn hw).pos hw hxy).ne'
  rw [hkey]
  exact hk

/-- **Theorem A**, the bound `κ ≤ 2` (Lemma 2.4 (ii)), for every random walk. -/
theorem lly_le_two_paper (hG : G.Connected) (hp : IsKernel p) (hs : ∀ x y, w x y = w y x)
    (hw : ∀ x y, G.Adj x y → 0 < w x y) {x y : V} (hxy : x ≠ y) : lly G p w x y ≤ 2 := by
  have hconn := hG.preconnected
  have hD : 0 < pathDist G w x y := (isDist_pathDist hconn hw).pos hw hxy
  have h1 := transMap_eq hp hconn hs hw (isCurv_lly hconn hs hw p x y)
  have h2 := transMap_nonneg (w := w) hp hconn (fun a b e => (hw a b e).le) x y
  rw [h1] at h2
  refine le_of_mul_le_mul_right ?_ hD
  linarith

end curvature

section maximum

/-- Let `M` be the largest of finitely many functions `F q` that are differentiable on `[a, b]`. If
at every time the derivative of `F q` is at most zero for each `q` with `F q = M`, then
`M b ≤ M a`. -/
theorem max_le_of_deriv_nonpos {ι : Type*} [Finite ι] {F : ι → ℝ → ℝ} {M : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hle : ∀ t ∈ Set.Icc a b, ∀ q, F q t ≤ M t)
    (hatt : ∀ t ∈ Set.Icc a b, ∃ q, F q t = M t)
    (hF : ∀ t ∈ Set.Icc a b, ∀ q, ∃ D, HasDerivWithinAt (F q) D (Set.Icc a b) t ∧
      (F q t = M t → D ≤ 0)) : M b ≤ M a := by
  have hFc : ∀ t ∈ Set.Icc a b, ∀ q, Tendsto (F q) (𝓝[Set.Icc a b] t) (𝓝 (F q t)) :=
    fun t ht q => by
      obtain ⟨D, hD, _⟩ := hF t ht q
      exact hD.continuousWithinAt
  -- `M` is continuous
  have hM : ContinuousOn M (Set.Icc a b) := fun t ht => by
    show Tendsto M (𝓝[Set.Icc a b] t) (𝓝 (M t))
    refine tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩
    · obtain ⟨q, hq⟩ := hatt t ht
      have h1 : c < F q t := by rw [hq]; exact hc
      filter_upwards [(hFc t ht q).eventually_const_lt h1, self_mem_nhdsWithin] with z hz hzI
      exact hz.trans_le (hle z hzI q)
    · have h1 : ∀ᶠ z in 𝓝[Set.Icc a b] t, ∀ q, F q z < c :=
        eventually_all.2 fun q => (hFc t ht q).eventually_lt_const ((hle t ht q).trans_lt hc)
      filter_upwards [h1, self_mem_nhdsWithin] with z hz hzI
      obtain ⟨q, hq⟩ := hatt z hzI
      rw [← hq]
      exact hz q
  -- the upper limit of its difference quotients to the right is at most zero
  have hslope : ∀ t ∈ Set.Ico a b, ∀ r : ℝ, 0 < r → ∃ᶠ z in 𝓝[>] t, slope M t z < r := by
    intro t ht r hr
    have htI : t ∈ Set.Icc a b := Set.Ico_subset_Icc_self ht
    have h1 : ∀ q, ∀ᶠ z in 𝓝[>] t, F q z < M t + r * (z - t) := fun q => by
      obtain ⟨D, hD, hD0⟩ := hF t htI q
      have hD' : HasDerivWithinAt (F q) D (Set.Ioi t) t :=
        hD.mono_of_mem_nhdsWithin (Icc_mem_nhdsGT_of_mem ht)
      rcases (hle t htI q).eq_or_lt with hq | hq
      · -- `F q` is the largest at the time `t`: use its derivative
        filter_upwards [hD'.limsup_slope_le' (lt_irrefl t) ((hD0 hq).trans_lt hr),
          self_mem_nhdsWithin] with z hz hzt
        rw [slope_def_field, div_lt_iff₀ (sub_pos.2 (Set.mem_Ioi.1 hzt)), hq] at hz
        linarith
      · -- otherwise continuity suffices
        have h2 : Tendsto (F q) (𝓝[>] t) (𝓝 (F q t)) := hD'.continuousWithinAt
        filter_upwards [h2.eventually_lt_const hq, self_mem_nhdsWithin] with z hz hzt
        have h3 := mul_pos hr (sub_pos.2 (Set.mem_Ioi.1 hzt))
        linarith
    have h2 : ∀ᶠ z in 𝓝[>] t, ∀ q, F q z < M t + r * (z - t) := eventually_all.2 h1
    refine Eventually.frequently ?_
    filter_upwards [h2, self_mem_nhdsWithin, Icc_mem_nhdsGT_of_mem ht] with z hz hzt hzI
    obtain ⟨q, hq⟩ := hatt z hzI
    have h3 := hz q
    rw [hq] at h3
    rw [slope_def_field, div_lt_iff₀ (sub_pos.2 (Set.mem_Ioi.1 hzt))]
    linarith
  exact image_le_of_liminf_slope_right_le_deriv_boundary (f := M) (B := fun _ => M a)
    (B' := fun _ => 0) hM le_rfl continuousOn_const
    (fun t _ => hasDerivWithinAt_const t (Set.Ici t) (M a)) hslope (Set.right_mem_Icc.2 hab)

end maximum

section flow

variable {κ w d : ℝ → V → V → ℝ} {I : Set ℝ}

/-- `w` solves `w' = -κ w` on the edges of `G`, on the time interval `I`. The lengths are positive,
and `w t x y = w t y x` because an edge has one length. At an end of `I` the derivative is
one-sided. -/
structure IsFlow (G : SimpleGraph V) (κ w : ℝ → V → V → ℝ) (I : Set ℝ) : Prop where
  symm : ∀ t ∈ I, ∀ x y, w t x y = w t y x
  pos : ∀ t ∈ I, ∀ x y, G.Adj x y → 0 < w t x y
  deriv : ∀ t ∈ I, ∀ x y, G.Adj x y →
    HasDerivWithinAt (fun s => w s x y) (-κ t x y * w t x y) I t

/-- The derivative of the length of a walk. -/
theorem hasDerivWithinAt_len {w' : V → V → ℝ} {t : ℝ}
    (h : ∀ x y, G.Adj x y → HasDerivWithinAt (fun s => w s x y) (w' x y) I t) {x y : V}
    (q : G.Walk x y) : HasDerivWithinAt (fun s => len (w s) q) (len w' q) I t := by
  induction q with
  | nil =>
    simp only [len_nil]
    exact hasDerivWithinAt_const t I (0 : ℝ)
  | cons e q ih =>
    simp only [len_cons]
    exact (h _ _ e).add ih

theorem len_neg_mul (κ w : V → V → ℝ) {x y : V} (q : G.Walk x y) :
    len (fun a b => -κ a b * w a b) q = -len (fun a b => κ a b * w a b) q := by
  induction q with
  | nil => simp only [len_nil, neg_zero]
  | cons e q ih =>
    simp only [len_cons, ih]
    ring

/-- The core of Theorem A. The only property of `κ` that is used is inequality (3.1) for the
shortest walks between the ends of the edge. -/
theorem IsFlow.ratio_antitoneOn (h : IsFlow G κ w I) (hI : I.OrdConnected)
    (hd : ∀ t ∈ I, IsDist G (w t) (d t)) {x y : V} (e : G.Adj x y)
    (hrate : ∀ t ∈ I, ∀ q : G.Walk x y, len (w t) q = d t x y →
      len (fun a b => κ t a b * w t a b) q ≤ κ t x y * d t x y) :
    AntitoneOn (fun t => w t x y / d t x y) I := by
  intro t₀ h₀ t₁ h₁ h01
  have hsub : Set.Icc t₀ t₁ ⊆ I := hI.out h₀ h₁
  have hfin : Finite (G.Path x y) := finite_path x y
  have hD : ∀ t ∈ I, 0 < d t x y := fun t ht => (hd t ht).pos (h.pos t ht) e.ne
  have hL : ∀ t ∈ I, ∀ q : G.Walk x y, 0 < len (w t) q := fun t ht q =>
    (hD t ht).trans_le ((hd t ht).le_len q)
  -- the ratio is the largest of the functions `w_e / ℓ(q)`, where `q` runs over the paths
  refine max_le_of_deriv_nonpos (F := fun (q : G.Path x y) s => w s x y / len (w s) q.1)
    (M := fun s => w s x y / d s x y) h01 (fun t ht q => ?_) (fun t ht => ?_) fun t ht q => ?_
  · exact div_le_div_of_nonneg_left (h.pos t (hsub ht) x y e).le (hD t (hsub ht))
      ((hd t (hsub ht)).le_len q.1)
  · obtain ⟨q, hq⟩ := (hd t (hsub ht)).exists_path (h.pos t (hsub ht)) x y
    refine ⟨q, ?_⟩
    show w t x y / len (w t) q.1 = w t x y / d t x y
    rw [hq]
  · have ht' : t ∈ I := hsub ht
    have hW : 0 < w t x y := h.pos t ht' x y e
    have h1 : HasDerivWithinAt (fun s => w s x y) (-κ t x y * w t x y) I t :=
      h.deriv t ht' x y e
    have h2 : HasDerivWithinAt (fun s => len (w s) q.1)
        (len (fun a b => -κ t a b * w t a b) q.1) I t :=
      hasDerivWithinAt_len (h.deriv t ht') q.1
    refine ⟨(-κ t x y * w t x y * len (w t) q.1 -
      w t x y * len (fun a b => -κ t a b * w t a b) q.1) / len (w t) q.1 ^ 2,
      (h1.fun_div h2 (hL t ht' q.1).ne').mono hsub, fun hq => ?_⟩
    -- where the maximum is attained, `q` is a shortest path and (3.1) applies
    have h3 : w t x y / len (w t) q.1 = w t x y / d t x y := hq
    rw [div_eq_div_iff (hL t ht' q.1).ne' (hD t ht').ne'] at h3
    have h4 : len (w t) q.1 = d t x y := (mul_left_cancel₀ hW.ne' h3).symm
    have h5 := mul_le_mul_of_nonneg_left (hrate t ht' q.1 h4) hW.le
    refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
    rw [len_neg_mul (κ t) (w t) q.1, h4]
    linarith

/-- If the rate of an edge is at most `C`, its length decays at most like `e^{-C t}`. -/
theorem IsFlow.lower (h : IsFlow G κ w I) (hI : I.OrdConnected) {C : ℝ} {x y : V} (e : G.Adj x y)
    (hC : ∀ t ∈ I, κ t x y ≤ C) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) (hst : s ≤ t) :
    Real.exp (-C * (t - s)) * w s x y ≤ w t x y := by
  have hder : ∀ r ∈ I, HasDerivWithinAt (fun r => Real.exp (C * r) * w r x y)
      (Real.exp (C * r) * (C * 1) * w r x y + Real.exp (C * r) * (-κ r x y * w r x y)) I r :=
    fun r hr =>
      ((hasDerivAt_id' r).const_mul C).exp.hasDerivWithinAt.fun_mul (h.deriv r hr x y e)
  have hmono : MonotoneOn (fun r => Real.exp (C * r) * w r x y) I := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg hI.convex
      (fun r hr => (hder r hr).continuousWithinAt)
      (fun r hr => (hder r (interior_subset hr)).mono interior_subset) fun r hr => ?_
    have hr' : r ∈ I := interior_subset hr
    have h1 := mul_pos (Real.exp_pos (C * r)) (h.pos r hr' x y e)
    have h2 := mul_nonneg (sub_nonneg.2 (hC r hr')) h1.le
    show 0 ≤ Real.exp (C * r) * (C * 1) * w r x y + Real.exp (C * r) * (-κ r x y * w r x y)
    linarith
  have h1 : Real.exp (C * s) * w s x y ≤ Real.exp (C * t) * w t x y := hmono hs ht hst
  have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-C * t)).le
  have h3 : Real.exp (-C * t) * (Real.exp (C * s) * w s x y) =
      Real.exp (-C * (t - s)) * w s x y := by
    have h4 : -C * (t - s) = -C * t + C * s := by ring
    rw [h4, Real.exp_add, mul_assoc]
  have h5 : Real.exp (-C * t) * (Real.exp (C * t) * w t x y) = w t x y := by
    have h6 : -C * t + C * t = 0 := by ring
    rw [← mul_assoc, ← Real.exp_add, h6, Real.exp_zero, one_mul]
  rw [h3, h5] at h2
  exact h2

end flow

section theoremA

variable {p w : ℝ → V → V → ℝ} {I : Set ℝ}

/-- **Theorem A** (no surgery), for a given solution. Let `w` solve the flow `w' = -κ w` (1.1) on
the time interval `I`, for instance `[0, ∞)`, where `κ` is the Lin–Lu–Yau curvature for the walk
`p t` at the time `t`. Then the ratio of the length of an edge to the distance of its ends does not
increase. It is at least `1` by `pathDist_le_edge`.

No property of `p` is used. For transition probabilities `P w` that depend on the lengths take
`p t = P (w t)`. -/
theorem no_surgery_paper (hG : G.Connected) (hI : I.OrdConnected)
    (h : IsFlow G (fun t => lly G (p t) (w t)) w I) {x y : V} (e : G.Adj x y) :
    AntitoneOn (fun t => w t x y / pathDist G (w t) x y) I := by
  have hd : ∀ t ∈ I, IsDist G (w t) (pathDist G (w t)) := fun t ht =>
    isDist_pathDist hG.preconnected (h.pos t ht)
  exact h.ratio_antitoneOn (d := fun t => pathDist G (w t)) hI hd e fun t ht q =>
    path_rate_paper (κ := lly G (p t) (w t)) (hd t ht)
      (isCurv_lly hG.preconnected (h.symm t ht) (h.pos t ht) (p t)) q

/-- **Theorem A**: an edge that is a shortest path between its ends at some time remains one.
Applied to all edges, this says that the flow does not leave the geodesic cone. -/
theorem no_surgery_geodesic_paper (hG : G.Connected) (hI : I.OrdConnected)
    (h : IsFlow G (fun t => lly G (p t) (w t)) w I) {x y : V} (e : G.Adj x y) {s t : ℝ}
    (hs : s ∈ I) (ht : t ∈ I) (hst : s ≤ t) (hgeo : w s x y = pathDist G (w s) x y) :
    w t x y = pathDist G (w t) x y := by
  have hD : ∀ r ∈ I, 0 < pathDist G (w r) x y := fun r hr =>
    (isDist_pathDist hG.preconnected (h.pos r hr)).pos (h.pos r hr) e.ne
  have h1 : w t x y / pathDist G (w t) x y ≤ w s x y / pathDist G (w s) x y :=
    no_surgery_paper hG hI h e hs ht hst
  rw [hgeo, div_self (hD s hs).ne', div_le_one (hD t ht)] at h1
  exact le_antisymm h1 (pathDist_le_edge (h.pos t ht) e)

/-- **Theorem A**, the lower bound `w_e(t) ≥ e^{-2 (t - s)} w_e(s)` for `s ≤ t`. -/
theorem no_surgery_lower_paper (hG : G.Connected) (hI : I.OrdConnected)
    (hp : ∀ t ∈ I, IsKernel (p t)) (h : IsFlow G (fun t => lly G (p t) (w t)) w I) {x y : V}
    (e : G.Adj x y) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) (hst : s ≤ t) :
    Real.exp (-2 * (t - s)) * w s x y ≤ w t x y :=
  h.lower (C := 2) hI e
    (fun r hr => lly_le_two_paper hG (hp r hr) (h.symm r hr) (h.pos r hr) e.ne) hs ht hst

end theoremA

section variants

/-! The last assertion of Theorem A (Theorem 3.4): the normalized flow, and Ollivier's curvature. -/

theorem len_sub_mul (c : ℝ) (κ w : V → V → ℝ) {x y : V} (q : G.Walk x y) :
    len (fun a b => (κ a b - c) * w a b) q = len (fun a b => κ a b * w a b) q - c * len w q := by
  induction q with
  | nil => simp only [len_nil, mul_zero, sub_zero]
  | cons e q ih =>
    simp only [len_cons, ih]
    ring

/-- For a shortest walk, inequality (3.1) for `κ` implies the same inequality for `κ - c`. -/
theorem rate_sub {κ w d : V → V → ℝ} {x y : V} {q : G.Walk x y} (c : ℝ) (hq : len w q = d x y)
    (h : len (fun a b => κ a b * w a b) q ≤ κ x y * d x y) :
    len (fun a b => (κ a b - c) * w a b) q ≤ (κ x y - c) * d x y := by
  rw [len_sub_mul c κ w q, hq]
  linarith

/-- Inequality (3.1) for Ollivier's curvature, with arbitrary transition measures `ν`. -/
theorem path_rate_ollivier {w d ν : V → V → ℝ} (hw : ∀ x y, G.Adj x y → 0 < w x y)
    (hd : IsDist G w d) (hν : ∀ x, IsProb (ν x)) {x y : V} (q : G.Walk x y) :
    len w q = d x y →
      len (fun a b => curvature d ν a b * w a b) q ≤ curvature d ν x y * d x y := by
  induction q with
  | @nil x =>
    intro _
    rw [len_nil, hd.self hw, mul_zero]
  | @cons x y z e q ih =>
    intro hq
    rw [len_cons] at hq
    have h1 := hd.le_edge e
    have h2 := hd.le_len q
    have h3 := hd.triangle x y z
    have hwe : w x y = d x y := by linarith
    have hq' : len w q = d y z := by linarith
    have hgeo : d x z = d x y + d y z := by linarith
    have h4 := ih hq'
    have hxy : 0 < d x y := hd.pos hw e.ne
    rw [len_cons, hwe]
    rcases eq_or_ne y z with hyz | hyz
    · subst hyz
      rw [hd.self hw, mul_zero] at h4
      linarith
    · -- `d - 𝒦` is `W₁`, which satisfies the triangle inequality
      have hyz' : 0 < d y z := hd.pos hw hyz
      have hxz' : 0 < d x z := by linarith
      have a1 := step_mul_dist (h := 1) (ν := ν) hxy.ne'
      have a2 := step_mul_dist (h := 1) (ν := ν) hyz'.ne'
      have a3 := step_mul_dist (h := 1) (ν := ν) hxz'.ne'
      have a4 := mix_triangle (h := 1) (hd.nonneg hw) hd.triangle hν zero_le_one le_rfl x y z
      linarith

variable {p w ν : ℝ → V → V → ℝ} {c : ℝ → ℝ} {I : Set ℝ}

/-- **Theorem A** for the normalized flow, for a given solution. The ratios do not increase under
`w' = (c - κ) w` for any function `c` of the time. The normalized flow (2.5) is the case in which
`c t` is the sum of `κ w` over the edges. -/
theorem no_surgery_normalized_paper (hG : G.Connected) (hI : I.OrdConnected)
    (h : IsFlow G (fun t a b => lly G (p t) (w t) a b - c t) w I) {x y : V} (e : G.Adj x y) :
    AntitoneOn (fun t => w t x y / pathDist G (w t) x y) I := by
  have hd : ∀ t ∈ I, IsDist G (w t) (pathDist G (w t)) := fun t ht =>
    isDist_pathDist hG.preconnected (h.pos t ht)
  exact h.ratio_antitoneOn (d := fun t => pathDist G (w t)) hI hd e fun t ht q hq =>
    rate_sub (κ := lly G (p t) (w t)) (d := pathDist G (w t)) (c t) hq
      (path_rate_paper (κ := lly G (p t) (w t)) (hd t ht)
        (isCurv_lly hG.preconnected (h.symm t ht) (h.pos t ht) (p t)) q hq)

/-- **Theorem A** for Ollivier's curvature `1 - W₁(ν_x, ν_y) / d(x, y)`, for a given solution of
`w' = (c - κ) w`. As in Proposition 3.3 the transition measures `ν t` are arbitrary; for a random
walk `p t` of idleness `1 - h` take `ν t = lazyMeasure (p t) h`. The flow `w' = -κ w` is the case
`c = 0`. -/
theorem no_surgery_ollivier_paper (hG : G.Connected) (hI : I.OrdConnected)
    (hν : ∀ t ∈ I, ∀ x, IsProb (ν t x))
    (h : IsFlow G (fun t a b => curvature (pathDist G (w t)) (ν t) a b - c t) w I) {x y : V}
    (e : G.Adj x y) : AntitoneOn (fun t => w t x y / pathDist G (w t) x y) I := by
  have hd : ∀ t ∈ I, IsDist G (w t) (pathDist G (w t)) := fun t ht =>
    isDist_pathDist hG.preconnected (h.pos t ht)
  exact h.ratio_antitoneOn (d := fun t => pathDist G (w t)) hI hd e fun t ht q hq =>
    rate_sub (κ := curvature (pathDist G (w t)) (ν t)) (d := pathDist G (w t)) (c t) hq
      (path_rate_ollivier (h.pos t ht) (hd t ht) (hν t ht) q hq)

end variants

end LLYFlow
