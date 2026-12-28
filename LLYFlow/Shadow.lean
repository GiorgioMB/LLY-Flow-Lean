/-
  Lemma 5.3: solutions of (1.1) with arbitrary initial lengths, compared with geodesic solutions.

  Let `d(t)` be the distances between the ends of the edges for a solution `w`, and let `v` be a
  geodesic solution. An inequality `v ≤ b d` is preserved. An inequality
  `log d - log v + log Q ≤ b` is preserved as well, where `Q` is the product of the ratios
  `w_e / d_e`. By Theorem A the ratios do not increase, so `d` stays between `v` and a bounded
  multiple of `v`.

  The paper differentiates the ratios almost everywhere. Here both quantities are written as the
  largest of finitely many differentiable functions, one for each edge and each choice of paths
  between the ends of the edges, as in the proof of Theorem A.
-/
module

public import LLYFlow.Order

@[expose] public section

set_option linter.unusedSectionVars false

open Filter Topology

namespace LLYFlow

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {p : V → V → ℝ}

section closure

variable {w : V → V → ℝ}

/-- The distances of the distances between the ends of the edges are the distances. -/
theorem pathDist_closure (hconn : G.Preconnected) (hw : IsLength G w) :
    pathDist G (pathDist G w) = pathDist G w := by
  have hd := isDist_pathDist hconn hw.pos
  have hdd := closure_paper hd hw.pos
  have hpos : ∀ x y, G.Adj x y → 0 < pathDist G w x y := fun x y e => hd.pos hw.pos e.ne
  have hd' := isDist_pathDist hconn hpos
  funext x y
  exact le_antisymm (hd'.mono hdd (fun _ _ _ => le_rfl) x y)
    (hdd.mono hd' (fun _ _ _ => le_rfl) x y)

/-- **Lemma 2.8**: the metric closure of `w` is geodesic. -/
theorem isGeodesic_closure (hconn : G.Preconnected) (hw : IsLength G w) :
    IsGeodesic G (pathDist G w) where
  symm := pathDist_comm hconn hw.symm hw.pos
  pos x y e := (isDist_pathDist hconn hw.pos).pos hw.pos e.ne
  edge x y _ := by rw [pathDist_closure hconn hw]

/-- The transport distances depend on the metric closure only. -/
theorem transMap_closure (hp : IsKernel p) (hconn : G.Preconnected) (hw : IsLength G w)
    (x y : V) : transMap G p (pathDist G w) x y = transMap G p w x y := by
  have hd := (isGeodesic_closure hconn hw).pos
  refine le_antisymm (transMap_mono hp hconn (fun a b e => (hd a b e).le)
    (fun a b e => pathDist_le_edge hw.pos e) x y) ?_
  refine transMap_le (fun a b e => (hw.pos a b e).le) fun f hf => ?_
  have h1 : EdgeLip G (pathDist G w) f := fun a b _ => hf.lip hconn a b
  exact gain_le_transMap hp hconn h1 x y

/-- Two length functions with the same distances have the same curvature. -/
theorem lly_congr_dist {w' : V → V → ℝ} (h : pathDist G w = pathDist G w') (x y : V) :
    lly G p w x y = lly G p w' x y := by
  unfold lly
  rw [h]

end closure

section lower

variable {w v : ℝ → V → V → ℝ} {s t b : ℝ}

/-- **Lemma 5.3**, the lower bound. If a geodesic solution lies below `b` times the metric closure
of a solution at some time, then also at all later times. -/
theorem shadow_lower (hG : G.Connected) (hp : IsKernel p) (hw : IsSolution G p w)
    (hv : IsSolution G p v) (hv0 : IsGeodesic G (v 0)) (hs : 0 ≤ s) (hst : s ≤ t)
    (h : ∀ x y, G.Adj x y → v s x y ≤ b * pathDist G (w s) x y) {x y : V} (e : G.Adj x y) :
    v t x y ≤ b * pathDist G (w t) x y := by
  have hconn := hG.preconnected
  have hne : Nonempty (Edge G) := ⟨⟨(x, y), e⟩⟩
  have hfin : ∀ q : Edge G, Finite (G.Path q.1.1 q.1.2) := fun q => finite_path q.1.1 q.1.2
  have hd : ∀ r : ℝ, 0 ≤ r → IsDist G (w r) (pathDist G (w r)) := fun r hr =>
    isDist_pathDist hconn (hw.pos r hr)
  have hD : ∀ r : ℝ, 0 ≤ r → ∀ q : Edge G, 0 < pathDist G (w r) q.1.1 q.1.2 := fun r hr q =>
    (hd r hr).pos (hw.pos r hr) q.2.ne
  -- the edge with the largest ratio at every time
  choose k hk using fun r : ℝ => Finite.exists_max fun q : Edge G =>
    v r q.1.1 q.1.2 / pathDist G (w r) q.1.1 q.1.2
  have hk' : ∀ (r : ℝ) (q : Edge G), v r q.1.1 q.1.2 / pathDist G (w r) q.1.1 q.1.2 ≤
      v r (k r).1.1 (k r).1.2 / pathDist G (w r) (k r).1.1 (k r).1.2 := hk
  have hmax : v t (k t).1.1 (k t).1.2 / pathDist G (w t) (k t).1.1 (k t).1.2 ≤
      v s (k s).1.1 (k s).1.2 / pathDist G (w s) (k s).1.1 (k s).1.2 := by
    refine max_le_of_deriv_nonpos (ι := Σ q : Edge G, G.Path q.1.1 q.1.2)
      (F := fun i r => v r i.1.1.1 i.1.1.2 / len (w r) i.2.1)
      (M := fun r => v r (k r).1.1 (k r).1.2 / pathDist G (w r) (k r).1.1 (k r).1.2) hst
      (fun r hr i => ?_) (fun r hr => ?_) fun r hr i => ?_
    · obtain ⟨q, P⟩ := i
      have hr0 : 0 ≤ r := hs.trans hr.1
      show v r q.1.1 q.1.2 / len (w r) P.1 ≤
        v r (k r).1.1 (k r).1.2 / pathDist G (w r) (k r).1.1 (k r).1.2
      exact (div_le_div_of_nonneg_left (hv.pos r hr0 q.1.1 q.1.2 q.2).le (hD r hr0 q)
        ((hd r hr0).le_len P.1)).trans (hk' r q)
    · have hr0 : 0 ≤ r := hs.trans hr.1
      obtain ⟨P, hP⟩ := (hd r hr0).exists_path (hw.pos r hr0) (k r).1.1 (k r).1.2
      refine ⟨⟨k r, P⟩, ?_⟩
      show v r (k r).1.1 (k r).1.2 / len (w r) P.1 =
        v r (k r).1.1 (k r).1.2 / pathDist G (w r) (k r).1.1 (k r).1.2
      rw [hP]
    · obtain ⟨q, P⟩ := i
      have hr0 : 0 ≤ r := hs.trans hr.1
      have hsub : Set.Icc s t ⊆ Set.Ici 0 := fun z hz => Set.mem_Ici.2 (hs.trans hz.1)
      have hV : 0 < v r q.1.1 q.1.2 := hv.pos r hr0 q.1.1 q.1.2 q.2
      have hdq := hD r hr0 q
      have hL : 0 < len (w r) P.1 := hdq.trans_le ((hd r hr0).le_len P.1)
      have h1 : HasDerivWithinAt (fun z => v z q.1.1 q.1.2)
          (-lly G p (v r) q.1.1 q.1.2 * v r q.1.1 q.1.2) (Set.Ici 0) r :=
        hv.deriv r hr0 q.1.1 q.1.2 q.2
      have h2 : HasDerivWithinAt (fun z => len (w z) P.1)
          (len (fun a b => -lly G p (w r) a b * w r a b) P.1) (Set.Ici 0) r :=
        hasDerivWithinAt_len (hw.deriv r hr0) P.1
      refine ⟨(-lly G p (v r) q.1.1 q.1.2 * v r q.1.1 q.1.2 * len (w r) P.1 -
        v r q.1.1 q.1.2 * len (fun a b => -lly G p (w r) a b * w r a b) P.1) /
          len (w r) P.1 ^ 2, (h1.fun_div h2 hL.ne').mono hsub, fun hq => ?_⟩
      have hq' : v r q.1.1 q.1.2 / len (w r) P.1 =
          v r (k r).1.1 (k r).1.2 / pathDist G (w r) (k r).1.1 (k r).1.2 := hq
      -- `P` is a shortest path, and `q` has the largest ratio `m`
      have h3 := hk' r q
      rw [← hq', div_le_div_iff₀ hdq hL] at h3
      have h5 : len (w r) P.1 = pathDist G (w r) q.1.1 q.1.2 :=
        le_antisymm (le_of_mul_le_mul_left h3 hV) ((hd r hr0).le_len P.1)
      obtain ⟨m, hm⟩ : ∃ m : ℝ, m = v r q.1.1 q.1.2 / pathDist G (w r) q.1.1 q.1.2 := ⟨_, rfl⟩
      have hm0 : 0 ≤ m := by
        rw [hm]
        exact (div_pos hV hdq).le
      have hVm : v r q.1.1 q.1.2 = m * pathDist G (w r) q.1.1 q.1.2 := by
        rw [hm]
        exact (div_mul_cancel₀ _ hdq.ne').symm
      have hle : ∀ a b, G.Adj a b → v r a b ≤ m * pathDist G (w r) a b := fun a b e' => by
        have h6 : v r a b / pathDist G (w r) a b ≤
            v r (k r).1.1 (k r).1.2 / pathDist G (w r) (k r).1.1 (k r).1.2 := hk' r ⟨(a, b), e'⟩
        rw [← hq', h5, ← hm] at h6
        exact (div_le_iff₀ (hD r hr0 ⟨(a, b), e'⟩)).1 h6
      -- so `T(v) ≤ m T(w)` at `q`, and (3.1) applies to `P`
      have h7 := transMap_le_mul (w := v r) (w' := pathDist G (w r)) hp hconn (hv.pos r hr0)
        (fun a b e' => hD r hr0 ⟨(a, b), e'⟩) hm0 hle q.1.1 q.1.2
      rw [transMap_closure hp hconn (hw.isLength hr0)] at h7
      have hgv := hv.geodesic hG hv0 hr0
      have h8 := lly_mul_dist (w := v r) hp hconn ⟨hgv.symm, hgv.pos⟩ q.1.1 q.1.2
      rw [hgv.edge q.1.1 q.1.2 q.2] at h8
      have h9 := lly_mul_dist (w := w r) hp hconn (hw.isLength hr0) q.1.1 q.1.2
      have h10 := path_rate_paper (κ := lly G p (w r)) (hd r hr0)
        (isCurv_lly hconn (hw.symm r hr0) (hw.pos r hr0) p) P.1 h5
      rw [h9] at h10
      refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
      rw [len_neg_mul (lly G p (w r)) (w r) P.1, h5]
      have h11 := mul_le_mul_of_nonneg_left h10 hV.le
      have h12 := mul_le_mul_of_nonneg_left h7 hdq.le
      have h13 : v r q.1.1 q.1.2 * transMap G p (w r) q.1.1 q.1.2 =
          pathDist G (w r) q.1.1 q.1.2 * (m * transMap G p (w r) q.1.1 q.1.2) := by
        rw [hVm]
        ring
      have h14 : lly G p (v r) q.1.1 q.1.2 * v r q.1.1 q.1.2 * pathDist G (w r) q.1.1 q.1.2 =
          2 * (v r q.1.1 q.1.2 - transMap G p (v r) q.1.1 q.1.2) *
            pathDist G (w r) q.1.1 q.1.2 := by rw [h8]
      linarith
  have h1 : v s (k s).1.1 (k s).1.2 / pathDist G (w s) (k s).1.1 (k s).1.2 ≤ b :=
    (div_le_iff₀ (hD s hs (k s))).2 (h (k s).1.1 (k s).1.2 (k s).2)
  exact (div_le_iff₀ (hD t (hs.trans hst) ⟨(x, y), e⟩)).1
    ((hk' t ⟨(x, y), e⟩).trans (hmax.trans h1))

end lower

section upper

variable {w v : ℝ → V → V → ℝ} {s t b : ℝ}

/-- The sum of the logarithms of the ratios `w_e / d_w(x, y)`. Every edge occurs with both
orientations. -/
noncomputable def excess (G : SimpleGraph V) [Fintype (Edge G)] (w : V → V → ℝ) : ℝ :=
  ∑ q : Edge G, (Real.log (w q.1.1 q.1.2) - Real.log (pathDist G w q.1.1 q.1.2))

/-- If a sum of nonnegative terms is at most one of its terms, then the other terms vanish. -/
theorem le_zero_of_sum_le {ι : Type*} {S : Finset ι} {f : ι → ℝ} (hf : ∀ i ∈ S, 0 ≤ f i)
    {i j : ι} (hi : i ∈ S) (hj : j ∈ S) (hij : i ≠ j) (h : ∑ k ∈ S, f k ≤ f i) : f j ≤ 0 := by
  have h1 := Finset.add_le_sum hf hi hj hij
  linarith

/-- If all terms of a sum but one are at most zero, then the sum is at most this term. -/
theorem sum_le_of_nonpos {ι : Type*} {S : Finset ι} {f : ι → ℝ} {i : ι} (hi : i ∈ S)
    (h : ∀ j ∈ S, j ≠ i → f j ≤ 0) : ∑ k ∈ S, f k ≤ f i := by
  classical
  rw [← Finset.add_sum_erase S f hi]
  have h1 : ∑ k ∈ S.erase i, f k ≤ 0 := Finset.sum_nonpos fun j hj =>
    h j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj)
  linarith

/-- **Lemma 5.3**, the upper bound. Let `v` be a geodesic solution, and `d` the metric closure of a
solution. If `log d - log v + excess ≤ b` on all edges at some time, then also at all later
times. -/
theorem shadow_upper [Fintype (Edge G)] (hG : G.Connected) (hp : IsKernel p)
    (hw : IsSolution G p w) (hv : IsSolution G p v) (hv0 : IsGeodesic G (v 0)) (hs : 0 ≤ s)
    (hst : s ≤ t) (h : ∀ x y, G.Adj x y → Real.log (pathDist G (w s) x y) - Real.log (v s x y) +
      excess G (w s) ≤ b) {x y : V} (e : G.Adj x y) :
    Real.log (pathDist G (w t) x y) - Real.log (v t x y) + excess G (w t) ≤ b := by
  have hconn := hG.preconnected
  have hne : Nonempty (Edge G) := ⟨⟨(x, y), e⟩⟩
  have hfin : ∀ q : Edge G, Finite (G.Path q.1.1 q.1.2) := fun q => finite_path q.1.1 q.1.2
  have hd : ∀ r : ℝ, 0 ≤ r → IsDist G (w r) (pathDist G (w r)) := fun r hr =>
    isDist_pathDist hconn (hw.pos r hr)
  have hD : ∀ r : ℝ, 0 ≤ r → ∀ q : Edge G, 0 < pathDist G (w r) q.1.1 q.1.2 := fun r hr q =>
    (hd r hr).pos (hw.pos r hr) q.2.ne
  have hL : ∀ r : ℝ, 0 ≤ r → ∀ (q : Edge G) (P : G.Path q.1.1 q.1.2), 0 < len (w r) P.1 :=
    fun r hr q P => (hD r hr q).trans_le ((hd r hr).le_len P.1)
  -- the edge at which `log d - log v` is largest, at every time
  choose k hk using fun r : ℝ => Finite.exists_max fun q : Edge G =>
    Real.log (pathDist G (w r) q.1.1 q.1.2) - Real.log (v r q.1.1 q.1.2)
  have hk' : ∀ (r : ℝ) (q : Edge G),
      Real.log (pathDist G (w r) q.1.1 q.1.2) - Real.log (v r q.1.1 q.1.2) ≤
        Real.log (pathDist G (w r) (k r).1.1 (k r).1.2) - Real.log (v r (k r).1.1 (k r).1.2) :=
    hk
  -- replacing distances by lengths of paths costs `∑ b - b_e`, where `b_q = log ℓ(P_q) - log d_q`
  have hbq : ∀ r : ℝ, 0 ≤ r → ∀ (P : ∀ q : Edge G, G.Path q.1.1 q.1.2),
      ∀ q ∈ (Finset.univ : Finset (Edge G)),
        0 ≤ Real.log (len (w r) (P q).1) - Real.log (pathDist G (w r) q.1.1 q.1.2) :=
    fun r hr P q _ => sub_nonneg.2 (Real.log_le_log (hD r hr q) ((hd r hr).le_len (P q).1))
  have hsum : ∀ (r : ℝ) (P : ∀ q : Edge G, G.Path q.1.1 q.1.2),
      ∑ q : Edge G, (Real.log (w r q.1.1 q.1.2) - Real.log (len (w r) (P q).1)) =
        excess G (w r) - ∑ q : Edge G,
          (Real.log (len (w r) (P q).1) - Real.log (pathDist G (w r) q.1.1 q.1.2)) :=
    fun r P => by
      unfold excess
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun q _ => by ring
  have hmax : Real.log (pathDist G (w t) (k t).1.1 (k t).1.2) -
        Real.log (v t (k t).1.1 (k t).1.2) + excess G (w t) ≤
      Real.log (pathDist G (w s) (k s).1.1 (k s).1.2) -
        Real.log (v s (k s).1.1 (k s).1.2) + excess G (w s) := by
    refine max_le_of_deriv_nonpos (ι := Edge G × ∀ q : Edge G, G.Path q.1.1 q.1.2)
      (F := fun i r => Real.log (len (w r) (i.2 i.1).1) - Real.log (v r i.1.1.1 i.1.1.2) +
        ∑ q : Edge G, (Real.log (w r q.1.1 q.1.2) - Real.log (len (w r) (i.2 q).1)))
      (M := fun r => Real.log (pathDist G (w r) (k r).1.1 (k r).1.2) -
        Real.log (v r (k r).1.1 (k r).1.2) + excess G (w r)) hst
      (fun r hr i => ?_) (fun r hr => ?_) fun r hr i => ?_
    · obtain ⟨q, P⟩ := i
      have hr0 : 0 ≤ r := hs.trans hr.1
      show Real.log (len (w r) (P q).1) - Real.log (v r q.1.1 q.1.2) +
        ∑ q : Edge G, (Real.log (w r q.1.1 q.1.2) - Real.log (len (w r) (P q).1)) ≤
          Real.log (pathDist G (w r) (k r).1.1 (k r).1.2) -
            Real.log (v r (k r).1.1 (k r).1.2) + excess G (w r)
      have h1 := Finset.single_le_sum (hbq r hr0 P) (Finset.mem_univ q)
      have h2 := hk' r q
      rw [hsum r P]
      linarith
    · have hr0 : 0 ≤ r := hs.trans hr.1
      choose P hP using fun q : Edge G => (hd r hr0).exists_path (hw.pos r hr0) q.1.1 q.1.2
      refine ⟨(k r, P), ?_⟩
      show Real.log (len (w r) (P (k r)).1) - Real.log (v r (k r).1.1 (k r).1.2) +
        ∑ q : Edge G, (Real.log (w r q.1.1 q.1.2) - Real.log (len (w r) (P q).1)) =
          Real.log (pathDist G (w r) (k r).1.1 (k r).1.2) -
            Real.log (v r (k r).1.1 (k r).1.2) + excess G (w r)
      have h1 : ∑ q : Edge G, (Real.log (len (w r) (P q).1) -
          Real.log (pathDist G (w r) q.1.1 q.1.2)) = 0 :=
        Finset.sum_eq_zero fun q _ => by rw [hP q, sub_self]
      rw [hsum r P, h1, hP (k r), sub_zero]
    · obtain ⟨q, P⟩ := i
      have hr0 : 0 ≤ r := hs.trans hr.1
      have hsub : Set.Icc s t ⊆ Set.Ici 0 := fun z hz => Set.mem_Ici.2 (hs.trans hz.1)
      have hV : 0 < v r q.1.1 q.1.2 := hv.pos r hr0 q.1.1 q.1.2 q.2
      have hdq := hD r hr0 q
      -- the derivatives of the logarithms
      have dw : ∀ j : Edge G, HasDerivWithinAt (fun z => Real.log (w z j.1.1 j.1.2))
          (-lly G p (w r) j.1.1 j.1.2 * w r j.1.1 j.1.2 / w r j.1.1 j.1.2) (Set.Icc s t) r :=
        fun j => HasDerivWithinAt.log ((hw.deriv r hr0 j.1.1 j.1.2 j.2).mono hsub)
          (hw.pos r hr0 j.1.1 j.1.2 j.2).ne'
      have dl : ∀ j : Edge G, HasDerivWithinAt (fun z => Real.log (len (w z) (P j).1))
          (len (fun a b => -lly G p (w r) a b * w r a b) (P j).1 / len (w r) (P j).1)
          (Set.Icc s t) r :=
        fun j => HasDerivWithinAt.log ((hasDerivWithinAt_len (hw.deriv r hr0) (P j).1).mono hsub)
          (hL r hr0 j (P j)).ne'
      have dv : HasDerivWithinAt (fun z => Real.log (v z q.1.1 q.1.2))
          (-lly G p (v r) q.1.1 q.1.2 * v r q.1.1 q.1.2 / v r q.1.1 q.1.2) (Set.Icc s t) r :=
        HasDerivWithinAt.log ((hv.deriv r hr0 q.1.1 q.1.2 q.2).mono hsub) hV.ne'
      refine ⟨len (fun a b => -lly G p (w r) a b * w r a b) (P q).1 / len (w r) (P q).1 -
          -lly G p (v r) q.1.1 q.1.2 * v r q.1.1 q.1.2 / v r q.1.1 q.1.2 +
        ∑ j : Edge G, (-lly G p (w r) j.1.1 j.1.2 * w r j.1.1 j.1.2 / w r j.1.1 j.1.2 -
          len (fun a b => -lly G p (w r) a b * w r a b) (P j).1 / len (w r) (P j).1),
        ((dl q).fun_sub dv).fun_add (HasDerivWithinAt.fun_sum fun j _ => (dw j).fun_sub (dl j)),
        fun hq => ?_⟩
      have hq' : Real.log (len (w r) (P q).1) - Real.log (v r q.1.1 q.1.2) +
          ∑ q : Edge G, (Real.log (w r q.1.1 q.1.2) - Real.log (len (w r) (P q).1)) =
            Real.log (pathDist G (w r) (k r).1.1 (k r).1.2) -
              Real.log (v r (k r).1.1 (k r).1.2) + excess G (w r) := hq
      rw [hsum r P] at hq'
      have hb := hbq r hr0 P
      have hb1 := Finset.single_le_sum hb (Finset.mem_univ q)
      have hkq := hk' r q
      -- at the maximum, all paths but the one for `q` are shortest, and `q` is optimal
      have hb2 : ∑ j : Edge G, (Real.log (len (w r) (P j).1) -
          Real.log (pathDist G (w r) j.1.1 j.1.2)) ≤
            Real.log (len (w r) (P q).1) - Real.log (pathDist G (w r) q.1.1 q.1.2) := by linarith
      have hopt : ∀ j : Edge G,
          Real.log (pathDist G (w r) j.1.1 j.1.2) - Real.log (v r j.1.1 j.1.2) ≤
            Real.log (pathDist G (w r) q.1.1 q.1.2) - Real.log (v r q.1.1 q.1.2) := fun j => by
        have h1 := hk' r j
        linarith
      have hshort : ∀ j : Edge G, j ≠ q → len (w r) (P j).1 = pathDist G (w r) j.1.1 j.1.2 :=
        fun j hj => by
          have h1 := le_zero_of_sum_le hb (Finset.mem_univ q) (Finset.mem_univ j) hj.symm hb2
          have h2 : Real.log (len (w r) (P j).1) ≤ Real.log (pathDist G (w r) j.1.1 j.1.2) := by
            linarith
          exact le_antisymm ((Real.log_le_log_iff (hL r hr0 j (P j)) (hD r hr0 j)).1 h2)
            ((hd r hr0).le_len (P j).1)
      -- by (3.1) the terms with `j ≠ q` are at most zero
      have hterm : ∀ j ∈ (Finset.univ : Finset (Edge G)), j ≠ q →
          -lly G p (w r) j.1.1 j.1.2 * w r j.1.1 j.1.2 / w r j.1.1 j.1.2 -
            len (fun a b => -lly G p (w r) a b * w r a b) (P j).1 / len (w r) (P j).1 ≤ 0 :=
        fun j _ hj => by
          have h1 := path_rate_paper (κ := lly G p (w r)) (hd r hr0)
            (isCurv_lly hconn (hw.symm r hr0) (hw.pos r hr0) p) (P j).1 (hshort j hj)
          rw [← hshort j hj] at h1
          have h2 := (div_le_iff₀ (hL r hr0 j (P j))).2 h1
          rw [mul_div_cancel_right₀ _ (hw.pos r hr0 j.1.1 j.1.2 j.2).ne',
            len_neg_mul (lly G p (w r)) (w r) (P j).1, neg_div]
          linarith
      have h1 := sum_le_of_nonpos (Finset.mem_univ q) hterm
      -- at `q` the curvature of `v` is at most the curvature of `w`
      have hle : ∀ a b, G.Adj a b → pathDist G (w r) a b ≤
          pathDist G (w r) q.1.1 q.1.2 / v r q.1.1 q.1.2 * v r a b := fun a b e' => by
        have h2 : Real.log (pathDist G (w r) a b) - Real.log (v r a b) ≤
            Real.log (pathDist G (w r) q.1.1 q.1.2) - Real.log (v r q.1.1 q.1.2) :=
          hopt ⟨(a, b), e'⟩
        have hdab : 0 < pathDist G (w r) a b := hD r hr0 ⟨(a, b), e'⟩
        have hvab : 0 < v r a b := hv.pos r hr0 a b e'
        rw [div_mul_eq_mul_div, le_div_iff₀ hV]
        refine (Real.log_le_log_iff (mul_pos hdab hV) (mul_pos hdq hvab)).1 ?_
        rw [Real.log_mul hdab.ne' hV.ne', Real.log_mul hdq.ne' hvab.ne']
        linarith
      obtain ⟨m, hm⟩ : ∃ m : ℝ, m = pathDist G (w r) q.1.1 q.1.2 / v r q.1.1 q.1.2 := ⟨_, rfl⟩
      rw [← hm] at hle
      have hm0 : 0 ≤ m := by
        rw [hm]
        exact (div_pos hdq hV).le
      have hdm : pathDist G (w r) q.1.1 q.1.2 = m * v r q.1.1 q.1.2 := by
        rw [hm]
        exact (div_mul_cancel₀ _ hV.ne').symm
      have h3 := transMap_le_mul (w := pathDist G (w r)) (w' := v r) hp hconn
        (fun a b e' => hD r hr0 ⟨(a, b), e'⟩) (hv.pos r hr0) hm0 hle q.1.1 q.1.2
      rw [transMap_closure hp hconn (hw.isLength hr0)] at h3
      have hgv := hv.geodesic hG hv0 hr0
      have h4 := lly_mul_dist (w := v r) hp hconn ⟨hgv.symm, hgv.pos⟩ q.1.1 q.1.2
      rw [hgv.edge q.1.1 q.1.2 q.2] at h4
      have h5 := lly_mul_dist (w := w r) hp hconn (hw.isLength hr0) q.1.1 q.1.2
      have h6 : lly G p (v r) q.1.1 q.1.2 ≤ lly G p (w r) q.1.1 q.1.2 := by
        refine le_of_mul_le_mul_right ?_ hdq
        have h7 : lly G p (v r) q.1.1 q.1.2 * pathDist G (w r) q.1.1 q.1.2 =
            m * (2 * (v r q.1.1 q.1.2 - transMap G p (v r) q.1.1 q.1.2)) := by
          rw [← h4, hdm]
          ring
        rw [h7, h5, hdm]
        linarith
      rw [mul_div_cancel_right₀ _ (hw.pos r hr0 q.1.1 q.1.2 q.2).ne'] at h1
      rw [mul_div_cancel_right₀ _ hV.ne']
      linarith
  have h1 := h (k s).1.1 (k s).1.2 (k s).2
  have h2 := hk' t ⟨(x, y), e⟩
  have h3 : Real.log (pathDist G (w t) x y) - Real.log (v t x y) ≤
      Real.log (pathDist G (w t) (k t).1.1 (k t).1.2) - Real.log (v t (k t).1.1 (k t).1.2) := h2
  linarith

end upper

end LLYFlow
