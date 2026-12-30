/-
  Theorem C (Theorem 5.4) for all initial lengths, with the bound for the distance of the limit to
  an Einstein metric, the collapse of edges in Theorem D (i), and Theorem D (iii).

  Let `d` be the metric closure of a solution `w`. By Lemma 5.3 (`Shadow.lean`), `d` stays within a
  factor close to one of a geodesic solution, from some time on. So the results for geodesic
  solutions (`Dichotomy.lean`) carry over to `d`. The ratios `w_e / d_e` do not increase by Theorem
  A, and so they converge. The proof does not use the convergence theorem of Li and Münch.
-/
module

public import LLYFlow.Dichotomy
public import LLYFlow.Shadow
public import LLYFlow.UnicyclicPosition

@[expose] public section

set_option linter.unusedSectionVars false

open Filter Topology

namespace LLYFlow

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {p : V → V → ℝ}

section reals

/-- A function that agrees with a constant up to factors arbitrarily close to one converges
to it. -/
theorem tendsto_of_ratio {x : ℝ → ℝ} {L : ℝ} (n : ℕ)
    (h : ∀ a : ℝ, 1 < a → ∃ S : ℝ, ∀ t : ℝ, S ≤ t → x t ≤ a ^ n * L ∧ L ≤ a ^ n * x t) :
    Tendsto x atTop (𝓝 L) := by
  -- close to `a = 1`, `aⁿ y` is close to `y`
  have hpow : ∀ y : ℝ, Tendsto (fun a : ℝ => a ^ n * y) (𝓝[>] 1) (𝓝 y) := fun y => by
    have hc : Continuous fun a : ℝ => a ^ n * y := by fun_prop
    have h1 : Tendsto (fun a : ℝ => a ^ n * y) (𝓝[>] 1) (𝓝 (1 ^ n * y)) :=
      (hc.tendsto 1).mono_left nhdsWithin_le_nhds
    rw [one_pow, one_mul] at h1
    exact h1
  refine tendsto_order.2 ⟨fun l hl => ?_, fun u hu => ?_⟩
  · obtain ⟨a, ha1, ha2⟩ :=
      (((hpow l).eventually_lt_const hl).and eventually_mem_nhdsWithin).exists
    have ha : 1 < a := Set.mem_Ioi.1 ha2
    obtain ⟨S, hS⟩ := h a ha
    refine (eventually_ge_atTop S).mono fun t ht => ?_
    have h1 := (hS t ht).2
    have h2 : 0 < a ^ n := pow_pos (zero_lt_one.trans ha) n
    exact lt_of_mul_lt_mul_left (lt_of_lt_of_le ha1 h1) h2.le
  · obtain ⟨a, ha1, ha2⟩ :=
      (((hpow L).eventually_lt_const hu).and eventually_mem_nhdsWithin).exists
    obtain ⟨S, hS⟩ := h a (Set.mem_Ioi.1 ha2)
    exact (eventually_ge_atTop S).mono fun t ht => lt_of_le_of_lt (hS t ht).1 ha1

/-- A function on `[0, ∞)` that does not increase and is bounded below converges. -/
theorem exists_tendsto_of_antitoneOn {x : ℝ → ℝ} {b : ℝ} (h : AntitoneOn x (Set.Ici 0))
    (hb : ∀ t : ℝ, 0 ≤ t → b ≤ x t) : ∃ L : ℝ, b ≤ L ∧ Tendsto x atTop (𝓝 L) := by
  have h1 : Antitone fun t : ℝ => x (max t 0) := fun s t hst =>
    h (Set.mem_Ici.2 (le_max_right s 0)) (Set.mem_Ici.2 (le_max_right t 0))
      (max_le_max hst le_rfl)
  have h2 : BddBelow (Set.range fun t : ℝ => x (max t 0)) :=
    ⟨b, by rintro _ ⟨t, rfl⟩; exact hb _ (le_max_right t 0)⟩
  have h3 := tendsto_atTop_ciInf h1 h2
  have h4 : Tendsto x atTop (𝓝 (⨅ t : ℝ, x (max t 0))) := by
    refine h3.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    show x (max t 0) = x t
    rw [max_eq_left ht]
  exact ⟨_, ge_of_tendsto h4 ((eventually_ge_atTop (0 : ℝ)).mono fun t ht => hb t ht), h4⟩

end reals

section shadowing

variable {w : ℝ → V → V → ℝ}

/-- The ratio of an edge to the distance between its ends does not increase (Theorem A). -/
theorem ratio_antitoneOn (hG : G.Connected) (hw : IsSolution G p w) {x y : V} (e : G.Adj x y) :
    AntitoneOn (fun t => w t x y / pathDist G (w t) x y) (Set.Ici 0) :=
  no_surgery_paper (p := fun _ => p) hG Set.ordConnected_Ici hw e

theorem one_le_ratio (hconn : G.Preconnected) {w : V → V → ℝ} (hw : IsLength G w) {x y : V}
    (e : G.Adj x y) : 1 ≤ w x y / pathDist G w x y :=
  (one_le_div ((isDist_pathDist hconn hw.pos).pos hw.pos e.ne)).2 (pathDist_le_edge hw.pos e)

theorem excess_nonneg [Fintype (Edge G)] (hconn : G.Preconnected) {w : V → V → ℝ}
    (hw : IsLength G w) : 0 ≤ excess G w := by
  unfold excess
  exact Finset.sum_nonneg fun q _ => sub_nonneg.2 (Real.log_le_log
    ((isDist_pathDist hconn hw.pos).pos hw.pos q.2.ne) (pathDist_le_edge hw.pos q.2))

/-- From some time on, the sum of the logarithms of the ratios is almost constant. -/
theorem exists_excess_le [Fintype (Edge G)] (hG : G.Connected) (hw : IsSolution G p w) {η : ℝ}
    (hη : 0 < η) : ∃ S : ℝ, 0 ≤ S ∧ ∀ t : ℝ, 0 ≤ t →
      excess G (w S) ≤ excess G (w t) + η := by
  have hbdd : BddBelow ((fun t => excess G (w t)) '' Set.Ici 0) :=
    ⟨0, by rintro _ ⟨t, ht, rfl⟩; exact excess_nonneg hG.preconnected (hw.isLength ht)⟩
  have hne : ((fun t => excess G (w t)) '' Set.Ici 0).Nonempty := ⟨_, 0, Set.self_mem_Ici, rfl⟩
  obtain ⟨_, ⟨S, hS, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right _ hη)
  refine ⟨S, hS, fun t ht => ?_⟩
  have h1 := csInf_le hbdd ⟨t, Set.mem_Ici.2 ht, rfl⟩
  have h2 : excess G (w S) < sInf ((fun t => excess G (w t)) '' Set.Ici 0) + η := hlt
  have h3 : sInf ((fun t => excess G (w t)) '' Set.Ici 0) ≤ excess G (w t) := h1
  linarith

/-- **Lemma 5.3.** Let `v` be the geodesic solution that starts at the metric closure of `w(S)`.
Then the metric closure of `w(t + S)` lies between `v(t)` and a multiple of `v(t)`. -/
theorem exists_shadow [Fintype (Edge G)] (hG : G.Connected) (hp : IsKernel p)
    (hw : IsSolution G p w) {S : ℝ} (hS : 0 ≤ S) :
    ∃ v : ℝ → V → V → ℝ, IsSolution G p v ∧ IsGeodesic G (v 0) ∧
      ∀ t : ℝ, 0 ≤ t → ∀ x y, G.Adj x y → v t x y ≤ pathDist G (w (t + S)) x y ∧
        pathDist G (w (t + S)) x y ≤
          Real.exp (excess G (w S) - excess G (w (t + S))) * v t x y := by
  have hconn := hG.preconnected
  have hwS := hw.isLength (Set.mem_Ici.2 hS)
  have hgeo := isGeodesic_closure hconn hwS
  obtain ⟨v, hv0, hv⟩ := exists_solution hG hp (w₀ := pathDist G (w S)) ⟨hgeo.symm, hgeo.pos⟩
  have hvg : IsGeodesic G (v 0) := by
    rw [hv0]
    exact hgeo
  have hu := hw.shift hS
  -- at the time `0` the two agree
  have h0 : ∀ a b, v 0 a b = pathDist G (w (0 + S)) a b := fun a b => by rw [hv0, zero_add]
  have h00 : ∀ a b, Real.log (pathDist G (w (0 + S)) a b) - Real.log (v 0 a b) +
      excess G (w (0 + S)) = excess G (w S) := fun a b => by
    rw [h0 a b, sub_self, zero_add, zero_add]
  refine ⟨v, hv, hvg, fun t ht x y e => ⟨?_, ?_⟩⟩
  · have h1 := shadow_lower (w := fun t => w (t + S)) (b := 1) hG hp hu hv hvg le_rfl ht
      (fun a b _ => by
        rw [one_mul]
        exact (h0 a b).le) e
    rw [one_mul] at h1
    exact h1
  · have h1 := shadow_upper (w := fun t => w (t + S)) (b := excess G (w S)) hG hp hu hv hvg le_rfl
      ht (fun a b _ => (h00 a b).le) e
    have h2 : Real.log (pathDist G (w (t + S)) x y) - Real.log (v t x y) +
        excess G (w (t + S)) ≤ excess G (w S) := h1
    have hts : 0 ≤ t + S := add_nonneg ht hS
    have hd : 0 < pathDist G (w (t + S)) x y :=
      (isDist_pathDist hconn (hw.pos _ hts)).pos (hw.pos _ hts) e.ne
    have hvt : 0 < v t x y := hv.pos t ht x y e
    refine (Real.log_le_log_iff hd (mul_pos (Real.exp_pos _) hvt)).1 ?_
    rw [Real.log_mul (Real.exp_pos _).ne' hvt.ne', Real.log_exp]
    linarith

end shadowing

section einstein

variable {w : V → V → ℝ} {κ : ℝ}

theorem IsEinstein.smul (h : IsEinstein G p w κ) (hp : IsKernel p) (hconn : G.Preconnected)
    {c : ℝ} (hc : 0 < c) : IsEinstein G p (fun a b => c * w a b) κ := by
  have h1 := h.isGeodesic.smul hconn hc
  have h2 := isEinstein_of_transMap (ρ := 1 - κ / 2) hp hconn h1.symm h1.pos (fun x y e r => by
    have h3 := pathDist_le h1.pos r
    rw [h1.edge x y e] at h3
    exact h3) fun x y e => by
      show transMap G p (fun a b => c * w a b) x y = (1 - κ / 2) * (c * w x y)
      rw [transMap_smul hp hconn (fun a b e' => (h.pos a b e').le) hc.le x y,
        h.transMap_eq hp hconn e]
      ring
  have h3 : 2 * (1 - (1 - κ / 2)) = κ := by ring
  rw [h3] at h2
  exact h2

/-- Whether lengths are a geodesic Einstein metric depends only on their values on the edges. -/
theorem IsEinstein.congr (h : IsEinstein G p w κ) {v : V → V → ℝ} (hv : IsLength G v)
    (heq : ∀ x y, G.Adj x y → v x y = w x y) : IsEinstein G p v κ := by
  refine ⟨hv.symm, hv.pos, fun x y e => ?_⟩
  obtain ⟨h1, h2⟩ := h.edge x y e
  have h3 := pathDist_congr heq
  refine ⟨?_, ?_⟩
  · rw [h3, heq x y e]
    exact h1
  · rw [h3, heq x y e]
    exact h2

/-- The eigenvalue `1 - κ / 2` of the transport map is nonnegative. -/
theorem IsEinstein.eigenvalue_nonneg (h : IsEinstein G p w κ) (hp : IsKernel p)
    (hconn : G.Preconnected) {x y : V} (e : G.Adj x y) : 0 ≤ 1 - κ / 2 := by
  have h1 := transMap_nonneg hp hconn (fun a b e' => (h.pos a b e').le) x y
  rw [h.transMap_eq hp hconn e] at h1
  refine le_of_mul_le_mul_right ?_ (h.pos x y e)
  rw [zero_mul]
  exact h1

end einstein

section theoremC

variable {w : ℝ → V → V → ℝ} {κ : ℝ}

/-- The core of Theorem C (i): from some time on, `e^{κ t}` times the metric closure of `w(t)` is
close to one geodesic Einstein metric. -/
theorem closure_close (hG : G.Connected) (hp : IsKernel p) (hE : ∃ x y, G.Adj x y)
    (hw : IsSolution G p w) {u : V → V → ℝ} (hu : IsEinstein G p u κ) {a : ℝ} (ha : 1 < a) :
    ∃ (Q : V → V → ℝ) (S : ℝ), 0 ≤ S ∧ IsEinstein G p Q κ ∧ ∀ t : ℝ, S ≤ t → ∀ x y, G.Adj x y →
      Q x y ≤ a * (Real.exp (κ * t) * pathDist G (w t) x y) ∧
        Real.exp (κ * t) * pathDist G (w t) x y ≤ a ^ 2 * Q x y := by
  classical
  have hconn := hG.preconnected
  have ha0 : 0 < a := zero_lt_one.trans ha
  obtain ⟨S, hS0, hS⟩ := exists_excess_le hG hw (Real.log_pos ha)
  obtain ⟨v, hv, hv0, hcmp⟩ := exists_shadow hG hp hw hS0
  obtain ⟨q, hq, hlim⟩ := geodesic_converges hG hp hE hv hv0 hu
  -- `e^{κ t} v(t)` is close to `q` from some time on
  have h1 : ∀ᶠ t : ℝ in atTop, ∀ e : Edge G,
      q e.1.1 e.1.2 / a < Real.exp (κ * t) * v t e.1.1 e.1.2 ∧
        Real.exp (κ * t) * v t e.1.1 e.1.2 < a * q e.1.1 e.1.2 := by
    refine eventually_all.2 fun e => ?_
    have hqe := hq.pos e.1.1 e.1.2 e.2
    have h2 := mul_lt_mul_of_pos_right ha hqe
    have h3 : q e.1.1 e.1.2 / a < q e.1.1 e.1.2 := (div_lt_iff₀ ha0).2 (by linarith)
    have h4 : q e.1.1 e.1.2 < a * q e.1.1 e.1.2 := by linarith
    exact ((hlim e.1.1 e.1.2 e.2).eventually_const_lt h3).and
      ((hlim e.1.1 e.1.2 e.2).eventually_lt_const h4)
  obtain ⟨R, hR⟩ := eventually_atTop.1 (h1.and (eventually_ge_atTop (0 : ℝ)))
  have hR0 : 0 ≤ R := (hR R le_rfl).2
  refine ⟨fun x y => Real.exp (κ * S) * q x y, R + S, add_nonneg hR0 hS0,
    hq.smul hp hconn (Real.exp_pos _), fun t ht x y e => ?_⟩
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = t - S := ⟨_, rfl⟩
  have hrt : r + S = t := by
    rw [hr]
    ring
  have hrR : R ≤ r := by
    rw [hr]
    linarith
  obtain ⟨h2, hr0⟩ := hR r hrR
  obtain ⟨h3, h4⟩ := h2 ⟨(x, y), e⟩
  have h5 := hcmp r hr0 x y e
  rw [hrt] at h5
  obtain ⟨h6, h7⟩ := h5
  have ht0 : 0 ≤ t := (add_nonneg hR0 hS0).trans ht
  have hvr : 0 < v r x y := hv.pos r hr0 x y e
  have hES : 0 < Real.exp (κ * S) := Real.exp_pos _
  have hexp : Real.exp (κ * t) = Real.exp (κ * S) * Real.exp (κ * r) := by
    have h8 : κ * t = κ * S + κ * r := by
      rw [← hrt]
      ring
    rw [h8, Real.exp_add]
  -- the factor of Lemma 5.3 is at most `a`
  have h8 : Real.exp (excess G (w S) - excess G (w t)) ≤ a := by
    rw [← Real.exp_log ha0]
    exact Real.exp_le_exp.2 (by linarith [hS t ht0])
  have h9 : pathDist G (w t) x y ≤ a * v r x y :=
    h7.trans (mul_le_mul_of_nonneg_right h8 hvr.le)
  have h10 : q x y ≤ Real.exp (κ * r) * v r x y * a := ((div_lt_iff₀ ha0).1 h3).le
  have h11 : Real.exp (κ * r) * v r x y ≤ a * q x y := h4.le
  constructor
  · show Real.exp (κ * S) * q x y ≤ a * (Real.exp (κ * t) * pathDist G (w t) x y)
    calc Real.exp (κ * S) * q x y ≤ Real.exp (κ * S) * (Real.exp (κ * r) * v r x y * a) :=
          mul_le_mul_of_nonneg_left h10 hES.le
      _ = a * (Real.exp (κ * t) * v r x y) := by
          rw [hexp]
          ring
      _ ≤ a * (Real.exp (κ * t) * pathDist G (w t) x y) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h6 (Real.exp_pos _).le) ha0.le
  · show Real.exp (κ * t) * pathDist G (w t) x y ≤ a ^ 2 * (Real.exp (κ * S) * q x y)
    calc Real.exp (κ * t) * pathDist G (w t) x y ≤ Real.exp (κ * t) * (a * v r x y) :=
          mul_le_mul_of_nonneg_left h9 (Real.exp_pos _).le
      _ = a * Real.exp (κ * S) * (Real.exp (κ * r) * v r x y) := by
          rw [hexp]
          ring
      _ ≤ a * Real.exp (κ * S) * (a * q x y) :=
          mul_le_mul_of_nonneg_left h11 (mul_pos ha0 hES).le
      _ = a ^ 2 * (Real.exp (κ * S) * q x y) := by ring

/-- The metric closure of a solution converges to a geodesic Einstein metric after scaling. -/
theorem closure_converges (hG : G.Connected) (hp : IsKernel p) (hE : ∃ x y, G.Adj x y)
    (hw : IsSolution G p w) {u : V → V → ℝ} (hu : IsEinstein G p u κ) :
    ∃ q : V → V → ℝ, IsEinstein G p q κ ∧ ∀ x y, G.Adj x y →
      Tendsto (fun t => Real.exp (κ * t) * pathDist G (w t) x y) atTop (𝓝 (q x y)) := by
  classical
  have hconn := hG.preconnected
  have hgeo : ∀ t : ℝ, 0 ≤ t → IsGeodesic G (pathDist G (w t)) := fun t ht =>
    isGeodesic_closure hconn (hw.isLength (Set.mem_Ici.2 ht))
  -- late values agree up to factors close to one, so every edge converges
  have hlim : ∀ e : Edge G, ∃ L : ℝ, 0 < L ∧
      Tendsto (fun t => Real.exp (κ * t) * pathDist G (w t) e.1.1 e.1.2) atTop (𝓝 L) :=
    fun e => by
      refine exists_tendsto_of_ratio
        (x := fun t => Real.exp (κ * t) * pathDist G (w t) e.1.1 e.1.2) (fun t ht =>
          mul_pos (Real.exp_pos _) ((hgeo t ht).pos e.1.1 e.1.2 e.2)) 3 fun a ha => ?_
      obtain ⟨Q, S, hS0, -, hQ⟩ := closure_close hG hp hE hw hu ha
      refine ⟨S, hS0, fun t t' ht ht' => ?_⟩
      have ha0 : 0 < a := zero_lt_one.trans ha
      calc Real.exp (κ * t) * pathDist G (w t) e.1.1 e.1.2 ≤ a ^ 2 * Q e.1.1 e.1.2 :=
            (hQ t ht e.1.1 e.1.2 e.2).2
        _ ≤ a ^ 2 * (a * (Real.exp (κ * t') * pathDist G (w t') e.1.1 e.1.2)) :=
            mul_le_mul_of_nonneg_left (hQ t' ht' e.1.1 e.1.2 e.2).1 (pow_pos ha0 2).le
        _ = a ^ 3 * (Real.exp (κ * t') * pathDist G (w t') e.1.1 e.1.2) := by ring
  choose L hL0 hL using hlim
  -- the limit is geodesic
  have hgL : IsGeodesic G (wt L) := by
    refine isGeodesic_wt_of_tendsto hconn (w := fun k : ℕ => pathDist G (w (k : ℝ)))
      (c := fun k : ℕ => Real.exp (κ * (k : ℝ))) (fun k => hgeo k (Nat.cast_nonneg k))
      (fun k => Real.exp_pos _) hL0 fun e => ?_
    exact (hL e).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  -- it lies between multiples of Einstein metrics, with factors close to one
  have hclose : ∀ a : ℝ, 1 < a → ∃ Q : V → V → ℝ, IsEinstein G p Q κ ∧
      ∀ x y, G.Adj x y → Q x y ≤ a * wt L x y ∧ wt L x y ≤ a ^ 2 * Q x y := by
    intro a ha
    obtain ⟨Q, S, hS0, hQE, hQ⟩ := closure_close hG hp hE hw hu ha
    refine ⟨Q, hQE, fun x y e => ?_⟩
    rw [wt_adj L e]
    exact ⟨ge_of_tendsto ((hL ⟨(x, y), e⟩).const_mul a)
      ((eventually_ge_atTop S).mono fun t ht => (hQ t ht x y e).1),
      le_of_tendsto (hL ⟨(x, y), e⟩) ((eventually_ge_atTop S).mono fun t ht => (hQ t ht x y e).2)⟩
  -- so it is an eigenvector of the transport map
  have hT : ∀ x y, G.Adj x y → transMap G p (wt L) x y = (1 - κ / 2) * wt L x y := by
    intro x y e
    have hρ := hu.eigenvalue_nonneg hp hconn e
    refine le_antisymm (le_of_forall_one_lt 3 fun a ha => ?_) (le_of_forall_one_lt 3 fun a ha => ?_)
    · obtain ⟨Q, hQE, hQ⟩ := hclose a ha
      have ha2 : 0 < a ^ 2 := pow_pos (zero_lt_one.trans ha) 2
      have h1 := transMap_le_mul (w := wt L) (w' := Q) hp hconn hgL.pos hQE.pos ha2.le
        (fun a b e' => (hQ a b e').2) x y
      rw [hQE.transMap_eq hp hconn e] at h1
      calc transMap G p (wt L) x y ≤ a ^ 2 * ((1 - κ / 2) * Q x y) := h1
        _ = a ^ 2 * (1 - κ / 2) * Q x y := by ring
        _ ≤ a ^ 2 * (1 - κ / 2) * (a * wt L x y) :=
            mul_le_mul_of_nonneg_left (hQ x y e).1 (mul_nonneg ha2.le hρ)
        _ = a ^ 3 * ((1 - κ / 2) * wt L x y) := by ring
    · obtain ⟨Q, hQE, hQ⟩ := hclose a ha
      have ha0 : 0 < a := zero_lt_one.trans ha
      have ha2 : 0 < a ^ 2 := pow_pos ha0 2
      have h1 := transMap_le_mul (w := Q) (w' := wt L) hp hconn hQE.pos hgL.pos ha0.le
        (fun a b e' => (hQ a b e').1) x y
      rw [hQE.transMap_eq hp hconn e] at h1
      calc (1 - κ / 2) * wt L x y ≤ (1 - κ / 2) * (a ^ 2 * Q x y) :=
            mul_le_mul_of_nonneg_left (hQ x y e).2 hρ
        _ = a ^ 2 * ((1 - κ / 2) * Q x y) := by ring
        _ ≤ a ^ 2 * (a * transMap G p (wt L) x y) := mul_le_mul_of_nonneg_left h1 ha2.le
        _ = a ^ 3 * transMap G p (wt L) x y := by ring
  refine ⟨wt L, ?_, fun x y e => ?_⟩
  · have h1 := isEinstein_of_transMap (ρ := 1 - κ / 2) hp hconn hgL.symm hgL.pos
      (fun x y e r => by
        have h2 := pathDist_le hgL.pos r
        rw [hgL.edge x y e] at h2
        exact h2) hT
    have h2 : 2 * (1 - (1 - κ / 2)) = κ := by ring
    rw [h2] at h1
    exact h1
  · rw [wt_adj L e]
    exact hL ⟨(x, y), e⟩

/-- **Theorem C (i)**. Suppose that there is an Einstein metric, geodesic or not, and let `κ` be its
constant. Then for all initial lengths `e^{κ t} w(t)` converges on every edge to an Einstein metric
`q` with the constant `κ`, and the curvature of every edge converges to `κ`. -/
theorem flow_converges_paper (hG : G.Connected) (hp : IsKernel p) (hE : ∃ x y, G.Adj x y)
    (hw : IsSolution G p w) {u : V → V → ℝ} (hu : IsEinsteinMetric G p u κ) :
    ∃ q : V → V → ℝ, IsEinsteinMetric G p q κ ∧
      (∀ x y, G.Adj x y → Tendsto (fun t => Real.exp (κ * t) * w t x y) atTop (𝓝 (q x y))) ∧
      ∀ x y, G.Adj x y → Tendsto (fun t => lly G p (w t) x y) atTop (𝓝 κ) := by
  have hconn := hG.preconnected
  obtain ⟨d, hd, hdlim⟩ := closure_converges hG hp hE hw (hu.closure hconn)
  have hD : ∀ t : ℝ, 0 ≤ t → ∀ x y, G.Adj x y → 0 < pathDist G (w t) x y := fun t ht =>
    (isGeodesic_closure hconn (hw.isLength (Set.mem_Ici.2 ht))).pos
  -- the ratios converge by Theorem A, and so do the lengths
  have hR : ∀ e : Edge G, ∃ R : ℝ, 1 ≤ R ∧
      Tendsto (fun t => w t e.1.1 e.1.2 / pathDist G (w t) e.1.1 e.1.2) atTop (𝓝 R) := fun e =>
    exists_tendsto_of_antitoneOn (ratio_antitoneOn hG hw e.2) fun t ht =>
      one_le_ratio hconn (hw.isLength (Set.mem_Ici.2 ht)) e.2
  choose R hR1 hRlim using hR
  have hqlim : ∀ e : Edge G, Tendsto (fun t => Real.exp (κ * t) * w t e.1.1 e.1.2) atTop
      (𝓝 (R e * d e.1.1 e.1.2)) := fun e => by
    refine ((hRlim e).mul (hdlim e.1.1 e.1.2 e.2)).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    calc w t e.1.1 e.1.2 / pathDist G (w t) e.1.1 e.1.2 *
          (Real.exp (κ * t) * pathDist G (w t) e.1.1 e.1.2)
        = Real.exp (κ * t) * (w t e.1.1 e.1.2 / pathDist G (w t) e.1.1 e.1.2 *
            pathDist G (w t) e.1.1 e.1.2) := by ring
      _ = Real.exp (κ * t) * w t e.1.1 e.1.2 := by
          rw [div_mul_cancel₀ _ (hD t ht e.1.1 e.1.2 e.2).ne']
  obtain ⟨q, hqdef⟩ : ∃ q : V → V → ℝ, q = wt fun e : Edge G => R e * d e.1.1 e.1.2 := ⟨_, rfl⟩
  have hqe : ∀ x y (e : G.Adj x y), q x y = R ⟨(x, y), e⟩ * d x y := fun x y e => by
    rw [hqdef]
    exact wt_adj _ e
  have hqlim' : ∀ x y, G.Adj x y →
      Tendsto (fun t => Real.exp (κ * t) * w t x y) atTop (𝓝 (q x y)) := fun x y e => by
    rw [hqe x y e]
    exact hqlim ⟨(x, y), e⟩
  have hq : IsLength G q := by
    refine ⟨?_, fun x y e => ?_⟩
    · rw [hqdef]
      exact wt_comm_of_tendsto (u := fun (k : ℕ) a b => Real.exp (κ * (k : ℝ)) * w (k : ℝ) a b)
        (fun k x y => by
          show Real.exp (κ * (k : ℝ)) * w (k : ℝ) x y = Real.exp (κ * (k : ℝ)) * w (k : ℝ) y x
          rw [hw.symm (k : ℝ) (Set.mem_Ici.2 (Nat.cast_nonneg k)) x y])
        fun e => (hqlim e).comp (tendsto_natCast_atTop_atTop (R := ℝ))
    · rw [hqe x y e]
      exact mul_pos (zero_lt_one.trans_le (hR1 _)) (hd.pos x y e)
  -- the limit `q` has the distances of `d`
  have hqD : ∀ x y, G.Adj x y → pathDist G q x y = d x y := fun x y e => by
    refine le_antisymm (le_of_forall_one_lt 1 fun a ha => ?_) ?_
    · have ha0 : 0 < a := zero_lt_one.trans ha
      have h1 : ∀ᶠ t : ℝ in atTop, ∀ f : Edge G,
          q f.1.1 f.1.2 / a < Real.exp (κ * t) * w t f.1.1 f.1.2 :=
        eventually_all.2 fun f => by
          have h2 := mul_lt_mul_of_pos_right ha (hq.pos f.1.1 f.1.2 f.2)
          exact (hqlim' f.1.1 f.1.2 f.2).eventually_const_lt ((div_lt_iff₀ ha0).2 (by linarith))
      have h3 : ∀ᶠ t : ℝ in atTop,
          pathDist G q x y ≤ a * (Real.exp (κ * t) * pathDist G (w t) x y) := by
        filter_upwards [h1, eventually_ge_atTop (0 : ℝ)] with t ht ht0
        have h4 := pathDist_le_mul (w := q) (w' := w t) (c := a * Real.exp (κ * t)) hconn hq.pos
          (hw.pos t ht0) (fun b c e' => by
            have h5 : q b c / a < Real.exp (κ * t) * w t b c := ht ⟨(b, c), e'⟩
            have h6 := ((div_lt_iff₀ ha0).1 h5).le
            linarith) x y
        rw [mul_assoc] at h4
        exact h4
      rw [pow_one]
      exact ge_of_tendsto ((hdlim x y e).const_mul a) h3
    · have h1 := pathDist_le_mul (w := d) (w' := q) (c := 1) hconn hd.pos hq.pos
        (fun b c e' => by
          rw [hqe b c e', one_mul]
          exact le_mul_of_one_le_left (hd.pos b c e').le (hR1 ⟨(b, c), e'⟩)) x y
      rw [one_mul, hd.isGeodesic.edge x y e] at h1
      exact h1
  have hdist : pathDist G q = pathDist G d := by
    have h1 : pathDist G (pathDist G q) = pathDist G d := pathDist_congr hqD
    rw [← h1, pathDist_closure hconn hq]
  refine ⟨q, ⟨hq.symm, hq.pos, fun x y e => ?_⟩, hqlim', fun x y e => ?_⟩
  · rw [lly_congr_dist hdist x y]
    exact (hd.isEinsteinMetric hconn).curv x y e
  · -- the curvature is `2 (1 - T / d)`, and `T / d` tends to `1 - κ / 2`
    have hρ := hd.eigenvalue_nonneg hp hconn e
    have h1 : Tendsto (fun t => transMap G p (w t) x y / pathDist G (w t) x y) atTop
        (𝓝 (1 - κ / 2)) := by
      refine tendsto_of_ratio 2 fun a ha => ?_
      have ha0 : 0 < a := zero_lt_one.trans ha
      have h2 : ∀ᶠ t : ℝ in atTop, ∀ f : Edge G,
          d f.1.1 f.1.2 / a < Real.exp (κ * t) * pathDist G (w t) f.1.1 f.1.2 ∧
            Real.exp (κ * t) * pathDist G (w t) f.1.1 f.1.2 < a * d f.1.1 f.1.2 := by
        refine eventually_all.2 fun f => ?_
        have h3 := mul_lt_mul_of_pos_right ha (hd.pos f.1.1 f.1.2 f.2)
        have h4 : d f.1.1 f.1.2 / a < d f.1.1 f.1.2 := (div_lt_iff₀ ha0).2 (by linarith)
        have h5 : d f.1.1 f.1.2 < a * d f.1.1 f.1.2 := by linarith
        exact ((hdlim f.1.1 f.1.2 f.2).eventually_const_lt h4).and
          ((hdlim f.1.1 f.1.2 f.2).eventually_lt_const h5)
      obtain ⟨S, hS⟩ := eventually_atTop.1 (h2.and (eventually_ge_atTop (0 : ℝ)))
      refine ⟨S, fun t ht => ?_⟩
      obtain ⟨h3, ht0⟩ := hS t ht
      have hwt := hw.isLength (Set.mem_Ici.2 ht0)
      have hDt := hD t ht0
      have hDe := hDt x y e
      have hX : 0 < Real.exp (κ * t) := Real.exp_pos _
      have h4 : ∀ b c, G.Adj b c → d b c ≤ a * Real.exp (κ * t) * pathDist G (w t) b c :=
        fun b c e' => by
          have h5 : d b c / a < Real.exp (κ * t) * pathDist G (w t) b c := (h3 ⟨(b, c), e'⟩).1
          have h6 := ((div_lt_iff₀ ha0).1 h5).le
          linarith
      have h5 : ∀ b c, G.Adj b c → pathDist G (w t) b c ≤ a / Real.exp (κ * t) * d b c :=
        fun b c e' => by
          have h6 : Real.exp (κ * t) * pathDist G (w t) b c < a * d b c := (h3 ⟨(b, c), e'⟩).2
          rw [div_mul_eq_mul_div, le_div_iff₀ hX]
          linarith
      have h6 := transMap_le_mul (w := pathDist G (w t)) (w' := d) hp hconn hDt hd.pos
        (div_pos ha0 hX).le h5 x y
      have h7 := transMap_le_mul (w := d) (w' := pathDist G (w t)) hp hconn hd.pos hDt
        (mul_pos ha0 hX).le h4 x y
      rw [transMap_closure hp hconn hwt, hd.transMap_eq hp hconn e] at h6 h7
      have h8 : Real.exp (κ * t) / Real.exp (κ * t) = 1 := div_self hX.ne'
      constructor
      · show transMap G p (w t) x y / pathDist G (w t) x y ≤ a ^ 2 * (1 - κ / 2)
        rw [div_le_iff₀ hDe]
        calc transMap G p (w t) x y ≤ a / Real.exp (κ * t) * ((1 - κ / 2) * d x y) := h6
          _ ≤ a / Real.exp (κ * t) *
                ((1 - κ / 2) * (a * Real.exp (κ * t) * pathDist G (w t) x y)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h4 x y e) hρ)
                (div_pos ha0 hX).le
          _ = a ^ 2 * (1 - κ / 2) * pathDist G (w t) x y *
                (Real.exp (κ * t) / Real.exp (κ * t)) := by ring
          _ = a ^ 2 * (1 - κ / 2) * pathDist G (w t) x y := by rw [h8, mul_one]
      · show 1 - κ / 2 ≤ a ^ 2 * (transMap G p (w t) x y / pathDist G (w t) x y)
        rw [← mul_div_assoc, le_div_iff₀ hDe]
        calc (1 - κ / 2) * pathDist G (w t) x y
            ≤ (1 - κ / 2) * (a / Real.exp (κ * t) * d x y) :=
              mul_le_mul_of_nonneg_left (h5 x y e) hρ
          _ = a / Real.exp (κ * t) * ((1 - κ / 2) * d x y) := by ring
          _ ≤ a / Real.exp (κ * t) * (a * Real.exp (κ * t) * transMap G p (w t) x y) :=
              mul_le_mul_of_nonneg_left h7 (div_pos ha0 hX).le
          _ = a ^ 2 * transMap G p (w t) x y * (Real.exp (κ * t) / Real.exp (κ * t)) := by ring
          _ = a ^ 2 * transMap G p (w t) x y := by rw [h8, mul_one]
    have h2 : Tendsto (fun t => 2 * (1 - transMap G p (w t) x y / pathDist G (w t) x y)) atTop
        (𝓝 (2 * (1 - (1 - κ / 2)))) := (h1.const_sub 1).const_mul 2
    have h3 : 2 * (1 - (1 - κ / 2)) = κ := by ring
    rw [h3] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have hDe := hD t ht x y e
    have h4 := lly_mul_dist (w := w t) hp hconn (hw.isLength (Set.mem_Ici.2 ht)) x y
    refine mul_right_cancel₀ hDe.ne' ?_
    rw [h4]
    calc 2 * (1 - transMap G p (w t) x y / pathDist G (w t) x y) * pathDist G (w t) x y
        = 2 * (pathDist G (w t) x y -
            transMap G p (w t) x y / pathDist G (w t) x y * pathDist G (w t) x y) := by ring
      _ = 2 * (pathDist G (w t) x y - transMap G p (w t) x y) := by
          rw [div_mul_cancel₀ _ hDe.ne']

/-- **Lemma 5.3**: a solution stays within a bounded factor of a geodesic solution. -/
theorem exists_comparison (hG : G.Connected) (hp : IsKernel p) (hw : IsSolution G p w) :
    ∃ (v : ℝ → V → V → ℝ) (C : ℝ), IsSolution G p v ∧ IsGeodesic G (v 0) ∧ 0 < C ∧
      ∀ t : ℝ, 0 ≤ t → ∀ x y, G.Adj x y → v t x y ≤ w t x y ∧ w t x y ≤ C * v t x y := by
  classical
  have hconn := hG.preconnected
  obtain ⟨v, hv, hv0, hcmp⟩ := exists_shadow (S := 0) hG hp hw le_rfl
  obtain ⟨R, hR0, hR⟩ := exists_bound fun x y => w 0 x y / pathDist G (w 0) x y
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = Real.exp (excess G (w 0)) := ⟨_, rfl⟩
  have hK0 : 0 < K := by
    rw [hK]
    exact Real.exp_pos _
  have hR1 : 0 < R + 1 := by linarith
  refine ⟨v, (R + 1) * K, hv, hv0, mul_pos hR1 hK0, fun t ht x y e => ?_⟩
  have h1 := hcmp t ht x y e
  rw [add_zero] at h1
  obtain ⟨h2, h3⟩ := h1
  have hwt := hw.isLength (Set.mem_Ici.2 ht)
  have hd : 0 < pathDist G (w t) x y := (isDist_pathDist hconn hwt.pos).pos hwt.pos e.ne
  have hvt : 0 < v t x y := hv.pos t ht x y e
  refine ⟨h2.trans (pathDist_le_edge hwt.pos e), ?_⟩
  -- the ratio is at most its initial value
  have h4 : w t x y / pathDist G (w t) x y ≤ w 0 x y / pathDist G (w 0) x y :=
    ratio_antitoneOn hG hw e Set.self_mem_Ici (Set.mem_Ici.2 ht) ht
  have h5 : w 0 x y / pathDist G (w 0) x y ≤ R := hR x y
  have h6 : w t x y ≤ R * pathDist G (w t) x y := (div_le_iff₀ hd).1 (h4.trans h5)
  have h7 : Real.exp (excess G (w 0) - excess G (w t)) ≤ K := by
    have h8 := excess_nonneg hconn hwt
    rw [hK]
    exact Real.exp_le_exp.2 (by linarith)
  have h8 : pathDist G (w t) x y ≤ K * v t x y :=
    h3.trans (mul_le_mul_of_nonneg_right h7 hvt.le)
  calc w t x y ≤ R * pathDist G (w t) x y := h6
    _ ≤ (R + 1) * pathDist G (w t) x y := mul_le_mul_of_nonneg_right (by linarith) hd.le
    _ ≤ (R + 1) * (K * v t x y) := mul_le_mul_of_nonneg_left h8 hR1.le
    _ = (R + 1) * K * v t x y := by ring

/-- **Theorem C (ii)**. If there is no Einstein metric, then for all initial lengths the smallest
normalized length tends to zero. -/
theorem flow_degenerates_paper (hG : G.Connected) (hp : IsKernel p) (hE : ∃ x y, G.Adj x y)
    (hw : IsSolution G p w) (hno : ¬∃ (u : V → V → ℝ) (κ : ℝ), IsEinsteinMetric G p u κ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ t : ℝ, T ≤ t → ∃ x y, G.Adj x y ∧ w t x y < ε * edgeSum G (w t) := by
  have hno' : ¬∃ (u : V → V → ℝ) (κ : ℝ), IsEinstein G p u κ := fun ⟨u, κ, hu⟩ =>
    hno ⟨u, κ, hu.isEinsteinMetric hG.preconnected⟩
  obtain ⟨v, C, hv, hv0, hC, hcmp⟩ := exists_comparison hG hp hw
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = C * (Fintype.card V * Fintype.card V * 2) := ⟨_, rfl⟩
  have hL0 : 0 ≤ L := by
    rw [hL]
    exact mul_nonneg hC.le (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      zero_le_two)
  have hL1 : 0 < L + 1 := by linarith
  have hε' : 0 < ε / (L + 1) := div_pos hε hL1
  obtain ⟨T, hT0, hT⟩ := geodesic_degenerates hG hp hE hv hv0 hno' hε'
  refine ⟨T, hT0, fun t ht => ?_⟩
  have ht0 : 0 ≤ t := hT0.trans ht
  obtain ⟨x, y, e, hlt⟩ := hT t ht
  refine ⟨x, y, e, ?_⟩
  have hw2 : ∀ a b, G.Adj a b → w t a b ≤ 2 * edgeSum G (w t) := fun a b e' =>
    le_two_mul_edgeSum (fun a b h => (hw.pos t ht0 a b h).le) e'
  have hS : 0 < edgeSum G (w t) := by
    have h1 := hw2 x y e
    have h2 := hw.pos t ht0 x y e
    linarith
  -- the total length of `v` is at most a constant times that of `w`
  have h1 : edgeSum G (v t) ≤ Fintype.card V * Fintype.card V * (2 * edgeSum G (w t)) := by
    refine (le_abs_self _).trans (abs_edgeSum_le (by linarith) fun a b e' => ?_)
    rw [abs_of_pos (hv.pos t ht0 a b e')]
    exact (hcmp t ht0 a b e').1.trans (hw2 a b e')
  have h2 : L / (L + 1) < 1 := (div_lt_one hL1).2 (by linarith)
  have h3 := mul_lt_mul_of_pos_left h2 hε
  rw [mul_one] at h3
  calc w t x y ≤ C * v t x y := (hcmp t ht0 x y e).2
    _ ≤ C * (ε / (L + 1) * edgeSum G (v t)) := mul_le_mul_of_nonneg_left hlt.le hC.le
    _ ≤ C * (ε / (L + 1) * (Fintype.card V * Fintype.card V * (2 * edgeSum G (w t)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hε'.le) hC.le
    _ = ε * (C * (Fintype.card V * Fintype.card V * 2) / (L + 1)) * edgeSum G (w t) := by ring
    _ = ε * (L / (L + 1)) * edgeSum G (w t) := by rw [← hL]
    _ < ε * edgeSum G (w t) := mul_lt_mul_of_pos_right h3 hS

/-- **Theorem C (i)** in the geodesic cone (Theorem 5.4 (i)), with the bound for the distance of the
limit: in Hilbert's projective metric, the limit `q` is at most as far from every geodesic Einstein
metric `v` as the initial lengths are. -/
theorem flow_converges_dist_paper (hG : G.Connected) (hp : IsKernel p) (hE : ∃ x y, G.Adj x y)
    (hw : IsSolution G p w) (hw0 : IsGeodesic G (w 0)) {u : V → V → ℝ} (hu : IsEinstein G p u κ) :
    ∃ q : V → V → ℝ, IsEinstein G p q κ ∧
      (∀ x y, G.Adj x y → Tendsto (fun t => Real.exp (κ * t) * w t x y) atTop (𝓝 (q x y))) ∧
      ∀ (v : V → V → ℝ) (κ' : ℝ), IsEinstein G p v κ' →
        hilbertDist G q v ≤ hilbertDist G (w 0) v := by
  obtain ⟨q, hq, hlim⟩ := geodesic_converges hG hp hE hw hw0 hu
  refine ⟨q, hq, hlim, fun v κ' hv =>
    (hilbertDist_le_iff hE hq.pos hv.pos).2 fun x y a b e e' => ?_⟩
  -- the inequality between two edges holds for `e^{κ t} w(t)` at all times `t ≥ 0`
  refine le_of_tendsto_of_tendsto ((hlim x y e).mul_const (v a b))
    (((hlim a b e').mul_const (v x y)).const_mul (Real.exp (hilbertDist G (w 0) v))) ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  have h1 : hilbertDist G (w t) v ≤ hilbertDist G (w 0) v :=
    hilbert_einstein_paper hG hp hE hw hw0 hv Set.self_mem_Ici ht ht
  have h2 := (hilbertDist_le_iff hE (hw.pos t ht) hv.pos).1 h1 x y a b e e'
  have h3 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (κ * t)).le
  show Real.exp (κ * t) * w t x y * v a b ≤
    Real.exp (hilbertDist G (w 0) v) * (Real.exp (κ * t) * w t a b * v x y)
  linarith

end theoremC

section collapse

variable {w : ℝ → V → V → ℝ}

/-- **Theorem D (i)**, the collapse of edges. Suppose that there is no Einstein metric. Then for all
initial lengths there are a nontrivial lumpable partition `s` into connected classes and times
`t k → ∞` along which the normalized length of an edge tends to zero if and only if the ends of the
edge lie in the same class. -/
theorem collapse_paper (hG : G.Connected) (hp : IsKernel p) (hE : ∃ x y, G.Adj x y)
    (hw : IsSolution G p w) (hno : ¬∃ (u : V → V → ℝ) (κ : ℝ), IsEinsteinMetric G p u κ) :
    ∃ s : Setoid V, IsNontrivialLumpable G p s ∧ ∃ t : ℕ → ℝ, (∀ k, 0 ≤ t k) ∧
      Tendsto t atTop atTop ∧ ∀ x y, G.Adj x y →
        (Tendsto (fun k => w (t k) x y / edgeSum G (w (t k))) atTop (𝓝 0) ↔ s x y) := by
  classical
  have hconn := hG.preconnected
  obtain ⟨x₀, y₀, e₀⟩ := hE
  have hne : Nonempty (Edge G) := ⟨⟨(x₀, y₀), e₀⟩⟩
  have hT := isSuperlinear_edgeMap (G := G) hp hconn
  obtain ⟨v, C, hv, hv0, hC, hcmp⟩ := exists_comparison hG hp hw
  -- an accumulation point `z` of the normalized geodesic solution `v` with the fewest zeros
  obtain ⟨z, hz0, hz1, hzT, t, ht0, htlim, hlim⟩ := (hv.isTraj hG hp hv0).exists_zero_limit hT
  have hS : ∀ k, 0 < ∑ j, edgeFun G (v (t k)) j := fun k =>
    Finset.sum_pos (fun j _ => hv.pos (t k) (ht0 k) j.1.1 j.1.2 j.2) Finset.univ_nonempty
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℝ, ∀ k, c k = (∑ j, edgeFun G (v (t k)) j)⁻¹ := ⟨_, fun _ => rfl⟩
  have hc0 : ∀ k, 0 < c k := fun k => by
    rw [hc k]
    exact inv_pos.2 (hS k)
  have hlim' : ∀ e : Edge G, Tendsto (fun k => c k * v (t k) e.1.1 e.1.2) atTop (𝓝 (z e)) :=
    fun e => by
      have h1 : (fun k => c k * v (t k) e.1.1 e.1.2) =
          fun k => edgeFun G (v (t k)) e / ∑ j, edgeFun G (v (t k)) j := funext fun k => by
        show c k * v (t k) e.1.1 e.1.2 = v (t k) e.1.1 e.1.2 / ∑ j, edgeFun G (v (t k)) j
        rw [hc k, div_eq_mul_inv, mul_comm]
      rw [h1]
      exact hlim e
  have hs : ∀ x y, wt z x y = wt z y x :=
    wt_comm_of_tendsto (u := fun k a b => c k * v (t k) a b) (fun k x y => by
      show c k * v (t k) x y = c k * v (t k) y x
      rw [hv.symm (t k) (ht0 k) x y]) hlim'
  have hwz : ∀ x y, G.Adj x y → 0 ≤ wt z x y := fun x y e => wt_nonneg hz0 x y e
  have hzT' : ∀ x y, G.Adj x y → wt z x y = 0 → transMap G p (wt z) x y = 0 := fun x y e h => by
    rw [wt_adj z e] at h
    exact hzT ⟨(x, y), e⟩ h
  -- `z` satisfies the inequalities of the geodesic cone
  have hgeo : ∀ x y, G.Adj x y → ∀ r : G.Walk x y, wt z x y ≤ len (wt z) r := fun x y e r => by
    have h1 : ∀ a b, G.Adj a b → Tendsto (fun k => c k * v (t k) a b) atTop (𝓝 (wt z a b)) :=
      fun a b e' => by
        rw [wt_adj z e']
        exact hlim' ⟨(a, b), e'⟩
    refine le_of_tendsto_of_tendsto' (h1 x y e)
      (tendsto_len (u := fun k a b => c k * v (t k) a b) h1 r) fun k => ?_
    have h2 := (hv.geodesic hG hv0 (ht0 k)).smul hconn (hc0 k)
    have h3 := pathDist_le h2.pos r
    rw [h2.edge x y e] at h3
    exact h3
  -- some edge collapses, since otherwise there would be an Einstein metric
  have hbot : ∃ x y, G.Adj x y ∧ wt z x y = 0 := by
    by_contra hcon
    have hzpos : ∀ e : Edge G, 0 < z e := fun e => by
      refine lt_of_le_of_ne (hz0 e) fun h => hcon ⟨e.1.1, e.1.2, e.2, ?_⟩
      have h1 : wt z e.1.1 e.1.2 = z e := wt_adj z e.2
      rw [h1]
      exact h.symm
    obtain ⟨e₁, he₁⟩ := Finite.exists_min z
    have hm := hzpos e₁
    have h1 : ∀ᶠ k in atTop, ∀ e : Edge G, z e₁ / 2 < c k * v (t k) e.1.1 e.1.2 :=
      eventually_all.2 fun e => (hlim' e).eventually_const_lt (by
        have h2 : z e₁ ≤ z e := he₁ e
        linarith)
    obtain ⟨u, κ, hu⟩ := exists_isEinstein_of_comparable hG hp ⟨x₀, y₀, e₀⟩ hv hv0 (half_pos hm)
      fun N => by
        obtain ⟨k, hk1, hk2⟩ := (h1.and (htlim.eventually_ge_atTop N)).exists
        refine ⟨t k, ht0 k, hk2, fun e f => ?_⟩
        have h2 : c k * v (t k) f.1.1 f.1.2 ≤ 1 := by
          rw [hc k, inv_mul_le_iff₀ (hS k), mul_one]
          exact Finset.single_le_sum (f := fun j : Edge G => edgeFun G (v (t k)) j)
            (fun j _ => (hv.pos (t k) (ht0 k) j.1.1 j.1.2 j.2).le) (Finset.mem_univ f)
        have h3 := hk1 e
        have h4 := mul_le_mul_of_nonneg_left h2 (half_pos hm).le
        refine le_of_mul_le_mul_left ?_ (hc0 k)
        linarith
    exact hno ⟨u, κ, hu.isEinsteinMetric hconn⟩
  -- and not every edge does, since the lengths `z` have the sum one
  have htop : ∃ x y, ¬(zeroGraph G (wt z) hs).Reachable x y := by
    by_contra hall
    have h1 : ∀ e : Edge G, z e = 0 := fun e => by
      have h2 : (zeroGraph G (wt z) hs).Reachable e.1.1 e.1.2 := by
        by_contra h3
        exact hall ⟨_, _, h3⟩
      obtain ⟨r⟩ := h2
      obtain ⟨r', hr'⟩ := exists_zero_walk r
      have h3 := hgeo e.1.1 e.1.2 e.2 r'
      have h4 : wt z e.1.1 e.1.2 = z e := wt_adj z e.2
      rw [hr', h4] at h3
      exact le_antisymm h3 (hz0 e)
    have h4 : ∑ e, z e = 0 := Finset.sum_eq_zero fun e _ => h1 e
    rw [hz1] at h4
    exact one_ne_zero h4
  refine ⟨(zeroGraph G (wt z) hs).reachableSetoid,
    isNontrivialLumpable_zeroGraph hp hconn hs hwz hzT' hbot htop, t, ht0, htlim, fun x y e => ?_⟩
  have hvlim : Tendsto (fun k => c k * v (t k) x y) atTop (𝓝 (z ⟨(x, y), e⟩)) :=
    hlim' ⟨(x, y), e⟩
  -- the normalized lengths of `w` and of `v` differ by bounded factors
  have hW2 : ∀ k a b, G.Adj a b → w (t k) a b ≤ 2 * edgeSum G (w (t k)) := fun k a b e' =>
    le_two_mul_edgeSum (fun a b h => (hw.pos (t k) (ht0 k) a b h).le) e'
  have hW : ∀ k, 0 < edgeSum G (w (t k)) := fun k => by
    have h1 := hW2 k x y e
    have h2 := hw.pos (t k) (ht0 k) x y e
    linarith
  have hA : ∀ k, w (t k) x y / edgeSum G (w (t k)) ≤
      2 * Fintype.card (Edge G) * C * (c k * v (t k) x y) := fun k => by
    have h1 : ∑ j, edgeFun G (v (t k)) j ≤
        Fintype.card (Edge G) * (2 * edgeSum G (w (t k))) := by
      calc ∑ j, edgeFun G (v (t k)) j ≤ ∑ _j : Edge G, 2 * edgeSum G (w (t k)) :=
            Finset.sum_le_sum fun j _ =>
              ((hcmp (t k) (ht0 k) j.1.1 j.1.2 j.2).1).trans (hW2 k j.1.1 j.1.2 j.2)
        _ = Fintype.card (Edge G) * (2 * edgeSum G (w (t k))) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h2 := (hcmp (t k) (ht0 k) x y e).2
    have h3 := (hv.pos (t k) (ht0 k) x y e).le
    -- `1 / W ≤ 2 N / S`
    have h4 : 1 ≤ c k * (Fintype.card (Edge G) * (2 * edgeSum G (w (t k)))) := by
      have h5 := mul_le_mul_of_nonneg_left h1 (hc0 k).le
      rw [hc k, inv_mul_cancel₀ (hS k).ne'] at h5
      rw [hc k]
      exact h5
    rw [div_le_iff₀ (hW k)]
    calc w (t k) x y ≤ C * v (t k) x y * 1 := by
          rw [mul_one]
          exact h2
      _ ≤ C * v (t k) x y * (c k * (Fintype.card (Edge G) * (2 * edgeSum G (w (t k))))) :=
          mul_le_mul_of_nonneg_left h4 (mul_nonneg hC.le h3)
      _ = 2 * Fintype.card (Edge G) * C * (c k * v (t k) x y) * edgeSum G (w (t k)) := by ring
  have hB : ∀ k, c k * v (t k) x y ≤ Fintype.card V * Fintype.card V * C *
      (w (t k) x y / edgeSum G (w (t k))) := fun k => by
    have h1 : edgeSum G (w (t k)) ≤
        Fintype.card V * Fintype.card V * (C * ∑ j, edgeFun G (v (t k)) j) := by
      refine (le_abs_self _).trans (abs_edgeSum_le (mul_pos hC (hS k)).le fun a b e' => ?_)
      rw [abs_of_pos (hw.pos (t k) (ht0 k) a b e')]
      refine (hcmp (t k) (ht0 k) a b e').2.trans (mul_le_mul_of_nonneg_left ?_ hC.le)
      exact Finset.single_le_sum (f := fun j : Edge G => edgeFun G (v (t k)) j)
        (fun j _ => (hv.pos (t k) (ht0 k) j.1.1 j.1.2 j.2).le) (Finset.mem_univ ⟨(a, b), e'⟩)
    have h2 := (hcmp (t k) (ht0 k) x y e).1
    have h3 := (hw.pos (t k) (ht0 k) x y e).le
    have h4 : c k * ∑ j, edgeFun G (v (t k)) j = 1 := by
      rw [hc k]
      exact inv_mul_cancel₀ (hS k).ne'
    rw [← mul_div_assoc, le_div_iff₀ (hW k)]
    calc c k * v (t k) x y * edgeSum G (w (t k)) ≤ c k * w (t k) x y * edgeSum G (w (t k)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (hc0 k).le) (hW k).le
      _ ≤ c k * w (t k) x y *
            (Fintype.card V * Fintype.card V * (C * ∑ j, edgeFun G (v (t k)) j)) :=
          mul_le_mul_of_nonneg_left h1 (mul_nonneg (hc0 k).le h3)
      _ = Fintype.card V * Fintype.card V * C * w (t k) x y *
            (c k * ∑ j, edgeFun G (v (t k)) j) := by ring
      _ = Fintype.card V * Fintype.card V * C * w (t k) x y := by rw [h4, mul_one]
  constructor
  · -- if the normalized length of `w` tends to zero, then `z` vanishes at the edge
    intro h
    have h1 := h.const_mul (Fintype.card V * Fintype.card V * C)
    rw [mul_zero] at h1
    have h2 : z ⟨(x, y), e⟩ ≤ 0 := le_of_tendsto_of_tendsto' hvlim h1 hB
    have h3 : z ⟨(x, y), e⟩ = 0 := le_antisymm h2 (hz0 _)
    have h4 : (zeroGraph G (wt z) hs).Adj x y := zeroGraph_adj.2 ⟨e, by
      rw [wt_adj z e]
      exact h3⟩
    show (zeroGraph G (wt z) hs).Reachable x y
    exact h4.reachable
  · -- vertices of the same class are joined by a walk of length zero
    intro h
    have h1 : (zeroGraph G (wt z) hs).Reachable x y := h
    obtain ⟨r⟩ := h1
    obtain ⟨r', hr'⟩ := exists_zero_walk r
    have h2 := hgeo x y e r'
    rw [hr', wt_adj z e] at h2
    have h3 : z ⟨(x, y), e⟩ = 0 := le_antisymm h2 (hz0 _)
    rw [h3] at hvlim
    have h4 := hvlim.const_mul (2 * Fintype.card (Edge G) * C)
    rw [mul_zero] at h4
    exact squeeze_zero (fun k => (div_pos (hw.pos (t k) (ht0 k) x y e) (hW k)).le) hA h4

end collapse

section attraction

variable {κ : ℝ}

/-- A walk of length one is an edge. -/
theorem len_of_length_eq_one {w : V → V → ℝ} {x y : V} (q : G.Walk x y) (h : q.length = 1) :
    len w q = w x y := by
  cases q with
  | nil => simp at h
  | cons e q =>
    cases q with
    | nil => rw [len_cons, len_nil, add_zero]
    | cons e' q =>
      simp only [SimpleGraph.Walk.length_cons] at h
      omega

theorem tendsto_len_real {F : ℝ → V → V → ℝ} {v : V → V → ℝ}
    (h : ∀ a b, G.Adj a b → Tendsto (fun t => F t a b) atTop (𝓝 (v a b))) {x y : V}
    (q : G.Walk x y) : Tendsto (fun t => len (F t) q) atTop (𝓝 (len v q)) := by
  induction q with
  | nil =>
    simp only [len_nil]
    exact tendsto_const_nhds
  | cons e q ih =>
    simp only [len_cons]
    exact (h _ _ e).add ih

/-- **Theorem D (iii)** (Proposition 6.5 (i)). Suppose that the geodesic Einstein metrics are the
multiples of `u`, and that `u` lies in the interior of the geodesic cone: every path that competes
with an edge is longer than the edge. Then every Einstein metric is geodesic, and so it is a
multiple of `u`. -/
theorem einstein_multiple_paper (hG : G.Connected) {u : V → V → ℝ}
    (huniq : ∀ (v : V → V → ℝ) (κ' : ℝ), IsEinstein G p v κ' →
      ∃ c : ℝ, 0 < c ∧ ∀ x y, G.Adj x y → v x y = c * u x y)
    (hint : ∀ x y, G.Adj x y → ∀ q : G.Walk x y, q.IsPath → q.length ≠ 1 → u x y < len u q)
    {v : V → V → ℝ} (hv : IsEinsteinMetric G p v κ) :
    IsEinstein G p v κ ∧ ∃ c : ℝ, 0 < c ∧ ∀ x y, G.Adj x y → v x y = c * u x y := by
  have hconn := hG.preconnected
  have hd := isDist_pathDist hconn hv.pos
  obtain ⟨c, hc, hdc⟩ := huniq (pathDist G v) κ (hv.closure hconn)
  have hgeo : ∀ x y, G.Adj x y → pathDist G v x y = v x y := fun x y e => by
    obtain ⟨P, hP⟩ := hd.exists_path hv.pos x y
    by_cases h1 : P.1.length = 1
    · rw [← hP]
      exact len_of_length_eq_one P.1 h1
    · -- a shortest path that competes with the edge would be too long
      exfalso
      have h2 : len (pathDist G v) P.1 ≤ len v P.1 :=
        len_mono (fun a b e' => pathDist_le_edge hv.pos e') P.1
      have h3 : len (pathDist G v) P.1 = c * len u P.1 := by
        rw [← len_mul]
        exact le_antisymm (len_mono (fun a b e' => (hdc a b e').le) P.1)
          (len_mono (fun a b e' => (hdc a b e').ge) P.1)
      have h4 := mul_lt_mul_of_pos_left (hint x y e P.1 P.2 h1) hc
      rw [h3, hP, hdc x y e] at h2
      exact absurd h4 (not_lt.2 h2)
  refine ⟨⟨hv.symm, hv.pos, fun x y e => ⟨hgeo x y e, ?_⟩⟩, c, hc, fun x y e => ?_⟩
  · have h1 := isCurv_lly hconn hv.symm hv.pos p x y
    rw [hv.curv x y e, hgeo x y e] at h1
    exact h1
  · rw [← hgeo x y e]
    exact hdc x y e

/-- **Theorem D (iii)** (Proposition 6.5 (ii), without the rate). Under the same hypotheses every
solution, for all initial lengths, is geodesic from some time on, and `e^{κ t} w(t)` converges to a
multiple of `u`. -/
theorem attraction_paper (hG : G.Connected) (hp : IsKernel p) (hE : ∃ x y, G.Adj x y)
    {u : V → V → ℝ} (hu : IsEinstein G p u κ)
    (huniq : ∀ (v : V → V → ℝ) (κ' : ℝ), IsEinstein G p v κ' →
      ∃ c : ℝ, 0 < c ∧ ∀ x y, G.Adj x y → v x y = c * u x y)
    (hint : ∀ x y, G.Adj x y → ∀ q : G.Walk x y, q.IsPath → q.length ≠ 1 → u x y < len u q)
    {w : ℝ → V → V → ℝ} (hw : IsSolution G p w) :
    (∃ T : ℝ, 0 ≤ T ∧ ∀ t : ℝ, T ≤ t → IsGeodesic G (w t)) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ x y, G.Adj x y →
        Tendsto (fun t => Real.exp (κ * t) * w t x y) atTop (𝓝 (c * u x y)) := by
  have hconn := hG.preconnected
  obtain ⟨q, hq, hlim, -⟩ := flow_converges_paper hG hp hE hw (hu.isEinsteinMetric hconn)
  obtain ⟨-, c, hc, hqc⟩ := einstein_multiple_paper hG huniq hint hq
  have hlim' : ∀ x y, G.Adj x y →
      Tendsto (fun t => Real.exp (κ * t) * w t x y) atTop (𝓝 (c * u x y)) := fun x y e => by
    rw [← hqc x y e]
    exact hlim x y e
  refine ⟨?_, c, hc, hlim'⟩
  have hfin : ∀ e : Edge G, Finite (G.Path e.1.1 e.1.2) := fun e => finite_path e.1.1 e.1.2
  -- from some time on, no edge is longer than a path between its ends
  have h1 : ∀ᶠ t : ℝ in atTop, ∀ i : Σ e : Edge G, G.Path e.1.1 e.1.2,
      Real.exp (κ * t) * w t i.1.1.1 i.1.1.2 ≤ Real.exp (κ * t) * len (w t) i.2.1 := by
    refine eventually_all.2 fun i => ?_
    obtain ⟨e, P⟩ := i
    by_cases hP : P.1.length = 1
    · refine Eventually.of_forall fun t => ?_
      show Real.exp (κ * t) * w t e.1.1 e.1.2 ≤ Real.exp (κ * t) * len (w t) P.1
      exact le_of_eq (by rw [len_of_length_eq_one P.1 hP])
    · have h2 : c * u e.1.1 e.1.2 < len (fun a b => c * u a b) P.1 := by
        rw [len_mul]
        exact mul_lt_mul_of_pos_left (hint e.1.1 e.1.2 e.2 P.1 P.2 hP) hc
      have h3 : Tendsto (fun t => len (fun a b => Real.exp (κ * t) * w t a b) P.1) atTop
          (𝓝 (len (fun a b => c * u a b) P.1)) :=
        tendsto_len_real (F := fun t a b => Real.exp (κ * t) * w t a b) hlim' P.1
      refine ((hlim' e.1.1 e.1.2 e.2).eventually_lt h3 h2).mono fun t ht => ?_
      show Real.exp (κ * t) * w t e.1.1 e.1.2 ≤ Real.exp (κ * t) * len (w t) P.1
      rw [← len_mul]
      exact ht.le
  obtain ⟨T, hT⟩ := eventually_atTop.1 (h1.and (eventually_ge_atTop (0 : ℝ)))
  refine ⟨T, (hT T le_rfl).2, fun t ht => ?_⟩
  obtain ⟨h2, ht0⟩ := hT t ht
  have hpos := hw.pos t ht0
  refine ⟨hw.symm t ht0, hpos, fun x y e => le_antisymm (pathDist_le_edge hpos e) ?_⟩
  obtain ⟨P, hP⟩ := (isDist_pathDist hconn hpos).exists_path hpos x y
  rw [← hP]
  exact le_of_mul_le_mul_left (h2 ⟨⟨(x, y), e⟩, P⟩) (Real.exp_pos (κ * t))

end attraction

end LLYFlow
