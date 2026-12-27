/-
  Theorem A, existence and uniqueness: the flow `w' = -κ w` (1.1) with the Lin–Lu–Yau curvature has
  exactly one solution on `[0, ∞)` for all initial lengths. The random walk may depend on the
  lengths if its transition probabilities are locally Lipschitz in them, as in Theorem 3.4.

  By Lemma 2.1, `κ d = 2 (d - T)` with the transport map `T`. The distance and `T` are monotone and
  homogeneous in the lengths, and this makes them Lipschitz on boxes.
-/
module

public import LLYFlow.FlowCurvature

@[expose] public section

set_option linter.unusedSectionVars false

namespace LLYFlow

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

section walk

/-- Transition probabilities `p w` that depend on the lengths `w` of the edges, as in Theorem 3.4:
`p w` is a random walk, depends only on the lengths of the edges, and is Lipschitz in them on every
box `[m, M]` with `0 < m`. For functions on `ℝ^E_{>0}` the last condition says that `p` is locally
Lipschitz, because every compact subset of `ℝ^E_{>0}` lies in such a box. -/
structure IsLipWalk (G : SimpleGraph V) (p : (V → V → ℝ) → V → V → ℝ) : Prop where
  kernel : ∀ w, IsLength G w → IsKernel (p w)
  congr : ∀ w w' : V → V → ℝ, (∀ x y, G.Adj x y → w x y = w' x y) → p w = p w'
  lip : ∀ m M : ℝ, 0 < m → ∃ L : ℝ, ∀ w w' : V → V → ℝ, IsLength G w → IsLength G w' →
    EdgeBox G m M w → EdgeBox G m M w' → ∀ δ : ℝ, (∀ x y, G.Adj x y → |w x y - w' x y| ≤ δ) →
      ∀ x y, |p w x y - p w' x y| ≤ L * δ

/-- A random walk that does not depend on the lengths. -/
theorem IsKernel.isLipWalk {p : V → V → ℝ} (hp : IsKernel p) : IsLipWalk G fun _ => p where
  kernel _ _ := hp
  congr _ _ _ := rfl
  lip _ _ _ := ⟨0, fun _ _ _ _ _ _ δ _ x y => by
    show |p x y - p x y| ≤ 0 * δ
    rw [sub_self, abs_zero, zero_mul]⟩

end walk

section transport

variable {p p' w w' : V → V → ℝ} {c D η : ℝ}

theorem transMap_le_mul (hp : IsKernel p) (hconn : G.Preconnected)
    (hw : ∀ x y, G.Adj x y → 0 < w x y) (hw' : ∀ x y, G.Adj x y → 0 < w' x y) (hc : 0 ≤ c)
    (h : ∀ x y, G.Adj x y → w x y ≤ c * w' x y) (x y : V) :
    transMap G p w x y ≤ c * transMap G p w' x y := by
  have h1 : transMap G p w x y ≤ transMap G p (fun a b => c * w' a b) x y :=
    transMap_mono hp hconn (fun a b e => (hw a b e).le) h x y
  have h2 : transMap G p (fun a b => c * w' a b) x y = c * transMap G p w' x y :=
    transMap_smul hp hconn (fun a b e => (hw' a b e).le) hc x y
  exact h1.trans h2.le

theorem transMap_le_two_mul (hp : IsKernel p) (hconn : G.Preconnected)
    (hw : ∀ x y, G.Adj x y → 0 < w x y) (hD : ∀ x y, pathDist G w x y ≤ D) (x y : V) :
    transMap G p w x y ≤ 2 * D := by
  refine transMap_le (fun a b e => (hw a b e).le) fun f hf => ?_
  have hL := hf.lip hconn
  have h1 := gain_le (f := fun s => f s - f x) (B := D) hp
    (fun s => (hL s x).trans (hD s x)) x y
  rw [gain_sub_const] at h1
  exact h1

/-- The transport map is Lipschitz in the transition probabilities. -/
theorem transMap_le_add (hp' : IsKernel p') (hconn : G.Preconnected)
    (hw : ∀ x y, G.Adj x y → 0 < w x y) (hD : ∀ x y, pathDist G w x y ≤ D)
    (hη : ∀ x y, |p x y - p' x y| ≤ η) (x y : V) :
    transMap G p w x y ≤ transMap G p' w x y + Fintype.card V * (η * D) := by
  refine transMap_le (fun a b e => (hw a b e).le) fun f hf => ?_
  have hL := hf.lip hconn
  have hlap : ∀ a, |lap p f a - lap p' f a| ≤ Fintype.card V * (η * D) := fun a => by
    have h1 : lap p f a - lap p' f a = ∑ z, (p a z - p' a z) * (f z - f a) := by
      unfold lap
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun z _ => by ring
    have h2 : ∀ z, |(p a z - p' a z) * (f z - f a)| ≤ η * D := fun z => by
      rw [abs_mul]
      exact mul_le_mul (hη a z) ((hL z a).trans (hD z a)) (abs_nonneg _)
        ((abs_nonneg _).trans (hη a z))
    rw [h1]
    calc |∑ z, (p a z - p' a z) * (f z - f a)|
        ≤ ∑ z, |(p a z - p' a z) * (f z - f a)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _z : V, η * D := Finset.sum_le_sum fun z _ => h2 z
      _ = Fintype.card V * (η * D) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h1 := gain_le_transMap hp' hconn hf x y
  have h2 := abs_le.1 (hlap y)
  have h3 := abs_le.1 (hlap x)
  rw [gain_def] at h1
  rw [gain_def]
  linarith [h2.2, h3.1]

/-- `κ(x, y) d(x, y) = 2 (d(x, y) - T(x, y))`. -/
theorem lly_mul_dist (hp : IsKernel p) (hconn : G.Preconnected) (hw : IsLength G w) (x y : V) :
    lly G p w x y * pathDist G w x y = 2 * (pathDist G w x y - transMap G p w x y) := by
  have h1 := transMap_eq hp hconn hw.symm hw.pos (isCurv_lly hconn hw.symm hw.pos p x y)
  linarith

theorem lly_comm (hconn : G.Preconnected) (hw : IsLength G w) (x y : V) :
    lly G p w x y = lly G p w y x := by
  rcases eq_or_ne x y with hxy | hxy
  · rw [hxy]
  · have hc := pathDist_comm hconn hw.symm hw.pos
    have h1 : IsCurv (pathDist G w) p y x (lly G p w x y * pathDist G w x y) :=
      (isCurv_lly hconn hw.symm hw.pos p x y).symm hc
    have h2 := isCurv_lly hconn hw.symm hw.pos p y x
    have h3 : lly G p w x y * pathDist G w x y = lly G p w y x * pathDist G w y x :=
      IsLeast.unique h1 h2
    rw [hc y x] at h3
    exact mul_right_cancel₀ ((isDist_pathDist hconn hw.pos).pos hw.pos hxy).ne' h3

theorem pathDist_congr (h : ∀ x y, G.Adj x y → w x y = w' x y) :
    pathDist G w = pathDist G w' := by
  funext x y
  unfold pathDist
  exact iInf_congr fun q => le_antisymm (len_mono (fun a b e => (h a b e).le) q)
    (len_mono (fun a b e => (h a b e).ge) q)

end transport

section theoremA

variable {p : (V → V → ℝ) → V → V → ℝ} {w₀ : V → V → ℝ}

/-- The Lin–Lu–Yau curvature has the properties that give existence and uniqueness. -/
theorem isCurvature_lly (hG : G.Connected) (hp : IsLipWalk G p) :
    ∃ C, IsCurvature G (fun w => lly G (p w) w) C := by
  have hconn := hG.preconnected
  obtain ⟨N, hN0, hN⟩ := exists_diam hconn
  refine ⟨4 * N + 2, ⟨by linarith, fun w hw x y _ => lly_comm hconn hw x y, fun w w' h x y _ => ?_,
    fun w hw x y q hq => ?_, fun w hw x y e => ?_, fun w hw B hB x y e => ?_, fun m M hm => ?_⟩⟩
  · -- the curvature depends only on the lengths of the edges
    show lly G (p w) w x y = lly G (p w') w' x y
    have h1 := hp.congr w w' h
    have h2 := pathDist_congr h
    unfold lly
    rw [h1, h2]
  · exact path_rate_paper (κ := lly G (p w) w) (isDist_pathDist hconn hw.pos)
      (isCurv_lly hconn hw.symm hw.pos (p w)) q hq
  · have h1 := lly_le_two_paper hG (hp.kernel w hw) hw.symm hw.pos e.ne
    show lly G (p w) w x y ≤ 4 * N + 2
    linarith
  · have hB0 : 0 ≤ B := (hw.pos x y e).le.trans (hB x y e)
    have h1 := transMap_le_two_mul (hp.kernel w hw) hconn hw.pos (hN w B hw.pos hB0 hB) x y
    have h2 := (isDist_pathDist hconn hw.pos).nonneg hw.pos x y
    show -((4 * N + 2) * B) ≤ lly G (p w) w x y * pathDist G w x y
    rw [lly_mul_dist (hp.kernel w hw) hconn hw x y]
    linarith
  · obtain ⟨L, hL⟩ := hp.lip m M hm
    refine ⟨2 * (N * M / m + (2 * (N * M) / m + Fintype.card V * (L * (N * M)))), ?_⟩
    intro w w' hw hw' hb hb' δ hδ x y e
    have hδ0 : 0 ≤ δ := (abs_nonneg _).trans (hδ x y e)
    have hδ' : ∀ x y, G.Adj x y → |w' x y - w x y| ≤ δ := fun x y e => by
      rw [abs_sub_comm]
      exact hδ x y e
    have hM0 : 0 ≤ M := (hw.pos x y e).le.trans (hb x y e).2
    have hD : ∀ a b, pathDist G w a b ≤ N * M := hN w M hw.pos hM0 fun a b h => (hb a b h).2
    have hD' : ∀ a b, pathDist G w' a b ≤ N * M := hN w' M hw'.pos hM0 fun a b h => (hb' a b h).2
    have hk := hp.kernel w hw
    have hk' := hp.kernel w' hw'
    have hc : 0 ≤ 1 + δ / m := add_nonneg zero_le_one (div_nonneg hδ0 hm.le)
    have hp1 : ∀ a b, |p w a b - p w' a b| ≤ L * δ := hL w w' hw hw' hb hb' δ hδ
    have hp2 : ∀ a b, |p w' a b - p w a b| ≤ L * δ := fun a b => by
      rw [abs_sub_comm]
      exact hp1 a b
    -- the distance, the transport map for fixed `p`, and the dependence on `p`
    have h1 := abs_pathDist_sub_le hconn hm hb hb' hδ0 hδ hD hD' x y
    have h2 : |transMap G (p w) w x y - transMap G (p w) w' x y| ≤ 2 * (N * M) / m * δ :=
      abs_sub_le_of_le_mul hm hδ0
        (transMap_le_mul hk hconn hw.pos hw'.pos hc (hb'.le_mul hm hδ) x y)
        (transMap_le_mul hk hconn hw'.pos hw.pos hc (hb.le_mul hm hδ') x y)
        (transMap_le_two_mul hk hconn hw.pos hD x y)
        (transMap_le_two_mul hk hconn hw'.pos hD' x y)
    have h3 := transMap_le_add hk' hconn hw'.pos hD' hp1 x y
    have h4 := transMap_le_add hk hconn hw'.pos hD' hp2 x y
    have a1 := abs_le.1 h1
    have a2 := abs_le.1 h2
    show |lly G (p w) w x y * pathDist G w x y - lly G (p w') w' x y * pathDist G w' x y| ≤ _
    rw [lly_mul_dist hk hconn hw x y, lly_mul_dist hk' hconn hw' x y]
    have h5 : 2 * (N * M / m + (2 * (N * M) / m + Fintype.card V * (L * (N * M)))) * δ =
        2 * (N * M / m * δ + (2 * (N * M) / m * δ + Fintype.card V * (L * δ * (N * M)))) := by
      ring
    rw [h5]
    exact abs_le.2 ⟨by linarith [a1.1, a2.2], by linarith [a1.2, a2.1]⟩

/-- **Theorem A**, existence and uniqueness, for every random walk whose transition probabilities
`p w` are locally Lipschitz in the lengths `w` (Theorem 3.4). For all initial lengths `w₀` the flow
`w' = -κ w` (1.1) has a solution on `[0, ∞)`, and every solution with the same initial lengths of
the edges agrees with it on the edges. The theorems `no_surgery_..._paper` apply to it. -/
theorem flow_exists_unique_paper (hG : G.Connected) (hp : IsLipWalk G p) (h₀ : IsLength G w₀) :
    ∃ w : ℝ → V → V → ℝ, w 0 = w₀ ∧
      IsFlow G (fun t => lly G (p (w t)) (w t)) w (Set.Ici 0) ∧
      ∀ v : ℝ → V → V → ℝ, IsFlow G (fun t => lly G (p (v t)) (v t)) v (Set.Ici 0) →
        (∀ x y, G.Adj x y → v 0 x y = w₀ x y) →
        ∀ t : ℝ, 0 ≤ t → ∀ x y, G.Adj x y → v t x y = w t x y := by
  obtain ⟨C, hκ⟩ := isCurvature_lly hG hp
  exact hκ.exists_unique hG h₀

/-- **Theorem A**, existence and uniqueness, for the simple random walk on a connected graph with at
least one edge. -/
theorem flow_exists_unique_simple_paper [DecidableRel G.Adj] (hG : G.Connected)
    (hE : ∃ x y, G.Adj x y) (h₀ : IsLength G w₀) :
    ∃ w : ℝ → V → V → ℝ, w 0 = w₀ ∧
      IsFlow G (fun t => lly G (simpleWalk G) (w t)) w (Set.Ici 0) ∧
      ∀ v : ℝ → V → V → ℝ, IsFlow G (fun t => lly G (simpleWalk G) (v t)) v (Set.Ici 0) →
        (∀ x y, G.Adj x y → v 0 x y = w₀ x y) →
        ∀ t : ℝ, 0 ≤ t → ∀ x y, G.Adj x y → v t x y = w t x y :=
  flow_exists_unique_paper (p := fun _ => simpleWalk G) hG
    (isKernel_of_connected hG hE).isLipWalk h₀

end theoremA

end LLYFlow
