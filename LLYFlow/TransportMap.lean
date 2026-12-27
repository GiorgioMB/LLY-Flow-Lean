/-
  The transport map `T` of Lemma 2.3, through Kantorovich's dual problem. `T_w(x, y)` is the largest
  difference between the means of `f` at `y` and at `x`, after one step of the walk of idleness `1/2`,
  over all potentials `f` that change by at most the length of the edge along every edge. For this
  definition all properties of `T` that are needed for the existence and the uniqueness of Einstein
  metrics are elementary. The curvature is `𝒦(x, y) = 2 (d(x, y) - T_w(x, y))`.
-/
module

public import LLYFlow.PathDist

@[expose] public section

set_option linter.unusedSectionVars false

open Filter Topology

namespace LLYFlow

section gain

variable {V : Type*} [Fintype V] {p : V → V → ℝ}

theorem lap_add (f g : V → ℝ) (x : V) :
    lap p (fun s => f s + g s) x = lap p f x + lap p g x := by
  unfold lap
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun y _ => by ring

theorem lap_mul (c : ℝ) (f : V → ℝ) (x : V) : lap p (fun s => c * f s) x = c * lap p f x := by
  unfold lap
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => by ring

theorem lap_eq (hp : IsKernel p) (f : V → ℝ) (x : V) : lap p f x = ∑ z, p x z * f z - f x := by
  have h : ∑ z, p x z * f x = f x := by rw [← Finset.sum_mul, hp.sum_eq_one x, one_mul]
  calc lap p f x = ∑ z, (p x z * f z - p x z * f x) := by
        unfold lap
        exact Finset.sum_congr rfl fun z _ => by ring
    _ = ∑ z, p x z * f z - f x := by rw [Finset.sum_sub_distrib, h]

/-- The mean of `f` at `y` minus the mean of `f` at `x`, after one step of the walk of idleness
`1/2`. -/
noncomputable def gain (p : V → V → ℝ) (f : V → ℝ) (x y : V) : ℝ :=
  mean p (1 / 2) f y - mean p (1 / 2) f x

theorem gain_def (f : V → ℝ) (x y : V) :
    gain p f x y = f y + 1 / 2 * lap p f y - (f x + 1 / 2 * lap p f x) := rfl

theorem gain_add (f g : V → ℝ) (x y : V) :
    gain p (fun s => f s + g s) x y = gain p f x y + gain p g x y := by
  rw [gain_def (fun s => f s + g s) x y, gain_def f x y, gain_def g x y, lap_add f g y,
    lap_add f g x]
  ring

theorem gain_mul (c : ℝ) (f : V → ℝ) (x y : V) :
    gain p (fun s => c * f s) x y = c * gain p f x y := by
  rw [gain_def (fun s => c * f s) x y, gain_def f x y, lap_mul c f y, lap_mul c f x]
  ring

theorem gain_sub_const (f : V → ℝ) (c : ℝ) (x y : V) :
    gain p (fun s => f s - c) x y = gain p f x y := by
  rw [gain_def (fun s => f s - c) x y, gain_def f x y, lap_sub_const f c y, lap_sub_const f c x]
  ring

theorem gain_self (f : V → ℝ) (x : V) : gain p f x x = 0 := sub_self _

theorem gain_comm (f : V → ℝ) (x y : V) : gain p f y x = -gain p f x y := by
  rw [gain_def f y x, gain_def f x y]; ring

theorem gain_trans (f : V → ℝ) (x y z : V) : gain p f x z = gain p f x y + gain p f y z := by
  rw [gain_def f x z, gain_def f x y, gain_def f y z]; ring

theorem gain_zero (x y : V) : gain p (fun _ => 0) x y = 0 := by
  have h : gain p (fun _ => 0 * (0 : ℝ)) x y = 0 * gain p (fun _ => 0) x y :=
    gain_mul 0 (fun _ => 0) x y
  have h1 : (fun _ : V => 0 * (0 : ℝ)) = fun _ => 0 := funext fun _ => zero_mul _
  rw [h1, zero_mul] at h
  exact h

theorem gain_le (hp : IsKernel p) {f : V → ℝ} {B : ℝ} (h : ∀ s, |f s| ≤ B) (x y : V) :
    gain p f x y ≤ 2 * B := by
  have h0 : ∀ s, lap p (fun _ => (0 : ℝ)) s = 0 := fun s => by unfold lap; simp
  have hup : ∀ s, lap p f s ≤ B - f s := fun s => by
    have h1 : lap p f s ≤ lap p (fun _ => (0 : ℝ)) s + (B - f s) := lap_le_add hp fun z => by
      have h2 := (abs_le.1 (h z)).2
      show f z - f s ≤ 0 - 0 + (B - f s)
      linarith
    rw [h0 s] at h1
    linarith
  have hlow : ∀ s, -(B + f s) ≤ lap p f s := fun s => by
    have h1 : lap p (fun _ => (0 : ℝ)) s ≤ lap p f s + (B + f s) := lap_le_add hp fun z => by
      have h2 := (abs_le.1 (h z)).1
      show (0 : ℝ) - 0 ≤ f z - f s + (B + f s)
      linarith
    rw [h0 s] at h1
    linarith
  have h1 := hup y
  have h2 := hlow x
  have h3 := (abs_le.1 (h y)).2
  have h4 := (abs_le.1 (h x)).1
  rw [gain_def]
  linarith

theorem tendsto_gain {f : ℕ → V → ℝ} {g : V → ℝ}
    (h : ∀ s, Tendsto (fun n => f n s) atTop (𝓝 (g s))) (x y : V) :
    Tendsto (fun n => gain p (f n) x y) atTop (𝓝 (gain p g x y)) := by
  have hl : ∀ z, Tendsto (fun n => lap p (f n) z) atTop (𝓝 (lap p g z)) := fun z => by
    unfold lap
    exact tendsto_finsetSum _ fun s _ => ((h s).sub (h z)).const_mul (p z s)
  exact ((h y).add ((hl y).const_mul (1 / 2))).sub ((h x).add ((hl x).const_mul (1 / 2)))

end gain

section potentials

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {u v w w' : V → V → ℝ} {f g : V → ℝ}

theorem edgeLip_zero (hw : ∀ x y, G.Adj x y → 0 ≤ w x y) : EdgeLip G w fun _ => 0 :=
  fun x y e => by
    show |(0 : ℝ) - 0| ≤ w x y
    rw [sub_zero, abs_zero]
    exact hw x y e

theorem EdgeLip.mono (hf : EdgeLip G w f) (h : ∀ x y, G.Adj x y → w x y ≤ w' x y) :
    EdgeLip G w' f := fun x y e => (hf x y e).trans (h x y e)

theorem EdgeLip.add (hf : EdgeLip G u f) (hg : EdgeLip G v g) :
    EdgeLip G (fun x y => u x y + v x y) fun s => f s + g s := fun x y e => by
  have h1 := abs_le.1 (hf x y e)
  have h2 := abs_le.1 (hg x y e)
  show |f x + g x - (f y + g y)| ≤ u x y + v x y
  exact abs_le.2 ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩

theorem EdgeLip.mul {c : ℝ} (hc : 0 ≤ c) (hf : EdgeLip G w f) :
    EdgeLip G (fun x y => c * w x y) fun s => c * f s := fun x y e => by
  show |c * f x - c * f y| ≤ c * w x y
  have h : c * f x - c * f y = c * (f x - f y) := by ring
  rw [h, abs_mul, abs_of_nonneg hc]
  exact mul_le_mul_of_nonneg_left (hf x y e) hc

theorem EdgeLip.sub_const (hf : EdgeLip G w f) (c : ℝ) : EdgeLip G w fun s => f s - c :=
  fun x y e => by
    show |f x - c - (f y - c)| ≤ w x y
    have h : f x - c - (f y - c) = f x - f y := by ring
    rw [h]
    exact hf x y e

theorem EdgeLip.neg (hf : EdgeLip G w f) : EdgeLip G w fun s => -1 * f s := fun x y e => by
  show |-1 * f x - -1 * f y| ≤ w x y
  have h : -1 * f x - -1 * f y = -(f x - f y) := by ring
  rw [h, abs_neg]
  exact hf x y e

/-- Potentials are bounded once they are normalized at one vertex. -/
theorem EdgeLip.bounded (hconn : G.Preconnected) (w : V → V → ℝ) (x : V) :
    ∃ B : ℝ, ∀ f, EdgeLip G w f → ∀ s, |f s - f x| ≤ B := by
  have q : ∀ s, G.Walk x s := fun s => Classical.choice (hconn x s)
  refine ⟨∑ s, |len w (q s)|, fun f hf s => ?_⟩
  calc |f s - f x| = |f x - f s| := abs_sub_comm _ _
    _ ≤ len w (q s) := hf.le_len (q s)
    _ ≤ |len w (q s)| := le_abs_self _
    _ ≤ ∑ s, |len w (q s)| :=
        Finset.single_le_sum (fun s _ => abs_nonneg (len w (q s))) (Finset.mem_univ s)

theorem len_mul (c : ℝ) (w : V → V → ℝ) {x y : V} (q : G.Walk x y) :
    len (fun a b => c * w a b) q = c * len w q := by
  induction q with
  | nil => rw [len_nil, len_nil, mul_zero]
  | cons e q ih => rw [len_cons, len_cons, ih, mul_add]

theorem tendsto_len {u : ℕ → V → V → ℝ}
    (h : ∀ a b, G.Adj a b → Tendsto (fun n => u n a b) atTop (𝓝 (w a b))) {x y : V}
    (q : G.Walk x y) : Tendsto (fun n => len (u n) q) atTop (𝓝 (len w q)) := by
  induction q with
  | nil =>
    simp only [len_nil]
    exact tendsto_const_nhds
  | cons e q ih =>
    simp only [len_cons]
    exact (h _ _ e).add ih

end potentials

section transport

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {p u v w w' : V → V → ℝ} {f : V → ℝ}

/-- The transport map: the greatest `gain` of a potential that is `1`-Lipschitz along the edges. -/
noncomputable def transMap (G : SimpleGraph V) (p w : V → V → ℝ) (x y : V) : ℝ :=
  sSup ((fun f => gain p f x y) '' {f | EdgeLip G w f})

theorem bddAbove_gain (hp : IsKernel p) (hconn : G.Preconnected) (w : V → V → ℝ) (x y : V) :
    BddAbove ((fun f => gain p f x y) '' {f | EdgeLip G w f}) := by
  obtain ⟨B, hB⟩ := EdgeLip.bounded hconn w x
  refine ⟨2 * B, ?_⟩
  rintro _ ⟨f, hf, rfl⟩
  have h := gain_le (f := fun s => f s - f x) hp (hB f hf) x y
  rw [gain_sub_const] at h
  exact h

theorem gain_le_transMap (hp : IsKernel p) (hconn : G.Preconnected) (hf : EdgeLip G w f)
    (x y : V) : gain p f x y ≤ transMap G p w x y :=
  le_csSup (bddAbove_gain hp hconn w x y) ⟨f, hf, rfl⟩

theorem transMap_le (hw : ∀ x y, G.Adj x y → 0 ≤ w x y) {x y : V} {c : ℝ}
    (h : ∀ f, EdgeLip G w f → gain p f x y ≤ c) : transMap G p w x y ≤ c := by
  refine csSup_le ⟨_, ⟨fun _ => 0, edgeLip_zero hw, rfl⟩⟩ ?_
  rintro _ ⟨f, hf, rfl⟩
  exact h f hf

theorem transMap_congr (h : ∀ x y, G.Adj x y → w x y = w' x y) (x y : V) :
    transMap G p w x y = transMap G p w' x y := by
  have hset : {f | EdgeLip G w f} = {f | EdgeLip G w' f} := Set.ext fun f =>
    ⟨fun hf => EdgeLip.mono hf fun a b e => (h a b e).le,
      fun hf => EdgeLip.mono hf fun a b e => (h a b e).ge⟩
  unfold transMap
  rw [hset]

theorem transMap_nonneg (hp : IsKernel p) (hconn : G.Preconnected)
    (hw : ∀ x y, G.Adj x y → 0 ≤ w x y) (x y : V) : 0 ≤ transMap G p w x y := by
  have h := gain_le_transMap hp hconn (edgeLip_zero hw) x y
  rwa [gain_zero] at h

theorem transMap_mono (hp : IsKernel p) (hconn : G.Preconnected)
    (hw : ∀ x y, G.Adj x y → 0 ≤ w x y) (h : ∀ x y, G.Adj x y → w x y ≤ w' x y) (x y : V) :
    transMap G p w x y ≤ transMap G p w' x y :=
  transMap_le hw fun _ hf => gain_le_transMap hp hconn (hf.mono h) x y

/-- The transport map is superadditive. -/
theorem transMap_add (hp : IsKernel p) (hconn : G.Preconnected)
    (hu : ∀ x y, G.Adj x y → 0 ≤ u x y) (hv : ∀ x y, G.Adj x y → 0 ≤ v x y) (x y : V) :
    transMap G p u x y + transMap G p v x y ≤ transMap G p (fun a b => u a b + v a b) x y := by
  have h1 : transMap G p u x y ≤
      transMap G p (fun a b => u a b + v a b) x y - transMap G p v x y :=
    transMap_le hu fun f hf => by
      have h2 : transMap G p v x y ≤
          transMap G p (fun a b => u a b + v a b) x y - gain p f x y :=
        transMap_le hv fun g hg => by
          have h3 := gain_le_transMap hp hconn (hf.add hg) x y
          rw [gain_add] at h3
          linarith
      linarith
  linarith

/-- The transport map is homogeneous. -/
theorem transMap_smul (hp : IsKernel p) (hconn : G.Preconnected)
    (hw : ∀ x y, G.Adj x y → 0 ≤ w x y) {c : ℝ} (hc : 0 ≤ c) (x y : V) :
    transMap G p (fun a b => c * w a b) x y = c * transMap G p w x y := by
  have hcw : ∀ a b, G.Adj a b → 0 ≤ c * w a b := fun a b e => mul_nonneg hc (hw a b e)
  rcases hc.eq_or_lt with h0 | h0
  · -- for `c = 0` all potentials are constant
    subst h0
    rw [zero_mul]
    refine le_antisymm (transMap_le hcw fun f hf => ?_) (transMap_nonneg hp hconn hcw x y)
    have hB : ∀ s, |f s - f x| ≤ 0 := fun s => by
      have q : G.Walk x s := Classical.choice (hconn x s)
      have h1 := hf.le_len q
      rw [len_mul, zero_mul, abs_sub_comm] at h1
      exact h1
    have h2 := gain_le (f := fun s => f s - f x) hp hB x y
    rw [gain_sub_const, mul_zero] at h2
    exact h2
  · refine le_antisymm (transMap_le hcw fun f hf => ?_) ?_
    · have h1 : EdgeLip G w fun s => c⁻¹ * f s :=
        (hf.mul (inv_nonneg.2 hc)).mono fun a b _ => by
          show c⁻¹ * (c * w a b) ≤ w a b
          rw [inv_mul_cancel_left₀ h0.ne']
      have h2 := mul_le_mul_of_nonneg_left (gain_le_transMap hp hconn h1 x y) hc
      rw [gain_mul, mul_inv_cancel_left₀ h0.ne'] at h2
      exact h2
    · have h1 : transMap G p w x y ≤ transMap G p (fun a b => c * w a b) x y / c :=
        transMap_le hw fun f hf => by
          have h2 := gain_le_transMap hp hconn (hf.mul hc) x y
          rw [gain_mul] at h2
          rw [le_div_iff₀ h0, mul_comm]
          exact h2
      rw [le_div_iff₀ h0, mul_comm] at h1
      exact h1

theorem transMap_self (hp : IsKernel p) (hconn : G.Preconnected)
    (hw : ∀ x y, G.Adj x y → 0 ≤ w x y) (x : V) : transMap G p w x x = 0 :=
  le_antisymm (transMap_le hw fun f _ => (gain_self f x).le) (transMap_nonneg hp hconn hw x x)

theorem transMap_comm (hp : IsKernel p) (hconn : G.Preconnected)
    (hw : ∀ x y, G.Adj x y → 0 ≤ w x y) (x y : V) :
    transMap G p w x y = transMap G p w y x := by
  have key : ∀ a b, transMap G p w a b ≤ transMap G p w b a := fun a b =>
    transMap_le hw fun f hf => by
      have h := gain_le_transMap hp hconn hf.neg b a
      rw [gain_mul, gain_comm] at h
      linarith
  exact le_antisymm (key x y) (key y x)

theorem transMap_triangle (hp : IsKernel p) (hconn : G.Preconnected)
    (hw : ∀ x y, G.Adj x y → 0 ≤ w x y) (x y z : V) :
    transMap G p w x z ≤ transMap G p w x y + transMap G p w y z :=
  transMap_le hw fun f hf => by
    have h1 := gain_le_transMap hp hconn hf x y
    have h2 := gain_le_transMap hp hconn hf y z
    rw [gain_trans f x y z]
    linarith

/-- The transport map is upper semicontinuous along sequences. -/
theorem transMap_usc (hp : IsKernel p) (hconn : G.Preconnected) {u : ℕ → V → V → ℝ} {c : ℕ → ℝ}
    {γ : ℝ} (hu0 : ∀ n x y, G.Adj x y → 0 ≤ u n x y)
    (hu : ∀ a b, G.Adj a b → Tendsto (fun n => u n a b) atTop (𝓝 (w a b)))
    (hc : Tendsto c atTop (𝓝 γ)) {x y : V} (h : ∀ n, c n ≤ transMap G p (u n) x y) :
    γ ≤ transMap G p w x y := by
  -- almost optimal potentials, normalized at `x`
  have h1 : ∀ n : ℕ, ∃ f, EdgeLip G (u n) f ∧ f x = 0 ∧
      c n - 1 / ((n : ℝ) + 1) ≤ gain p f x y := fun n => by
    have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hne : ((fun f => gain p f x y) '' {f | EdgeLip G (u n) f}).Nonempty :=
      ⟨_, ⟨fun _ => 0, edgeLip_zero (hu0 n), rfl⟩⟩
    have hlt : c n - 1 / ((n : ℝ) + 1) <
        sSup ((fun f => gain p f x y) '' {f | EdgeLip G (u n) f}) := by
      have h2 : c n ≤ sSup ((fun f => gain p f x y) '' {f | EdgeLip G (u n) f}) := h n
      linarith
    obtain ⟨_, ⟨f, hf, rfl⟩, hlt'⟩ := exists_lt_of_lt_csSup hne hlt
    have hf' : EdgeLip G (u n) f := hf
    refine ⟨fun s => f s - f x, hf'.sub_const (f x), sub_self _, ?_⟩
    rw [gain_sub_const]
    exact hlt'.le
  choose f hf hfx hfc using h1
  -- they stay in a compact box
  have q : ∀ s, G.Walk x s := fun s => Classical.choice (hconn x s)
  have hlen : ∀ s, ∃ B, ∀ n, len (u n) (q s) ≤ B := fun s => by
    obtain ⟨B, hB⟩ := (tendsto_len hu (q s)).bddAbove_range
    exact ⟨B, fun n => hB ⟨n, rfl⟩⟩
  choose B hB using hlen
  have hbox : ∀ n s, f n s ∈ Set.Icc (-B s) (B s) := fun n s => by
    have h2 := (hf n).le_len (q s)
    rw [hfx n, zero_sub, abs_neg] at h2
    exact abs_le.1 (h2.trans (hB s n))
  obtain ⟨g, -, φ, hφ, hlim⟩ :=
    (isCompact_univ_pi fun s => isCompact_Icc (a := -B s) (b := B s)).tendsto_subseq
      (x := f) fun n => Set.mem_univ_pi.2 (hbox n)
  have hg : ∀ s, Tendsto (fun n => f (φ n) s) atTop (𝓝 (g s)) := tendsto_pi_nhds.1 hlim
  -- and the limit of a subsequence is a potential for `w`
  have hgL : EdgeLip G w g := fun a b e => by
    have h2 : Tendsto (fun n => |f (φ n) a - f (φ n) b|) atTop (𝓝 |g a - g b|) :=
      ((hg a).sub (hg b)).abs
    have h3 : Tendsto (fun n => u (φ n) a b) atTop (𝓝 (w a b)) :=
      (hu a b e).comp hφ.tendsto_atTop
    exact le_of_tendsto_of_tendsto' h2 h3 fun n => hf (φ n) a b e
  have h4 : Tendsto (fun n => gain p (f (φ n)) x y) atTop (𝓝 (gain p g x y)) :=
    tendsto_gain hg x y
  have h5 : Tendsto (fun n => c (φ n) - 1 / ((φ n : ℝ) + 1)) atTop (𝓝 (γ - 0)) :=
    (hc.comp hφ.tendsto_atTop).sub
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
  have h6 := le_of_tendsto_of_tendsto' h5 h4 fun n => hfc (φ n)
  rw [sub_zero] at h6
  exact h6.trans (gain_le_transMap hp hconn hgL x y)

end transport

end LLYFlow
