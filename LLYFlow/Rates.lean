/-
  Rates of convergence where the flow is linear: Corollary E (a) and (b).

  Let `u` be an Einstein metric at which the curvature is given by the tree formula, `K = -R_G`.
  Then `z = e^{κ t} w` solves `z' = (R_G + κ) z`. The matrix `R_G` is symmetric, so the component of
  `z` along `u` does not change, and the square of the norm of the rest decays with the rate `2 γ`,
  where `γ` is the spectral gap of `R_G` at `u`. The gap is positive, because
  `⟨y, -R_G y⟩ - κ ⟨y, y⟩ = ∑ₓ (2 / dₓ) (Sₓ(y² / u) Sₓ(u) - Sₓ(y)²)`, and by the Cauchy–Schwarz
  inequality this vanishes only for multiples of `u`.
-/
module

public import LLYFlow.Balanced
public import LLYFlow.FlowExamples

@[expose] public section

set_option linter.unusedSectionVars false

open Filter Topology

namespace LLYFlow

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

section forms

variable {f g u y : V → V → ℝ} {κ : ℝ}

/-- The inner product of two functions on the edges. Every edge is counted twice. -/
noncomputable def edgeInner (G : SimpleGraph V) [DecidableRel G.Adj] (f g : V → V → ℝ) : ℝ :=
  ∑ x, ∑ z ∈ G.neighborFinset x, f x z * g x z

theorem edgeInner_congr {f' g' : V → V → ℝ} (hf : ∀ a b, G.Adj a b → f a b = f' a b)
    (hg : ∀ a b, G.Adj a b → g a b = g' a b) : edgeInner G f g = edgeInner G f' g' := by
  unfold edgeInner
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z hz => ?_
  have h : G.Adj x z := (G.mem_neighborFinset x z).1 hz
  rw [hf x z h, hg x z h]

theorem edgeInner_comm (f g : V → V → ℝ) : edgeInner G f g = edgeInner G g f := by
  unfold edgeInner
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => mul_comm _ _

/-- `⟨a f - b g, h⟩ = a ⟨f, h⟩ - b ⟨g, h⟩`. -/
theorem edgeInner_lin (a b : ℝ) (f g h : V → V → ℝ) :
    edgeInner G (fun x z => a * f x z - b * g x z) h =
      a * edgeInner G f h - b * edgeInner G g h := by
  unfold edgeInner
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  show (a * f x z - b * g x z) * h x z = a * (f x z * h x z) - b * (g x z * h x z)
  ring

theorem edgeInner_nonneg (hf : ∀ a b, G.Adj a b → 0 ≤ f a b) (hg : ∀ a b, G.Adj a b → 0 ≤ g a b) :
    0 ≤ edgeInner G f g := by
  unfold edgeInner
  refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun z hz => ?_
  have h : G.Adj x z := (G.mem_neighborFinset x z).1 hz
  exact mul_nonneg (hf x z h) (hg x z h)

/-- The square of the value at an edge is at most the square of the norm. -/
theorem mul_self_le_edgeInner (y : V → V → ℝ) {a b : V} (e : G.Adj a b) :
    y a b * y a b ≤ edgeInner G y y := by
  have h1 : y a b * y a b ≤ ∑ z ∈ G.neighborFinset a, y a z * y a z :=
    Finset.single_le_sum (f := fun z => y a z * y a z) (fun z _ => mul_self_nonneg (y a z))
      ((G.mem_neighborFinset a b).2 e)
  have h2 : ∑ z ∈ G.neighborFinset a, y a z * y a z ≤
      ∑ x, ∑ z ∈ G.neighborFinset x, y x z * y x z :=
    Finset.single_le_sum (f := fun x => ∑ z ∈ G.neighborFinset x, y x z * y x z)
      (fun x _ => Finset.sum_nonneg fun z _ => mul_self_nonneg (y x z)) (Finset.mem_univ a)
  exact h1.trans h2

/-- The inner product of two positive functions is positive. -/
theorem edgeInner_pos (hE : ∃ x y, G.Adj x y) (hf : ∀ a b, G.Adj a b → 0 < f a b)
    (hg : ∀ a b, G.Adj a b → 0 < g a b) : 0 < edgeInner G f g := by
  obtain ⟨a, b, e⟩ := hE
  have hN : ∀ x, ∀ z ∈ G.neighborFinset x, 0 ≤ f x z * g x z := fun x z hz =>
    have h := (G.mem_neighborFinset x z).1 hz
    (mul_pos (hf x z h) (hg x z h)).le
  have h1 : f a b * g a b ≤ ∑ z ∈ G.neighborFinset a, f a z * g a z :=
    Finset.single_le_sum (f := fun z => f a z * g a z) (hN a) ((G.mem_neighborFinset a b).2 e)
  have h2 : ∑ z ∈ G.neighborFinset a, f a z * g a z ≤
      ∑ x, ∑ z ∈ G.neighborFinset x, f x z * g x z :=
    Finset.single_le_sum (f := fun x => ∑ z ∈ G.neighborFinset x, f x z * g x z)
      (fun x _ => Finset.sum_nonneg (hN x)) (Finset.mem_univ a)
  exact (mul_pos (hf a b e) (hg a b e)).trans_le (h1.trans h2)

theorem sum_neighbors_swap (F : V → V → ℝ) :
    ∑ x, ∑ z ∈ G.neighborFinset x, F x z = ∑ x, ∑ z ∈ G.neighborFinset x, F z x :=
  Finset.sum_comm' fun x z => by
    rw [G.mem_neighborFinset, G.mem_neighborFinset]
    exact ⟨fun h => ⟨h.2.symm, Finset.mem_univ z⟩, fun h => ⟨Finset.mem_univ x, h.1.symm⟩⟩

/-- The quadratic form of `-R_G`, vertex by vertex. -/
theorem edgeInner_treeRate (hf : ∀ a b, f a b = f b a) (hg : ∀ a b, g a b = g b a) :
    edgeInner G f (treeRate G g) = ∑ x, 2 / (G.degree x : ℝ) *
      (2 * ∑ z ∈ G.neighborFinset x, f x z * g x z - starLen G f x * starLen G g x) := by
  obtain ⟨A, hA⟩ : ∃ A : V → V → ℝ, ∀ x z,
      A x z = f x z * ((2 * g x z - starLen G g x) / (G.degree x : ℝ)) := ⟨_, fun _ _ => rfl⟩
  have h1 : edgeInner G f (treeRate G g) =
      ∑ x, ∑ z ∈ G.neighborFinset x, (A x z + A z x) := by
    unfold edgeInner
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => ?_
    rw [hA x z, hA z x, hf z x, hg z x]
    unfold treeRate
    ring
  have h2 : ∑ x, ∑ z ∈ G.neighborFinset x, (A x z + A z x) =
      2 * ∑ x, ∑ z ∈ G.neighborFinset x, A x z := by
    simp only [Finset.sum_add_distrib]
    rw [← sum_neighbors_swap (G := G) A]
    ring
  have h3 : ∀ x, ∑ z ∈ G.neighborFinset x, A x z =
      (2 * ∑ z ∈ G.neighborFinset x, f x z * g x z - starLen G f x * starLen G g x) /
        (G.degree x : ℝ) := fun x => by
    have h4 : ∑ z ∈ G.neighborFinset x, A x z = ∑ z ∈ G.neighborFinset x,
        (2 * (f x z * g x z) - f x z * starLen G g x) / (G.degree x : ℝ) :=
      Finset.sum_congr rfl fun z _ => by
        rw [hA x z]
        ring
    have h5 : starLen G f x = ∑ z ∈ G.neighborFinset x, f x z := rfl
    rw [h4, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← h5]
  rw [h1, h2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [h3 x]
  ring

/-- `R_G` is symmetric. -/
theorem edgeInner_treeRate_comm (hf : ∀ a b, f a b = f b a) (hg : ∀ a b, g a b = g b a) :
    edgeInner G f (treeRate G g) = edgeInner G g (treeRate G f) := by
  rw [edgeInner_treeRate hf hg, edgeInner_treeRate hg hf]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h : ∑ z ∈ G.neighborFinset x, f x z * g x z = ∑ z ∈ G.neighborFinset x, g x z * f x z :=
    Finset.sum_congr rfl fun z _ => mul_comm _ _
  rw [h, mul_comm (starLen G f x)]

/-- `τ(a f - b g) = a τ(f) - b τ(g)`. -/
theorem treeRate_lin (a b : ℝ) (f g : V → V → ℝ) (x z : V) :
    treeRate G (fun x z => a * f x z - b * g x z) x z =
      a * treeRate G f x z - b * treeRate G g x z := by
  have h : ∀ x, starLen G (fun x z => a * f x z - b * g x z) x =
      a * starLen G f x - b * starLen G g x := fun x => by
    unfold starLen
    rw [Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
  have h1 : treeRate G (fun x z => a * f x z - b * g x z) x z =
      (2 * (a * f x z - b * g x z) - starLen G (fun x z => a * f x z - b * g x z) x) /
        (G.degree x : ℝ) +
      (2 * (a * f x z - b * g x z) - starLen G (fun x z => a * f x z - b * g x z) z) /
        (G.degree z : ℝ) := rfl
  rw [h1, h x, h z]
  unfold treeRate
  ring

theorem treeRate_congr (h : ∀ a b, G.Adj a b → f a b = g a b) {x z : V} (e : G.Adj x z) :
    treeRate G f x z = treeRate G g x z := by
  have h1 : ∀ x, starLen G f x = starLen G g x := fun x => by
    unfold starLen
    exact Finset.sum_congr rfl fun v hv => h x v ((G.mem_neighborFinset x v).1 hv)
  unfold treeRate
  rw [h1 x, h1 z, h x z e]

end forms

section gap

variable {u y : V → V → ℝ} {κ γ : ℝ}

/-- `γ` is a spectral gap of `R_G` at `u`: on the orthogonal complement of `u` the quadratic form of
`-R_G` is at least `κ + γ`. If `u` is a positive eigenvector, `-R_G u = κ u`, then `-κ = λ₁(R_G)`,
and by the variational principle the largest gap is `λ₁(R_G) - λ₂(R_G)`. -/
def IsGap (G : SimpleGraph V) [DecidableRel G.Adj] (u : V → V → ℝ) (κ γ : ℝ) : Prop :=
  ∀ y : V → V → ℝ, (∀ a b, y a b = y b a) → edgeInner G y u = 0 →
    (κ + γ) * edgeInner G y y ≤ edgeInner G y (treeRate G y)

/-- The difference of the two quadratic forms, for a positive eigenvector `u`. -/
theorem form_eq (hs : ∀ a b, u a b = u b a) (h0 : ∀ a b, G.Adj a b → 0 < u a b)
    (hu : ∀ a b, G.Adj a b → treeRate G u a b = κ * u a b) (hy : ∀ a b, y a b = y b a) :
    edgeInner G y (treeRate G y) - κ * edgeInner G y y = ∑ x, 2 / (G.degree x : ℝ) *
      (starLen G (fun a b => y a b * y a b / u a b) x * starLen G u x -
        starLen G y x * starLen G y x) := by
  obtain ⟨F, hF⟩ : ∃ F : V → V → ℝ, ∀ a b, F a b = y a b * y a b / u a b := ⟨_, fun _ _ => rfl⟩
  have hFs : ∀ a b, F a b = F b a := fun a b => by rw [hF a b, hF b a, hy a b, hs a b]
  have h1 : κ * edgeInner G y y = edgeInner G F (treeRate G u) := by
    unfold edgeInner
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z hz => ?_
    have e : G.Adj x z := (G.mem_neighborFinset x z).1 hz
    rw [hu x z e, hF x z]
    have h2 : y x z * y x z / u x z * (κ * u x z) = κ * (y x z * y x z / u x z * u x z) := by ring
    rw [h2, div_mul_cancel₀ _ (h0 x z e).ne']
  have h3 : (fun a b => y a b * y a b / u a b) = F :=
    funext fun a => funext fun b => (hF a b).symm
  rw [h1, edgeInner_treeRate hy hy, edgeInner_treeRate hFs hs, ← Finset.sum_sub_distrib, h3]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h4 : ∑ z ∈ G.neighborFinset x, F x z * u x z =
      ∑ z ∈ G.neighborFinset x, y x z * y x z := Finset.sum_congr rfl fun z hz => by
    have e : G.Adj x z := (G.mem_neighborFinset x z).1 hz
    rw [hF x z, div_mul_cancel₀ _ (h0 x z e).ne']
  rw [h4]
  ring

/-- The Cauchy–Schwarz inequality at a vertex, with the case of equality. -/
theorem star_cauchy (h0 : ∀ a b, G.Adj a b → 0 < u a b) (y : V → V → ℝ) (x : V) :
    0 ≤ starLen G (fun a b => y a b * y a b / u a b) x * starLen G u x -
        starLen G y x * starLen G y x ∧
      (starLen G (fun a b => y a b * y a b / u a b) x * starLen G u x -
        starLen G y x * starLen G y x = 0 → ∃ h : ℝ, ∀ z, G.Adj x z → y x z = h * u x z) := by
  rcases (G.neighborFinset x).eq_empty_or_nonempty with hN | ⟨z₀, hz₀⟩
  · have h1 : ∀ f : V → V → ℝ, starLen G f x = 0 := fun f => by
      unfold starLen
      rw [hN, Finset.sum_empty]
    rw [h1, h1, h1]
    refine ⟨by norm_num, fun _ => ⟨0, fun z e => ?_⟩⟩
    have h2 := (G.mem_neighborFinset x z).2 e
    rw [hN] at h2
    exact absurd h2 (Finset.notMem_empty z)
  · have hpos : ∀ z ∈ G.neighborFinset x, 0 < u x z := fun z hz =>
      h0 x z ((G.mem_neighborFinset x z).1 hz)
    have hS : 0 < starLen G u x := by
      unfold starLen
      exact Finset.sum_pos hpos ⟨z₀, hz₀⟩
    obtain ⟨h, hh⟩ : ∃ h : ℝ, h = starLen G y x / starLen G u x := ⟨_, rfl⟩
    have hhS : h * starLen G u x = starLen G y x := by
      rw [hh]
      exact div_mul_cancel₀ _ hS.ne'
    -- the sum of the squares `(y - h u)² / u`
    have h1 : ∑ z ∈ G.neighborFinset x, (y x z - h * u x z) * (y x z - h * u x z) / u x z =
        starLen G (fun a b => y a b * y a b / u a b) x - h * starLen G y x := by
      have h2 : ∑ z ∈ G.neighborFinset x, (y x z - h * u x z) * (y x z - h * u x z) / u x z =
          ∑ z ∈ G.neighborFinset x,
            (y x z * y x z / u x z - 2 * h * y x z + h * h * u x z) :=
        Finset.sum_congr rfl fun z hz => by
          have h3 : u x z / u x z = 1 := div_self (hpos z hz).ne'
          calc (y x z - h * u x z) * (y x z - h * u x z) / u x z
              = y x z * y x z / u x z - 2 * h * y x z * (u x z / u x z) +
                  h * h * u x z * (u x z / u x z) := by ring
            _ = y x z * y x z / u x z - 2 * h * y x z + h * h * u x z := by
                rw [h3, mul_one, mul_one]
      have h4 : ∑ z ∈ G.neighborFinset x, y x z = starLen G y x := rfl
      have h5 : ∑ z ∈ G.neighborFinset x, u x z = starLen G u x := rfl
      have h6 : ∑ z ∈ G.neighborFinset x, y x z * y x z / u x z =
          starLen G (fun a b => y a b * y a b / u a b) x := rfl
      rw [h2, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        h4, h5, h6, mul_assoc h h, hhS]
      ring
    have h2 : ∀ z ∈ G.neighborFinset x,
        0 ≤ (y x z - h * u x z) * (y x z - h * u x z) / u x z := fun z hz =>
      div_nonneg (mul_self_nonneg _) (hpos z hz).le
    have h3 : starLen G (fun a b => y a b * y a b / u a b) x * starLen G u x -
        starLen G y x * starLen G y x = starLen G u x *
          ∑ z ∈ G.neighborFinset x, (y x z - h * u x z) * (y x z - h * u x z) / u x z := by
      rw [h1, ← hhS]
      ring
    refine ⟨?_, fun h4 => ⟨h, fun z e => ?_⟩⟩
    · rw [h3]
      exact mul_nonneg hS.le (Finset.sum_nonneg h2)
    · rw [h3] at h4
      have h5 := (mul_eq_zero.1 h4).resolve_left hS.ne'
      have hz : z ∈ G.neighborFinset x := (G.mem_neighborFinset x z).2 e
      have h6 := (Finset.sum_eq_zero_iff_of_nonneg h2).1 h5 z hz
      rcases div_eq_zero_iff.1 h6 with h7 | h7
      · have h8 := mul_self_eq_zero.1 h7
        linarith
      · exact absurd h7 (hpos z hz).ne'

/-- `⟨y, -R_G y⟩ ≥ κ ⟨y, y⟩`, and equality holds only for multiples of `u`. -/
theorem form_nonneg (hG : G.Connected) (hs : ∀ a b, u a b = u b a)
    (h0 : ∀ a b, G.Adj a b → 0 < u a b) (hu : ∀ a b, G.Adj a b → treeRate G u a b = κ * u a b)
    (hy : ∀ a b, y a b = y b a) :
    κ * edgeInner G y y ≤ edgeInner G y (treeRate G y) ∧
      (edgeInner G y (treeRate G y) ≤ κ * edgeInner G y y →
        ∃ h : ℝ, ∀ a b, G.Adj a b → y a b = h * u a b) := by
  have h1 := form_eq hs h0 hu hy
  have h2 : ∀ x ∈ Finset.univ, 0 ≤ 2 / (G.degree x : ℝ) *
      (starLen G (fun a b => y a b * y a b / u a b) x * starLen G u x -
        starLen G y x * starLen G y x) := fun x _ =>
    mul_nonneg (div_nonneg zero_le_two (Nat.cast_nonneg _)) (star_cauchy h0 y x).1
  refine ⟨by linarith [Finset.sum_nonneg h2], fun h3 => ?_⟩
  have h4 : ∑ x, 2 / (G.degree x : ℝ) *
      (starLen G (fun a b => y a b * y a b / u a b) x * starLen G u x -
        starLen G y x * starLen G y x) = 0 :=
    le_antisymm (by linarith) (Finset.sum_nonneg h2)
  -- at every vertex `y` is a multiple of `u`, and at adjacent vertices with the same factor
  have h5 : ∀ x, ∃ h : ℝ, ∀ z, G.Adj x z → y x z = h * u x z := fun x => by
    rcases (G.neighborFinset x).eq_empty_or_nonempty with hN | ⟨z₀, hz₀⟩
    · refine ⟨0, fun z e => ?_⟩
      have h6 := (G.mem_neighborFinset x z).2 e
      rw [hN] at h6
      exact absurd h6 (Finset.notMem_empty z)
    · have h6 := (Finset.sum_eq_zero_iff_of_nonneg h2).1 h4 x (Finset.mem_univ x)
      have h7 : 0 < (G.degree x : ℝ) := by
        rw [← G.card_neighborFinset_eq_degree x]
        exact Nat.cast_pos.2 (Finset.card_pos.2 ⟨z₀, hz₀⟩)
      exact (star_cauchy h0 y x).2 ((mul_eq_zero.1 h6).resolve_left (div_pos two_pos h7).ne')
  choose h hh using h5
  have h6 : ∀ a b, G.Adj a b → h a = h b := fun a b e => by
    have h7 := hh a b e
    rw [hy a b, hh b a e.symm, hs b a] at h7
    exact (mul_right_cancel₀ (h0 a b e).ne' h7).symm
  have h7 : ∀ a b, G.Walk a b → h a = h b := fun a b q => by
    induction q with
    | nil => rfl
    | cons e q ih => exact (h6 _ _ e).trans ih
  obtain ⟨o⟩ := hG.nonempty
  refine ⟨h o, fun a b e => ?_⟩
  obtain ⟨q⟩ := hG.preconnected o a
  rw [h7 o a q]
  exact hh a b e

end gap

section compactness

variable {u : V → V → ℝ} {κ : ℝ}

theorem tendsto_edgeInner {f g : ℕ → V → V → ℝ} {f' g' : V → V → ℝ}
    (hf : ∀ a b, Tendsto (fun n => f n a b) atTop (𝓝 (f' a b)))
    (hg : ∀ a b, Tendsto (fun n => g n a b) atTop (𝓝 (g' a b))) :
    Tendsto (fun n => edgeInner G (f n) (g n)) atTop (𝓝 (edgeInner G f' g')) := by
  unfold edgeInner
  exact tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun b _ => (hf a b).mul (hg a b)

theorem tendsto_treeRate {f : ℕ → V → V → ℝ} {f' : V → V → ℝ}
    (hf : ∀ a b, Tendsto (fun n => f n a b) atTop (𝓝 (f' a b))) (a b : V) :
    Tendsto (fun n => treeRate G (f n) a b) atTop (𝓝 (treeRate G f' a b)) := by
  have h : ∀ x, Tendsto (fun n => starLen G (f n) x) atTop (𝓝 (starLen G f' x)) := fun x => by
    unfold starLen
    exact tendsto_finsetSum _ fun v _ => hf x v
  unfold treeRate
  exact ((((hf a b).const_mul 2).sub (h a)).div_const _).add
    ((((hf a b).const_mul 2).sub (h b)).div_const _)

/-- A function on the edges, scaled, and zero off the edges. -/
noncomputable def cutScale (G : SimpleGraph V) [DecidableRel G.Adj] (s : ℝ) (y : V → V → ℝ)
    (a b : V) : ℝ :=
  if G.Adj a b then s * y a b else 0

theorem cutScale_adj (s : ℝ) (y : V → V → ℝ) {a b : V} (e : G.Adj a b) :
    cutScale G s y a b = s * y a b := by
  unfold cutScale
  exact ite_eq_left e

theorem cutScale_not (s : ℝ) (y : V → V → ℝ) {a b : V} (e : ¬G.Adj a b) :
    cutScale G s y a b = 0 := by
  unfold cutScale
  exact ite_eq_right e

/-- The spectral gap at a positive eigenvector is positive. -/
theorem exists_gap (hG : G.Connected) (hE : ∃ x y, G.Adj x y) (hs : ∀ a b, u a b = u b a)
    (h0 : ∀ a b, G.Adj a b → 0 < u a b)
    (hu : ∀ a b, G.Adj a b → treeRate G u a b = κ * u a b) :
    ∃ γ : ℝ, 0 < γ ∧ IsGap G u κ γ := by
  by_contra hcon
  -- otherwise there are normalized functions `v n`, orthogonal to `u`, with forms close to `κ`
  have h1 : ∀ n : ℕ, ∃ v : V → V → ℝ, (∀ a b, v a b = v b a) ∧ (∀ a b, |v a b| ≤ 1) ∧
      edgeInner G v u = 0 ∧ edgeInner G v v = 1 ∧
      edgeInner G v (treeRate G v) ≤ κ + 1 / ((n : ℝ) + 1) := fun n => by
    have hn' : (0 : ℝ) < 1 / ((n : ℝ) + 1) := one_div_pos.2 (by positivity)
    obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 1 / ((n : ℝ) + 1) := ⟨_, rfl⟩
    rw [← hc] at hn' ⊢
    have h2 : ¬IsGap G u κ c := fun h => hcon ⟨c, hn', h⟩
    obtain ⟨y, hy, hyu, hlt⟩ : ∃ y : V → V → ℝ, (∀ a b, y a b = y b a) ∧ edgeInner G y u = 0 ∧
        edgeInner G y (treeRate G y) < (κ + c) * edgeInner G y y := by
      by_contra h3
      refine h2 fun y hy hyu => ?_
      by_contra h4
      exact h3 ⟨y, hy, hyu, not_le.1 h4⟩
    have h3 := (form_nonneg hG hs h0 hu hy).1
    obtain ⟨N, hN⟩ : ∃ N : ℝ, N = edgeInner G y y := ⟨_, rfl⟩
    rw [← hN] at hlt h3
    have hN0 : 0 < N := by
      have h4 : (κ + c) * N = κ * N + c * N := by ring
      by_contra h5
      have h6 := mul_nonneg hn'.le (sub_nonneg.2 (not_lt.1 h5))
      linarith
    obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = (Real.sqrt N)⁻¹ := ⟨_, rfl⟩
    have hsN : s * s * N = 1 := by
      rw [hsdef, ← mul_inv, Real.mul_self_sqrt hN0.le, inv_mul_cancel₀ hN0.ne']
    have hv : ∀ a b, G.Adj a b → cutScale G s y a b = s * y a b := fun a b e => cutScale_adj s y e
    have hvv : edgeInner G (cutScale G s y) (cutScale G s y) = 1 := by
      rw [edgeInner_congr hv hv]
      have h4 : edgeInner G (fun a b => s * y a b) (fun a b => s * y a b) =
          s * s * edgeInner G y y := by
        unfold edgeInner
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        show s * y x z * (s * y x z) = s * s * (y x z * y x z)
        ring
      rw [h4, ← hN, hsN]
    refine ⟨cutScale G s y, fun a b => ?_, fun a b => ?_, ?_, hvv, ?_⟩
    · by_cases e : G.Adj a b
      · rw [hv a b e, hv b a e.symm, hy a b]
      · rw [cutScale_not s y e, cutScale_not s y fun e' => e e'.symm]
    · by_cases e : G.Adj a b
      · have h4 := mul_self_le_edgeInner (cutScale G s y) e
        rw [hvv] at h4
        exact abs_le_of_sq_le_sq (by rw [one_pow, sq]; exact h4) zero_le_one
      · rw [cutScale_not s y e, abs_zero]
        exact zero_le_one
    · rw [edgeInner_congr (g' := u) hv fun _ _ _ => rfl]
      have h4 := edgeInner_lin (G := G) s 0 y y u
      have h5 : edgeInner G (fun a b => s * y a b - 0 * y a b) u =
          edgeInner G (fun a b => s * y a b) u :=
        edgeInner_congr (fun a b _ => by
          show s * y a b - 0 * y a b = s * y a b
          ring) fun _ _ _ => rfl
      rw [h5, hyu] at h4
      rw [h4]
      ring
    · have h4 : edgeInner G (cutScale G s y) (treeRate G (cutScale G s y)) =
          s * s * edgeInner G y (treeRate G y) := by
        have h5 : ∀ a b, G.Adj a b → treeRate G (cutScale G s y) a b = s * treeRate G y a b :=
          fun a b e => by
            have h6 : treeRate G (fun a b => s * y a b - 0 * y a b) a b = s * treeRate G y a b := by
              rw [treeRate_lin]
              ring
            rw [← h6]
            exact treeRate_congr (fun a b e => by
              show cutScale G s y a b = s * y a b - 0 * y a b
              rw [hv a b e]
              ring) e
        rw [edgeInner_congr hv h5]
        unfold edgeInner
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        show s * y x z * (s * treeRate G y x z) = s * s * (y x z * treeRate G y x z)
        ring
      rw [h4]
      have h5 := mul_le_mul_of_nonneg_left hlt.le (mul_self_nonneg s)
      have h6 : s * s * ((κ + c) * N) = κ + c := by
        calc s * s * ((κ + c) * N) = (κ + c) * (s * s * N) := by ring
          _ = κ + c := by rw [hsN, mul_one]
      rw [h6] at h5
      exact h5
  choose v hvs hv1 hvu hvv hvf using h1
  -- a subsequence converges
  have hbox : IsCompact (Set.univ.pi fun _ : V => Set.univ.pi fun _ : V => Set.Icc (-1 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨y, -, φ, hφ, hlim⟩ := hbox.tendsto_subseq (x := v) fun n =>
    Set.mem_univ_pi.2 fun a => Set.mem_univ_pi.2 fun b => abs_le.1 (hv1 n a b)
  have hlim' : ∀ a b, Tendsto (fun n => v (φ n) a b) atTop (𝓝 (y a b)) := fun a b =>
    tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hlim a) b
  have hy : ∀ a b, y a b = y b a := fun a b =>
    tendsto_nhds_unique (hlim' a b) ((hlim' b a).congr fun n => hvs (φ n) b a)
  have hyu : edgeInner G y u = 0 :=
    tendsto_nhds_unique
      (tendsto_edgeInner (g := fun _ => u) hlim' fun _ _ => tendsto_const_nhds)
      (tendsto_const_nhds.congr fun n => (hvu (φ n)).symm)
  have hyy : edgeInner G y y = 1 :=
    tendsto_nhds_unique (tendsto_edgeInner hlim' hlim')
      (tendsto_const_nhds.congr fun n => (hvv (φ n)).symm)
  have hyf : edgeInner G y (treeRate G y) ≤ κ := by
    have h2 := tendsto_edgeInner (G := G) (g := fun n => treeRate G (v (φ n)))
      (g' := treeRate G y) hlim' fun a b => tendsto_treeRate hlim' a b
    have h3 : Tendsto (fun n => κ + 1 / (((φ n : ℕ) : ℝ) + 1)) atTop (𝓝 (κ + 0)) :=
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop).const_add κ
    rw [add_zero] at h3
    exact le_of_tendsto_of_tendsto' h2 h3 fun n => hvf (φ n)
  -- the limit is a multiple of `u` and orthogonal to it, so it vanishes on the edges
  obtain ⟨h, hh⟩ := (form_nonneg hG hs h0 hu hy).2 (by rw [hyy, mul_one]; exact hyf)
  obtain ⟨a₀, b₀, e₀⟩ := hE
  have hU : 0 < edgeInner G u u :=
    (mul_pos (h0 a₀ b₀ e₀) (h0 a₀ b₀ e₀)).trans_le (mul_self_le_edgeInner u e₀)
  have h2 : edgeInner G y u = h * edgeInner G u u := by
    have h3 := edgeInner_lin (G := G) h 0 u u u
    have h4 : edgeInner G (fun a b => h * u a b - 0 * u a b) u = edgeInner G y u :=
      edgeInner_congr (fun a b e => by
        show h * u a b - 0 * u a b = y a b
        rw [hh a b e]
        ring) fun _ _ _ => rfl
    rw [h4] at h3
    rw [h3]
    ring
  rw [hyu] at h2
  have h3 : h = 0 := (mul_eq_zero.1 h2.symm).resolve_right hU.ne'
  have h4 : edgeInner G y y = edgeInner G (fun _ _ => 0) (fun _ _ => 0) :=
    edgeInner_congr (fun a b e => by rw [hh a b e, h3, zero_mul]) fun a b e => by
      rw [hh a b e, h3, zero_mul]
  have h5 : edgeInner G (fun _ _ => (0 : ℝ)) (fun _ _ => 0) = 0 := by
    unfold edgeInner
    simp only [mul_zero, Finset.sum_const_zero]
  rw [hyy, h5] at h4
  exact one_ne_zero h4

end compactness

section rate

variable {u : V → V → ℝ} {κ γ : ℝ}

theorem hasDerivWithinAt_edgeInner {z : ℝ → V → V → ℝ} {z' : V → V → ℝ} {I : Set ℝ} {t : ℝ}
    (h : ∀ a b, G.Adj a b → HasDerivWithinAt (fun s => z s a b) (z' a b) I t)
    (g : V → V → ℝ) :
    HasDerivWithinAt (fun s => edgeInner G (z s) g) (edgeInner G z' g) I t := by
  unfold edgeInner
  exact HasDerivWithinAt.fun_sum fun a _ => HasDerivWithinAt.fun_sum fun b hb =>
    (h a b ((G.mem_neighborFinset a b).1 hb)).mul_const (g a b)

theorem hasDerivWithinAt_edgeInner_self {z : ℝ → V → V → ℝ} {z' : V → V → ℝ} {I : Set ℝ} {t : ℝ}
    (h : ∀ a b, G.Adj a b → HasDerivWithinAt (fun s => z s a b) (z' a b) I t) :
    HasDerivWithinAt (fun s => edgeInner G (z s) (z s)) (2 * edgeInner G (z t) z') I t := by
  have h1 : HasDerivWithinAt (fun s => ∑ a, ∑ b ∈ G.neighborFinset a, z s a b * z s a b)
      (∑ a, ∑ b ∈ G.neighborFinset a, (z' a b * z t a b + z t a b * z' a b)) I t :=
    HasDerivWithinAt.fun_sum fun a _ => HasDerivWithinAt.fun_sum fun b hb =>
      (h a b ((G.mem_neighborFinset a b).1 hb)).fun_mul (h a b ((G.mem_neighborFinset a b).1 hb))
  have h2 : ∑ a, ∑ b ∈ G.neighborFinset a, (z' a b * z t a b + z t a b * z' a b) =
      2 * edgeInner G (z t) z' := by
    unfold edgeInner
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  rw [h2] at h1
  exact h1

/-- A function on `[s, t]` with derivative zero is constant. -/
theorem eq_of_deriv_zero {x : ℝ → ℝ} {s t : ℝ} (hst : s ≤ t)
    (h : ∀ r ∈ Set.Icc s t, HasDerivWithinAt x 0 (Set.Icc s t) r) : x t = x s := by
  have h1 := exp_mul_le (x' := fun _ => 0) (C := 0) hst h fun r _ => (zero_mul (x r)).le
  have h2 := exp_mul_le (x := fun r => -x r) (x' := fun _ => -0) (C := 0) hst
    (fun r hr => (h r hr).fun_neg) fun r _ => by
      show (0 : ℝ) * -x r ≤ -0
      rw [zero_mul, neg_zero]
  have h3 : -x s ≤ -x t := by
    have h4 : Real.exp (0 * (t - s)) * -x s ≤ -x t := h2
    rwa [zero_mul, Real.exp_zero, one_mul] at h4
  rw [zero_mul, Real.exp_zero, one_mul] at h1
  linarith

/-- The rate where the flow is linear. Let `u` be a positive eigenvector of `R_G`, `-R_G u = κ u`,
with the spectral gap `γ`, and let the curvature be given by the tree formula from the time `T` on.
Then `e^{κ t} w(t)` converges to a multiple of `u` with the error `O(e^{-γ t})`. The factor is that
of the orthogonal projection onto `u` at the time `T`. -/
theorem rate_of_linear (hE : ∃ x y, G.Adj x y) (hs : ∀ a b, u a b = u b a)
    (h0 : ∀ a b, G.Adj a b → 0 < u a b) (hu : ∀ a b, G.Adj a b → treeRate G u a b = κ * u a b)
    (hgap : IsGap G u κ γ) {w : ℝ → V → V → ℝ} (hw : IsSolution G (simpleWalk G) w) {T : ℝ}
    (hT : 0 ≤ T) (hlin : ∀ t : ℝ, T ≤ t → ∀ a b, G.Adj a b →
      lly G (simpleWalk G) (w t) a b * w t a b = treeRate G (w t) a b) :
    ∃ C : ℝ, ∀ t : ℝ, T ≤ t → ∀ a b, G.Adj a b →
      |Real.exp (κ * t) * w t a b - edgeInner G (fun a b => Real.exp (κ * T) * w T a b) u /
        edgeInner G u u * u a b| ≤ C * Real.exp (-γ * t) := by
  obtain ⟨z, hz⟩ : ∃ z : ℝ → V → V → ℝ, ∀ t a b, z t a b = Real.exp (κ * t) * w t a b :=
    ⟨_, fun _ _ _ => rfl⟩
  have hzs : ∀ t : ℝ, T ≤ t → ∀ a b, z t a b = z t b a := fun t ht a b => by
    rw [hz, hz, hw.symm t (hT.trans ht) a b]
  -- `z = e^{κ t} w` solves `z' = κ z - τ(z)`
  have hzd : ∀ S t : ℝ, t ∈ Set.Icc T S → ∀ a b, G.Adj a b →
      HasDerivWithinAt (fun s => z s a b) (κ * z t a b - treeRate G (z t) a b)
        (Set.Icc T S) t := fun S t ht a b e => by
    have h1 : HasDerivWithinAt (fun s => Real.exp (κ * s) * w s a b)
        (Real.exp (κ * t) * (κ * 1) * w t a b +
          Real.exp (κ * t) * (-lly G (simpleWalk G) (w t) a b * w t a b)) (Set.Icc T S) t :=
      ((hasDerivAt_id' t).const_mul κ).exp.hasDerivWithinAt.fun_mul
        ((hw.deriv t (hT.trans ht.1) a b e).mono fun r hr => Set.mem_Ici.2 (hT.trans hr.1))
    have h2 : treeRate G (z t) a b = Real.exp (κ * t) * treeRate G (w t) a b := by
      have h3 : z t = fun a b => Real.exp (κ * t) * w t a b - 0 * w t a b :=
        funext fun a => funext fun b => by
          rw [hz t a b]
          ring
      rw [h3, treeRate_lin]
      ring
    have h4 : (fun s => z s a b) = fun s => Real.exp (κ * s) * w s a b :=
      funext fun s => hz s a b
    have h5 : Real.exp (κ * t) * (κ * 1) * w t a b +
        Real.exp (κ * t) * (-lly G (simpleWalk G) (w t) a b * w t a b) =
        κ * z t a b - treeRate G (z t) a b := by
      rw [h2, hz t a b, ← hlin t ht.1 a b e]
      ring
    rw [h4, ← h5]
    exact h1
  obtain ⟨a₀, b₀, e₀⟩ := hE
  have hU : 0 < edgeInner G u u :=
    (mul_pos (h0 a₀ b₀ e₀) (h0 a₀ b₀ e₀)).trans_le (mul_self_le_edgeInner u e₀)
  -- the component along `u` does not change
  have hI : ∀ S : ℝ, T ≤ S → edgeInner G (z S) u = edgeInner G (z T) u := fun S hS => by
    refine eq_of_deriv_zero (x := fun s => edgeInner G (z s) u) hS fun t ht => ?_
    have h1 := hasDerivWithinAt_edgeInner (hzd S t ht) u
    have h2 : edgeInner G (fun a b => κ * z t a b - treeRate G (z t) a b) u = 0 := by
      have h3 := edgeInner_lin (G := G) κ 1 (z t) (treeRate G (z t)) u
      have h4 : edgeInner G (fun a b => κ * z t a b - 1 * treeRate G (z t) a b) u =
          edgeInner G (fun a b => κ * z t a b - treeRate G (z t) a b) u :=
        edgeInner_congr (fun a b _ => by
          show κ * z t a b - 1 * treeRate G (z t) a b = κ * z t a b - treeRate G (z t) a b
          rw [one_mul]) fun _ _ _ => rfl
      have h5 : edgeInner G (treeRate G (z t)) u = κ * edgeInner G (z t) u := by
        rw [edgeInner_comm, edgeInner_treeRate_comm hs (hzs t ht.1), edgeInner_congr (f := z t)
          (f' := z t) (g' := fun a b => κ * u a b) (fun _ _ _ => rfl) hu]
        unfold edgeInner
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        show z t a b * (κ * u a b) = κ * (z t a b * u a b)
        ring
      rw [h4, h5] at h3
      rw [h3]
      ring
    rw [h2] at h1
    exact h1
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = edgeInner G (z T) u / edgeInner G u u := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : ℝ → V → V → ℝ, ∀ t a b, y t a b = z t a b - c * u a b :=
    ⟨_, fun _ _ _ => rfl⟩
  have hylin : ∀ t, y t = fun a b => 1 * z t a b - c * u a b := fun t =>
    funext fun a => funext fun b => by rw [hy t a b, one_mul]
  have hys : ∀ t : ℝ, T ≤ t → ∀ a b, y t a b = y t b a := fun t ht a b => by
    rw [hy, hy, hzs t ht a b, hs a b]
  have hyu : ∀ t : ℝ, T ≤ t → edgeInner G (y t) u = 0 := fun t ht => by
    rw [hylin t, edgeInner_lin, hI t ht, hc, div_mul_cancel₀ _ hU.ne', one_mul, sub_self]
  -- the rest solves the same equation, and its norm decays
  have hyd : ∀ S t : ℝ, t ∈ Set.Icc T S → ∀ a b, G.Adj a b →
      HasDerivWithinAt (fun s => y s a b) (κ * y t a b - 1 * treeRate G (y t) a b)
        (Set.Icc T S) t := fun S t ht a b e => by
    have h1 := (hzd S t ht a b e).sub_const (c * u a b)
    have h2 : (fun s => y s a b) = fun s => z s a b - c * u a b := funext fun s => hy s a b
    have h4 : treeRate G (y t) a b = 1 * treeRate G (z t) a b - c * treeRate G u a b := by
      rw [hylin t, treeRate_lin]
    have h3 : κ * y t a b - 1 * treeRate G (y t) a b = κ * z t a b - treeRate G (z t) a b := by
      rw [h4, hy t a b, hu a b e]
      ring
    rw [h2, h3]
    exact h1
  have hE' : ∀ S : ℝ, T ≤ S → edgeInner G (y S) (y S) ≤
      Real.exp (-(2 * γ) * (S - T)) * edgeInner G (y T) (y T) := fun S hS => by
    have h1 := exp_mul_le (x := fun s => -edgeInner G (y s) (y s))
      (x' := fun t => -(2 * edgeInner G (y t) fun a b => κ * y t a b - 1 * treeRate G (y t) a b))
      (C := -(2 * γ)) hS (fun t ht => (hasDerivWithinAt_edgeInner_self (hyd S t ht)).fun_neg)
      fun t ht => by
        have h2 := hgap (y t) (hys t ht.1) (hyu t ht.1)
        have h3 := edgeInner_lin (G := G) κ 1 (y t) (treeRate G (y t)) (y t)
        have h4 : (edgeInner G (y t) fun a b => κ * y t a b - 1 * treeRate G (y t) a b) =
            κ * edgeInner G (y t) (y t) - 1 * edgeInner G (y t) (treeRate G (y t)) := by
          rw [edgeInner_comm, h3, edgeInner_comm (treeRate G (y t)) (y t)]
        show -(2 * γ) * -edgeInner G (y t) (y t) ≤
          -(2 * edgeInner G (y t) fun a b => κ * y t a b - 1 * treeRate G (y t) a b)
        rw [h4]
        linarith
    have h2 : Real.exp (-(2 * γ) * (S - T)) * -edgeInner G (y T) (y T) ≤
        -edgeInner G (y S) (y S) := h1
    linarith
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = edgeInner G (y T) (y T) := ⟨_, rfl⟩
  have hN0 : 0 ≤ N := by
    rw [hN]
    exact (mul_self_nonneg _).trans (mul_self_le_edgeInner (y T) e₀)
  refine ⟨Real.sqrt N * Real.exp (γ * T), fun t ht a b e => ?_⟩
  have h1 := (mul_self_le_edgeInner (y t) e).trans (hE' t ht)
  rw [← hN] at h1
  have h2 : (Real.sqrt N * Real.exp (γ * T) * Real.exp (-γ * t)) ^ 2 =
      Real.exp (-(2 * γ) * (t - T)) * N := by
    have h3 : -(2 * γ) * (t - T) = γ * T + γ * T + (-γ * t + -γ * t) := by ring
    rw [h3, Real.exp_add, Real.exp_add, Real.exp_add]
    calc (Real.sqrt N * Real.exp (γ * T) * Real.exp (-γ * t)) ^ 2
        = Real.sqrt N ^ 2 * (Real.exp (γ * T) * Real.exp (γ * T) *
            (Real.exp (-γ * t) * Real.exp (-γ * t))) := by ring
      _ = Real.exp (γ * T) * Real.exp (γ * T) * (Real.exp (-γ * t) * Real.exp (-γ * t)) * N := by
          rw [Real.sq_sqrt hN0]
          ring
  have h3 : y t a b ^ 2 ≤ (Real.sqrt N * Real.exp (γ * T) * Real.exp (-γ * t)) ^ 2 := by
    rw [h2, sq]
    exact h1
  have h4 := abs_le_of_sq_le_sq h3 (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
    (Real.exp_pos _).le) (Real.exp_pos _).le)
  have h5 : z T = fun a b => Real.exp (κ * T) * w T a b :=
    funext fun a => funext fun b => hz T a b
  rw [hy t a b, hz t a b, hc, h5] at h4
  exact h4

end rate

section trees

/-- On a tree every length function is geodesic. -/
theorem tree_isGeodesic (hG : G.IsTree) {w : V → V → ℝ} (hw : IsLength G w) : IsGeodesic G w := by
  refine ⟨hw.symm, hw.pos, fun x y e => ?_⟩
  obtain ⟨q, hq⟩ :=
    (isDist_pathDist hG.connected.preconnected hw.pos).exists_path hw.pos x y
  have h1 : q = SimpleGraph.Path.singleton e := (hG.isAcyclic.subsingleton_path x y).elim _ _
  have h2 : (SimpleGraph.Path.singleton e).1 =
      SimpleGraph.Walk.cons e SimpleGraph.Walk.nil := rfl
  have h3 : len w q.1 = w x y := by rw [h1, h2, len_cons, len_nil, add_zero]
  exact hq.symm.trans h3

/-- The tree formula. -/
theorem tree_formula (hG : G.IsTree) {w : V → V → ℝ} (hw : IsLength G w) {x y : V}
    (e : G.Adj x y) : lly G (simpleWalk G) w x y * w x y = treeRate G w x y :=
  balanced_off_cycle_paper hG.connected.preconnected (tree_isGeodesic hG hw) e fun h =>
    SimpleGraph.isBridge_iff.1
      (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.1 hG.isAcyclic e) h.2

/-- **Corollary 7.1** (Corollary E (a)). On a tree there is a geodesic Einstein metric `u`, with the
constant `κ`, such that `e^{κ t} w(t)` converges to a multiple `c u` for all initial lengths, with
the error `O(e^{-γ t})` for every spectral gap `γ` of `R_G` at `u`. There is a positive gap, and the
largest one is `λ₁(R_G) - λ₂(R_G)`. -/
theorem tree_rate_paper (hG : G.IsTree) (hE : ∃ x y, G.Adj x y) :
    ∃ (u : V → V → ℝ) (κ : ℝ), IsEinstein G (simpleWalk G) u κ ∧
      (∃ γ : ℝ, 0 < γ ∧ IsGap G u κ γ) ∧
      ∀ w : ℝ → V → V → ℝ, IsSolution G (simpleWalk G) w → ∃ c : ℝ, 0 < c ∧
        ∀ γ : ℝ, IsGap G u κ γ → ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → ∀ a b, G.Adj a b →
          |Real.exp (κ * t) * w t a b - c * u a b| ≤ C * Real.exp (-γ * t) := by
  obtain ⟨u, κ, hu, -⟩ := tree_flow_paper hG hE
  have heig : ∀ a b, G.Adj a b → treeRate G u a b = κ * u a b := fun a b e => by
    rw [← tree_formula (w := u) hG ⟨hu.symm, hu.pos⟩ e,
      (hu.isEinsteinMetric hG.connected.preconnected).curv a b e]
  refine ⟨u, κ, hu, exists_gap hG.connected hE hu.symm hu.pos heig, fun w hw => ?_⟩
  refine ⟨edgeInner G (fun a b => Real.exp (κ * 0) * w 0 a b) u / edgeInner G u u,
    div_pos (edgeInner_pos hE (fun a b e => mul_pos (Real.exp_pos _)
      (hw.pos 0 Set.self_mem_Ici a b e)) hu.pos) (edgeInner_pos hE hu.pos hu.pos),
    fun γ hγ => rate_of_linear hE hu.symm hu.pos heig hγ hw le_rfl fun t ht a b e => ?_⟩
  exact tree_formula hG (hw.isLength (Set.mem_Ici.2 ht)) e

end trees

section balanced

variable {u : V → V → ℝ} {κ : ℝ}

/-- `w` is strictly balanced: any three consecutive edges of the cycle are together less than half
as long as the cycle. -/
def IsStrictlyBalanced (G : SimpleGraph V) (w : V → V → ℝ) : Prop :=
  ∀ a b c d, OnCycle G a b → OnCycle G b c → OnCycle G c d → a ≠ c → b ≠ d →
    w a b + w b c + w c d < cycleLen G w / 2

theorem symLen_eq (w : V → V → ℝ) (a b : V) : symLen w s(a, b) = (w a b + w b a) / 2 :=
  Sym2.lift_mk _ a b

theorem cycleLen_smul (c : ℝ) (w : V → V → ℝ) :
    cycleLen G (fun a b => c * w a b) = c * cycleLen G w := by
  unfold cycleLen
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  induction e using Sym2.ind with
  | h a b =>
    rw [symLen_eq, symLen_eq]
    show (c * w a b + c * w b a) / 2 = c * ((w a b + w b a) / 2)
    ring

theorem tendsto_cycleLen {F : ℝ → V → V → ℝ} {f : V → V → ℝ}
    (h : ∀ a b, G.Adj a b → Tendsto (fun t => F t a b) atTop (𝓝 (f a b))) :
    Tendsto (fun t => cycleLen G (F t)) atTop (𝓝 (cycleLen G f)) := by
  unfold cycleLen
  refine tendsto_finsetSum _ fun e he => ?_
  obtain ⟨a, b, hab, hc⟩ := exists_of_mem_cycleEdges he
  have h1 : (fun t => symLen (F t) e) = fun t => (F t a b + F t b a) / 2 := funext fun t => by
    rw [hab, symLen_eq]
  rw [h1, hab, symLen_eq]
  exact ((h a b hc.1).add (h b a hc.1.symm)).div_const 2

theorem onCycle_of_square {a b c d : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d)
    (hda : G.Adj d a) (hac : a ≠ c) (hbd : b ≠ d) : OnCycle G a b :=
  ⟨hab, ((del_adj hda.symm (mk_ne_right hda.ne hbd.symm)).reachable.trans
    (del_adj hcd.symm (mk_ne_left hda.ne hbd.symm)).reachable).trans
      (del_adj hbc.symm (mk_ne_left hac.symm hbc.ne')).reachable⟩

/-- A triangle is never strictly balanced. -/
theorem IsStrictlyBalanced.no_triangle (hb : IsStrictlyBalanced G u) (hG : IsUnicyclic G)
    (hu : IsGeodesic G u) {x y z : V} (hxy : G.Adj x y) (hxz : G.Adj x z) (hzy : G.Adj z y) :
    False := by
  have c1 : OnCycle G x y := onCycle_of_triangle hxy hxz hzy
  have c2 : OnCycle G y z := onCycle_of_triangle hzy.symm hxy.symm hxz
  have c3 : OnCycle G z x := onCycle_of_triangle hxz.symm hzy hxy.symm
  have h1 := OnCycle.dist_eq c3 hG.connected hG.card.le hu c1 c2 hzy.ne hxz.ne
  have h2 := hb z x y z c3 c1 c2 hzy.ne hxz.ne
  have p1 := hu.pos z x hxz.symm
  have p2 := hu.pos x y hxy
  have p3 := hu.pos y z hzy.symm
  have h3 : min (u z x + u x y + u y z) (cycleLen G u - (u z x + u x y + u y z)) =
      u z x + u x y + u y z := min_eq_left (by linarith)
  rw [pathDist_self hu.pos z, h3] at h1
  linarith

/-- A square is never strictly balanced. -/
theorem IsStrictlyBalanced.no_square (hb : IsStrictlyBalanced G u) (hG : IsUnicyclic G)
    (hu : IsGeodesic G u) {a b c d : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d)
    (hda : G.Adj d a) (hac : a ≠ c) (hbd : b ≠ d) : False := by
  have c1 : OnCycle G a b := onCycle_of_square hab hbc hcd hda hac hbd
  have c2 : OnCycle G b c := onCycle_of_square hbc hcd hda hab hbd hac.symm
  have c3 : OnCycle G c d := onCycle_of_square hcd hda hab hbc hac.symm hbd.symm
  have c4 : OnCycle G d a := onCycle_of_square hda hab hbc hcd hbd.symm hac
  have h1 := OnCycle.dist_eq c4 hG.connected hG.card.le hu c1 c2 hbd.symm hac
  have h2 := OnCycle.dist_eq c3 hG.connected hG.card.le hu c4 c1 hac.symm hbd.symm
  have t1 := hb d a b c c4 c1 c2 hbd.symm hac
  have t2 := hb c d a b c3 c4 c1 hac.symm hbd.symm
  have h3 : min (u d a + u a b + u b c) (cycleLen G u - (u d a + u a b + u b c)) =
      u d a + u a b + u b c := min_eq_left (by linarith)
  have h4 : min (u c d + u d a + u a b) (cycleLen G u - (u c d + u d a + u a b)) =
      u c d + u d a + u a b := min_eq_left (by linarith)
  rw [hu.edge d c hcd.symm, h3] at h1
  rw [hu.edge c b hbc.symm, h4] at h2
  have p1 := hu.pos d a hda
  have p2 := hu.pos a b hab
  have s1 := hu.symm d c
  have s2 := hu.symm c b
  linarith

/-- **Theorem 7.6** (Corollary E (b)). Let `G` be unicyclic, and let `u` be a positive eigenvector
of `R_G`, `-R_G u = κ u`, that lies in the geodesic cone and is strictly balanced. Then `u` is an
Einstein metric with the constant `κ`, and for all initial lengths `e^{κ t} w(t)` converges to a
multiple `c u`, with the error `O(e^{-γ t})` for every spectral gap `γ` of `R_G` at `u`. There is a
positive gap, and the largest one is `λ₁(R_G) - λ₂(R_G)`. -/
theorem balanced_rate_paper (hG : IsUnicyclic G) (hu : IsGeodesic G u)
    (heig : ∀ a b, G.Adj a b → treeRate G u a b = κ * u a b) (hb : IsStrictlyBalanced G u) :
    IsEinstein G (simpleWalk G) u κ ∧ (∃ γ : ℝ, 0 < γ ∧ IsGap G u κ γ) ∧
      ∀ w : ℝ → V → V → ℝ, IsSolution G (simpleWalk G) w → ∃ c T : ℝ, 0 < c ∧ 0 ≤ T ∧
        ∀ γ : ℝ, IsGap G u κ γ → ∃ C : ℝ, ∀ t : ℝ, T ≤ t → ∀ a b, G.Adj a b →
          |Real.exp (κ * t) * w t a b - c * u a b| ≤ C * Real.exp (-γ * t) := by
  classical
  have hE := hG.exists_adj
  have hb' : IsBalanced G u := fun a b c d h1 h2 h3 h4 h5 => (hb a b c d h1 h2 h3 h4 h5).le
  have hEin : IsEinstein G (simpleWalk G) u κ :=
    ⟨hu.symm, hu.pos, fun x y e => ⟨hu.edge x y e, by
      have h1 := hu.isCurv hG.connected.preconnected (simpleWalk G) e
      rw [balanced_regime_paper hG hu hb' e, heig x y e] at h1
      exact h1⟩⟩
  -- uniqueness, and the position in the interior of the cone
  have h3 : ¬(G.girth = 3 ∧ decorated G ≤ 2) := fun h => by
    obtain ⟨x, y, z, hxy, hxz, hzy⟩ := exists_triangle_of_girth h.1
    exact hb.no_triangle hG hu hxy hxz hzy
  have hno : ¬∃ s : Setoid V, IsNontrivialLumpable G (simpleWalk G) s := fun hl => by
    rcases lumpable_cases hG.connected hG.card.le hl with
      ⟨x, y, z, hx, hy⟩ | ⟨a, b, c, d, hac, hbd, ha, hb1, hc, hd⟩
    · exact hb.no_triangle hG hu ((hx y).2 (Or.inl rfl)) ((hx z).2 (Or.inr rfl))
        ((hy z).2 (Or.inr rfl)).symm
    · exact hb.no_square hG hu ((ha b).2 (Or.inl rfl)) ((hb1 c).2 (Or.inr rfl))
        ((hc d).2 (Or.inr rfl)) ((hd a).2 (Or.inl rfl)) hac hbd
  have h1 : G.edgeFinset.card = Fintype.card V := SimpleGraph.edgeFinset_card.trans
    (Nat.card_eq_fintype_card.symm.trans (hG.card.trans Nat.card_eq_fintype_card))
  have h2 := hG.three_le_card
  refine ⟨hEin, exists_gap hG.connected hE hu.symm hu.pos heig, fun w hw => ?_⟩
  obtain ⟨⟨T₁, hT₁, hgeo⟩, c₁, hc₁, hlim⟩ :=
    attraction_paper hG.connected (isKernel_of_connected hG.connected hE) hE hEin
      (fun v κ' hv => (einstein_unique_sparse_paper hG.connected hE hno (by omega) hv hEin).2)
      (fun x y e q hq hq1 => unicyclic_interior_paper hG h3 hEin e q hq hq1) hw
  -- from some time on the lengths are balanced
  have hL := tendsto_cycleLen (F := fun t a b => Real.exp (κ * t) * w t a b)
    (f := fun a b => c₁ * u a b) hlim
  have hev : ∀ᶠ t in atTop, ∀ a b c d, OnCycle G a b → OnCycle G b c → OnCycle G c d → a ≠ c →
      b ≠ d → Real.exp (κ * t) * w t a b + Real.exp (κ * t) * w t b c +
        Real.exp (κ * t) * w t c d < cycleLen G (fun a b => Real.exp (κ * t) * w t a b) / 2 := by
    refine eventually_all.2 fun a => eventually_all.2 fun b => eventually_all.2 fun c =>
      eventually_all.2 fun d => ?_
    by_cases h : OnCycle G a b ∧ OnCycle G b c ∧ OnCycle G c d ∧ a ≠ c ∧ b ≠ d
    · obtain ⟨n1, n2, n3, n4, n5⟩ := h
      have h4 := ((hlim a b n1.1).add (hlim b c n2.1)).add (hlim c d n3.1)
      have h6 : c₁ * u a b + c₁ * u b c + c₁ * u c d <
          cycleLen G (fun a b => c₁ * u a b) / 2 := by
        rw [cycleLen_smul]
        have h7 := mul_lt_mul_of_pos_left (hb a b c d n1 n2 n3 n4 n5) hc₁
        linarith
      exact (h4.eventually_lt (hL.div_const 2) h6).mono fun t ht _ _ _ _ _ => ht
    · exact Eventually.of_forall fun t n1 n2 n3 n4 n5 => absurd ⟨n1, n2, n3, n4, n5⟩ h
  obtain ⟨T₂, hT₂⟩ := eventually_atTop.1 hev
  have hT0 : 0 ≤ max T₁ T₂ := hT₁.trans (le_max_left _ _)
  refine ⟨edgeInner G (fun a b => Real.exp (κ * max T₁ T₂) * w (max T₁ T₂) a b) u /
    edgeInner G u u, max T₁ T₂, div_pos (edgeInner_pos hE (fun a b e => mul_pos (Real.exp_pos _)
      (hw.pos _ (Set.mem_Ici.2 hT0) a b e)) hu.pos) (edgeInner_pos hE hu.pos hu.pos), hT0,
    fun γ hγ => rate_of_linear hE hu.symm hu.pos heig hγ hw hT0 fun t ht a b e => ?_⟩
  refine balanced_regime_paper hG (hgeo t ((le_max_left _ _).trans ht))
    (fun a b c d n1 n2 n3 n4 n5 => ?_) e
  have h4 := hT₂ t ((le_max_right _ _).trans ht) a b c d n1 n2 n3 n4 n5
  rw [cycleLen_smul] at h4
  have h5 : Real.exp (κ * t) * (w t a b + w t b c + w t c d) <
      Real.exp (κ * t) * (cycleLen G (w t) / 2) := by linarith
  exact (lt_of_mul_lt_mul_left h5 (Real.exp_pos (κ * t)).le).le

end balanced

end LLYFlow
