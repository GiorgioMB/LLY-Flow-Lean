/-
  The limit-free formula for the Lin–Lu–Yau curvature and its consequences: superadditivity along
  geodesics (Lemma 2.6), the rate at which a shortest path shrinks (3.1), the formula up to idleness
  `1/2` (Lemma 2.1), the transport map (Lemma 2.3) and cooperativity (Lemma 2.7).
-/
module

public import LLYFlow.Transport
public import LLYFlow.Distance

@[expose] public section

set_option linter.unusedSectionVars false

namespace LLYFlow

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- `f` is `1`-Lipschitz for `d`. -/
def Lip (d : V → V → ℝ) (f : V → ℝ) : Prop := ∀ a b, |f a - f b| ≤ d a b

theorem Lip.le {d : V → V → ℝ} {f : V → ℝ} (hf : Lip d f) (a b : V) : f a - f b ≤ d a b :=
  (abs_le.1 (hf a b)).2

theorem Lip.le' {d : V → V → ℝ} {f : V → ℝ} (hf : Lip d f) (a b : V) : f b - f a ≤ d a b := by
  have := (abs_le.1 (hf a b)).1
  linarith

/-- The transition probabilities of a random walk. -/
structure IsKernel (p : V → V → ℝ) : Prop where
  nonneg : ∀ x y, 0 ≤ p x y
  sum_eq_one : ∀ x, ∑ y, p x y = 1

/-- The Laplacian `Δ f (x) = ∑ p(x, y) (f(y) - f(x))` of the walk. -/
def lap (p : V → V → ℝ) (f : V → ℝ) (x : V) : ℝ := ∑ y, p x y * (f y - f x)

/-- The potentials over which the limit-free formula minimizes. -/
def Admissible (d : V → V → ℝ) (x y : V) (f : V → ℝ) : Prop :=
  Lip d f ∧ f x = 0 ∧ f y = d x y

/-- `k = 𝒦(x, y)`: the least value of `Δ f (x) - Δ f (y)` over the admissible potentials (2.4). -/
def IsCurv (d p : V → V → ℝ) (x y : V) (k : ℝ) : Prop :=
  IsLeast ((fun f => lap p f x - lap p f y) '' {f | Admissible d x y f}) k

section laplacian

variable {p : V → V → ℝ}

theorem lap_sub_const (f : V → ℝ) (c : ℝ) (x : V) : lap p (fun s => f s - c) x = lap p f x := by
  unfold lap
  exact Finset.sum_congr rfl fun y _ => by ring

theorem lap_le_add (hp : IsKernel p) {f g : V → ℝ} {x : V} {c : ℝ}
    (h : ∀ z, f z - f x ≤ g z - g x + c) : lap p f x ≤ lap p g x + c := by
  have hc : ∑ z, p x z * c = c := by rw [← Finset.sum_mul, hp.sum_eq_one x, one_mul]
  calc lap p f x ≤ ∑ z, p x z * (g z - g x + c) := by
        unfold lap
        exact Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (h z) (hp.nonneg x z)
    _ = ∑ z, p x z * (g z - g x) + ∑ z, p x z * c := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun z _ => by ring
    _ = lap p g x + c := by rw [hc]; rfl

/-- The simple random walk. -/
noncomputable def simpleWalk (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) : ℝ :=
  if G.Adj x y then (G.degree x : ℝ)⁻¹ else 0

theorem isKernel_simpleWalk [DecidableRel G.Adj] (h : ∀ x, 0 < G.degree x) :
    IsKernel (simpleWalk G) where
  nonneg x y := by
    unfold simpleWalk
    split_ifs
    · exact inv_nonneg.2 (Nat.cast_nonneg _)
    · exact le_rfl
  sum_eq_one x := by
    have hset : (Finset.univ.filter fun y => G.Adj x y) = G.neighborFinset x := by
      ext y; simp
    have hdeg : (G.degree x : ℝ) ≠ 0 := by exact_mod_cast (h x).ne'
    unfold simpleWalk
    rw [← Finset.sum_filter, hset, Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree,
      nsmul_eq_mul]
    exact mul_inv_cancel₀ hdeg

end laplacian

section superadditivity

variable {w d p : V → V → ℝ} {x y z : V}

/-- **Lemma 2.6** (superadditivity along geodesics). -/
theorem superadditive_paper {k k₁ k₂ : ℝ} (hxy : IsCurv d p x y k) (hxz : IsCurv d p x z k₁)
    (hzy : IsCurv d p z y k₂) (hgeo : d x y = d x z + d z y) : k₁ + k₂ ≤ k := by
  obtain ⟨⟨f, ⟨hf, hfx, hfy⟩, hk⟩, -⟩ := hxy
  have hk' : lap p f x - lap p f y = k := hk
  have hfz : f z = d x z := by
    have h1 := hf.le' x z
    have h2 := hf.le' z y
    linarith
  have h1 : k₁ ≤ lap p f x - lap p f z := hxz.2 ⟨f, ⟨hf, hfx, hfz⟩, rfl⟩
  have hadm : Admissible d z y (fun s => f s - f z) := by
    refine ⟨fun a b => ?_, ?_, ?_⟩
    · show |f a - f z - (f b - f z)| ≤ d a b
      have hab : f a - f z - (f b - f z) = f a - f b := by ring
      rw [hab]; exact hf a b
    · show f z - f z = 0
      exact sub_self _
    · show f y - f z = d z y
      linarith
  have h2 : k₂ ≤ lap p (fun s => f s - f z) z - lap p (fun s => f s - f z) y :=
    hzy.2 ⟨_, hadm, rfl⟩
  rw [lap_sub_const, lap_sub_const] at h2
  linarith

/-- **(3.1)**, the inequality behind Theorem 3.1. Let `κ` be the curvature and let `q` be a shortest
walk from `x` to `y`. Under the flow `w' = -κ w` the length of `q` changes at the rate
`-∑ κ_f w_f` over the edges `f` of `q`. This is at least `-κ(x, y) d(x, y)`. -/
theorem path_rate_paper {κ : V → V → ℝ} (hd : IsDist G w d)
    (hκ : ∀ a b, IsCurv d p a b (κ a b * d a b)) (q : G.Walk x y) :
    len w q = d x y → len (fun a b => κ a b * w a b) q ≤ κ x y * d x y := by
  induction q with
  | @nil x =>
    intro _
    obtain ⟨⟨f, _, hk⟩, -⟩ := hκ x x
    have hk' : lap p f x - lap p f x = κ x x * d x x := hk
    rw [len_nil, ← hk', sub_self]
  | @cons x y z e q ih =>
    intro hq
    rw [len_cons] at hq
    have h1 := hd.le_edge e
    have h2 := hd.le_len q
    have h3 := hd.triangle x y z
    have hwe : w x y = d x y := by linarith
    have hq' : len w q = d y z := by linarith
    have hgeo : d x z = d x y + d y z := by linarith
    have h4 := superadditive_paper (hκ x z) (hκ x y) (hκ y z) hgeo
    have h5 := ih hq'
    rw [len_cons, hwe]
    linarith

end superadditivity

section idleness

variable {d p : V → V → ℝ} {x y : V} {h k : ℝ}

/-- The mean of `f` after one step of the walk with idleness `1 - h`; see `sum_lazy`. -/
def mean (p : V → V → ℝ) (h : ℝ) (f : V → ℝ) (x : V) : ℝ := f x + h * lap p f x

/-- **Lemma 2.1**, dual form. For `h ≤ 1/2` the greatest value of the Kantorovich dual problem for the
measures of idleness `1 - h` is `d(x, y) - h 𝒦(x, y)`. -/
theorem idleness_paper (hp : IsKernel p) (hself : ∀ a, d a a = 0) (hsymm : ∀ a b, d a b = d b a)
    (htri : ∀ a b c, d a c ≤ d a b + d b c) (h0 : 0 ≤ h) (h1 : 2 * h ≤ 1)
    (hk : IsCurv d p x y k) :
    IsGreatest ((fun f => mean p h f y - mean p h f x) '' {f | Lip d f}) (d x y - h * k) := by
  constructor
  · obtain ⟨⟨f, ⟨hf, hfx, hfy⟩, hkf⟩, -⟩ := hk
    have hkf' : lap p f x - lap p f y = k := hkf
    refine ⟨f, hf, ?_⟩
    show f y + h * lap p f y - (f x + h * lap p f x) = d x y - h * k
    rw [hfy, hfx]
    linear_combination (-h) * hkf'
  · rintro _ ⟨f, hf', rfl⟩
    have hf : Lip d f := hf'
    show f y + h * lap p f y - (f x + h * lap p f x) ≤ d x y - h * k
    -- raise `f` at `y` until `f y - f x = d x y`
    obtain ⟨t, ht⟩ : ∃ t : V → ℝ, ∀ s, t s = f x + d x y - d s y := ⟨_, fun _ => rfl⟩
    obtain ⟨g, hg⟩ : ∃ g : V → ℝ, ∀ s, g s = max (f s) (t s) := ⟨_, fun _ => rfl⟩
    have hδ : 0 ≤ f x + d x y - f y := by have := hf.le' x y; linarith
    have hfg : ∀ s, f s ≤ g s := fun s => by rw [hg]; exact le_max_left _ _
    have htg : ∀ s, t s ≤ g s := fun s => by rw [hg]; exact le_max_right _ _
    have hgf : ∀ s, g s ≤ f s + (f x + d x y - f y) := fun s => by
      rw [hg]
      refine max_le (by linarith) ?_
      have h2 := hf.le' s y
      rw [ht]; linarith
    have hgx : g x = f x := by
      rw [hg, ht, add_sub_cancel_right, max_self]
    have hgy : g y = f x + d x y := by
      have h2 := hf.le' x y
      rw [hg, ht, hself, sub_zero]
      exact max_eq_right (by linarith)
    have hstep : ∀ a b, g a ≤ g b + d a b := fun a b => by
      rw [hg a]
      refine max_le ?_ ?_
      · have h2 := hf.le a b; have h3 := hfg b; linarith
      · have h2 := htri b a y; have h3 := htg b
        rw [ht] at h3 ⊢
        rw [hsymm b a] at h2
        linarith
    have hgLip : Lip d g := fun a b => by
      have h2 := hstep a b
      have h3 := hstep b a
      rw [hsymm b a] at h3
      exact abs_le.2 ⟨by linarith, by linarith⟩
    -- the value of the dual problem does not decrease
    have hy : lap p f y ≤ lap p g y + (f x + d x y - f y) :=
      lap_le_add hp fun s => by have h2 := hfg s; rw [hgy]; linarith
    have hx : lap p g x ≤ lap p f x + (f x + d x y - f y) :=
      lap_le_add hp fun s => by have h2 := hgf s; rw [hgx]; linarith
    -- and `g` is admissible after subtracting a constant
    have hadm : Admissible d x y (fun s => g s - g x) := by
      refine ⟨fun a b => ?_, ?_, ?_⟩
      · show |g a - g x - (g b - g x)| ≤ d a b
        have hab : g a - g x - (g b - g x) = g a - g b := by ring
        rw [hab]; exact hgLip a b
      · show g x - g x = 0
        exact sub_self _
      · show g y - g x = d x y
        rw [hgy, hgx]; ring
    have hkg : k ≤ lap p (fun s => g s - g x) x - lap p (fun s => g s - g x) y :=
      hk.2 ⟨_, hadm, rfl⟩
    rw [lap_sub_const, lap_sub_const] at hkg
    have a1 := mul_le_mul_of_nonneg_left hy h0
    have a2 := mul_le_mul_of_nonneg_left hx h0
    have a3 := mul_le_mul_of_nonneg_left hkg h0
    have a4 := mul_nonneg (sub_nonneg.2 h1) hδ
    nlinarith [a1, a2, a3, a4]

variable [DecidableEq V]

/-- The measure `μ_x` of idleness `1 - h`. -/
def lazyMeasure (p : V → V → ℝ) (h : ℝ) (x z : V) : ℝ := (1 - h) * (if z = x then 1 else 0) + h * p x z

theorem sum_lazy (hp : IsKernel p) (h : ℝ) (f : V → ℝ) (x : V) :
    ∑ z, lazyMeasure p h x z * f z = mean p h f x := by
  have h1 : ∑ z, (if z = x then (1 : ℝ) else 0) * f z = f x := by simp
  have h2 : lap p f x = ∑ z, p x z * f z - f x := by
    unfold lap
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [← Finset.sum_mul, hp.sum_eq_one, one_mul]
  unfold mean lazyMeasure
  rw [h2]
  calc ∑ z, ((1 - h) * (if z = x then (1 : ℝ) else 0) + h * p x z) * f z
      = (1 - h) * ∑ z, (if z = x then (1 : ℝ) else 0) * f z + h * ∑ z, p x z * f z := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun z _ => by ring
    _ = f x + h * (∑ z, p x z * f z - f x) := by rw [h1]; ring

theorem isProb_lazy (hp : IsKernel p) (h0 : 0 ≤ h) (h1 : h ≤ 1) (x : V) : IsProb (lazyMeasure p h x) where
  nonneg z := by
    unfold lazyMeasure
    refine add_nonneg (mul_nonneg (sub_nonneg.2 h1) ?_) (mul_nonneg h0 (hp.nonneg x z))
    split_ifs
    · exact zero_le_one
    · exact le_rfl
  sum_eq_one := by
    have h2 := sum_lazy hp h (fun _ => 1) x
    have h3 : lap p (fun _ => (1 : ℝ)) x = 0 := by unfold lap; simp
    unfold mean at h2
    rw [h3] at h2
    simpa using h2

/-- Weak Kantorovich duality. -/
theorem dual_le_W1 {μ ν : V → ℝ} (hne : ∃ π, IsCoupling μ ν π) {f : V → ℝ} (hf : Lip d f) :
    ∑ y, ν y * f y - ∑ x, μ x * f x ≤ W1 d μ ν := by
  refine le_W1 hne fun π hπ => ?_
  have e1 : ∑ y, ν y * f y = ∑ x, ∑ y, π x y * f y := by
    calc ∑ y, ν y * f y = ∑ y, ∑ x, π x y * f y :=
          Finset.sum_congr rfl fun y _ => by rw [← hπ.2.2 y, Finset.sum_mul]
      _ = ∑ x, ∑ y, π x y * f y := Finset.sum_comm
  have e2 : ∑ x, μ x * f x = ∑ x, ∑ y, π x y * f x :=
    Finset.sum_congr rfl fun x _ => by rw [← hπ.2.1 x, Finset.sum_mul]
  rw [e1, e2, ← Finset.sum_sub_distrib]
  unfold cost
  refine Finset.sum_le_sum fun x _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun y _ => ?_
  have h2 := mul_le_mul_of_nonneg_left (hf.le' x y) (hπ.1 x y)
  linarith [mul_sub (π x y) (f y) (f x), mul_comm (d x y) (π x y)]

/-- **Lemma 2.1**, one inequality for `W₁`: `d(x, y) - h 𝒦(x, y) ≤ W₁`. The other one is Kantorovich
duality applied to `idleness_paper`; see `idleness_W1_paper` in `Duality.lean`. -/
theorem idleness_le_W1_paper (hp : IsKernel p) (hself : ∀ a, d a a = 0)
    (hsymm : ∀ a b, d a b = d b a) (htri : ∀ a b c, d a c ≤ d a b + d b c) (h0 : 0 ≤ h)
    (h1 : 2 * h ≤ 1) (hk : IsCurv d p x y k) :
    d x y - h * k ≤ W1 d (lazyMeasure p h x) (lazyMeasure p h y) := by
  obtain ⟨⟨f, hf, hfk⟩, -⟩ := idleness_paper hp hself hsymm htri h0 h1 hk
  have hfk' : mean p h f y - mean p h f x = d x y - h * k := hfk
  have hh : h ≤ 1 := by linarith
  rw [← hfk', ← sum_lazy hp h f y, ← sum_lazy hp h f x]
  exact dual_le_W1 (exists_coupling (isProb_lazy hp h0 hh x) (isProb_lazy hp h0 hh y)) hf

end idleness

section order

variable {u v du dv p ν : V → V → ℝ} {x y : V}

/-- **Lemma 2.3 (i)**, monotonicity: longer edges give larger transport distances. -/
theorem transport_mono_paper (hu : IsDist G u du) (hv : IsDist G v dv)
    (hu0 : ∀ a b, G.Adj a b → 0 < u a b) (huv : ∀ a b, G.Adj a b → u a b ≤ v a b)
    (hν : ∀ a, IsProb (ν a)) : W1 du (ν x) (ν y) ≤ W1 dv (ν x) (ν y) :=
  W1_mono (hu.nonneg hu0) (hu.mono hv huv) (exists_coupling (hν x) (hν y))

/-- **Lemma 2.3 (ii)**: the transport distances of the edges form a geodesic weighting. -/
theorem transport_cone_paper (hu : IsDist G u du) (hu0 : ∀ a b, G.Adj a b → 0 < u a b)
    (hν : ∀ a, IsProb (ν a)) (hxy : x ≠ y) (q : G.Walk x y) :
    W1 du (ν x) (ν y) ≤ len (fun a b => W1 du (ν a) (ν b)) q := by
  have htri : ∀ a b c, W1 du (ν a) (ν c) ≤ W1 du (ν a) (ν b) + W1 du (ν b) (ν c) := fun a b c =>
    W1_triangle (hu.nonneg hu0) hu.triangle (exists_coupling (hν a) (hν b))
      (exists_coupling (hν b) (hν c))
  rcases rho_le_len (ρ := fun a b => W1 du (ν a) (ν b)) (w := fun a b => W1 du (ν a) (ν b)) htri
    (fun _ _ _ => le_rfl) q with
    ⟨h, _⟩ | h
  · exact absurd h hxy
  · exact h

/-- **Lemma 2.7** (cooperativity). -/
theorem cooperativity_paper (hu : IsDist G u du) (hv : IsDist G v dv)
    (huv : ∀ a b, G.Adj a b → u a b ≤ v a b) (e : G.Adj x y) (he : u x y = v x y)
    (hgeo : du x y = u x y) {ku kv : ℝ} (hku : IsCurv du p x y ku) (hkv : IsCurv dv p x y kv) :
    dv x y = v x y ∧ kv ≤ ku := by
  have hle := hu.mono hv huv
  have hdv : dv x y = v x y := by
    have h1 := hle x y
    have h2 := hv.le_edge e
    linarith
  refine ⟨hdv, ?_⟩
  obtain ⟨⟨f, ⟨hf, hfx, hfy⟩, hk⟩, -⟩ := hku
  have hk' : lap p f x - lap p f y = ku := hk
  have hadm : Admissible dv x y f :=
    ⟨fun a b => (hf a b).trans (hle a b), hfx, by rw [hfy]; linarith⟩
  have h1 : kv ≤ lap p f x - lap p f y := hkv.2 ⟨f, hadm, rfl⟩
  linarith

end order

end LLYFlow
