/-
  Lemma 2.3 (i): for each edge the transport map is the minimum of finitely many linear functions
  of the lengths, with nonnegative coefficients. So it is linear on short segments that start at a
  given length function (Lemma 2.4 (iii)).

  Among the optimal plans for a cost, one with the smallest support is the only coupling with this
  support: otherwise one could move away from the other coupling until an entry vanishes, without
  increasing the cost. So one plan for each possible support is enough for all costs. The distances
  are minima over the finitely many paths.
-/
module

public import LLYFlow.Duality
public import LLYFlow.FlowExistence

@[expose] public section

set_option linter.unusedSectionVars false

namespace LLYFlow

variable {V : Type*} [Fintype V]

section plans

variable {d : V → V → ℝ} {μ ν : V → ℝ}

/-- `π` is a coupling with the least cost. -/
def IsOptimal (d : V → V → ℝ) (μ ν : V → ℝ) (π : V → V → ℝ) : Prop :=
  IsCoupling μ ν π ∧ ∀ ρ, IsCoupling μ ν ρ → cost d π ≤ cost d ρ

/-- If there is an optimal plan, there is one that is the only coupling with its support. -/
theorem exists_extreme_plan (hne : ∃ π, IsOptimal d μ ν π) :
    ∃ π, IsOptimal d μ ν π ∧
      ∀ σ, IsCoupling μ ν σ → (∀ x y, π x y = 0 → σ x y = 0) → σ = π := by
  classical
  have hex : ∃ n : ℕ, ∃ π, IsOptimal d μ ν π ∧
      (Finset.univ.filter fun q : V × V => π q.1 q.2 ≠ 0).card = n := by
    obtain ⟨π, h⟩ := hne
    exact ⟨_, π, h, rfl⟩
  obtain ⟨n, ⟨π, hopt, hn⟩, hleast⟩ : ∃ n : ℕ, (∃ π, IsOptimal d μ ν π ∧
      (Finset.univ.filter fun q : V × V => π q.1 q.2 ≠ 0).card = n) ∧
      ∀ π, IsOptimal d μ ν π → n ≤ (Finset.univ.filter fun q : V × V => π q.1 q.2 ≠ 0).card :=
    ⟨Nat.find hex, Nat.find_spec hex, fun π h => Nat.find_min' hex ⟨π, h, rfl⟩⟩
  refine ⟨π, hopt, fun σ hσ hsupp => ?_⟩
  obtain ⟨hπ, hmin⟩ := hopt
  by_contra hne'
  -- there is an entry at which `σ` is larger
  obtain ⟨x₀, y₀, h0⟩ : ∃ x y, π x y < σ x y := by
    by_contra hcon
    have hle : ∀ x y, σ x y ≤ π x y := fun x y => not_lt.1 fun h => hcon ⟨x, y, h⟩
    refine hne' (funext fun x => funext fun y => ?_)
    have h1 : ∑ z, σ x z = ∑ z, π x z := (hσ.2.1 x).trans (hπ.2.1 x).symm
    exact (Finset.sum_eq_sum_iff_of_le fun z _ => hle x z).1 h1 y (Finset.mem_univ y)
  -- the largest step away from `σ`
  obtain ⟨q, hq, hqmin⟩ := Finset.exists_min_image
    (Finset.univ.filter fun q : V × V => π q.1 q.2 < σ q.1 q.2)
    (fun q => π q.1 q.2 / (σ q.1 q.2 - π q.1 q.2))
    ⟨(x₀, y₀), Finset.mem_filter.2 ⟨Finset.mem_univ _, h0⟩⟩
  have hq' : π q.1 q.2 < σ q.1 q.2 := (Finset.mem_filter.1 hq).2
  have hdq : 0 < σ q.1 q.2 - π q.1 q.2 := sub_pos.2 hq'
  have hπq : 0 < π q.1 q.2 := by
    refine lt_of_le_of_ne (hπ.1 q.1 q.2) fun h => ?_
    rw [hsupp q.1 q.2 h.symm, ← h] at hq'
    exact lt_irrefl _ hq'
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = π q.1 q.2 / (σ q.1 q.2 - π q.1 q.2) := ⟨_, rfl⟩
  have ht0 : 0 < t := by
    rw [ht]
    exact div_pos hπq hdq
  obtain ⟨τ, hτ⟩ : ∃ τ : V → V → ℝ, ∀ x y, τ x y = π x y + t * (π x y - σ x y) :=
    ⟨_, fun _ _ => rfl⟩
  have hτ0 : ∀ x y, 0 ≤ τ x y := fun x y => by
    rw [hτ x y]
    rcases le_or_gt (σ x y) (π x y) with h | h
    · exact add_nonneg (hπ.1 x y) (mul_nonneg ht0.le (sub_nonneg.2 h))
    · have h1 : t ≤ π x y / (σ x y - π x y) := by
        rw [ht]
        exact hqmin (x, y) (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
      have h2 := (le_div_iff₀ (sub_pos.2 h)).1 h1
      linarith
  have hτc : IsCoupling μ ν τ := by
    refine ⟨hτ0, fun x => ?_, fun y => ?_⟩
    · have h1 : ∑ y, τ x y = ∑ y, π x y + t * (∑ y, π x y - ∑ y, σ x y) := by
        simp only [hτ]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
      rw [h1, hπ.2.1 x, hσ.2.1 x, sub_self, mul_zero, add_zero]
    · have h1 : ∑ x, τ x y = ∑ x, π x y + t * (∑ x, π x y - ∑ x, σ x y) := by
        simp only [hτ]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
      rw [h1, hπ.2.2 y, hσ.2.2 y, sub_self, mul_zero, add_zero]
  have hcost : cost d τ = cost d π + t * (cost d π - cost d σ) := by
    have h1 : ∀ x, ∑ y, d x y * τ x y =
        ∑ y, d x y * π x y + t * (∑ y, d x y * π x y - ∑ y, d x y * σ x y) := fun x => by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun y _ => by
        rw [hτ x y]
        ring
    unfold cost
    simp only [h1]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
  have hτo : IsOptimal d μ ν τ := ⟨hτc, fun ρ hρ => by
    have h1 := mul_nonneg ht0.le (sub_nonneg.2 (hmin σ hσ))
    rw [hcost]
    linarith [hmin ρ hρ]⟩
  -- its support is smaller
  have hτq : τ q.1 q.2 = 0 := by
    have h1 : t * (σ q.1 q.2 - π q.1 q.2) = π q.1 q.2 := by
      rw [ht]
      exact div_mul_cancel₀ _ hdq.ne'
    rw [hτ q.1 q.2]
    linarith
  have hsub : (Finset.univ.filter fun q : V × V => τ q.1 q.2 ≠ 0) ⊆
      Finset.univ.filter fun q : V × V => π q.1 q.2 ≠ 0 := fun z hz => by
    have h1 := (Finset.mem_filter.1 hz).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ z, fun h2 => h1 ?_⟩
    rw [hτ z.1 z.2, h2, hsupp z.1 z.2 h2]
    ring
  have hlt : (Finset.univ.filter fun q : V × V => τ q.1 q.2 ≠ 0).card <
      (Finset.univ.filter fun q : V × V => π q.1 q.2 ≠ 0).card :=
    Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).2
      ⟨q, Finset.mem_filter.2 ⟨Finset.mem_univ q, hπq.ne'⟩,
        fun h => (Finset.mem_filter.1 h).2 hτq⟩)
  have h1 := hleast τ hτo
  omega

/-- Finitely many couplings contain an optimal one for every cost that has one. -/
theorem exists_finite_plans (hμ : IsProb μ) (hν : IsProb ν) :
    ∃ F : Finset (V × V) → V → V → ℝ, (∀ S, IsCoupling μ ν (F S)) ∧
      ∀ d : V → V → ℝ, (∃ π, IsOptimal d μ ν π) → ∃ S, IsOptimal d μ ν (F S) := by
  classical
  obtain ⟨π₀, hπ₀⟩ := exists_coupling hμ hν
  -- the only coupling with support in `S`, if there is one
  have h1 : ∀ S : Finset (V × V), ∃ π, IsCoupling μ ν π ∧ ∀ ρ, IsCoupling μ ν ρ →
      (∀ x y, (x, y) ∉ S → ρ x y = 0) →
      (∀ σ, IsCoupling μ ν σ → (∀ x y, (x, y) ∉ S → σ x y = 0) → σ = ρ) → π = ρ := fun S => by
    by_cases h : ∃ ρ, IsCoupling μ ν ρ ∧ (∀ x y, (x, y) ∉ S → ρ x y = 0) ∧
        ∀ σ, IsCoupling μ ν σ → (∀ x y, (x, y) ∉ S → σ x y = 0) → σ = ρ
    · obtain ⟨ρ, h2, h3, h4⟩ := h
      exact ⟨ρ, h2, fun ρ' _ _ h5 => h5 ρ h2 h3⟩
    · exact ⟨π₀, hπ₀, fun ρ h2 h3 h4 => absurd ⟨ρ, h2, h3, h4⟩ h⟩
  choose F hF hF' using h1
  refine ⟨F, hF, fun d hd => ?_⟩
  obtain ⟨π, hπ, huniq⟩ := exists_extreme_plan hd
  refine ⟨Finset.univ.filter fun q : V × V => π q.1 q.2 ≠ 0, ?_⟩
  have h2 : ∀ x y, (x, y) ∉ (Finset.univ.filter fun q : V × V => π q.1 q.2 ≠ 0) → π x y = 0 :=
    fun x y h => by
      by_contra h3
      exact h (Finset.mem_filter.2 ⟨Finset.mem_univ _, h3⟩)
  have h3 : F (Finset.univ.filter fun q : V × V => π q.1 q.2 ≠ 0) = π :=
    hF' _ π hπ.1 h2 fun σ hσ h4 => huniq σ hσ fun x y h5 =>
      h4 x y fun h6 => (Finset.mem_filter.1 h6).2 h5
  rw [h3]
  exact hπ

end plans

section linear

variable {G : SimpleGraph V} {p : V → V → ℝ}

/-- The cost of the plan `π` if the mass from `a` to `b` is moved along the path `P a b`. It is a
linear function of the lengths `v`. -/
def planLen (π : V → V → ℝ) (P : ∀ a b : V, G.Path a b) (v : V → V → ℝ) : ℝ :=
  ∑ a, ∑ b, π a b * len v (P a b).1

theorem len_lin (s t : ℝ) (v w : V → V → ℝ) {x y : V} (q : G.Walk x y) :
    len (fun a b => s * v a b + t * w a b) q = s * len v q + t * len w q := by
  induction q with
  | nil =>
    simp only [len_nil]
    ring
  | cons e q ih =>
    simp only [len_cons, ih]
    ring

theorem planLen_lin (π : V → V → ℝ) (P : ∀ a b : V, G.Path a b) (s t : ℝ) (v w : V → V → ℝ) :
    planLen π P (fun a b => s * v a b + t * w a b) = s * planLen π P v + t * planLen π P w := by
  unfold planLen
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [len_lin]
  ring

theorem planLen_mono {π : V → V → ℝ} (hπ : ∀ a b, 0 ≤ π a b) (P : ∀ a b : V, G.Path a b)
    {v w : V → V → ℝ} (h : ∀ a b, G.Adj a b → v a b ≤ w a b) : planLen π P v ≤ planLen π P w := by
  unfold planLen
  exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
    mul_le_mul_of_nonneg_left (len_mono h _) (hπ a b)

/-- **Lemma 2.3 (i)**. For fixed `x` and `y` the transport distance is the minimum of the linear
functions `planLen (F S) P`, where `S` runs over the finitely many sets of pairs of vertices and `P`
over the finitely many choices of paths. The coefficients are nonnegative. -/
theorem transMap_linear_paper (hp : IsKernel p) (hconn : G.Preconnected) (x y : V) :
    ∃ F : Finset (V × V) → V → V → ℝ, (∀ S a b, 0 ≤ F S a b) ∧
      ∀ w : V → V → ℝ, IsLength G w →
        (∀ S (P : ∀ a b : V, G.Path a b), transMap G p w x y ≤ planLen (F S) P w) ∧
        ∃ S, ∃ P : ∀ a b : V, G.Path a b, transMap G p w x y = planLen (F S) P w := by
  classical
  have h0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have h1 : 2 * (1 / 2 : ℝ) ≤ 1 := by norm_num
  have h1' : (1 / 2 : ℝ) ≤ 1 := by norm_num
  obtain ⟨F, hF, hF'⟩ := exists_finite_plans (isProb_lazy hp h0 h1' x) (isProb_lazy hp h0 h1' y)
  refine ⟨F, fun S => (hF S).1, fun w hw => ?_⟩
  obtain ⟨D, hD⟩ : ∃ D : V → V → ℝ, D = pathDist G w := ⟨_, rfl⟩
  have hdist := isDist_pathDist hconn hw.pos
  have hself := pathDist_self hw.pos
  have hsymm := pathDist_comm hconn hw.symm hw.pos
  have htri := pathDist_triangle hconn hw.pos
  have hD0 : ∀ a b, 0 ≤ pathDist G w a b := fun a b => hdist.nonneg hw.pos a b
  -- the transport distance as `W₁`, and an optimal plan
  have hk := isCurv_lly hconn hw.symm hw.pos p x y
  have hval : pathDist G w x y - 1 / 2 * (lly G p w x y * pathDist G w x y) =
      transMap G p w x y := by
    have h2 := lly_mul_dist hp hconn hw x y
    linarith
  have hW : W1 (pathDist G w) (lazyMeasure p (1 / 2) x) (lazyMeasure p (1 / 2) y) =
      transMap G p w x y := by
    rw [idleness_W1_paper hp hself hsymm htri h0 h1 hk, hval]
  have hdual := (idleness_paper hp hself hsymm htri h0 h1 hk).2
  have hopt : ∃ π, IsOptimal (pathDist G w) (lazyMeasure p (1 / 2) x)
      (lazyMeasure p (1 / 2) y) π := by
    obtain ⟨π, hπ, hc⟩ := exists_coupling_le (m := transMap G p w x y) hself hsymm htri
      (isProb_lazy hp h0 h1' x) (isProb_lazy hp h0 h1' y) fun f hf => by
        have h2 : mean p (1 / 2) f y - mean p (1 / 2) f x ≤
            pathDist G w x y - 1 / 2 * (lly G p w x y * pathDist G w x y) :=
          mem_upperBounds.1 hdual _ ⟨f, hf, rfl⟩
        have h3 : ∀ a, ∑ z, f z * lazyMeasure p (1 / 2) a z = mean p (1 / 2) f a := fun a => by
          rw [← sum_lazy hp (1 / 2) f a]
          exact Finset.sum_congr rfl fun z _ => mul_comm _ _
        rw [h3 y, h3 x, ← hval]
        exact h2
    refine ⟨π, hπ, fun ρ hρ => hc.trans ?_⟩
    rw [← hW]
    exact W1_le_cost hD0 hρ
  have hle : ∀ S (P : ∀ a b : V, G.Path a b),
      cost (pathDist G w) (F S) ≤ planLen (F S) P w := fun S P => by
    unfold cost planLen
    refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (hdist.le_len (P a b).1) ((hF S).1 a b)
  refine ⟨fun S P => ?_, ?_⟩
  · rw [← hW]
    exact (W1_le_cost hD0 (hF S)).trans (hle S P)
  · obtain ⟨S, hS⟩ := hF' (pathDist G w) hopt
    choose P hP using fun a b : V => hdist.exists_path hw.pos a b
    refine ⟨S, P, ?_⟩
    have h2 : planLen (F S) P w = cost (pathDist G w) (F S) := by
      unfold cost planLen
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [hP a b, mul_comm]
    rw [h2, ← hW]
    refine le_antisymm (W1_le_cost hD0 (hF S)) ?_
    exact le_W1 ⟨F S, hF S⟩ fun ρ hρ => hS.2 ρ hρ

/-- **Lemma 2.4 (iii)**, locally: near a length function `u` the transport map is linear on the
segments that start at `u`. -/
theorem exists_linear_radius (hp : IsKernel p) (hconn : G.Preconnected) {u : V → V → ℝ}
    (hu : IsLength G u) : ∃ r : ℝ, 0 < r ∧ ∀ v : V → V → ℝ, IsLength G v →
      (∀ a b, G.Adj a b → u a b ≤ v a b ∧ v a b ≤ (1 + r) * u a b) →
      ∀ s : ℝ, 0 ≤ s → s ≤ 1 → ∀ x y,
        transMap G p (fun a b => (1 - s) * u a b + s * v a b) x y =
          (1 - s) * transMap G p u x y + s * transMap G p v x y := by
  classical
  choose F hF0 hF using fun q : V × V => transMap_linear_paper (G := G) hp hconn q.1 q.2
  have hu0 : ∀ a b, G.Adj a b → 0 ≤ u a b := fun a b e => (hu.pos a b e).le
  have hT0 : ∀ x y, 0 ≤ transMap G p u x y := transMap_nonneg hp hconn hu0
  -- the gaps of the linear functions that are not active at `u`
  obtain ⟨g, hg⟩ : ∃ g : (V × V) × Finset (V × V) × (∀ a b : V, G.Path a b) → ℝ, ∀ i,
      g i = if transMap G p u i.1.1 i.1.2 < planLen (F i.1 i.2.1) i.2.2 u then
        (planLen (F i.1 i.2.1) i.2.2 u - transMap G p u i.1.1 i.1.2) /
          (transMap G p u i.1.1 i.1.2 + 1) else 1 := ⟨_, fun _ => rfl⟩
  have hgpos : ∀ i, 0 < g i := fun i => by
    rw [hg i]
    split_ifs with h
    · exact div_pos (sub_pos.2 h) (by linarith [hT0 i.1.1 i.1.2])
    · exact one_pos
  obtain ⟨r, hr0, hr⟩ : ∃ r : ℝ, 0 < r ∧ ∀ i, r ≤ g i := by
    have hfin : ∀ a b : V, Finite (G.Path a b) := fun a b => finite_path a b
    rcases isEmpty_or_nonempty ((V × V) × Finset (V × V) × (∀ a b : V, G.Path a b)) with h | h
    · exact ⟨1, one_pos, fun i => h.elim i⟩
    · obtain ⟨i, hi⟩ := Finite.exists_min g
      exact ⟨g i, hgpos i, hi⟩
  refine ⟨r, hr0, fun v hv hb s hs0 hs1 x y => ?_⟩
  have hv0 : ∀ a b, G.Adj a b → 0 ≤ v a b := fun a b e => (hv.pos a b e).le
  have hs1' : 0 ≤ 1 - s := sub_nonneg.2 hs1
  refine le_antisymm ?_ ?_
  · -- a linear function that is active at `v` is active at `u`
    obtain ⟨S, P, hSP⟩ := (hF (x, y) v hv).2
    have h1 : transMap G p u x y ≤ planLen (F (x, y) S) P u := (hF (x, y) u hu).1 S P
    have h2 : planLen (F (x, y) S) P u = transMap G p u x y := by
      by_contra hne
      have hlt : transMap G p u x y < planLen (F (x, y) S) P u := lt_of_le_of_ne h1 (Ne.symm hne)
      have h3 := hr ((x, y), S, P)
      rw [hg ((x, y), S, P)] at h3
      have h4 : r ≤ (planLen (F (x, y) S) P u - transMap G p u x y) /
          (transMap G p u x y + 1) := by
        rw [ite_eq_left hlt] at h3
        exact h3
      have hTu := hT0 x y
      rw [le_div_iff₀ (by linarith : 0 < transMap G p u x y + 1)] at h4
      have h5 : transMap G p v x y ≤ (1 + r) * transMap G p u x y :=
        transMap_le_mul hp hconn hv.pos hu.pos (by linarith) (fun a b e => (hb a b e).2) x y
      have h6 : planLen (F (x, y) S) P u ≤ planLen (F (x, y) S) P v :=
        planLen_mono (hF0 (x, y) S) P fun a b e => (hb a b e).1
      have hSP' : transMap G p v x y = planLen (F (x, y) S) P v := hSP
      linarith
    have hmix : IsLength G fun a b => (1 - s) * u a b + s * v a b := by
      refine ⟨fun a b => ?_, fun a b e => ?_⟩
      · show (1 - s) * u a b + s * v a b = (1 - s) * u b a + s * v b a
        rw [hu.symm a b, hv.symm a b]
      · have h3 := mul_nonneg hs0 (sub_nonneg.2 (hb a b e).1)
        have h4 := hu.pos a b e
        show 0 < (1 - s) * u a b + s * v a b
        linarith
    have h3 : transMap G p (fun a b => (1 - s) * u a b + s * v a b) x y ≤
        planLen (F (x, y) S) P (fun a b => (1 - s) * u a b + s * v a b) :=
      (hF (x, y) _ hmix).1 S P
    have hSP' : transMap G p v x y = planLen (F (x, y) S) P v := hSP
    rw [planLen_lin, h2, ← hSP'] at h3
    exact h3
  · have h1 := transMap_add hp hconn (u := fun a b => (1 - s) * u a b)
      (v := fun a b => s * v a b) (fun a b e => mul_nonneg hs1' (hu0 a b e))
      (fun a b e => mul_nonneg hs0 (hv0 a b e)) x y
    rw [transMap_smul hp hconn hu0 hs1' x y, transMap_smul hp hconn hv0 hs0 x y] at h1
    exact h1

end linear

end LLYFlow
