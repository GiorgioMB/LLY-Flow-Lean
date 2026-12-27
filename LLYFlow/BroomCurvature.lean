/-
  Proposition 7.14 for `B_{g,q}`, geometry: if the edge lengths satisfy the equations and inequalities of
  `IsBroomMetric`, they form an Einstein metric on `B_{g,q}` with `g = m + 1`. For each type of edge
  an explicit potential gives the upper bound for the curvature. The lower bound uses only the
  lengths of the neighbouring edges and, for the two cycle edges at `v_0`, the way around the cycle.
-/
module

public import LLYFlow.Broom

@[expose] public section

set_option linter.unusedSectionVars false

namespace LLYFlow

/-- The lengths `a j` of `c_j`, `η` of `v_0 h` and `ℓ` of the leaf edges satisfy the equations of an
unbalanced Einstein metric with constant `-lam` on `B_{m+1,q}`. `S i` is the length of the arc
`v_0 v_1 … v_i`, so `S (m + 1)` is the length of the cycle. -/
structure IsBroomMetric (m q : ℕ) (a S : ℕ → ℝ) (η ℓ lam : ℝ) : Prop where
  pos : ∀ j, 0 < a j
  hub_pos : 0 < η
  leaf_pos : 0 < ℓ
  S_zero : S 0 = 0
  S_succ : ∀ i, S (i + 1) = S i + a (i + 1)
  symm₁ : a (m + 1) = a 1
  symm₂ : a m = a 2
  window : ∀ j, j + 2 ≤ m → 2 * (a (j + 1) + a (j + 2) + a (j + 3)) ≤ S (m + 1)
  unbalanced : S (m + 1) < 2 * (a (m + 1) + a 1 + a 2)
  cycle_eq : ∀ j, j + 2 ≤ m → a (j + 2) - (a (j + 1) + a (j + 3)) / 2 = -lam * a (j + 2)
  wrap_eq : -η / 3 + (a 1 - a 2) / 2 + (2 * (a (m + 1) + a 1 + a 2) - S (m + 1)) / 3 = -lam * a 1
  hub_eq : (η - 2 * a 1) / 3 + (η - q * ℓ) / ((q : ℝ) + 1) = -lam * η
  leaf_eq : ℓ + (2 * ℓ - η - q * ℓ) / ((q : ℝ) + 1) = -lam * ℓ

section real

theorem div_mono {x y z : ℝ} (h : x ≤ y) (hz : 0 ≤ z) : x / z ≤ y / z := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right h (inv_nonneg.2 hz)

theorem abs_shift_lip {x y z δ : ℝ} (h1 : x - y ≤ δ) (h2 : y - x ≤ δ) :
    |x - z| - |y - z| ≤ δ := by
  have h := abs_sub_abs_le_abs_sub (x - z) (y - z)
  have e : x - z - (y - z) = x - y := by ring
  rw [e] at h
  exact h.trans (abs_le.2 ⟨by linarith, h1⟩)

/-- The distance on a circle of length `L` is `1`-Lipschitz along an arc. -/
theorem min_lip {L x y δ : ℝ} (h1 : x - y ≤ δ) (h2 : y - x ≤ δ) :
    |min x (L - x) - min y (L - y)| ≤ δ := by
  have key : ∀ s t : ℝ, s - t ≤ δ → t - s ≤ δ → min s (L - s) - min t (L - t) ≤ δ := by
    intro s t h1 h2
    rcases min_choice t (L - t) with e | e
    · rw [e]
      have := min_le_left s (L - s)
      linarith
    · rw [e]
      have := min_le_right s (L - s)
      linarith
  have k1 := key x y h1 h2
  have k2 := key y x h2 h1
  exact abs_le.2 ⟨by linarith, k1⟩

/-- The same across the point where the circle is cut open. -/
theorem min_close {A B δ : ℝ} (hδ : 0 ≤ δ) : |min (A - δ) (B + δ) - min B A| ≤ δ := by
  have k1 : min (A - δ) (B + δ) - min B A ≤ δ := by
    rcases min_choice B A with e | e
    · rw [e]
      have := min_le_right (A - δ) (B + δ)
      linarith
    · rw [e]
      have := min_le_left (A - δ) (B + δ)
      linarith
  have k2 : min B A - min (A - δ) (B + δ) ≤ δ := by
    rcases min_choice (A - δ) (B + δ) with e | e
    · rw [e]
      have := min_le_right B A
      linarith
    · rw [e]
      have := min_le_left B A
      linarith
  exact abs_le.2 ⟨by linarith, k1⟩

end real

namespace IsBroomMetric

variable {m q : ℕ} {a S : ℕ → ℝ} {η ℓ lam : ℝ} {f : BVert (m + 1) q → ℝ}

theorem S_mono (M : IsBroomMetric m q a S η ℓ lam) {i k : ℕ} (h : i ≤ k) : S i ≤ S k := by
  have key : ∀ d, S i ≤ S (i + d) := by
    intro d
    induction d with
    | zero => exact le_rfl
    | succ d ih =>
      have h1 : S (i + (d + 1)) = S (i + d) + a (i + d + 1) := M.S_succ (i + d)
      have h2 := M.pos (i + d + 1)
      linarith
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  exact key d

theorem S_nonneg (M : IsBroomMetric m q a S η ℓ lam) (i : ℕ) : 0 ≤ S i := by
  have h := M.S_mono (Nat.zero_le i)
  rwa [M.S_zero] at h

theorem S_one (M : IsBroomMetric m q a S η ℓ lam) : S 1 = a 1 := by
  have h1 : S 1 = S 0 + a 1 := M.S_succ 0
  have h2 := M.S_zero
  linarith

theorem S_two (M : IsBroomMetric m q a S η ℓ lam) : S 2 = a 1 + a 2 := by
  have h1 : S 2 = S 1 + a 2 := M.S_succ 1
  have h2 := M.S_one
  linarith

/-- The first window; it bounds the lengths of `c_1` and `c_2`. -/
theorem window_zero (M : IsBroomMetric m q a S η ℓ lam) (hm : 2 ≤ m) :
    2 * (a 1 + a 2 + a 3) ≤ S (m + 1) :=
  M.window 0 (by omega)

theorem hw (M : IsBroomMetric m q a S η ℓ lam) (x y : BVert (m + 1) q)
    (_ : (broom (m + 1) q).Adj x y) : 0 < bw a η ℓ x y :=
  bw_pos M.pos M.hub_pos M.leaf_pos x y

section lipschitz

variable (M : IsBroomMetric m q a S η ℓ lam)
  (hf : Lip (pathDist (broom (m + 1) q) (bw a η ℓ)) f)

include M hf

theorem e_succ {i : ℕ} (hi : i + 1 < m + 1) :
    |f (cyc i (by omega)) - f (cyc (i + 1) hi)| ≤ a (i + 1) := by
  have h := hf.edge M.hw (adj_succ hi)
  rwa [bw_succ hi] at h

theorem e_close (hm : 2 ≤ m) :
    |f (cyc 0 (by omega)) - f (cyc m (by omega))| ≤ a (m + 1) := by
  have h := hf.edge M.hw (adj_close (g := m + 1) (q := q) rfl (by omega)).symm
  rwa [bw_close rfl hm] at h

theorem e_hub : |f (cyc 0 (by omega)) - f hub| ≤ η :=
  hf.edge M.hw (adj_cyc_hub.2 rfl)

theorem e_leaf (k : Fin q) : |f hub - f (leaf k)| ≤ ℓ :=
  hf.edge M.hw (adj_hub_leaf k)

/-- A Lipschitz function changes along an arc by at most its length. -/
theorem arc {i k : ℕ} (hik : i ≤ k) (hk : k < m + 1) :
    |f (cyc i (by omega)) - f (cyc k hk)| ≤ S k - S i := by
  have key : ∀ d (h : i + d < m + 1),
      |f (cyc i (by omega)) - f (cyc (i + d) h)| ≤ S (i + d) - S i := by
    intro d
    induction d with
    | zero =>
      intro h
      show |f (cyc i _) - f (cyc i _)| ≤ S i - S i
      rw [sub_self, sub_self, abs_zero]
    | succ d ih =>
      intro h
      have h1 := ih (by omega)
      have h2 : |f (cyc (i + d) (by omega)) - f (cyc (i + d + 1) h)| ≤ a (i + d + 1) :=
        e_succ M hf h
      have h3 : S (i + d + 1) = S (i + d) + a (i + d + 1) := M.S_succ (i + d)
      have h4 := abs_sub_le (f (cyc i (by omega))) (f (cyc (i + d) (by omega)))
        (f (cyc (i + d + 1) h))
      show |f (cyc i _) - f (cyc (i + d + 1) h)| ≤ S (i + d + 1) - S i
      linarith
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hik
  exact key d hk

end lipschitz

section edges

variable [DecidableRel (broom (m + 1) q).Adj]

/-- The leaf edges. -/
theorem einstein_leaf (M : IsBroomMetric m q a S η ℓ lam) (hm : 2 ≤ m) (k : Fin q) :
    EdgeEinstein (broom (m + 1) q) (bw a η ℓ) (simpleWalk (broom (m + 1) q)) (-lam)
      hub (leaf k) := by
  have hq : (0 : ℝ) < (q : ℝ) + 1 := by positivity
  have hη := M.hub_pos
  have hℓ := M.leaf_pos
  have hone : (if k = k then 2 * ℓ else 0) = 2 * ℓ := by simp
  have hsum : ∑ j : Fin q, ((if j = k then 2 * ℓ else 0) - ℓ) = 2 * ℓ - q * ℓ := by
    simp [Finset.sum_sub_distrib]
  have hval : (-η + (2 * ℓ - q * ℓ)) / ((q : ℝ) + 1) + ℓ = -lam * ℓ := by
    rw [← M.leaf_eq]; ring
  obtain ⟨F, hFc, hFh, hFl⟩ : ∃ F : BVert (m + 1) q → ℝ,
      (∀ i (hi : i < m + 1), F (cyc i hi) = -η) ∧ F hub = 0 ∧
        ∀ j, F (leaf j) = (if j = k then 2 * ℓ else 0) - ℓ :=
    exists_pot (fun _ => -η) 0 fun j => (if j = k then 2 * ℓ else 0) - ℓ
  have hFk : F (leaf k) = ℓ := by rw [hFl, hone]; ring
  have hs' : ∑ j : Fin q, (F (leaf j) - F hub) = 2 * ℓ - q * ℓ := by
    rw [← hsum]
    exact Finset.sum_congr rfl fun j _ => by rw [hFl, hFh, sub_zero]
  refine edgeEinstein_of (broom_preconnected (Nat.succ_pos m)) M.hw (adj_hub_leaf k) (F := F)
    ?_ hFh hFk ?_ ?_
  · refine edgeLip_broom (φ := fun _ => -η) (ψ := fun j => (if j = k then 2 * ℓ else 0) - ℓ)
      rfl hm hFc hFh hFl ?_ ?_ ?_ ?_
    · intro i _
      show |-η - -η| ≤ a (i + 1)
      rw [sub_self, abs_zero]; exact (M.pos _).le
    · show |-η - -η| ≤ a (m + 1)
      rw [sub_self, abs_zero]; exact (M.pos _).le
    · show |-η - 0| ≤ η
      rw [sub_zero, abs_neg, abs_of_pos hη]
    · intro j
      show |0 - ((if j = k then 2 * ℓ else 0) - ℓ)| ≤ ℓ
      rw [abs_le]
      split_ifs <;> constructor <;> linarith
  · show lap _ F hub - lap _ F (leaf k) = -lam * ℓ
    rw [lap_hub F (Nat.succ_pos m), lap_leaf, hs', hFc, hFk, hFh, ← hval]
    ring
  · intro f hf h0 h1
    have h1' : f (leaf k) = ℓ := h1
    have b0 := abs_le.1 (e_hub M hf)
    have hj : ∀ j : Fin q, (if j = k then 2 * ℓ else 0) - ℓ ≤ f (leaf j) - f hub := by
      intro j
      by_cases hjk : j = k
      · have e : f (leaf j) = ℓ := by rw [hjk]; exact h1'
        have e' : (if j = k then 2 * ℓ else 0) = 2 * ℓ := by simp [hjk]
        rw [e, e', h0]; linarith
      · have b := abs_le.1 (e_leaf M hf j)
        have e' : (if j = k then 2 * ℓ else 0) = 0 := by simp [hjk]
        rw [e']; linarith [b.2]
    have hs : 2 * ℓ - q * ℓ ≤ ∑ j : Fin q, (f (leaf j) - f hub) := by
      rw [← hsum]; exact Finset.sum_le_sum fun j _ => hj j
    have hA : -η + (2 * ℓ - q * ℓ) ≤
        (f (cyc 0 (Nat.succ_pos m)) - f hub) + ∑ j : Fin q, (f (leaf j) - f hub) := by
      linarith [b0.1]
    have hB := div_mono hA hq.le
    show -lam * ℓ ≤ lap _ f hub - lap _ f (leaf k)
    rw [lap_hub f (Nat.succ_pos m), lap_leaf, ← hval]
    linarith

/-- The edge `v_0 h`. -/
theorem einstein_hub (M : IsBroomMetric m q a S η ℓ lam) (hm : 2 ≤ m) :
    EdgeEinstein (broom (m + 1) q) (bw a η ℓ) (simpleWalk (broom (m + 1) q)) (-lam)
      (cyc 0 (Nat.succ_pos m)) hub := by
  have hq : (0 : ℝ) < (q : ℝ) + 1 := by positivity
  have hη := M.hub_pos
  have hℓ := M.leaf_pos
  have hS1 := M.S_one
  have hw0 := M.window_zero hm
  have p1 := M.pos 1
  have p2 := M.pos 2
  have p3 := M.pos 3
  have hs1 := M.symm₁
  have hSm : S (m + 1) = S m + a (m + 1) := M.S_succ m
  have hL := M.S_nonneg (m + 1)
  have e0 : min (S 0) (S (m + 1) - S 0) = 0 := by
    rw [M.S_zero, sub_zero]; exact min_eq_left hL
  have e1 : min (S 1) (S (m + 1) - S 1) = a 1 := by
    rw [hS1]; exact min_eq_left (by linarith)
  have em : min (S m) (S (m + 1) - S m) = a (m + 1) := by
    have h : S (m + 1) - S m = a (m + 1) := by linarith
    rw [h]; exact min_eq_right (by linarith)
  obtain ⟨F, hFc, hFh, hFl⟩ : ∃ F : BVert (m + 1) q → ℝ,
      (∀ i (hi : i < m + 1), F (cyc i hi) = -min (S i) (S (m + 1) - S i)) ∧ F hub = η ∧
        ∀ j : Fin q, F (leaf j) = η + ℓ :=
    exists_pot (fun i => -min (S i) (S (m + 1) - S i)) η fun _ => η + ℓ
  have v0 : F (cyc 0 (Nat.succ_pos m)) = 0 := by rw [hFc, e0, neg_zero]
  have v1 : F (cyc 1 (by omega)) = -a 1 := by rw [hFc, e1]
  have vm : F (cyc m (by omega)) = -a (m + 1) := by rw [hFc, em]
  have hs' : ∑ j : Fin q, (F (leaf j) - F hub) = q * ℓ := by
    calc ∑ j : Fin q, (F (leaf j) - F hub) = ∑ _j : Fin q, ℓ :=
          Finset.sum_congr rfl fun j _ => by rw [hFl, hFh]; ring
      _ = q * ℓ := by simp
  refine edgeEinstein_of (broom_preconnected (Nat.succ_pos m)) M.hw (adj_cyc_hub.2 rfl) (F := F)
    ?_ v0 hFh ?_ ?_
  · refine edgeLip_broom (φ := fun i => -min (S i) (S (m + 1) - S i)) (ψ := fun _ => η + ℓ)
      rfl hm hFc hFh hFl ?_ ?_ ?_ ?_
    · intro i _
      show |-min (S i) (S (m + 1) - S i) - -min (S (i + 1)) (S (m + 1) - S (i + 1))| ≤ a (i + 1)
      have h1 := M.S_succ i
      have h2 := M.pos (i + 1)
      rw [neg_sub_neg]
      exact min_lip (by linarith) (by linarith)
    · show |-min (S m) (S (m + 1) - S m) - -min (S 0) (S (m + 1) - S 0)| ≤ a (m + 1)
      rw [em, e0, neg_zero, sub_zero, abs_neg, abs_of_pos (M.pos (m + 1))]
    · show |-min (S 0) (S (m + 1) - S 0) - η| ≤ η
      rw [e0, neg_zero, zero_sub, abs_neg, abs_of_pos hη]
    · intro j
      show |η - (η + ℓ)| ≤ ℓ
      rw [abs_le]
      constructor <;> linarith
  · show lap _ F (cyc 0 (Nat.succ_pos m)) - lap _ F hub = -lam * η
    rw [lap_zero F rfl hm, lap_hub F (Nat.succ_pos m), hs', v0, v1, vm, hFh, ← M.hub_eq, hs1]
    ring
  · intro f hf h0 h1
    have h1' : f hub = η := h1
    have b1 : |f (cyc 0 (Nat.succ_pos m)) - f (cyc 1 (by omega))| ≤ a 1 :=
      e_succ M hf (i := 0) (by omega)
    have bm := abs_le.1 (e_close M hf hm)
    have hs : ∑ j : Fin q, (f (leaf j) - f hub) ≤ q * ℓ := by
      calc ∑ j : Fin q, (f (leaf j) - f hub) ≤ ∑ _j : Fin q, ℓ :=
            Finset.sum_le_sum fun j _ => by
              have b := abs_le.1 (e_leaf M hf j)
              linarith [b.1]
        _ = q * ℓ := by simp
    have hA : (f (cyc 0 (Nat.succ_pos m)) - f hub) + ∑ j : Fin q, (f (leaf j) - f hub) ≤
        -(η - q * ℓ) := by
      linarith
    have hB := div_mono hA hq.le
    rw [neg_div] at hB
    have b1' : -a 1 ≤ f (cyc 1 (by omega)) := by
      have h := (abs_le.1 b1).2
      rw [h0] at h
      linarith
    have bm' : -a 1 ≤ f (cyc m (by omega)) := by
      have h := bm.2
      rw [h0] at h
      linarith
    show -lam * η ≤ lap _ f (cyc 0 (Nat.succ_pos m)) - lap _ f hub
    rw [lap_zero f rfl hm, lap_hub f (Nat.succ_pos m), ← M.hub_eq]
    linarith

/-- The cycle edge `c_1`, for which transport around the cycle is cheaper. -/
theorem einstein_wrap₁ (M : IsBroomMetric m q a S η ℓ lam) (hm : 2 ≤ m) :
    EdgeEinstein (broom (m + 1) q) (bw a η ℓ) (simpleWalk (broom (m + 1) q)) (-lam)
      (cyc 0 (Nat.succ_pos m)) (cyc 1 (by omega)) := by
  have hη := M.hub_pos
  have hℓ := M.leaf_pos
  have hS1 := M.S_one
  have hS2 := M.S_two
  have hw0 := M.window_zero hm
  have p1 := M.pos 1
  have p2 := M.pos 2
  have p3 := M.pos 3
  have hs1 := M.symm₁
  have hub' := M.unbalanced
  have hSm : S (m + 1) = S m + a (m + 1) := M.S_succ m
  have hwe : bw a η ℓ (cyc 0 (Nat.succ_pos m) : BVert (m + 1) q) (cyc 1 (by omega)) = a 1 :=
    bw_succ (i := 0) (by omega)
  have q0 : S 2 - |S 0 - S 2| = 0 := by
    rw [M.S_zero, zero_sub, abs_neg, abs_of_nonneg (M.S_nonneg 2), sub_self]
  have q1 : S 2 - |S 1 - S 2| = a 1 := by
    have h : S 1 - S 2 = -a 2 := by linarith
    rw [h, abs_neg, abs_of_pos p2]; linarith
  have qm : S 2 - |S m - S 2| = 2 * S 2 - S m := by
    rw [abs_of_nonneg (sub_nonneg.2 (M.S_mono hm))]; ring
  obtain ⟨F, hFc, hFh, hFl⟩ : ∃ F : BVert (m + 1) q → ℝ,
      (∀ i (hi : i < m + 1), F (cyc i hi) = S 2 - |S i - S 2|) ∧ F hub = -η ∧
        ∀ j : Fin q, F (leaf j) = -η :=
    exists_pot (fun i => S 2 - |S i - S 2|) (-η) fun _ => -η
  have v0 : F (cyc 0 (Nat.succ_pos m)) = 0 := by rw [hFc, q0]
  have v1 : F (cyc 1 (by omega)) = a 1 := by rw [hFc, q1]
  have v2 : F (cyc 2 (by omega)) = S 2 := by rw [hFc, sub_self, abs_zero, sub_zero]
  have vm : F (cyc m (by omega)) = 2 * S 2 - S m := by rw [hFc, qm]
  have hl1 : ∀ f : BVert (m + 1) q → ℝ,
      lap (simpleWalk (broom (m + 1) q)) f (cyc 1 (by omega)) =
        ((f (cyc 0 (by omega)) - f (cyc 1 (by omega))) +
          (f (cyc 2 (by omega)) - f (cyc 1 (by omega)))) / 2 :=
    fun f => lap_mid f (k := 0) (by omega)
  refine edgeEinstein_of (broom_preconnected (Nat.succ_pos m)) M.hw (adj_succ (i := 0) (by omega))
    (F := F) ?_ v0 (v1.trans hwe.symm) ?_ ?_
  · refine edgeLip_broom (φ := fun i => S 2 - |S i - S 2|) (ψ := fun _ => -η)
      rfl hm hFc hFh hFl ?_ ?_ ?_ ?_
    · intro i _
      show |S 2 - |S i - S 2| - (S 2 - |S (i + 1) - S 2|)| ≤ a (i + 1)
      have h1 := M.S_succ i
      have h2 := M.pos (i + 1)
      have k1 := abs_shift_lip (x := S i) (y := S (i + 1)) (z := S 2) (δ := a (i + 1))
        (by linarith) (by linarith)
      have k2 := abs_shift_lip (x := S (i + 1)) (y := S i) (z := S 2) (δ := a (i + 1))
        (by linarith) (by linarith)
      rw [abs_le]
      constructor <;> linarith
    · show |S 2 - |S m - S 2| - (S 2 - |S 0 - S 2|)| ≤ a (m + 1)
      rw [q0, qm, sub_zero, abs_le]
      constructor <;> linarith
    · show |S 2 - |S 0 - S 2| - -η| ≤ η
      rw [q0, zero_sub, neg_neg, abs_of_pos hη]
    · intro j
      show |-η - -η| ≤ ℓ
      rw [sub_self, abs_zero]; exact hℓ.le
  · rw [hwe]
    show lap _ F (cyc 0 (Nat.succ_pos m)) - lap _ F (cyc 1 (by omega)) = -lam * a 1
    rw [lap_zero F rfl hm, hl1 F, v0, v1, v2, vm, hFh]
    have h := M.wrap_eq
    linarith
  · intro f hf h0 h1
    rw [hwe] at h1
    have bh := abs_le.1 (e_hub M hf)
    have b2 : |f (cyc 1 (by omega)) - f (cyc 2 (by omega))| ≤ a 2 :=
      e_succ M hf (i := 1) (by omega)
    have b2' := abs_le.1 b2
    have bm := abs_le.1 (arc M hf (i := 2) (k := m) hm (by omega))
    rw [hwe]
    show -lam * a 1 ≤ lap _ f (cyc 0 (Nat.succ_pos m)) - lap _ f (cyc 1 (by omega))
    rw [lap_zero f rfl hm, hl1 f, h0, h1]
    rw [h0] at bh
    rw [h1] at b2'
    have h := M.wrap_eq
    linarith [bh.2, b2'.1, bm.2]

end edges

end IsBroomMetric

end LLYFlow
