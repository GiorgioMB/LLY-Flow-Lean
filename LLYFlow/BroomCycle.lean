/-
  Proposition 7.14 for `B_{g,q}`, geometry, continued: the remaining cycle edges, and the conclusion that a solution of
  `IsBroomMetric` is an Einstein metric.
-/
module

public import LLYFlow.BroomCurvature

@[expose] public section

set_option linter.unusedSectionVars false

namespace LLYFlow

namespace IsBroomMetric

variable {m q : ℕ} {a S : ℕ → ℝ} {η ℓ lam : ℝ}

/-- The cycle edge `c_g`, the mirror image of `c_1`. -/
theorem einstein_wrap₂ {n : ℕ} [DecidableRel (broom (n + 1 + 1) q).Adj]
    (M : IsBroomMetric (n + 1) q a S η ℓ lam) (hn : 1 ≤ n) :
    EdgeEinstein (broom (n + 1 + 1) q) (bw a η ℓ) (simpleWalk (broom (n + 1 + 1) q)) (-lam)
      (cyc 0 (by omega)) (cyc (n + 1) (by omega)) := by
  have hm : 2 ≤ n + 1 := by omega
  have hη := M.hub_pos
  have hℓ := M.leaf_pos
  have hS1 := M.S_one
  have hw0 := M.window_zero hm
  have p1 := M.pos 1
  have p2 := M.pos 2
  have p3 := M.pos 3
  have hs1 := M.symm₁
  have hs2 := M.symm₂
  have hub' := M.unbalanced
  have hSm : S (n + 1 + 1) = S (n + 1) + a (n + 1 + 1) := M.S_succ (n + 1)
  have hSn : S (n + 1) = S n + a (n + 1) := M.S_succ n
  have h1n : S 1 ≤ S n := M.S_mono hn
  have hwe : bw a η ℓ (cyc 0 (by omega) : BVert (n + 1 + 1) q) (cyc (n + 1) (by omega)) =
      a (n + 1 + 1) := bw_close rfl hm
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = a (n + 1 + 1) + a (n + 1) := ⟨_, rfl⟩
  obtain ⟨φ, hφ0, hφ⟩ : ∃ φ : ℕ → ℝ, φ 0 = 0 ∧ ∀ i, φ (i + 1) = K - |S (i + 1) - S n| :=
    ⟨fun i => if i = 0 then 0 else K - |S i - S n|, by simp, fun i => by simp⟩
  have f1 : φ 1 = K - (S n - S 1) := by
    have h : φ 1 = K - |S 1 - S n| := hφ 0
    rw [h, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h1n)]
  have fn : φ n = K := by
    obtain ⟨k, hk⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have h := hφ k
    rw [← hk, sub_self, abs_zero, sub_zero] at h
    exact h
  have fm : φ (n + 1) = a (n + 1 + 1) := by
    have h : S (n + 1) - S n = a (n + 1) := by linarith
    rw [hφ, h, abs_of_pos (M.pos (n + 1)), hK]; ring
  obtain ⟨F, hFc, hFh, hFl⟩ : ∃ F : BVert (n + 1 + 1) q → ℝ,
      (∀ i (hi : i < n + 1 + 1), F (cyc i hi) = φ i) ∧ F hub = -η ∧
        ∀ j : Fin q, F (leaf j) = -η :=
    exists_pot φ (-η) fun _ => -η
  have v0 : F (cyc 0 (by omega)) = 0 := by rw [hFc, hφ0]
  have v1 : F (cyc 1 (by omega)) = K - (S n - S 1) := by rw [hFc, f1]
  have vn : F (cyc n (by omega)) = K := by rw [hFc, fn]
  have vm : F (cyc (n + 1) (by omega)) = a (n + 1 + 1) := by rw [hFc, fm]
  have hl : ∀ f : BVert (n + 1 + 1) q → ℝ,
      lap (simpleWalk (broom (n + 1 + 1) q)) f (cyc (n + 1) (by omega)) =
        ((f (cyc n (by omega)) - f (cyc (n + 1) (by omega))) +
          (f (cyc 0 (by omega)) - f (cyc (n + 1) (by omega)))) / 2 :=
    fun f => lap_last f (k := n) rfl (by omega)
  refine edgeEinstein_of (broom_preconnected (by omega)) M.hw
    (adj_close (m := n + 1) rfl (by omega)).symm (F := F) ?_ v0 (vm.trans hwe.symm) ?_ ?_
  · refine edgeLip_broom (φ := φ) (ψ := fun _ => -η) rfl hm hFc hFh hFl ?_ ?_ ?_ ?_
    · intro i hi
      rcases i with _ | i
      · show |φ 0 - φ 1| ≤ a 1
        rw [hφ0, f1, abs_le]
        constructor <;> linarith
      · have h1 : S (i + 1 + 1) = S (i + 1) + a (i + 1 + 1) := M.S_succ (i + 1)
        have h2 := M.pos (i + 1 + 1)
        have k1 := abs_shift_lip (x := S (i + 1)) (y := S (i + 1 + 1)) (z := S n)
          (δ := a (i + 1 + 1)) (by linarith) (by linarith)
        have k2 := abs_shift_lip (x := S (i + 1 + 1)) (y := S (i + 1)) (z := S n)
          (δ := a (i + 1 + 1)) (by linarith) (by linarith)
        rw [hφ i, hφ (i + 1), abs_le]
        constructor <;> linarith
    · rw [fm, hφ0, sub_zero, abs_of_pos (M.pos (n + 1 + 1))]
    · rw [hφ0, zero_sub, neg_neg, abs_of_pos hη]
    · intro j
      show |-η - -η| ≤ ℓ
      rw [sub_self, abs_zero]; exact hℓ.le
  · rw [hwe]
    show lap _ F (cyc 0 (by omega)) - lap _ F (cyc (n + 1) (by omega)) = -lam * a (n + 1 + 1)
    rw [lap_zero F rfl hm, hl F, v0, v1, vn, vm, hFh, hs1]
    have h := M.wrap_eq
    linarith
  · intro f hf h0 h1
    rw [hwe] at h1
    have bh := abs_le.1 (e_hub M hf)
    have bn := abs_le.1 (e_succ M hf (i := n) (by omega))
    have b1 := abs_le.1 (arc M hf (i := 1) (k := n) hn (by omega))
    rw [hwe, hs1]
    show -lam * a 1 ≤ lap _ f (cyc 0 (by omega)) - lap _ f (cyc (n + 1) (by omega))
    rw [lap_zero f rfl hm, hl f, h0, h1]
    rw [h0] at bh
    rw [h1] at bn
    have h := M.wrap_eq
    linarith [bh.2, bn.2, b1.1]

variable [DecidableRel (broom (m + 1) q).Adj]

/-- The vertex after `v_{j+2}` on the cycle: it is `v_{j+3}`, or `v_0` if `j + 2 = m`. -/
theorem next_vertex (M : IsBroomMetric m q a S η ℓ lam) (hm : 2 ≤ m) {j : ℕ} (hj : j + 2 ≤ m) :
    ∃ z : BVert (m + 1) q,
      (∀ f : BVert (m + 1) q → ℝ,
        lap (simpleWalk (broom (m + 1) q)) f (cyc (j + 2) (by omega)) =
          ((f (cyc (j + 1) (by omega)) - f (cyc (j + 2) (by omega))) +
            (f z - f (cyc (j + 2) (by omega)))) / 2) ∧
      (∀ f : BVert (m + 1) q → ℝ, Lip (pathDist (broom (m + 1) q) (bw a η ℓ)) f →
        |f (cyc (j + 2) (by omega)) - f z| ≤ a (j + 3)) ∧
      ∃ i, (∃ hi : i < m + 1, z = cyc i hi) ∧ (i = j + 3 ∨ i = 0 ∧ m = j + 2) := by
  rcases Nat.lt_or_ge (j + 2) m with h | h
  · exact ⟨cyc (j + 3) (by omega), fun f => lap_mid f (k := j + 1) (by omega),
      fun f hf => e_succ M hf (i := j + 2) (by omega), j + 3, ⟨by omega, rfl⟩, Or.inl rfl⟩
  · obtain rfl : m = j + 2 := by omega
    refine ⟨cyc 0 (by omega), fun f => lap_last f (k := j + 1) rfl (by omega), fun f hf => ?_,
      0, ⟨by omega, rfl⟩, Or.inr ⟨rfl, rfl⟩⟩
    rw [abs_sub_comm]
    exact e_close M hf hm

/-- The cycle edges `c_2, …, c_{g-1}`, for which the tree formula holds. -/
theorem einstein_mid (M : IsBroomMetric m q a S η ℓ lam) (hm : 2 ≤ m) {j : ℕ} (hj : j + 2 ≤ m) :
    EdgeEinstein (broom (m + 1) q) (bw a η ℓ) (simpleWalk (broom (m + 1) q)) (-lam)
      (cyc (j + 1) (by omega)) (cyc (j + 2) (by omega)) := by
  have hη := M.hub_pos
  have hℓ := M.leaf_pos
  have p1 := M.pos (j + 1)
  have p2 := M.pos (j + 2)
  have p3 := M.pos (j + 3)
  have hW := M.window j hj
  have s1 : S (j + 1) = S j + a (j + 1) := M.S_succ j
  have s2 : S (j + 2) = S (j + 1) + a (j + 2) := M.S_succ (j + 1)
  have s3 : S (j + 3) = S (j + 2) + a (j + 3) := M.S_succ (j + 2)
  have hSj := M.S_nonneg j
  have hSm : S (m + 1) = S m + a (m + 1) := M.S_succ m
  have hjm : S j ≤ S m := M.S_mono (by omega)
  have hL := M.S_nonneg (m + 1)
  have hj0 : |S 0 - S j| = S j := by rw [M.S_zero, zero_sub, abs_neg, abs_of_nonneg hSj]
  -- the distance from `v_j` on the cycle
  obtain ⟨D, hD⟩ : ∃ D : ℕ → ℝ, ∀ i, D i = min |S i - S j| (S (m + 1) - |S i - S j|) :=
    ⟨_, fun _ => rfl⟩
  have d0 : D j = 0 := by
    rw [hD, sub_self, abs_zero, sub_zero]; exact min_eq_left hL
  have d1 : D (j + 1) = a (j + 1) := by
    have h : S (j + 1) - S j = a (j + 1) := by linarith
    rw [hD, h, abs_of_pos p1]; exact min_eq_left (by linarith)
  have d2 : D (j + 2) = a (j + 1) + a (j + 2) := by
    have h : S (j + 2) - S j = a (j + 1) + a (j + 2) := by linarith
    have h' : 0 < a (j + 1) + a (j + 2) := by linarith
    rw [hD, h, abs_of_pos h']; exact min_eq_left (by linarith)
  have dz : ∀ i, (i = j + 3 ∨ i = 0 ∧ m = j + 2) →
      D i = a (j + 1) + a (j + 2) + a (j + 3) := by
    rintro i (rfl | ⟨rfl, hmj⟩)
    · have h : S (j + 3) - S j = a (j + 1) + a (j + 2) + a (j + 3) := by linarith
      have h' : 0 < a (j + 1) + a (j + 2) + a (j + 3) := by linarith
      rw [hD, h, abs_of_pos h']; exact min_eq_left (by linarith)
    · have h4 : S (m + 1) = S (j + 3) := by subst hmj; rfl
      have h5 : min (S j) (S (m + 1) - S j) = S (m + 1) - S j := min_eq_right (by linarith)
      rw [hD, hj0, h5]; linarith
  have dlip : ∀ i, |D i - D (i + 1)| ≤ a (i + 1) := by
    intro i
    have h1 := M.S_succ i
    have h2 := M.pos (i + 1)
    rw [hD i, hD (i + 1)]
    exact min_lip (abs_shift_lip (by linarith) (by linarith))
      (abs_shift_lip (by linarith) (by linarith))
  have dclose : |D m - D 0| ≤ a (m + 1) := by
    have h0 : 0 ≤ S m - S j := by linarith
    have h1 : |S m - S j| = S (m + 1) - S j - a (m + 1) := by
      rw [abs_of_nonneg h0]; linarith
    have h2 : S (m + 1) - (S (m + 1) - S j - a (m + 1)) = S j + a (m + 1) := by ring
    rw [hD m, hD 0, h1, hj0, h2]
    exact min_close (M.pos (m + 1)).le
  obtain ⟨z, hz, hzL, hzF⟩ := next_vertex M hm hj
  obtain ⟨F, hFc, hFh, hFl⟩ : ∃ F : BVert (m + 1) q → ℝ,
      (∀ i (hi : i < m + 1), F (cyc i hi) = D i - a (j + 1)) ∧ F hub = D 0 - a (j + 1) ∧
        ∀ k : Fin q, F (leaf k) = D 0 - a (j + 1) :=
    exists_pot (fun i => D i - a (j + 1)) (D 0 - a (j + 1)) fun _ => D 0 - a (j + 1)
  have vj : F (cyc j (by omega)) = -a (j + 1) := by rw [hFc, d0, zero_sub]
  have vx : F (cyc (j + 1) (by omega)) = 0 := by rw [hFc, d1, sub_self]
  have vy : F (cyc (j + 2) (by omega)) = a (j + 2) := by rw [hFc, d2]; ring
  have vz : F z = a (j + 2) + a (j + 3) := by
    obtain ⟨i, ⟨hi, hzi⟩, hi'⟩ := hzF
    rw [hzi, hFc, dz i hi']; ring
  have hwe : bw a η ℓ (cyc (j + 1) (by omega) : BVert (m + 1) q) (cyc (j + 2) (by omega)) =
      a (j + 2) := bw_succ (i := j + 1) (by omega)
  have hlx : ∀ f : BVert (m + 1) q → ℝ,
      lap (simpleWalk (broom (m + 1) q)) f (cyc (j + 1) (by omega)) =
        ((f (cyc j (by omega)) - f (cyc (j + 1) (by omega))) +
          (f (cyc (j + 2) (by omega)) - f (cyc (j + 1) (by omega)))) / 2 :=
    fun f => lap_mid f (k := j) (by omega)
  refine edgeEinstein_of (broom_preconnected (Nat.succ_pos m)) M.hw
    (adj_succ (i := j + 1) (by omega)) (F := F) ?_ vx (vy.trans hwe.symm) ?_ ?_
  · refine edgeLip_broom (φ := fun i => D i - a (j + 1)) (ψ := fun _ => D 0 - a (j + 1))
      rfl hm hFc hFh hFl ?_ ?_ ?_ ?_
    · intro i _
      show |D i - a (j + 1) - (D (i + 1) - a (j + 1))| ≤ a (i + 1)
      have e : D i - a (j + 1) - (D (i + 1) - a (j + 1)) = D i - D (i + 1) := by ring
      rw [e]; exact dlip i
    · show |D m - a (j + 1) - (D 0 - a (j + 1))| ≤ a (m + 1)
      have e : D m - a (j + 1) - (D 0 - a (j + 1)) = D m - D 0 := by ring
      rw [e]; exact dclose
    · show |D 0 - a (j + 1) - (D 0 - a (j + 1))| ≤ η
      rw [sub_self, abs_zero]; exact hη.le
    · intro k
      show |D 0 - a (j + 1) - (D 0 - a (j + 1))| ≤ ℓ
      rw [sub_self, abs_zero]; exact hℓ.le
  · rw [hwe]
    show lap _ F (cyc (j + 1) (by omega)) - lap _ F (cyc (j + 2) (by omega)) = -lam * a (j + 2)
    rw [hlx F, hz F, vj, vx, vy, vz, ← M.cycle_eq j hj]
    ring
  · intro f hf h0 h1
    rw [hwe] at h1
    have b1 : |f (cyc j (by omega)) - f (cyc (j + 1) (by omega))| ≤ a (j + 1) :=
      e_succ M hf (i := j) (by omega)
    have b1' := abs_le.1 b1
    have b2 := abs_le.1 (hzL f hf)
    rw [hwe]
    show -lam * a (j + 2) ≤
      lap _ f (cyc (j + 1) (by omega)) - lap _ f (cyc (j + 2) (by omega))
    rw [hlx f, hz f, h0, h1, ← M.cycle_eq j hj]
    rw [h0] at b1'
    rw [h1] at b2
    linarith [b1'.1, b2.1]

/-- A solution of `IsBroomMetric` is an Einstein metric: every edge is a shortest path, and its
curvature is `-lam`. -/
theorem einstein (M : IsBroomMetric m q a S η ℓ lam) (hm : 2 ≤ m) {x y : BVert (m + 1) q}
    (e : (broom (m + 1) q).Adj x y) :
    EdgeEinstein (broom (m + 1) q) (bw a η ℓ) (simpleWalk (broom (m + 1) q)) (-lam) x y := by
  have hconn : (broom (m + 1) q).Preconnected := broom_preconnected (Nat.succ_pos m)
  have key : ∀ x y : BVert (m + 1) q, BRel x y →
      EdgeEinstein (broom (m + 1) q) (bw a η ℓ) (simpleWalk (broom (m + 1) q)) (-lam) x y := by
    intro x y r
    rcases x with ⟨i, hi⟩ | (_ | k) <;> rcases y with ⟨j, hj⟩ | (_ | l)
    · have r' : i + 1 = j ∨ i + 1 = m + 1 ∧ j = 0 := r
      rcases r' with h | ⟨h1, h2⟩
      · subst h
        rcases i with _ | i
        · exact M.einstein_wrap₁ hm
        · exact M.einstein_mid hm (j := i) (by omega)
      · obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
        obtain rfl : i = n + 1 := by omega
        subst h2
        exact (M.einstein_wrap₂ (by omega)).symm hconn bw_comm M.hw
    · have r' : i = 0 := r
      subst r'
      exact M.einstein_hub hm
    · exact False.elim r
    · exact False.elim r
    · exact False.elim r
    · exact M.einstein_leaf hm l
    · exact False.elim r
    · exact False.elim r
    · exact False.elim r
  rcases (broom_adj.1 e).2 with r | r
  · exact key x y r
  · exact (key y x r).symm hconn bw_comm M.hw

end IsBroomMetric

end LLYFlow
