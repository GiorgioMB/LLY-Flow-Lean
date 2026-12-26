/-
  The graphs `B_{g,q}` of Theorem F: the cycle `v_0 … v_{g-1}`, a vertex `h` joined to `v_0`, and `q`
  leaves at `h`. The edge `c_j` joins `v_{j-1}` to `v_j`, and `c_g` joins `v_{g-1}` to `v_0`.
-/
module

public import LLYFlow.PathDist

@[expose] public section

set_option linter.unusedSectionVars false

namespace LLYFlow

/-- The vertices of `B_{g,q}`: cycle vertices, the hub `h`, and the leaves. -/
abbrev BVert (g q : ℕ) := Fin g ⊕ Option (Fin q)

/-- The cycle vertex `v_i`. -/
abbrev cyc {g q : ℕ} (i : ℕ) (h : i < g) : BVert g q := Sum.inl ⟨i, h⟩

/-- The vertex `h`. -/
abbrev hub {g q : ℕ} : BVert g q := Sum.inr none

/-- The leaves at `h`. -/
abbrev leaf {g q : ℕ} (k : Fin q) : BVert g q := Sum.inr (some k)

/-- The edges, in one direction. -/
def BRel {g q : ℕ} : BVert g q → BVert g q → Prop
  | .inl i, .inl j => i.val + 1 = j.val ∨ i.val + 1 = g ∧ j.val = 0
  | .inl i, .inr none => i.val = 0
  | .inr none, .inr (some _) => True
  | _, _ => False

/-- The graph `B_{g,q}`. -/
def broom (g q : ℕ) : SimpleGraph (BVert g q) := SimpleGraph.fromRel BRel

/-- Edge lengths: `a j` on `c_j`, `η` on `v_0 h`, and `ℓ` on the leaf edges. -/
def bw {g q : ℕ} (a : ℕ → ℝ) (η ℓ : ℝ) : BVert g q → BVert g q → ℝ
  | .inl i, .inl j =>
      if i.val + 1 = j.val then a j.val else if j.val + 1 = i.val then a i.val else a g
  | .inl _, .inr none => η
  | .inr none, .inl _ => η
  | .inr none, .inr (some _) => ℓ
  | .inr (some _), .inr none => ℓ
  | _, _ => 1

variable {g q : ℕ}

section adjacency

theorem broom_adj {x y : BVert g q} :
    (broom g q).Adj x y ↔ x ≠ y ∧ (BRel x y ∨ BRel y x) := by
  first
    | exact Iff.rfl
    | exact SimpleGraph.fromRel_adj _ _ _
    | simp [broom]

theorem cyc_inj {i j : ℕ} {hi : i < g} {hj : j < g} :
    (cyc i hi : BVert g q) = cyc j hj ↔ i = j :=
  ⟨fun h => congrArg Fin.val (Sum.inl.inj h), fun h => by subst h; rfl⟩

theorem adj_cyc {i j : ℕ} {hi : i < g} {hj : j < g} :
    (broom g q).Adj (cyc i hi) (cyc j hj) ↔
      i ≠ j ∧ ((i + 1 = j ∨ i + 1 = g ∧ j = 0) ∨ (j + 1 = i ∨ j + 1 = g ∧ i = 0)) :=
  ⟨fun h => ⟨fun hij => (broom_adj.1 h).1 (cyc_inj.2 hij), (broom_adj.1 h).2⟩,
    fun h => broom_adj.2 ⟨fun hij => h.1 (cyc_inj.1 hij), h.2⟩⟩

theorem adj_cyc_hub {i : ℕ} {hi : i < g} : (broom g q).Adj (cyc i hi) hub ↔ i = 0 :=
  ⟨fun h => Or.elim (broom_adj.1 h).2 (fun h => h) (fun h => False.elim h),
    fun h => broom_adj.2 ⟨Sum.inl_ne_inr, Or.inl h⟩⟩

theorem not_adj_cyc_leaf {i : ℕ} {hi : i < g} {k : Fin q} :
    ¬(broom g q).Adj (cyc i hi) (leaf k) :=
  fun h => Or.elim (broom_adj.1 h).2 (fun h => False.elim h) (fun h => False.elim h)

theorem adj_hub_leaf (k : Fin q) : (broom g q).Adj hub (leaf k) :=
  broom_adj.2 ⟨fun h => Option.some_ne_none k (Sum.inr.inj h).symm, Or.inl trivial⟩

theorem not_adj_leaf_leaf {j k : Fin q} : ¬(broom g q).Adj (leaf j) (leaf k) :=
  fun h => Or.elim (broom_adj.1 h).2 (fun h => False.elim h) (fun h => False.elim h)

theorem adj_succ {i : ℕ} (hi : i + 1 < g) :
    (broom g q).Adj (cyc i (Nat.lt_of_succ_lt hi)) (cyc (i + 1) hi) :=
  adj_cyc.2 ⟨by omega, Or.inl (Or.inl rfl)⟩

theorem adj_close {m : ℕ} (hm : m + 1 = g) (h0 : 0 < m) :
    (broom g q).Adj (cyc m (by omega)) (cyc 0 (by omega)) :=
  adj_cyc.2 ⟨by omega, Or.inl (Or.inr ⟨hm, rfl⟩)⟩

theorem broom_preconnected (hg : 0 < g) : (broom g q).Preconnected := by
  have hc : ∀ i (hi : i < g), (broom g q).Reachable (cyc 0 hg) (cyc i hi) := by
    intro i
    induction i with
    | zero => intro hi; exact SimpleGraph.Reachable.refl _
    | succ i ih => intro hi; exact (ih (Nat.lt_of_succ_lt hi)).trans (adj_succ hi).reachable
  have hh : (broom g q).Reachable (cyc 0 hg) hub := (adj_cyc_hub.2 rfl).reachable
  have hr : ∀ x, (broom g q).Reachable (cyc 0 hg) x := by
    intro x
    rcases x with ⟨i, hi⟩ | (_ | k)
    · exact hc i hi
    · exact hh
    · exact hh.trans (adj_hub_leaf k).reachable
  exact fun x y => (hr x).symm.trans (hr y)

end adjacency

section lengths

variable {a : ℕ → ℝ} {η ℓ : ℝ}

theorem bw_comm (x y : BVert g q) : bw a η ℓ x y = bw a η ℓ y x := by
  rcases x with i | (_ | k) <;> rcases y with j | (_ | l) <;> try rfl
  show (if i.val + 1 = j.val then a j.val else if j.val + 1 = i.val then a i.val else a g) =
    (if j.val + 1 = i.val then a i.val else if i.val + 1 = j.val then a j.val else a g)
  split_ifs <;> first | rfl | (exfalso; omega)

theorem bw_pos (ha : ∀ j, 0 < a j) (hη : 0 < η) (hℓ : 0 < ℓ) (x y : BVert g q) :
    0 < bw a η ℓ x y := by
  rcases x with i | (_ | k) <;> rcases y with j | (_ | l) <;>
    first
      | exact hη
      | exact hℓ
      | exact zero_lt_one
      | (unfold bw; split_ifs <;> exact ha _)

theorem bw_succ {i : ℕ} (hi : i + 1 < g) :
    bw a η ℓ (cyc i (Nat.lt_of_succ_lt hi) : BVert g q) (cyc (i + 1) hi) = a (i + 1) := by
  show (if i + 1 = i + 1 then a (i + 1) else if i + 1 + 1 = i then a i else a g) = a (i + 1)
  split_ifs <;> first | rfl | (exfalso; omega)

theorem bw_close {m : ℕ} (hm : m + 1 = g) (h2 : 2 ≤ m) :
    bw a η ℓ (cyc 0 (by omega) : BVert g q) (cyc m (by omega)) = a g := by
  show (if 0 + 1 = m then a m else if m + 1 = 0 then a 0 else a g) = a g
  split_ifs <;> first | rfl | (exfalso; omega)

end lengths

section potentials

/-- There is a potential with any given values `φ i` at `v_i`, `c` at `h` and `ψ k` at the leaves. -/
theorem exists_pot (φ : ℕ → ℝ) (c : ℝ) (ψ : Fin q → ℝ) : ∃ F : BVert g q → ℝ,
    (∀ i (hi : i < g), F (cyc i hi) = φ i) ∧ F hub = c ∧ ∀ k, F (leaf k) = ψ k :=
  ⟨fun x => match x with
    | .inl i => φ i.val
    | .inr none => c
    | .inr (some k) => ψ k, fun _ _ => rfl, rfl, fun _ => rfl⟩

theorem edgeLip_broom {m : ℕ} (hm : m + 1 = g) (h2 : 2 ≤ m) {a φ : ℕ → ℝ} {η ℓ c : ℝ}
    {ψ : Fin q → ℝ} {F : BVert g q → ℝ} (hFc : ∀ i (hi : i < g), F (cyc i hi) = φ i)
    (hFh : F hub = c) (hFl : ∀ k, F (leaf k) = ψ k)
    (h1 : ∀ i, i + 1 < g → |φ i - φ (i + 1)| ≤ a (i + 1)) (hcl : |φ m - φ 0| ≤ a g)
    (h3 : |φ 0 - c| ≤ η) (h4 : ∀ k, |c - ψ k| ≤ ℓ) : EdgeLip (broom g q) (bw a η ℓ) F := by
  have key : ∀ x y : BVert g q, BRel x y → |F x - F y| ≤ bw a η ℓ x y := by
    intro x y r
    rcases x with ⟨i, hi⟩ | (_ | k) <;> rcases y with ⟨j, hj⟩ | (_ | l)
    · have r' : i + 1 = j ∨ i + 1 = g ∧ j = 0 := r
      rcases r' with rfl | ⟨r1, r2⟩
      · have e : bw a η ℓ (cyc i hi : BVert g q) (cyc (i + 1) hj) = a (i + 1) := bw_succ hj
        have h := h1 i hj
        rw [← hFc i hi, ← hFc (i + 1) hj] at h
        exact h.trans e.ge
      · have ei : (cyc i hi : BVert g q) = cyc m (by omega) := cyc_inj.2 (by omega)
        have ej : (cyc j hj : BVert g q) = cyc 0 (by omega) := cyc_inj.2 r2
        show |F (cyc i hi) - F (cyc j hj)| ≤ bw a η ℓ (cyc i hi) (cyc j hj)
        rw [ei, ej, hFc, hFc, bw_comm, bw_close hm h2]
        exact hcl
    · have r' : i = 0 := r
      subst r'
      have h := h3
      rw [← hFc 0 hi, ← hFh] at h
      exact h
    · exact False.elim r
    · exact False.elim r
    · exact False.elim r
    · have h := h4 l
      rw [← hFh, ← hFl l] at h
      exact h
    · exact False.elim r
    · exact False.elim r
    · exact False.elim r
  intro x y e
  rcases (broom_adj.1 e).2 with r | r
  · exact key x y r
  · rw [abs_sub_comm, bw_comm]; exact key y x r

end potentials

section laplacians

variable [DecidableRel (broom g q).Adj] (f : BVert g q → ℝ)

theorem lap_leaf (k : Fin q) :
    lap (simpleWalk (broom g q)) f (leaf k) = f hub - f (leaf k) := by
  refine lap_one f fun y => ?_
  rcases y with ⟨j, hj⟩ | (_ | j)
  · exact ⟨fun h => absurd h.symm not_adj_cyc_leaf, fun h => (Sum.inl_ne_inr h).elim⟩
  · exact ⟨fun _ => rfl, fun _ => (adj_hub_leaf k).symm⟩
  · exact ⟨fun h => absurd h not_adj_leaf_leaf,
      fun h => absurd (Sum.inr.inj h) (Option.some_ne_none j)⟩

/-- At an inner cycle vertex. -/
theorem lap_mid {k : ℕ} (hk : k + 2 < g) :
    lap (simpleWalk (broom g q)) f (cyc (k + 1) (by omega)) =
      ((f (cyc k (by omega)) - f (cyc (k + 1) (by omega))) +
        (f (cyc (k + 2) hk) - f (cyc (k + 1) (by omega)))) / 2 := by
  refine lap_two f (fun y => ?_) fun h => absurd (cyc_inj.1 h) (by omega)
  rcases y with ⟨j, hj⟩ | (_ | j)
  · refine adj_cyc.trans (Iff.trans ?_ (or_congr cyc_inj cyc_inj).symm)
    omega
  · exact ⟨fun h => absurd (adj_cyc_hub.1 h) (by omega),
      fun h => h.elim (fun h => (Sum.inr_ne_inl h).elim) fun h => (Sum.inr_ne_inl h).elim⟩
  · exact ⟨fun h => absurd h not_adj_cyc_leaf,
      fun h => h.elim (fun h => (Sum.inr_ne_inl h).elim) fun h => (Sum.inr_ne_inl h).elim⟩

/-- At the last cycle vertex `v_{g-1}`. -/
theorem lap_last {k : ℕ} (hk : k + 2 = g) (h0 : 0 < k) :
    lap (simpleWalk (broom g q)) f (cyc (k + 1) (by omega)) =
      ((f (cyc k (by omega)) - f (cyc (k + 1) (by omega))) +
        (f (cyc 0 (by omega)) - f (cyc (k + 1) (by omega)))) / 2 := by
  refine lap_two f (fun y => ?_) fun h => absurd (cyc_inj.1 h) (by omega)
  rcases y with ⟨j, hj⟩ | (_ | j)
  · refine adj_cyc.trans (Iff.trans ?_ (or_congr cyc_inj cyc_inj).symm)
    omega
  · exact ⟨fun h => absurd (adj_cyc_hub.1 h) (by omega),
      fun h => h.elim (fun h => (Sum.inr_ne_inl h).elim) fun h => (Sum.inr_ne_inl h).elim⟩
  · exact ⟨fun h => absurd h not_adj_cyc_leaf,
      fun h => h.elim (fun h => (Sum.inr_ne_inl h).elim) fun h => (Sum.inr_ne_inl h).elim⟩

/-- At `v_0`. -/
theorem lap_zero {m : ℕ} (hm : m + 1 = g) (h2 : 2 ≤ m) :
    lap (simpleWalk (broom g q)) f (cyc 0 (by omega)) =
      ((f (cyc 1 (by omega)) - f (cyc 0 (by omega))) +
        (f (cyc m (by omega)) - f (cyc 0 (by omega))) + (f hub - f (cyc 0 (by omega)))) / 3 := by
  refine lap_three f (fun y => ?_) (fun h => absurd (cyc_inj.1 h) (by omega))
    Sum.inl_ne_inr Sum.inl_ne_inr
  rcases y with ⟨j, hj⟩ | (_ | j)
  · refine adj_cyc.trans (Iff.trans (b := j = 1 ∨ j = m) (by omega) ?_)
    constructor
    · rintro (h | h)
      · exact Or.inl (cyc_inj.2 h)
      · exact Or.inr (Or.inl (cyc_inj.2 h))
    · rintro (h | h | h)
      · exact Or.inl (cyc_inj.1 h)
      · exact Or.inr (cyc_inj.1 h)
      · exact (Sum.inl_ne_inr h).elim
  · exact ⟨fun _ => Or.inr (Or.inr rfl), fun _ => adj_cyc_hub.2 rfl⟩
  · refine ⟨fun h => absurd h not_adj_cyc_leaf, fun h => ?_⟩
    rcases h with h | h | h
    · exact (Sum.inr_ne_inl h).elim
    · exact (Sum.inr_ne_inl h).elim
    · exact absurd (Sum.inr.inj h) (Option.some_ne_none j)

/-- At `h`. -/
theorem lap_hub (h0 : 0 < g) :
    lap (simpleWalk (broom g q)) f hub =
      ((f (cyc 0 h0) - f hub) + ∑ k : Fin q, (f (leaf k) - f hub)) / ((q : ℝ) + 1) := by
  have hinj : Function.Injective fun k : Fin q => (leaf k : BVert g q) :=
    fun a b h => Option.some.inj (Sum.inr.inj h)
  have hnot : (cyc 0 h0 : BVert g q) ∉ Finset.univ.image fun k : Fin q => (leaf k : BVert g q) := by
    rw [Finset.mem_image]
    rintro ⟨k, _, h⟩
    exact Sum.inr_ne_inl h
  have hcard : (insert (cyc 0 h0 : BVert g q)
      (Finset.univ.image fun k : Fin q => (leaf k : BVert g q))).card = q + 1 := by
    first
      | rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ hinj,
          Finset.card_univ, Fintype.card_fin]
      | rw [Finset.card_insert_of_not_mem hnot, Finset.card_image_of_injective _ hinj,
          Finset.card_univ, Fintype.card_fin]
  have hN : ∀ y, (broom g q).Adj hub y ↔
      y ∈ insert (cyc 0 h0 : BVert g q) (Finset.univ.image fun k : Fin q => leaf k) := by
    intro y
    rw [Finset.mem_insert, Finset.mem_image]
    rcases y with ⟨j, hj⟩ | (_ | j)
    · constructor
      · intro h
        exact Or.inl (cyc_inj.2 (adj_cyc_hub.1 h.symm))
      · rintro (h | ⟨k, _, h⟩)
        · exact (adj_cyc_hub.2 (cyc_inj.1 h)).symm
        · exact (Sum.inr_ne_inl h).elim
    · constructor
      · intro h
        exact absurd rfl h.ne
      · rintro (h | ⟨k, _, h⟩)
        · exact (Sum.inr_ne_inl h).elim
        · exact absurd (Sum.inr.inj h) (Option.some_ne_none k)
    · exact ⟨fun _ => Or.inr ⟨j, Finset.mem_univ j, rfl⟩, fun _ => adj_hub_leaf j⟩
  rw [lap_simpleWalk f hub _ hN, Finset.sum_insert hnot,
    Finset.sum_image fun a _ b _ h => hinj h, hcard, Nat.cast_add, Nat.cast_one]

end laplacians

end LLYFlow
