/-
  Unicyclic graphs, for Theorem 7.3. Let `G` be connected with at most as many edges as vertices. If
  an edge of a cycle is removed, a tree remains. Hence two edges of the cycle together separate the
  ends of each of them. This gives all the combinatorics that is needed: a vertex has at most two
  edges on the cycle, a triangle is the only cycle, and Lemma 7.2: a nontrivial connected lumpable
  partition exists only on `C₄`, and on a triangle with trees attached at no more than one vertex.
-/
module

public import LLYFlow.Lumpable

@[expose] public section

set_option linter.unusedSectionVars false

namespace LLYFlow

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {x y z : V}

section edges

/-- Two edges are different if the first vertex of the first one is not a vertex of the second. -/
theorem mk_ne_left {a b c d : V} (h1 : a ≠ c) (h2 : a ≠ d) : s(a, b) ≠ s(c, d) := fun h => by
  rcases Sym2.eq_iff.1 h with ⟨h3, -⟩ | ⟨h3, -⟩
  · exact h1 h3
  · exact h2 h3

/-- Two edges are different if the second vertex of the first one is not a vertex of the second. -/
theorem mk_ne_right {a b c d : V} (h1 : b ≠ c) (h2 : b ≠ d) : s(a, b) ≠ s(c, d) := fun h => by
  rcases Sym2.eq_iff.1 h with ⟨-, h3⟩ | ⟨-, h3⟩
  · exact h2 h3
  · exact h1 h3

theorem del_adj {a b c d : V} (h : G.Adj a b) (h1 : s(a, b) ≠ s(c, d)) :
    (G.deleteEdges {s(c, d)}).Adj a b :=
  SimpleGraph.deleteEdges_adj.2 ⟨h, h1⟩

theorem del₂_adj {a b : V} {e₁ e₂ : Sym2 V} (h : G.Adj a b) (h1 : s(a, b) ≠ e₁)
    (h2 : s(a, b) ≠ e₂) : (G.deleteEdges {e₁, e₂}).Adj a b :=
  SimpleGraph.deleteEdges_adj.2 ⟨h, fun h3 => (Set.mem_insert_iff.1 h3).elim h1 h2⟩

/-- A walk that avoids the vertex `b` stays in every graph that contains the edges away from `b`. -/
theorem reachable_of_notMem {H K : SimpleGraph V} {b : V}
    (hH : ∀ c d, K.Adj c d → c ≠ b → d ≠ b → H.Adj c d) {c d : V} (p : K.Walk c d)
    (hb : b ∉ p.support) : H.Reachable c d := by
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | cons e p ih =>
    rw [SimpleGraph.Walk.support_cons, List.mem_cons, not_or] at hb
    have h1 := hH _ _ e (fun h => hb.1 h.symm) fun h => hb.2 (by
      rw [← h]
      exact p.start_mem_support)
    exact h1.reachable.trans (ih hb.2)

/-- In a connected graph, a property that passes to neighbours holds everywhere. -/
theorem forall_of_closed (hG : G.Connected) {S : V → Prop} (hx : S x)
    (hS : ∀ a b, S a → G.Adj a b → S b) (v : V) : S v := by
  have key : ∀ a b, G.Walk a b → S a → S b := by
    intro a b q
    induction q with
    | nil => exact fun h => h
    | cons e q ih => exact fun h => ih (hS _ _ h e)
  obtain ⟨q⟩ := hG.preconnected x v
  exact key x v q hx

end edges

section cycle

/-- The edge `x y` lies on a cycle: its ends are still joined when it is removed. -/
def OnCycle (G : SimpleGraph V) (x y : V) : Prop :=
  G.Adj x y ∧ (G.deleteEdges {s(x, y)}).Reachable x y

theorem OnCycle.symm (h : OnCycle G x y) : OnCycle G y x := by
  refine ⟨h.1.symm, ?_⟩
  rw [Sym2.eq_swap]
  exact h.2.symm

theorem onCycle_of_triangle (hxy : G.Adj x y) (hxz : G.Adj x z) (hzy : G.Adj z y) :
    OnCycle G x y :=
  ⟨hxy, (del_adj hxz (mk_ne_right hxz.ne' hzy.ne)).reachable.trans
    (del_adj hzy (mk_ne_left hxz.ne' hzy.ne)).reachable⟩

/-- If an edge of a cycle is removed from a connected graph with at most as many edges as vertices,
a tree remains. -/
theorem isTree_deleteEdges (hG : G.Connected) (hcard : Nat.card G.edgeSet ≤ Nat.card V)
    (h : OnCycle G x y) : (G.deleteEdges {s(x, y)}).IsTree := by
  have h1 : (G.deleteEdges {s(x, y)}).Connected :=
    hG.preconnected.connected_deleteEdges_of_not_isBridge fun hb =>
      SimpleGraph.isBridge_iff.1 hb h.2
  have h2 := h1.card_vert_le_card_edgeSet_add_one
  have h3 : (G.edgeSet \ {s(x, y)}).ncard + 1 = G.edgeSet.ncard :=
    Set.ncard_sdiff_singleton_add_one (G.mem_edgeSet.2 h.1)
  have h4 : Nat.card (G.deleteEdges {s(x, y)}).edgeSet = (G.edgeSet \ {s(x, y)}).ncard := by
    rw [Nat.card_coe_set_eq, SimpleGraph.edgeSet_deleteEdges]
  have h5 : Nat.card G.edgeSet = G.edgeSet.ncard := Nat.card_coe_set_eq _
  refine SimpleGraph.isTree_iff_connected_and_card.2 ⟨h1, ?_⟩
  omega

/-- Two edges of the cycle together separate the ends of each of them. -/
theorem OnCycle.not_reachable (hG : G.Connected) (hcard : Nat.card G.edgeSet ≤ Nat.card V)
    {u v : V} (h₁ : OnCycle G x y) (h₂ : OnCycle G u v) (hne : s(u, v) ≠ s(x, y)) :
    ¬(G.deleteEdges {s(x, y), s(u, v)}).Reachable x y := fun hr => by
  have hT := isTree_deleteEdges hG hcard h₁
  have hadj : (G.deleteEdges {s(x, y)}).Adj u v := del_adj h₂.1 hne
  -- `u v` is an edge of a tree, so it is a bridge
  have hb : ¬((G.deleteEdges {s(x, y)}).deleteEdges {s(u, v)}).Reachable u v :=
    SimpleGraph.isBridge_iff.1 (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.1 hT.isAcyclic hadj)
  have hle : G.deleteEdges {s(x, y), s(u, v)} ≤
      (G.deleteEdges {s(x, y)}).deleteEdges {s(u, v)} := fun a b h => by
    have h1 := SimpleGraph.deleteEdges_adj.1 h
    have h2 : s(a, b) ≠ s(x, y) := fun h3 => h1.2 (Set.mem_insert_iff.2 (Or.inl h3))
    have h3 : s(a, b) ≠ s(u, v) := fun h4 => h1.2 (Set.mem_insert_iff.2 (Or.inr h4))
    exact del_adj (del_adj h1.1 h2) h3
  -- but the route `hr` replaces the edge `x y` in a walk from `u` to `v`
  have key : ∀ a b, (G.deleteEdges {s(u, v)}).Walk a b →
      (G.deleteEdges {s(x, y), s(u, v)}).Reachable a b := by
    intro a b q
    induction q with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons a c b e q ih =>
      refine SimpleGraph.Reachable.trans ?_ ih
      have h1 := SimpleGraph.deleteEdges_adj.1 e
      have h2 : s(a, c) ≠ s(u, v) := h1.2
      by_cases h3 : s(a, c) = s(x, y)
      · rcases Sym2.eq_iff.1 h3 with ⟨h4, h5⟩ | ⟨h4, h5⟩
        · rw [h4, h5]
          exact hr
        · rw [h4, h5]
          exact hr.symm
      · exact (del₂_adj h1.1 h3 h2).reachable
  obtain ⟨q⟩ := h₂.2
  exact hb ((key u v q).mono hle)

/-- A vertex has at most two edges on the cycle. -/
theorem OnCycle.eq_of_ne (hG : G.Connected) (hcard : Nat.card G.edgeSet ≤ Nat.card V)
    {b r₁ r₂ r₃ : V} (h₁ : OnCycle G b r₁) (h₂ : OnCycle G b r₂) (h₃ : OnCycle G b r₃)
    (h12 : r₂ ≠ r₁) (h13 : r₃ ≠ r₁) : r₂ = r₃ := by
  obtain ⟨p, hp⟩ := h₁.2.exists_isPath
  cases p with
  | nil => exact absurd rfl h₁.1.ne
  | @cons _ t _ e p =>
    have h4 := SimpleGraph.deleteEdges_adj.1 e
    have h5 : s(b, t) ≠ s(b, r₁) := h4.2
    have hbp : b ∉ p.support := ((SimpleGraph.Walk.cons_isPath_iff e p).1 hp).2
    -- the second edge of the cycle at `b` is the first step of `p`
    have key : ∀ r, OnCycle G b r → r ≠ r₁ → r = t := fun r hr hne => by
      by_contra hrt
      refine h₁.not_reachable hG hcard hr (mk_ne_right hr.1.ne' hne) ?_
      have h6 : s(b, t) ≠ s(b, r) := mk_ne_right h4.1.ne' fun h => hrt h.symm
      refine (del₂_adj h4.1 h5 h6).reachable.trans
        (reachable_of_notMem (fun c d e' hc hd => ?_) p hbp)
      have h7 := SimpleGraph.deleteEdges_adj.1 e'
      have h8 : s(c, d) ≠ s(b, r₁) := h7.2
      exact del₂_adj h7.1 h8 (mk_ne_left (fun h => hc h.symm) fun h => hd h.symm).symm
    exact (key r₂ h₂ h12).trans (key r₃ h₃ h13).symm

/-- Every edge on a cycle has its ends in a given triangle. -/
theorem OnCycle.mem_triangle (hG : G.Connected) (hcard : Nat.card G.edgeSet ≤ Nat.card V)
    (hxy : G.Adj x y) (hxz : G.Adj x z) (hzy : G.Adj z y) {u v : V} (h : OnCycle G u v) :
    u = x ∨ u = y ∨ u = z := by
  by_contra hcon
  rw [not_or, not_or] at hcon
  obtain ⟨h1, h2, h3⟩ := hcon
  refine (onCycle_of_triangle hxy hxz hzy).not_reachable hG hcard h (mk_ne_left h1 h2) ?_
  exact (del₂_adj hxz (mk_ne_right hxz.ne' hzy.ne) (mk_ne_left h1 h3).symm).reachable.trans
    (del₂_adj hzy (mk_ne_left hxz.ne' hzy.ne) (mk_ne_left h3 h2).symm).reachable

/-- A vertex lies on a cycle if and only if one of its edges does. -/
theorem exists_isCycle_iff (v : V) :
    (∃ c : G.Walk v v, c.IsCycle) ↔ ∃ u, OnCycle G v u := by
  classical
  constructor
  · rintro ⟨c, hc⟩
    cases c with
    | nil => exact absurd rfl hc.ne_nil
    | @cons _ u _ e p =>
      refine ⟨u, SimpleGraph.adj_and_reachable_delete_edges_iff_exists_cycle.2 ⟨v, _, hc, ?_⟩⟩
      rw [SimpleGraph.Walk.edges_cons]
      exact List.mem_cons_self
  · rintro ⟨u, h⟩
    obtain ⟨a, p, hp, he⟩ :=
      SimpleGraph.adj_and_reachable_delete_edges_iff_exists_cycle.1 ⟨h.1, h.2⟩
    exact ⟨p.rotate v (p.fst_mem_support_of_mem_edges he), hp.rotate _⟩

end cycle

section lumpable

variable {s : Setoid V}

theorem reachable_class {H : SimpleGraph V} {a b : V}
    (h : Relation.ReflTransGen (fun a b => G.Adj a b ∧ s a b) a b)
    (hH : ∀ c d, G.Adj c d → s a c → s a d → H.Adj c d) : H.Reachable a b := by
  have key : s a b ∧ H.Reachable a b := by
    induction h with
    | refl => exact ⟨s.refl' a, SimpleGraph.Reachable.refl _⟩
    | tail _ h2 ih =>
      have h3 := s.trans' ih.1 h2.2
      exact ⟨h3, ih.2.trans (hH _ _ h2.1 ih.1 h3).reachable⟩
  exact key.2

/-- The proof of Lemma 7.2. The classes of `s` are connected (`hconn`), and the vertices of a class
have neighbours in the same classes (`hstep`). Let `x y` be an edge within a class, and let some
edge join this class to the class of `d`. Then the class is `{x, y}`, and each of `x` and `y` has
exactly one other neighbour, in the class of `d`. -/
theorem lump_core (hG : G.Connected) (hcard : Nat.card G.edgeSet ≤ Nat.card V)
    (hconn : ∀ a b, s a b → Relation.ReflTransGen (fun a b => G.Adj a b ∧ s a b) a b)
    (hstep : ∀ a b, s a b → ∀ c, G.Adj a c → ∃ c', G.Adj b c' ∧ s c c')
    {c d : V} (hxy : G.Adj x y) (h : s x y) (hc : s x c) (hcd : G.Adj c d) (hd : ¬s x d) :
    (∀ v, s x v → v = x ∨ v = y) ∧ ∃ x' y', s d x' ∧ s d y' ∧
      (∀ v, G.Adj x v ↔ v = y ∨ v = x') ∧ ∀ v, G.Adj y v ↔ v = x ∨ v = y' := by
  -- the two classes are disjoint
  have hout : ∀ a b, s x a → s d b → a ≠ b := fun a b ha hb hab => by
    rw [← hab] at hb
    exact hd (s.trans' ha (s.symm' hb))
  have hnbr : ∀ a, s x a → ∃ a', G.Adj a a' ∧ s d a' := fun a ha =>
    hstep c a (s.trans' (s.symm' hc) ha) d hcd
  -- a route through the class of `d`
  have hroute : ∀ H : SimpleGraph V, (∀ p q, G.Adj p q → s d q → H.Adj p q) →
      ∀ a b, s x a → s x b → H.Reachable a b := fun H hH a b ha hb => by
    obtain ⟨a', haa', hda'⟩ := hnbr a ha
    obtain ⟨b', hbb', hdb'⟩ := hnbr b hb
    have h1 : H.Reachable a' b' := reachable_class (hconn a' b' (s.trans' (s.symm' hda') hdb'))
      fun p q e _ hq => hH p q e (s.trans' hda' hq)
    exact ((hH a a' haa' hda').reachable.trans h1).trans (hH b b' hbb' hdb').reachable.symm
  -- so every edge within the class of `x` lies on a cycle
  have hcyc : ∀ a b, G.Adj a b → s x a → s x b → OnCycle G a b := fun a b e ha hb =>
    ⟨e, hroute _ (fun p q e' hq =>
      del_adj e' (mk_ne_right (hout a q ha hq).symm (hout b q hb hq).symm)) a b ha hb⟩
  have hxx : s x x := s.refl' x
  have hO := hcyc x y hxy hxx h
  -- and there is only one
  have hone : ∀ a b, G.Adj a b → s x a → s x b → s(a, b) = s(x, y) := fun a b e ha hb => by
    by_contra hne
    refine hO.not_reachable hG hcard (hcyc a b e ha hb) hne
      (hroute _ (fun p q e' hq => ?_) x y hxx h)
    exact del₂_adj e' (mk_ne_right (hout x q hxx hq).symm (hout y q h hq).symm)
      (mk_ne_right (hout a q ha hq).symm (hout b q hb hq).symm)
  have hclass : ∀ v, s x v → v = x ∨ v = y := fun v hv => by
    have h1 : ∀ v, Relation.ReflTransGen (fun a b => G.Adj a b ∧ s a b) x v →
        s x v ∧ (v = x ∨ v = y) := fun v hv => by
      induction hv with
      | refl => exact ⟨hxx, Or.inl rfl⟩
      | tail _ h2 ih =>
        have h3 := s.trans' ih.1 h2.2
        refine ⟨h3, ?_⟩
        rcases Sym2.eq_iff.1 (hone _ _ h2.1 ih.1 h3) with ⟨-, h4⟩ | ⟨-, h4⟩
        · exact Or.inr h4
        · exact Or.inl h4
    exact (h1 v (hconn x v hv)).2
  -- a vertex of the class has only one neighbour outside of it
  have hsnd : ∀ a b a' u, G.Adj a b → s x a → s x b → G.Adj a a' → s d a' → G.Adj a u → ¬s x u →
      u = a' := fun a b a' u e ha hb haa' hda' hau hu => by
    by_contra hne
    have hub : u ≠ b := fun h1 => hu (by rw [h1]; exact hb)
    have hua : ∀ p, s u p → a ≠ p := fun p hp h1 => by
      rw [← h1] at hp
      exact hu (s.trans' ha (s.symm' hp))
    have hba' : a' ≠ b := (hout b a' hb hda').symm
    -- the edge `a u` lies on a cycle through `b`
    obtain ⟨u', hbu', huu'⟩ := hstep a b (s.trans' (s.symm' ha) hb) u hau
    have hau' : OnCycle G a u := by
      refine ⟨hau, ?_⟩
      have h1 : (G.deleteEdges {s(a, u)}).Reachable u u' := reachable_class (hconn u u' huu')
        fun p q e' hp hq => del_adj e' (mk_ne_left (hua p hp) (hua q hq)).symm
      exact ((del_adj e (mk_ne_right e.ne' hub.symm)).reachable.trans
        (del_adj hbu' (mk_ne_left e.ne' hub.symm)).reachable).trans h1.symm
    -- but the route from `a` to `b` through `a'` avoids it
    obtain ⟨b', hbb', hdb'⟩ := hnbr b hb
    refine (hcyc a b e ha hb).not_reachable hG hcard hau' (mk_ne_right hau.ne' hub) ?_
    have h2 : (G.deleteEdges {s(a, b), s(a, u)}).Reachable a' b' :=
      reachable_class (hconn a' b' (s.trans' (s.symm' hda') hdb')) fun p q e' hp hq =>
        del₂_adj e' (mk_ne_left (hout a p ha (s.trans' hda' hp)).symm
          (hout b p hb (s.trans' hda' hp)).symm)
          (mk_ne_left (hout a p ha (s.trans' hda' hp)) (hout a q ha (s.trans' hda' hq))).symm
    have h3 : (G.deleteEdges {s(a, b), s(a, u)}).Adj a a' :=
      del₂_adj haa' (mk_ne_right haa'.ne' hba') (mk_ne_right haa'.ne' fun h1 => hne h1.symm)
    have h4 : (G.deleteEdges {s(a, b), s(a, u)}).Adj b b' :=
      del₂_adj hbb' (mk_ne_right (hout a b' ha hdb').symm hbb'.ne') (mk_ne_left e.ne' hub.symm)
    exact (h3.reachable.trans h2).trans h4.reachable.symm
  obtain ⟨x', hxx', hdx'⟩ := hnbr x hxx
  obtain ⟨y', hyy', hdy'⟩ := hnbr y h
  refine ⟨hclass, x', y', hdx', hdy', fun v => ⟨fun e => ?_, ?_⟩, fun v => ⟨fun e => ?_, ?_⟩⟩
  · by_cases hv : s x v
    · exact Or.inl ((hclass v hv).resolve_left e.ne')
    · exact Or.inr (hsnd x y x' v hxy hxx h hxx' hdx' e hv)
  · rintro (h1 | h1)
    · rw [h1]
      exact hxy
    · rw [h1]
      exact hxx'
  · by_cases hv : s x v
    · exact Or.inl ((hclass v hv).resolve_right e.ne')
    · exact Or.inr (hsnd y x y' v hxy.symm h hxx hyy' hdy' e hv)
  · rintro (h1 | h1)
    · rw [h1]
      exact hxy.symm
    · rw [h1]
      exact hyy'

variable [DecidableRel G.Adj]

theorem simpleWalk_eq_zero {a b : V} (h : ¬G.Adj a b) : simpleWalk G a b = 0 := by
  unfold simpleWalk
  exact ite_eq_right h

theorem simpleWalk_pos {a b : V} (h : G.Adj a b) : 0 < simpleWalk G a b := by
  have h1 : simpleWalk G a b = (G.degree a : ℝ)⁻¹ := by
    unfold simpleWalk
    exact ite_eq_left h
  rw [h1]
  exact inv_pos.2 (Nat.cast_pos.2 ((G.degree_pos_iff_exists_adj a).2 ⟨b, h⟩))

/-- In a lumpable partition, the vertices of a class have neighbours in the same classes. -/
theorem IsNontrivialLumpable.exists_adj (h : IsNontrivialLumpable G (simpleWalk G) s) (a b : V)
    (hab : s a b) (c : V) (hac : G.Adj a c) : ∃ c', G.Adj b c' ∧ s c c' := by
  classical
  by_contra hcon
  have h1 := h.lumpable a b hab c
  have h2 : 0 < ∑ v with s c v, simpleWalk G a v := by
    refine Finset.sum_pos' (fun v _ => ?_) ⟨c, ?_, simpleWalk_pos hac⟩
    · by_cases hv : G.Adj a v
      · exact (simpleWalk_pos hv).le
      · exact (simpleWalk_eq_zero hv).ge
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ c, s.refl' c⟩
  have h3 : ∑ v with s c v, simpleWalk G b v = 0 := Finset.sum_eq_zero fun v hv =>
    simpleWalk_eq_zero fun hbv => hcon ⟨v, hbv, (Finset.mem_filter.1 hv).2⟩
  have h4 : ∑ v with s c v, simpleWalk G a v = 0 := by
    refine Eq.trans ?_ (h1.trans (Eq.trans ?_ h3))
    · exact Finset.sum_congr (Finset.filter_congr fun _ _ => Iff.rfl) fun _ _ => rfl
    · exact Finset.sum_congr (Finset.filter_congr fun _ _ => Iff.rfl) fun _ _ => rfl
  exact h2.ne' h4

/-- **Lemma 7.2.** A connected graph with at most as many edges as vertices whose simple random walk
has a nontrivial connected lumpable partition contains a triangle with two vertices `x`, `y` of
degree two, or it is a cycle `a b c d` of length four. -/
theorem lumpable_cases (hG : G.Connected) (hcard : Nat.card G.edgeSet ≤ Nat.card V)
    (h : ∃ s : Setoid V, IsNontrivialLumpable G (simpleWalk G) s) :
    (∃ x y z, (∀ v, G.Adj x v ↔ v = y ∨ v = z) ∧ ∀ v, G.Adj y v ↔ v = x ∨ v = z) ∨
      ∃ a b c d, a ≠ c ∧ b ≠ d ∧ (∀ v, G.Adj a v ↔ v = b ∨ v = d) ∧
        (∀ v, G.Adj b v ↔ v = a ∨ v = c) ∧ (∀ v, G.Adj c v ↔ v = b ∨ v = d) ∧
        ∀ v, G.Adj d v ↔ v = a ∨ v = c := by
  obtain ⟨s, h⟩ := h
  have hfst : ∀ a b, a ≠ b → s a b → ∃ c, G.Adj a c ∧ s a c := fun a b hne hs => by
    rcases (h.connected a b hs).cases_head with h1 | ⟨c, h1, -⟩
    · exact absurd h1 hne
    · exact ⟨c, h1⟩
  obtain ⟨x, y₀, hne, hs⟩ := h.not_bot
  obtain ⟨y, hxy, hsxy⟩ := hfst x y₀ hne hs
  -- some edge leaves the class of `x`
  obtain ⟨c, d, hc, hcd, hd⟩ : ∃ c d, s x c ∧ G.Adj c d ∧ ¬s x d := by
    by_contra hcon
    obtain ⟨u, v, huv⟩ := h.not_top
    have h1 : ∀ v, s x v := forall_of_closed hG (S := fun v => s x v) (s.refl' x)
      fun a b ha e => by
        by_contra hb
        exact hcon ⟨a, b, ha, e, hb⟩
    exact huv (s.trans' (s.symm' (h1 u)) (h1 v))
  obtain ⟨-, x', y', hx', hy', hNx, hNy⟩ :=
    lump_core hG hcard h.connected h.exists_adj hxy hsxy hc hcd hd
  have hxx' : G.Adj x x' := (hNx x').2 (Or.inr rfl)
  have hyy' : G.Adj y y' := (hNy y').2 (Or.inr rfl)
  by_cases hxy' : x' = y'
  · refine Or.inl ⟨x, y, x', hNx, ?_⟩
    rw [hxy']
    exact hNy
  · -- the class of `d` contains an edge as well
    have hs' : s x' y' := s.trans' (s.symm' hx') hy'
    obtain ⟨t, hxt, hst⟩ := hfst x' y' hxy' hs'
    have hx0 : ¬s x' x := fun h1 => hd (s.symm' (s.trans' hx' h1))
    have hy0 : ¬s x' y := fun h1 => hx0 (s.trans' h1 (s.symm' hsxy))
    obtain ⟨hcl, p, q, -, -, hNx', hNt⟩ :=
      lump_core hG hcard h.connected h.exists_adj hxt hst (s.refl' x') hxx'.symm hx0
    have hyt : y' = t := (hcl y' hs').resolve_left fun h1 => hxy' h1.symm
    rw [← hyt] at hNx' hNt
    -- the other neighbours of `x'` and `y'` are `x` and `y`
    have hpx : x = p := ((hNx' x).1 hxx'.symm).resolve_left fun h1 => hx0 (by rw [h1]; exact hs')
    have hqy : y = q := ((hNt y).1 hyy'.symm).resolve_left fun h1 => hy0 (by
      rw [h1]
      exact s.refl' x')
    rw [← hpx] at hNx'
    rw [← hqy] at hNt
    refine Or.inr ⟨x, y, y', x', fun h1 => hx0 (by rw [h1]; exact hs'), fun h1 => hy0 (by
      rw [h1]
      exact s.refl' x'), hNx, hNy, fun v => (hNt v).trans or_comm, fun v => (hNx' v).trans or_comm⟩

end lumpable

section degree

variable [DecidableRel G.Adj]

theorem degree_eq_two (h : ∀ v, G.Adj x v ↔ v = y ∨ v = z) (hyz : y ≠ z) : G.degree x = 2 := by
  classical
  have h1 : G.neighborFinset x = {y, z} := by
    ext v
    rw [SimpleGraph.mem_neighborFinset, h v, Finset.mem_insert, Finset.mem_singleton]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, h1, Finset.card_pair hyz]

theorem two_le_degree (hy : G.Adj x y) (hz : G.Adj x z) (hyz : y ≠ z) : 2 ≤ G.degree x := by
  classical
  have h1 : ({y, z} : Finset V) ⊆ G.neighborFinset x := fun u hu => by
    rw [SimpleGraph.mem_neighborFinset]
    rcases Finset.mem_insert.1 hu with h | h
    · rw [h]
      exact hy
    · rw [Finset.mem_singleton.1 h]
      exact hz
  have h2 := Finset.card_le_card h1
  rw [Finset.card_pair hyz, SimpleGraph.card_neighborFinset_eq_degree] at h2
  exact h2

/-- A vertex of degree two with the neighbours `y ≠ z` has no others. -/
theorem adj_iff_of_degree_two (hd : G.degree x = 2) (hy : G.Adj x y) (hz : G.Adj x z)
    (hyz : y ≠ z) (v : V) : G.Adj x v ↔ v = y ∨ v = z := by
  classical
  have h1 : ({y, z} : Finset V) = G.neighborFinset x := by
    refine Finset.eq_of_subset_of_card_le (fun u hu => ?_) ?_
    · rw [SimpleGraph.mem_neighborFinset]
      rcases Finset.mem_insert.1 hu with h | h
      · rw [h]
        exact hy
      · rw [Finset.mem_singleton.1 h]
        exact hz
    · rw [SimpleGraph.card_neighborFinset_eq_degree, hd, Finset.card_pair hyz]
  have h2 : v ∈ G.neighborFinset x ↔ G.Adj x v := by rw [SimpleGraph.mem_neighborFinset]
  rw [← h2, ← h1, Finset.mem_insert, Finset.mem_singleton]

end degree

section invariants

/-- A unicyclic graph: connected, with as many edges as vertices. -/
structure IsUnicyclic (G : SimpleGraph V) : Prop where
  connected : G.Connected
  card : Nat.card G.edgeSet = Nat.card V

theorem exists_triangle_of_girth (h : G.girth = 3) :
    ∃ x y z, G.Adj x y ∧ G.Adj x z ∧ G.Adj z y := by
  classical
  have hac : ¬G.IsAcyclic := fun h1 => by
    rw [h1.girth_eq_zero] at h
    exact absurd h (by norm_num)
  obtain ⟨a, w, hw, hl⟩ := SimpleGraph.exists_girth_eq_length.2 hac
  obtain ⟨t, ht⟩ :=
    SimpleGraph.is3Clique_iff_exists_cycle_length_three.2 ⟨a, w, hw, hl.symm.trans h⟩
  obtain ⟨x, y, z, h1, h2, h3, -⟩ := SimpleGraph.is3Clique_iff.1 ht
  exact ⟨x, y, z, h1, h2, h3.symm⟩

theorem girth_of_triangle (hxy : G.Adj x y) (hxz : G.Adj x z) (hzy : G.Adj z y) :
    G.girth = 3 := by
  classical
  obtain ⟨a, w, hw, hl⟩ := SimpleGraph.is3Clique_iff_exists_cycle_length_three.1
    ⟨{x, y, z}, SimpleGraph.is3Clique_triple_iff.2 ⟨hxy, hxz, hzy.symm⟩⟩
  exact le_antisymm (hw.girth_le_length.trans hl.le) (SimpleGraph.three_le_girth fun h => h w hw)

theorem isPath_two {a b c : V} (h1 : G.Adj a b) (h2 : G.Adj b c) (hac : a ≠ c) :
    (SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 SimpleGraph.Walk.nil)).IsPath := by
  refine (SimpleGraph.Walk.cons_isPath_iff _ _).2
    ⟨(SimpleGraph.Walk.cons_isPath_iff _ _).2 ⟨SimpleGraph.Walk.IsPath.nil, ?_⟩, ?_⟩
  · rw [SimpleGraph.Walk.support_nil, List.mem_singleton]
    exact h2.ne
  · rw [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
      List.mem_singleton]
    rintro (h | h)
    · exact h1.ne h
    · exact hac h

/-- A graph that contains a cycle `a b c d` has girth three or four. -/
theorem girth_of_square {a b c d : V} (hac : a ≠ c) (hbd : b ≠ d) (hab : G.Adj a b)
    (hbc : G.Adj b c) (had : G.Adj a d) (hdc : G.Adj d c) : 3 ≤ G.girth ∧ G.girth ≤ 4 := by
  have hne : SimpleGraph.Walk.cons hab (SimpleGraph.Walk.cons hbc SimpleGraph.Walk.nil) ≠
      SimpleGraph.Walk.cons had (SimpleGraph.Walk.cons hdc SimpleGraph.Walk.nil) := fun h => by
    have h1 := congrArg SimpleGraph.Walk.support h
    simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil] at h1
    exact hbd (List.cons.inj (List.cons.inj h1).2).1
  obtain ⟨w, -, -, q, hq, hl⟩ :=
    (isPath_two hab hbc hac).exists_isCycle_length_le_add_of_ne (isPath_two had hdc hac) hne
  simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at hl
  have h1 := hq.girth_le_length
  exact ⟨SimpleGraph.three_le_girth fun h => h q hq, by omega⟩

/-- In a connected graph in which `a b c d` is a cycle and these vertices have no other neighbours,
there are no other vertices. -/
theorem mem_square (hG : G.Connected) {a b c d : V} (ha : ∀ v, G.Adj a v ↔ v = b ∨ v = d)
    (hb : ∀ v, G.Adj b v ↔ v = a ∨ v = c) (hc : ∀ v, G.Adj c v ↔ v = b ∨ v = d)
    (hd : ∀ v, G.Adj d v ↔ v = a ∨ v = c) (v : V) : v = a ∨ v = b ∨ v = c ∨ v = d := by
  refine forall_of_closed hG (x := a) (S := fun v => v = a ∨ v = b ∨ v = c ∨ v = d) (Or.inl rfl)
    (fun u v hu e => ?_) v
  show v = a ∨ v = b ∨ v = c ∨ v = d
  rcases hu with h | h | h | h
  · rw [h] at e
    rcases (ha v).1 e with h1 | h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inr h1))
  · rw [h] at e
    rcases (hb v).1 e with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inr (Or.inl h1))
  · rw [h] at e
    rcases (hc v).1 e with h1 | h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inr h1))
  · rw [h] at e
    rcases (hd v).1 e with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inr (Or.inl h1))

/-- The cycle of length four has girth four. -/
theorem girth_eq_four (hG : G.Connected) {a b c d : V} (hac : a ≠ c) (hbd : b ≠ d)
    (ha : ∀ v, G.Adj a v ↔ v = b ∨ v = d) (hb : ∀ v, G.Adj b v ↔ v = a ∨ v = c)
    (hc : ∀ v, G.Adj c v ↔ v = b ∨ v = d) (hd : ∀ v, G.Adj d v ↔ v = a ∨ v = c) :
    G.girth = 4 := by
  have hab : G.Adj a b := (ha b).2 (Or.inl rfl)
  have had : G.Adj a d := (ha d).2 (Or.inr rfl)
  have hbc : G.Adj b c := (hb c).2 (Or.inr rfl)
  have hdc : G.Adj d c := (hd c).2 (Or.inr rfl)
  obtain ⟨h3, h4⟩ := girth_of_square hac hbd hab hbc had hdc
  -- every edge joins `{a, c}` and `{b, d}`, so there is no triangle
  obtain ⟨P, hP⟩ : ∃ P : V → Prop, ∀ v, P v ↔ v = a ∨ v = c := ⟨_, fun _ => Iff.rfl⟩
  have hb' : ¬P b := fun h => ((hP b).1 h).elim hab.ne' hbc.ne
  have hd' : ¬P d := fun h => ((hP d).1 h).elim had.ne' hdc.ne
  have h1 : ∀ u v, G.Adj u v → P u → ¬P v := fun u v e hu => by
    rcases (hP u).1 hu with h | h
    · rw [h] at e
      rcases (ha v).1 e with h5 | h5
      · rw [h5]
        exact hb'
      · rw [h5]
        exact hd'
    · rw [h] at e
      rcases (hc v).1 e with h5 | h5
      · rw [h5]
        exact hb'
      · rw [h5]
        exact hd'
  have h2 : ∀ u v, G.Adj u v → ¬P u → P v := fun u v e hu => by
    rcases mem_square hG ha hb hc hd u with h | h | h | h
    · exact absurd ((hP u).2 (Or.inl h)) hu
    · rw [h] at e
      exact (hP v).2 ((hb v).1 e)
    · exact absurd ((hP u).2 (Or.inr h)) hu
    · rw [h] at e
      exact (hP v).2 ((hd v).1 e)
  have h5 : G.girth ≠ 3 := fun h => by
    obtain ⟨u, v, w, huv, huw, hwv⟩ := exists_triangle_of_girth h
    by_cases hu : P u
    · exact h1 u v huv hu (h2 w v hwv (h1 u w huw hu))
    · exact h1 w v hwv (h2 u w huw hu) (h2 u v huv hu)
  omega

theorem IsUnicyclic.three_le_card (h : IsUnicyclic G) : 3 ≤ Fintype.card V := by
  classical
  have h1 : Nat.card G.edgeSet ≤ (Fintype.card V).choose 2 := by
    rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
    exact SimpleGraph.card_edgeFinset_le_card_choose_two
  rw [h.card, Nat.card_eq_fintype_card] at h1
  obtain ⟨v⟩ := h.connected.nonempty
  have h2 : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨v⟩
  obtain ⟨n, hn⟩ : ∃ n, n = Fintype.card V := ⟨_, rfl⟩
  rw [← hn] at h1 h2 ⊢
  by_contra hlt
  have h3 : n = 1 ∨ n = 2 := by omega
  rcases h3 with h3 | h3
  · rw [h3] at h1
    exact absurd h1 (by decide)
  · rw [h3] at h1
    exact absurd h1 (by decide)

theorem IsUnicyclic.exists_adj (h : IsUnicyclic G) : ∃ x y, G.Adj x y := by
  have h1 := h.three_le_card
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  obtain ⟨v⟩ := h.connected.nonempty
  exact ⟨v, h.connected.preconnected.exists_adj_of_nontrivial v⟩

variable [DecidableRel G.Adj]

/-- The number `k` of vertices of degree at least three that lie on a cycle. -/
noncomputable def decorated (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  {v | (∃ c : G.Walk v v, c.IsCycle) ∧ 3 ≤ G.degree v}.ncard

/-- The vertices on a cycle are those of a given triangle. -/
theorem mem_triangle_of_isCycle (hG : G.Connected) (hcard : Nat.card G.edgeSet ≤ Nat.card V)
    (hxy : G.Adj x y) (hxz : G.Adj x z) (hzy : G.Adj z y) {v : V}
    (h : ∃ c : G.Walk v v, c.IsCycle) : v = x ∨ v = y ∨ v = z := by
  obtain ⟨u, hu⟩ := (exists_isCycle_iff v).1 h
  exact hu.mem_triangle hG hcard hxy hxz hzy

/-- If two vertices of a triangle have degree two, then `k ≤ 1`, and `k = 1` if the third one has
larger degree. -/
theorem decorated_of_two (hG : G.Connected) (hcard : Nat.card G.edgeSet ≤ Nat.card V)
    (hx : ∀ v, G.Adj x v ↔ v = y ∨ v = z) (hy : ∀ v, G.Adj y v ↔ v = x ∨ v = z) :
    decorated G ≤ 1 ∧ (3 ≤ G.degree z → decorated G = 1) := by
  have hxy : G.Adj x y := (hx y).2 (Or.inl rfl)
  have hxz : G.Adj x z := (hx z).2 (Or.inr rfl)
  have hyz : G.Adj y z := (hy z).2 (Or.inr rfl)
  have hdx := degree_eq_two hx hyz.ne
  have hdy := degree_eq_two hy hxz.ne
  have hsub : {v | (∃ c : G.Walk v v, c.IsCycle) ∧ 3 ≤ G.degree v} ⊆ {z} := fun v hv => by
    obtain ⟨h1, h2⟩ := hv
    rcases mem_triangle_of_isCycle hG hcard hxy hxz hyz.symm h1 with h3 | h3 | h3
    · rw [h3] at h2
      omega
    · rw [h3] at h2
      omega
    · exact h3
  have hle : decorated G ≤ 1 := by
    have h1 := Set.ncard_le_ncard hsub
    rw [Set.ncard_singleton] at h1
    exact h1
  refine ⟨hle, fun hz => le_antisymm hle ?_⟩
  have h1 : z ∈ {v | (∃ c : G.Walk v v, c.IsCycle) ∧ 3 ≤ G.degree v} :=
    ⟨(exists_isCycle_iff z).2 ⟨x, onCycle_of_triangle hxz.symm hyz.symm hxy.symm⟩, hz⟩
  have h2 : 0 < {v | (∃ c : G.Walk v v, c.IsCycle) ∧ 3 ≤ G.degree v}.ncard :=
    (Set.ncard_pos (Set.toFinite _)).2 ⟨z, h1⟩
  exact h2

/-- If a vertex of a triangle has degree two, then `k ≤ 2`. -/
theorem decorated_le_two (hG : G.Connected) (hcard : Nat.card G.edgeSet ≤ Nat.card V)
    (hxy : G.Adj x y) (hz : ∀ v, G.Adj z v ↔ v = x ∨ v = y) : decorated G ≤ 2 := by
  have hzx : G.Adj z x := (hz x).2 (Or.inl rfl)
  have hzy : G.Adj z y := (hz y).2 (Or.inr rfl)
  have hdz := degree_eq_two hz hxy.ne
  have hsub : {v | (∃ c : G.Walk v v, c.IsCycle) ∧ 3 ≤ G.degree v} ⊆ {x, y} := fun v hv => by
    obtain ⟨h1, h2⟩ := hv
    rcases mem_triangle_of_isCycle hG hcard hxy hzx.symm hzy h1 with h3 | h3 | h3
    · exact Set.mem_insert_iff.2 (Or.inl h3)
    · exact Set.mem_insert_iff.2 (Or.inr h3)
    · rw [h3] at h2
      omega
  have h1 := Set.ncard_le_ncard hsub
  rw [Set.ncard_pair hxy.ne] at h1
  exact h1

/-- On a cycle of length four, `k = 0`. -/
theorem decorated_of_four (hG : G.Connected) {a b c d : V} (hac : a ≠ c) (hbd : b ≠ d)
    (ha : ∀ v, G.Adj a v ↔ v = b ∨ v = d) (hb : ∀ v, G.Adj b v ↔ v = a ∨ v = c)
    (hc : ∀ v, G.Adj c v ↔ v = b ∨ v = d) (hd : ∀ v, G.Adj d v ↔ v = a ∨ v = c) :
    decorated G = 0 := by
  have hdeg : ∀ v, G.degree v = 2 := fun v => by
    rcases mem_square hG ha hb hc hd v with h | h | h | h
    · rw [h]
      exact degree_eq_two ha hbd
    · rw [h]
      exact degree_eq_two hb hac
    · rw [h]
      exact degree_eq_two hc hbd
    · rw [h]
      exact degree_eq_two hd hac
  have hempty : {v | (∃ c : G.Walk v v, c.IsCycle) ∧ 3 ≤ G.degree v} = ∅ :=
    Set.eq_empty_iff_forall_notMem.2 fun v hv => by
      have h1 : 3 ≤ G.degree v := hv.2
      rw [hdeg v] at h1
      omega
  unfold decorated
  rw [hempty, Set.ncard_empty]

/-- `(g, k) = (3, 1)`: a triangle with trees attached at exactly one vertex `z`. -/
theorem exists_of_three_one (h : IsUnicyclic G) (hg : G.girth = 3) (hk : decorated G = 1) :
    ∃ x y z, (∀ v, G.Adj x v ↔ v = y ∨ v = z) ∧ (∀ v, G.Adj y v ↔ v = x ∨ v = z) ∧
      3 ≤ G.degree z := by
  obtain ⟨a, b, c, hab, hac, hcb⟩ := exists_triangle_of_girth hg
  obtain ⟨z, hz⟩ := Set.ncard_eq_one.1 hk
  have hmem : ∀ v, ((∃ c : G.Walk v v, c.IsCycle) ∧ 3 ≤ G.degree v) ↔ v = z := fun v =>
    Set.ext_iff.1 hz v
  obtain ⟨hz1, hz2⟩ := (hmem z).2 rfl
  -- the other two vertices of the triangle
  obtain ⟨x, y, hxy, hxz, hzy⟩ : ∃ x y, G.Adj x y ∧ G.Adj x z ∧ G.Adj z y := by
    rcases mem_triangle_of_isCycle h.connected h.card.le hab hac hcb hz1 with h1 | h1 | h1
    · exact ⟨b, c, hcb.symm, by rw [h1]; exact hab.symm, by rw [h1]; exact hac⟩
    · exact ⟨a, c, hac, by rw [h1]; exact hab, by rw [h1]; exact hcb.symm⟩
    · exact ⟨a, b, hab, by rw [h1]; exact hac, by rw [h1]; exact hcb⟩
  have hdeg : ∀ v, v ≠ z → (∃ c : G.Walk v v, c.IsCycle) → 2 ≤ G.degree v → G.degree v = 2 :=
    fun v hv hc h2 => by
      by_contra h3
      exact hv ((hmem v).1 ⟨hc, by omega⟩)
  have hcx := (exists_isCycle_iff x).2 ⟨y, onCycle_of_triangle hxy hxz hzy⟩
  have hcy := (exists_isCycle_iff y).2 ⟨x, (onCycle_of_triangle hxy hxz hzy).symm⟩
  refine ⟨x, y, z, ?_, ?_, hz2⟩
  · exact adj_iff_of_degree_two (hdeg x hxz.ne hcx (two_le_degree hxy hxz hzy.ne')) hxy hxz hzy.ne'
  · exact adj_iff_of_degree_two (hdeg y hzy.ne' hcy (two_le_degree hxy.symm hzy.symm hxz.ne))
      hxy.symm hzy.symm hxz.ne

/-- `(g, k) = (3, 2)`: a triangle with trees attached at exactly two vertices `x` and `y`. -/
theorem exists_of_three_two (h : IsUnicyclic G) (hg : G.girth = 3) (hk : decorated G = 2) :
    ∃ x y z, G.Adj x y ∧ (∀ v, G.Adj z v ↔ v = x ∨ v = y) ∧ 3 ≤ G.degree x ∧ 3 ≤ G.degree y := by
  obtain ⟨a, b, c, hab, hac, hcb⟩ := exists_triangle_of_girth hg
  obtain ⟨x, y, hne, hS⟩ := Set.ncard_eq_two.1 hk
  have hmem : ∀ v, ((∃ c : G.Walk v v, c.IsCycle) ∧ 3 ≤ G.degree v) ↔ v = x ∨ v = y := fun v =>
    Set.ext_iff.1 hS v
  obtain ⟨hx1, hx2⟩ := (hmem x).2 (Or.inl rfl)
  obtain ⟨hy1, hy2⟩ := (hmem y).2 (Or.inr rfl)
  -- the third vertex of the triangle
  obtain ⟨z, hxy, hxz, hzy⟩ : ∃ z, G.Adj x y ∧ G.Adj x z ∧ G.Adj z y := by
    have hx3 := mem_triangle_of_isCycle h.connected h.card.le hab hac hcb hx1
    have hy3 := mem_triangle_of_isCycle h.connected h.card.le hab hac hcb hy1
    rcases hx3 with h1 | h1 | h1 <;> rcases hy3 with h2 | h2 | h2
    · exact absurd (h1.trans h2.symm) hne
    · rw [h1, h2]
      exact ⟨c, hab, hac, hcb⟩
    · rw [h1, h2]
      exact ⟨b, hac, hab, hcb.symm⟩
    · rw [h1, h2]
      exact ⟨c, hab.symm, hcb.symm, hac.symm⟩
    · exact absurd (h1.trans h2.symm) hne
    · rw [h1, h2]
      exact ⟨a, hcb.symm, hab.symm, hac⟩
    · rw [h1, h2]
      exact ⟨b, hac.symm, hcb, hab.symm⟩
    · rw [h1, h2]
      exact ⟨a, hcb, hac.symm, hab⟩
    · exact absurd (h1.trans h2.symm) hne
  have hcz := (exists_isCycle_iff z).2 ⟨x, onCycle_of_triangle hxz.symm hzy hxy.symm⟩
  have hdz : G.degree z = 2 := by
    have h1 := two_le_degree hxz.symm hzy hxy.ne
    by_contra h2
    rcases (hmem z).1 ⟨hcz, by omega⟩ with h3 | h3
    · exact hxz.ne' h3
    · exact hzy.ne h3
  exact ⟨x, y, z, hxy, adj_iff_of_degree_two hdz hxz.symm hzy hxy.ne, hx2, hy2⟩

end invariants

end LLYFlow
