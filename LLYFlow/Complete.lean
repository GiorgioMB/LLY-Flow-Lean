/-
  Complete graphs (Remark 5.6 (b)), and the cycle `C₃` as the case of three vertices (Theorem
  7.11 (a)). On a complete graph with `n` vertices, `Δ f (x) - Δ f (y) = n / (n - 1) (f(y) - f(x))`
  for every function `f`. So every edge has the curvature `n / (n - 1)`, for all lengths, geodesic
  or not, and the solution of the flow (1.1) that starts at `w₀` is `e^{-n t / (n - 1)} w₀`.
-/
module

public import LLYFlow.FlowExistence
public import LLYFlow.UnicyclicExistence

@[expose] public section

set_option linter.unusedSectionVars false

namespace LLYFlow

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

section curvature

theorem preconnected_of_complete (hG : ∀ a b, a ≠ b → G.Adj a b) : G.Preconnected := fun a b => by
  by_cases h : a = b
  · subst h
    exact SimpleGraph.Reachable.refl _
  · exact (hG a b h).reachable

/-- The Laplacian on a complete graph. -/
theorem lap_complete (hG : ∀ a b, a ≠ b → G.Adj a b) (f : V → ℝ) (x : V) :
    lap (simpleWalk G) f x =
      (∑ v, f v - (Fintype.card V : ℝ) * f x) / ((Fintype.card V : ℝ) - 1) := by
  classical
  have h0 : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨x⟩
  have h1 : 1 ≤ Fintype.card V := by omega
  have hN : ∀ y, G.Adj x y ↔ y ∈ Finset.univ.erase x := fun y => by
    rw [Finset.mem_erase]
    exact ⟨fun h => ⟨h.ne', Finset.mem_univ y⟩, fun h => hG x y h.1.symm⟩
  have h2 : ∑ y ∈ Finset.univ.erase x, (f y - f x) = ∑ y, (f y - f x) :=
    Finset.sum_erase Finset.univ (f := fun y => f y - f x) (a := x) (sub_self (f x))
  have h3 : ∑ y, (f y - f x) = ∑ y, f y - (Fintype.card V : ℝ) * f x := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [lap_simpleWalk f x _ hN, h2, h3, Finset.card_erase_of_mem (Finset.mem_univ x),
    Finset.card_univ, Nat.cast_sub h1, Nat.cast_one]

theorem lap_sub_complete (hG : ∀ a b, a ≠ b → G.Adj a b) (f : V → ℝ) (x y : V) :
    lap (simpleWalk G) f x - lap (simpleWalk G) f y =
      (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 1) * (f y - f x) := by
  rw [lap_complete hG f x, lap_complete hG f y]
  ring

/-- **Remark 5.6 (b).** On a complete graph with `n` vertices every edge has the curvature
`n / (n - 1)`, for all lengths, geodesic or not. -/
theorem lly_complete_paper (hG : ∀ a b, a ≠ b → G.Adj a b) {w : V → V → ℝ} (hw : IsLength G w)
    {x y : V} (hxy : x ≠ y) :
    lly G (simpleWalk G) w x y = (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 1) := by
  have hconn := preconnected_of_complete hG
  have hD : 0 < pathDist G w x y := (isDist_pathDist hconn hw.pos).pos hw.pos hxy
  obtain ⟨⟨f, ⟨-, hfx, hfy⟩, hk⟩, -⟩ := isCurv_lly hconn hw.symm hw.pos (simpleWalk G) x y
  have hk' : lap (simpleWalk G) f x - lap (simpleWalk G) f y =
      lly G (simpleWalk G) w x y * pathDist G w x y := hk
  rw [lap_sub_complete hG f x y, hfx, hfy, sub_zero] at hk'
  exact (mul_right_cancel₀ hD.ne' hk').symm

end curvature

section flow

/-- The flow on a complete graph with `n` vertices, for the simple random walk. With
`c = n / (n - 1)`, the lengths `e^{-c t} w₀` solve the flow (1.1), and every solution with the same
initial lengths agrees with them on the edges. -/
theorem complete_flow_paper (hG : ∀ a b, a ≠ b → G.Adj a b) {w₀ : V → V → ℝ} (h₀ : IsLength G w₀)
    {c : ℝ} (hc : c = (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 1)) :
    IsFlow G (fun t => lly G (simpleWalk G) fun a b => Real.exp (-c * t) * w₀ a b)
        (fun t a b => Real.exp (-c * t) * w₀ a b) (Set.Ici 0) ∧
      ∀ v : ℝ → V → V → ℝ, IsFlow G (fun t => lly G (simpleWalk G) (v t)) v (Set.Ici 0) →
        (∀ x y, G.Adj x y → v 0 x y = w₀ x y) →
        ∀ t : ℝ, 0 ≤ t → ∀ x y, G.Adj x y → v t x y = Real.exp (-c * t) * w₀ x y := by
  have hlen : ∀ t : ℝ, IsLength G fun a b => Real.exp (-c * t) * w₀ a b := fun t => by
    refine ⟨fun a b => ?_, fun a b e => ?_⟩
    · show Real.exp (-c * t) * w₀ a b = Real.exp (-c * t) * w₀ b a
      rw [h₀.symm a b]
    · show 0 < Real.exp (-c * t) * w₀ a b
      exact mul_pos (Real.exp_pos _) (h₀.pos a b e)
  have hflow : IsFlow G (fun t => lly G (simpleWalk G) fun a b => Real.exp (-c * t) * w₀ a b)
      (fun t a b => Real.exp (-c * t) * w₀ a b) (Set.Ici 0) := by
    refine ⟨fun t _ => (hlen t).symm, fun t _ => (hlen t).pos, fun t _ x y e => ?_⟩
    have h1 : HasDerivWithinAt (fun s => Real.exp (-c * s) * w₀ x y)
        (Real.exp (-c * t) * (-c * 1) * w₀ x y) (Set.Ici 0) t :=
      (((hasDerivAt_id' t).const_mul (-c)).exp.mul_const (w₀ x y)).hasDerivWithinAt
    have h2 : Real.exp (-c * t) * (-c * 1) * w₀ x y =
        -lly G (simpleWalk G) (fun a b => Real.exp (-c * t) * w₀ a b) x y *
          (Real.exp (-c * t) * w₀ x y) := by
      rw [lly_complete_paper hG (hlen t) e.ne, ← hc]
      ring
    rw [h2] at h1
    exact h1
  refine ⟨hflow, fun v hv hv0 t ht x y e => ?_⟩
  have hG' : G.Connected :=
    (G.connected_iff_exists_forall_reachable).2 ⟨x, preconnected_of_complete hG x⟩
  obtain ⟨u, -, -, hu⟩ := flow_exists_unique_simple_paper hG' ⟨x, y, e⟩ h₀
  have h1 : ∀ a b, G.Adj a b → Real.exp (-c * 0) * w₀ a b = w₀ a b := fun a b _ => by
    rw [mul_zero, Real.exp_zero, one_mul]
  have h2 : Real.exp (-c * t) * w₀ x y = u t x y :=
    hu (fun t a b => Real.exp (-c * t) * w₀ a b) hflow h1 t ht x y e
  rw [hu v hv hv0 t ht x y e, h2]

/-- **Theorem 7.11 (a).** On the cycle `C₃` every length function is an Einstein metric with
constant `3/2`, geodesic or not. The solution of the flow (1.1) that starts at `w₀` is
`e^{-3t/2} w₀`. -/
theorem triangle_flow_paper (hG : ∀ a b, a ≠ b → G.Adj a b) (h3 : Fintype.card V = 3)
    {w₀ : V → V → ℝ} (h₀ : IsLength G w₀) :
    IsEinsteinMetric G (simpleWalk G) w₀ (3 / 2) ∧
      IsFlow G (fun t => lly G (simpleWalk G) fun a b => Real.exp (-(3 / 2) * t) * w₀ a b)
        (fun t a b => Real.exp (-(3 / 2) * t) * w₀ a b) (Set.Ici 0) ∧
      ∀ v : ℝ → V → V → ℝ, IsFlow G (fun t => lly G (simpleWalk G) (v t)) v (Set.Ici 0) →
        (∀ x y, G.Adj x y → v 0 x y = w₀ x y) →
        ∀ t : ℝ, 0 ≤ t → ∀ x y, G.Adj x y → v t x y = Real.exp (-(3 / 2) * t) * w₀ x y := by
  have hc : (3 / 2 : ℝ) = (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 1) := by
    rw [h3]
    norm_num
  exact ⟨⟨h₀.symm, h₀.pos, fun x y e => (lly_complete_paper hG h₀ e.ne).trans hc.symm⟩,
    complete_flow_paper hG h₀ hc⟩

end flow

end LLYFlow
