/-
  The rates of Corollary E (a) and (b) in terms of eigenvalues, and the bound for the girth in
  Theorem 7.6.

  Let `u` be a positive eigenvector of the Ricci matrix `R_G`, `-R_G u = κ u`. By the Cauchy–Schwarz
  inequality of `Rates.lean`, `λ₁ = -κ` is the largest eigenvalue, and it is simple. The quadratic
  form of `-R_G` attains its minimum `m` on the unit sphere of the orthogonal complement of `u`. The
  minimizer is an eigenvector, so `λ₂ = -m` is the second eigenvalue, and the spectral gaps are the
  numbers `γ ≤ λ₁ - λ₂`.

  If the cycle had at most six edges, two triples of consecutive edges would cover it. In a strictly
  balanced graph both would be shorter than half of the cycle.

  The last part contains the rates on the cycles `C_g`, `g ≥ 5` (Theorem 7.11 (c), Corollary E (c)).
  For `g ≥ 7` the uniform metric is strictly balanced, and it remains to bound the second
  eigenvalue. For `g = 5` and `g = 6` the differences of the lengths of consecutive edges are
  controlled directly by their equations.
-/
module

public import LLYFlow.Cycles
public import LLYFlow.Rates
public import LLYFlow.SmallGraphs

@[expose] public section

set_option linter.unusedSectionVars false

open Filter Topology

namespace LLYFlow

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

section eigen

variable {u y : V → V → ℝ} {κ μ : ℝ}

/-- `y` is an eigenvector of the Ricci matrix `R_G` with the eigenvalue `μ`: a symmetric function on
the edges that does not vanish, with `R_G y = μ y`. Recall that `treeRate G y = -R_G y`. -/
structure IsEigen (G : SimpleGraph V) [DecidableRel G.Adj] (μ : ℝ) (y : V → V → ℝ) : Prop where
  symm : ∀ a b, y a b = y b a
  ne_zero : ∃ a b, G.Adj a b ∧ y a b ≠ 0
  eigen : ∀ a b, G.Adj a b → treeRate G y a b = -μ * y a b

/-- `μ₁` and `μ₂` are the two largest eigenvalues of `R_G`: `μ₁` is simple, `μ₂ < μ₁`, and there is
no other eigenvalue above `μ₂`. -/
structure IsTopPair (G : SimpleGraph V) [DecidableRel G.Adj] (μ₁ μ₂ : ℝ) : Prop where
  first : ∃ y, IsEigen G μ₁ y
  simple : ∀ y z, IsEigen G μ₁ y → IsEigen G μ₁ z →
    ∃ h : ℝ, ∀ a b, G.Adj a b → z a b = h * y a b
  second : ∃ y, IsEigen G μ₂ y
  lt : μ₂ < μ₁
  max : ∀ μ y, IsEigen G μ y → μ = μ₁ ∨ μ ≤ μ₂

theorem edgeInner_smul_right (c : ℝ) (f g : V → V → ℝ) :
    edgeInner G f (fun a b => c * g a b) = c * edgeInner G f g := by
  unfold edgeInner
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  show f a b * (c * g a b) = c * (f a b * g a b)
  ring

theorem edgeInner_zero_left (g : V → V → ℝ) : edgeInner G (fun _ _ => 0) g = 0 := by
  unfold edgeInner
  simp only [zero_mul, Finset.sum_const_zero]

theorem edgeInner_self_nonneg (y : V → V → ℝ) : 0 ≤ edgeInner G y y := by
  unfold edgeInner
  exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => mul_self_nonneg (y a b)

theorem eq_zero_of_norm (h : edgeInner G y y ≤ 0) {a b : V} (e : G.Adj a b) : y a b = 0 :=
  mul_self_eq_zero.1 (le_antisymm ((mul_self_le_edgeInner y e).trans h) (mul_self_nonneg _))

theorem treeRate_symm (hy : ∀ a b, y a b = y b a) (a b : V) :
    treeRate G y a b = treeRate G y b a := by
  unfold treeRate
  rw [hy a b]
  ring

theorem IsEigen.norm_pos (h : IsEigen G μ y) : 0 < edgeInner G y y := by
  obtain ⟨a, b, e, hne⟩ := h.ne_zero
  exact (mul_self_pos.2 hne).trans_le (mul_self_le_edgeInner y e)

theorem IsEigen.form (h : IsEigen G μ y) (z : V → V → ℝ) :
    edgeInner G z (treeRate G y) = -μ * edgeInner G z y := by
  rw [edgeInner_congr (f := z) (f' := z) (g' := fun a b => -μ * y a b) (fun _ _ _ => rfl) h.eigen,
    edgeInner_smul_right]

/-- A function that does not vanish on the edges, scaled to norm one and cut off outside the
edges. -/
theorem exists_normalized (hy : ∀ a b, y a b = y b a) (hyu : edgeInner G y u = 0)
    (hN0 : 0 < edgeInner G y y) :
    ∃ (s : ℝ) (v : V → V → ℝ), s * s * edgeInner G y y = 1 ∧ (∀ a b, v a b = v b a) ∧
      (∀ a b, ¬G.Adj a b → v a b = 0) ∧ edgeInner G v u = 0 ∧ edgeInner G v v = 1 ∧
      edgeInner G v (treeRate G v) = s * s * edgeInner G y (treeRate G y) := by
  obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = (Real.sqrt (edgeInner G y y))⁻¹ := ⟨_, rfl⟩
  have hsN : s * s * edgeInner G y y = 1 := by
    rw [hsdef, ← mul_inv, Real.mul_self_sqrt hN0.le, inv_mul_cancel₀ hN0.ne']
  have hv : ∀ a b, G.Adj a b → cutScale G s y a b = s * y a b := fun a b e => cutScale_adj s y e
  refine ⟨s, cutScale G s y, hsN, fun a b => ?_, fun a b e => cutScale_not s y e, ?_, ?_, ?_⟩
  · by_cases e : G.Adj a b
    · rw [hv a b e, hv b a e.symm, hy a b]
    · rw [cutScale_not s y e, cutScale_not s y fun e' => e e'.symm]
  · rw [edgeInner_congr (g' := u) hv fun _ _ _ => rfl, edgeInner_comm, edgeInner_smul_right,
      edgeInner_comm, hyu, mul_zero]
  · rw [edgeInner_congr hv hv, edgeInner_smul_right, edgeInner_comm, edgeInner_smul_right,
      ← mul_assoc, hsN]
  · have h5 : ∀ a b, G.Adj a b → treeRate G (cutScale G s y) a b = s * treeRate G y a b :=
      fun a b e => by
        have h6 : treeRate G (fun a b => s * y a b - 0 * y a b) a b = s * treeRate G y a b := by
          rw [treeRate_lin]
          ring
        rw [← h6]
        exact treeRate_congr (fun a b e => by
          show cutScale G s y a b = s * y a b - 0 * y a b
          rw [hv a b e]
          ring) e
    rw [edgeInner_congr hv h5, edgeInner_smul_right, edgeInner_comm, edgeInner_smul_right,
      edgeInner_comm (treeRate G y) y, ← mul_assoc]

/-- The unit sphere of the orthogonal complement of `u`. -/
def unitSet (G : SimpleGraph V) [DecidableRel G.Adj] (u : V → V → ℝ) : Set (V → V → ℝ) :=
  {y | (∀ a b, y a b = y b a) ∧ (∀ a b, ¬G.Adj a b → y a b = 0) ∧ edgeInner G y u = 0 ∧
    edgeInner G y y = 1}

theorem isCompact_unitSet (u : V → V → ℝ) : IsCompact (unitSet G u) := by
  have hbox : IsCompact (Set.univ.pi fun _ : V => Set.univ.pi fun _ : V => Set.Icc (-1 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have hseq : IsSeqClosed (unitSet G u) := fun v y hv hlim => by
    have hlim' : ∀ a b, Tendsto (fun n => v n a b) atTop (𝓝 (y a b)) := fun a b =>
      tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hlim a) b
    refine ⟨fun a b => ?_, fun a b e => ?_, ?_, ?_⟩
    · exact tendsto_nhds_unique (hlim' a b) ((hlim' b a).congr fun n => (hv n).1 b a)
    · exact tendsto_nhds_unique (hlim' a b)
        (tendsto_const_nhds.congr fun n => ((hv n).2.1 a b e).symm)
    · exact tendsto_nhds_unique
        (tendsto_edgeInner (g := fun _ => u) hlim' fun _ _ => tendsto_const_nhds)
        (tendsto_const_nhds.congr fun n => (hv n).2.2.1.symm)
    · exact tendsto_nhds_unique (tendsto_edgeInner hlim' hlim')
        (tendsto_const_nhds.congr fun n => (hv n).2.2.2.symm)
  refine IsCompact.of_isClosed_subset hbox hseq.isClosed fun y hy =>
    Set.mem_univ_pi.2 fun a => Set.mem_univ_pi.2 fun b => ?_
  by_cases e : G.Adj a b
  · have h1 := mul_self_le_edgeInner y e
    have h2 : edgeInner G y y = 1 := hy.2.2.2
    rw [h2] at h1
    have h3 : |y a b| ≤ 1 := abs_le_of_sq_le_sq (by rw [one_pow, sq]; exact h1) zero_le_one
    exact abs_le.1 h3
  · have h1 : y a b = 0 := hy.2.1 a b e
    rw [h1]
    exact ⟨by norm_num, zero_le_one⟩

theorem continuous_form : Continuous fun y : V → V → ℝ => edgeInner G y (treeRate G y) := by
  refine continuous_iff_seqContinuous.2 fun v y hlim => ?_
  have hlim' : ∀ a b, Tendsto (fun n => v n a b) atTop (𝓝 (y a b)) := fun a b =>
    tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hlim a) b
  exact tendsto_edgeInner (g := fun n => treeRate G (v n)) (g' := treeRate G y) hlim' fun a b =>
    tendsto_treeRate hlim' a b

/-- If there are two edges, the unit sphere is not empty: it contains the normalized projection of
the indicator function of one of the edges. -/
theorem unitSet_nonempty (hs : ∀ a b, u a b = u b a) (h0 : ∀ a b, G.Adj a b → 0 < u a b)
    {a b c d : V} (e₁ : G.Adj a b) (e₂ : G.Adj c d) (hne : s(a, b) ≠ s(c, d)) :
    (unitSet G u).Nonempty := by
  classical
  have hU : 0 < edgeInner G u u := edgeInner_pos ⟨a, b, e₁⟩ h0 h0
  obtain ⟨f, hf⟩ : ∃ f : V → V → ℝ, ∀ x z, f x z = if s(x, z) = s(a, b) then 1 else 0 :=
    ⟨_, fun _ _ => rfl⟩
  have hfs : ∀ x z, f x z = f z x := fun x z => by
    have h1 : s(x, z) = s(z, x) := Sym2.eq_swap
    rw [hf x z, hf z x, h1]
  obtain ⟨h, hh⟩ : ∃ h : ℝ, h = edgeInner G f u / edgeInner G u u := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : V → V → ℝ, ∀ x z, y x z = 1 * f x z - h * u x z := ⟨_, fun _ _ => rfl⟩
  have hyfun : y = fun x z => 1 * f x z - h * u x z := funext fun x => funext fun z => hy x z
  have hys : ∀ x z, y x z = y z x := fun x z => by rw [hy x z, hy z x, hfs x z, hs x z]
  have hyu : edgeInner G y u = 0 := by
    rw [hyfun, edgeInner_lin, hh, div_mul_cancel₀ _ hU.ne', one_mul, sub_self]
  have hN : 0 < edgeInner G y y := by
    by_contra hN
    have h1 := eq_zero_of_norm (not_lt.1 hN) e₂
    have h2 := eq_zero_of_norm (not_lt.1 hN) e₁
    rw [hy c d, hf c d, ite_eq_right hne.symm, mul_zero, zero_sub, neg_eq_zero] at h1
    have h3 : h = 0 := (mul_eq_zero.1 h1).resolve_right (h0 c d e₂).ne'
    have h4 : (if s(a, b) = s(a, b) then (1 : ℝ) else 0) = 1 := ite_eq_left rfl
    rw [hy a b, hf a b, h4, h3, zero_mul, sub_zero, mul_one] at h2
    exact one_ne_zero h2
  obtain ⟨_, v, _, h1, h2, h3, h4, _⟩ := exists_normalized hys hyu hN
  exact ⟨v, h1, h2, h3, h4⟩

/-- The two largest eigenvalues of `R_G`. Let `u` be a positive eigenvector, `-R_G u = κ u`, and let
`G` have at least two edges. Then `-κ` is the largest eigenvalue, it is simple, there is a second
largest one `μ₂`, and the spectral gaps at `u` are the numbers `γ ≤ -κ - μ₂`. -/
theorem exists_second_eigenvalue (hG : G.Connected) (hs : ∀ a b, u a b = u b a)
    (h0 : ∀ a b, G.Adj a b → 0 < u a b) (hu : ∀ a b, G.Adj a b → treeRate G u a b = κ * u a b)
    {a b c d : V} (e₁ : G.Adj a b) (e₂ : G.Adj c d) (hne : s(a, b) ≠ s(c, d)) :
    ∃ μ₂ : ℝ, IsTopPair G (-κ) μ₂ ∧ ∀ γ : ℝ, IsGap G u κ γ ↔ γ ≤ -κ - μ₂ := by
  have hU : 0 < edgeInner G u u := edgeInner_pos ⟨a, b, e₁⟩ h0 h0
  obtain ⟨y, hy, hmin⟩ := (isCompact_unitSet (G := G) u).exists_isMinOn
    (unitSet_nonempty hs h0 e₁ e₂ hne) (continuous_form (G := G)).continuousOn
  have hys := hy.1
  have hyu : edgeInner G y u = 0 := hy.2.2.1
  have hyy : edgeInner G y y = 1 := hy.2.2.2
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = edgeInner G y (treeRate G y) := ⟨_, rfl⟩
  have hmin' : ∀ v ∈ unitSet G u, m ≤ edgeInner G v (treeRate G v) := fun v hv => by
    rw [hm]
    exact isMinOn_iff.1 hmin v hv
  -- the bound on the whole orthogonal complement
  have hquad : ∀ z : V → V → ℝ, (∀ a b, z a b = z b a) → edgeInner G z u = 0 →
      m * edgeInner G z z ≤ edgeInner G z (treeRate G z) := fun z hz hzu => by
    rcases (edgeInner_self_nonneg (G := G) z).eq_or_lt with hN | hN
    · have h1 : ∀ a b, G.Adj a b → z a b = 0 := fun a b e => eq_zero_of_norm hN.ge e
      have h2 : edgeInner G z (treeRate G z) = 0 := by
        rw [edgeInner_congr (f' := fun _ _ => 0) (g' := treeRate G z) h1 fun _ _ _ => rfl,
          edgeInner_zero_left]
      rw [← hN, h2, mul_zero]
    · obtain ⟨s, v, hsN, hv1, hv2, hv3, hv4, hv5⟩ := exists_normalized hz hzu hN
      have h1 := hmin' v ⟨hv1, hv2, hv3, hv4⟩
      rw [hv5] at h1
      have h2 := mul_le_mul_of_nonneg_right h1 hN.le
      have h3 : s * s * edgeInner G z (treeRate G z) * edgeInner G z z =
          edgeInner G z (treeRate G z) := by
        calc s * s * edgeInner G z (treeRate G z) * edgeInner G z z
            = s * s * edgeInner G z z * edgeInner G z (treeRate G z) := by ring
          _ = edgeInner G z (treeRate G z) := by rw [hsN, one_mul]
      rw [h3] at h2
      exact h2
  -- the minimum is larger than `κ`
  have hκm : κ < m := by
    by_contra hle
    have h1 : edgeInner G y (treeRate G y) ≤ κ * edgeInner G y y := by
      rw [hyy, mul_one, ← hm]
      exact not_lt.1 hle
    obtain ⟨h, hh⟩ := (form_nonneg hG hs h0 hu hys).2 h1
    have h2 : edgeInner G y u = h * edgeInner G u u := by
      rw [edgeInner_congr (f' := fun a b => h * u a b) (g' := u) hh fun _ _ _ => rfl,
        edgeInner_comm, edgeInner_smul_right]
    rw [hyu] at h2
    have h3 : h = 0 := (mul_eq_zero.1 h2.symm).resolve_right hU.ne'
    have h4 : edgeInner G y y = 0 := by
      rw [edgeInner_congr (f' := fun _ _ => 0) (g' := y) (fun a b e => by
        rw [hh a b e, h3, zero_mul]) fun _ _ _ => rfl, edgeInner_zero_left]
    rw [hyy] at h4
    exact one_ne_zero h4
  -- the minimizer is an eigenvector, because the form is stationary in the direction `τ(y) - m y`
  have heig : ∀ a b, G.Adj a b → treeRate G y a b = m * y a b := by
    obtain ⟨z, hz⟩ : ∃ z : V → V → ℝ, ∀ a b, z a b = 1 * treeRate G y a b - m * y a b :=
      ⟨_, fun _ _ => rfl⟩
    have hzfun : z = fun a b => 1 * treeRate G y a b - m * y a b :=
      funext fun a => funext fun b => hz a b
    have hzs : ∀ a b, z a b = z b a := fun a b => by
      rw [hz a b, hz b a, treeRate_symm hys a b, hys a b]
    have hτu : edgeInner G (treeRate G y) u = 0 := by
      rw [edgeInner_comm, edgeInner_treeRate_comm hs hys, edgeInner_congr (f := y) (f' := y)
        (g' := fun a b => κ * u a b) (fun _ _ _ => rfl) hu, edgeInner_smul_right, hyu, mul_zero]
    have hzu : edgeInner G z u = 0 := by
      rw [hzfun, edgeInner_lin, hτu, hyu, mul_zero, mul_zero, sub_zero]
    obtain ⟨N, hN⟩ : ∃ N : ℝ, N = edgeInner G z z := ⟨_, rfl⟩
    obtain ⟨P, hP⟩ : ∃ P : ℝ, P = edgeInner G y z := ⟨_, rfl⟩
    obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = edgeInner G z (treeRate G y) := ⟨_, rfl⟩
    obtain ⟨W, hW⟩ : ∃ W : ℝ, W = edgeInner G z (treeRate G z) := ⟨_, rfl⟩
    have hN0 : 0 ≤ N := by
      rw [hN]
      exact edgeInner_self_nonneg z
    have hNPQ : N = Q - m * P := by
      have h1 := edgeInner_lin (G := G) 1 m (treeRate G y) y z
      have h2 : edgeInner G (fun a b => 1 * treeRate G y a b - m * y a b) z =
          edgeInner G z z := congrArg (fun f => edgeInner G f z) hzfun.symm
      rw [h2, edgeInner_comm (treeRate G y) z, ← hN, ← hP, ← hQ, one_mul] at h1
      exact h1
    have hC : 0 ≤ W - m * N := by
      have h1 := hquad z hzs hzu
      rw [← hN, ← hW] at h1
      linarith
    -- the form at `y - t z`
    have hvar : ∀ t : ℝ, 0 ≤ -(2 * t * N) + t * t * (W - m * N) := fun t => by
      obtain ⟨v, hv⟩ : ∃ v : V → V → ℝ, ∀ a b, v a b = 1 * y a b - t * z a b := ⟨_, fun _ _ => rfl⟩
      have hvfun : v = fun a b => 1 * y a b - t * z a b :=
        funext fun a => funext fun b => hv a b
      have hvs : ∀ a b, v a b = v b a := fun a b => by rw [hv a b, hv b a, hys a b, hzs a b]
      have hvu : edgeInner G v u = 0 := by
        rw [hvfun, edgeInner_lin, hyu, hzu, mul_zero, mul_zero, sub_zero]
      have hvl : ∀ g : V → V → ℝ, edgeInner G v g = edgeInner G y g - t * edgeInner G z g :=
        fun g => by rw [hvfun, edgeInner_lin, one_mul]
      have hτv : ∀ g : V → V → ℝ, edgeInner G g (treeRate G v) =
          edgeInner G g (treeRate G y) - t * edgeInner G g (treeRate G z) := fun g => by
        have h1 : treeRate G v = fun a b => 1 * treeRate G y a b - t * treeRate G z a b :=
          funext fun a => funext fun b => by rw [hvfun, treeRate_lin]
        rw [h1, edgeInner_comm, edgeInner_lin, one_mul, edgeInner_comm (treeRate G y) g,
          edgeInner_comm (treeRate G z) g]
      have h1 := hquad v hvs hvu
      have h2 : edgeInner G v v = 1 - 2 * t * P + t * t * N := by
        rw [hvl v, edgeInner_comm y v, edgeInner_comm z v, hvl y, hvl z, hyy,
          edgeInner_comm z y, ← hP, ← hN]
        ring
      have h3 : edgeInner G v (treeRate G v) = m - 2 * t * Q + t * t * W := by
        rw [hτv v, hvl (treeRate G y), hvl (treeRate G z), edgeInner_treeRate_comm hys hzs, ← hm,
          ← hQ, ← hW]
        ring
      rw [h2, h3] at h1
      have h4 : m - 2 * t * Q + t * t * W - m * (1 - 2 * t * P + t * t * N) =
          -(2 * t * (Q - m * P)) + t * t * (W - m * N) := by ring
      rw [← hNPQ] at h4
      linarith
    have hN1 : N ≤ 0 := by
      by_contra hpos
      have hNpos := not_le.1 hpos
      have hC1 : 0 < 1 + (W - m * N) := by linarith
      obtain ⟨t, ht⟩ : ∃ t : ℝ, t = N / (1 + (W - m * N)) := ⟨_, rfl⟩
      have ht0 : 0 < t := by
        rw [ht]
        exact div_pos hNpos hC1
      have ht1 : t * (1 + (W - m * N)) = N := by
        rw [ht]
        exact div_mul_cancel₀ _ hC1.ne'
      have h1 := hvar t
      have h2 : t * t * (W - m * N) = t * N - t * t := by
        calc t * t * (W - m * N) = t * (t * (1 + (W - m * N))) - t * t := by ring
          _ = t * N - t * t := by rw [ht1]
      rw [h2] at h1
      have h3 := mul_pos ht0 hNpos
      have h4 := mul_pos ht0 ht0
      linarith
    intro a b e
    rw [hN] at hN1
    have h1 := eq_zero_of_norm hN1 e
    rw [hz a b] at h1
    linarith
  -- an eigenvector for `-κ` is a multiple of `u`
  have hsimple : ∀ v, IsEigen G (-κ) v → ∃ h : ℝ, ∀ a b, G.Adj a b → v a b = h * u a b :=
    fun v hv => by
      refine (form_nonneg hG hs h0 hu hv.symm).2 (le_of_eq ?_)
      rw [hv.form v, neg_neg]
  refine ⟨-m, ⟨⟨u, hs, ⟨a, b, e₁, (h0 a b e₁).ne'⟩, fun a b e => ?_⟩, fun v z hv hz => ?_,
    ⟨y, hys, ?_, fun a b e => ?_⟩, neg_lt_neg hκm, fun μ v hv => ?_⟩, fun γ => ⟨fun hγ => ?_,
      fun hγ z hz hzu => ?_⟩⟩
  · rw [hu a b e, neg_neg]
  · obtain ⟨h₁, hh₁⟩ := hsimple v hv
    obtain ⟨h₂, hh₂⟩ := hsimple z hz
    have h₁0 : h₁ ≠ 0 := fun h => by
      obtain ⟨a, b, e, hne'⟩ := hv.ne_zero
      exact hne' (by rw [hh₁ a b e, h, zero_mul])
    refine ⟨h₂ / h₁, fun a b e => ?_⟩
    rw [hh₁ a b e, hh₂ a b e, ← mul_assoc, div_mul_cancel₀ _ h₁0]
  · by_contra hcon
    have h1 : ∀ a b, G.Adj a b → y a b = 0 := fun a b e => by
      by_contra h2
      exact hcon ⟨a, b, e, h2⟩
    have h2 : edgeInner G y y = 0 := by
      rw [edgeInner_congr (f' := fun _ _ => 0) (g' := y) h1 fun _ _ _ => rfl, edgeInner_zero_left]
    rw [hyy] at h2
    exact one_ne_zero h2
  · rw [heig a b e, neg_neg]
  · by_cases hμ : μ = -κ
    · exact Or.inl hμ
    · refine Or.inr ?_
      -- eigenvectors for different eigenvalues are orthogonal
      have h1 : edgeInner G v u = 0 := by
        have h2 := hv.form u
        rw [edgeInner_treeRate_comm hs hv.symm, edgeInner_congr (f := v) (f' := v)
          (g' := fun a b => κ * u a b) (fun _ _ _ => rfl) hu, edgeInner_smul_right,
          edgeInner_comm u v] at h2
        have h3 : (κ + μ) * edgeInner G v u = 0 := by linarith
        refine (mul_eq_zero.1 h3).resolve_left fun h4 => hμ ?_
        linarith
      have h2 := hquad v hv.symm h1
      rw [hv.form v] at h2
      have h3 := le_of_mul_le_mul_right h2 hv.norm_pos
      linarith
  · have h1 := hγ y hys hyu
    rw [hyy, mul_one, ← hm] at h1
    linarith
  · refine le_trans ?_ (hquad z hz hzu)
    exact mul_le_mul_of_nonneg_right (by linarith) (edgeInner_self_nonneg z)

/-- **Corollary 7.1** (Corollary E (a)), with the eigenvalues. On a tree with at least two edges let
`μ₁ > μ₂` be the two largest eigenvalues of `R_G`. There is a geodesic Einstein metric `u` with the
constant `-μ₁`, and for all initial lengths `e^{-μ₁ t} w(t)` converges to a multiple `c u` with the
error `O(e^{-(μ₁ - μ₂) t})`. -/
theorem tree_rate_eigenvalue_paper (hG : G.IsTree) {a b c d : V} (e₁ : G.Adj a b)
    (e₂ : G.Adj c d) (hne : s(a, b) ≠ s(c, d)) :
    ∃ (u : V → V → ℝ) (μ₁ μ₂ : ℝ), IsEinstein G (simpleWalk G) u (-μ₁) ∧ IsTopPair G μ₁ μ₂ ∧
      ∀ w : ℝ → V → V → ℝ, IsSolution G (simpleWalk G) w → ∃ k C : ℝ, 0 < k ∧
        ∀ t : ℝ, 0 ≤ t → ∀ x y, G.Adj x y →
          |Real.exp (-μ₁ * t) * w t x y - k * u x y| ≤ C * Real.exp (-(μ₁ - μ₂) * t) := by
  obtain ⟨u, κ, hu, -, hflow⟩ := tree_rate_paper hG ⟨a, b, e₁⟩
  have heig : ∀ x y, G.Adj x y → treeRate G u x y = κ * u x y := fun x y e => by
    rw [← tree_formula (w := u) hG ⟨hu.symm, hu.pos⟩ e,
      (hu.isEinsteinMetric hG.connected.preconnected).curv x y e]
  obtain ⟨μ₂, htop, hgap⟩ := exists_second_eigenvalue hG.connected hu.symm hu.pos heig e₁ e₂ hne
  refine ⟨u, -κ, μ₂, ?_, htop, fun w hw => ?_⟩
  · rw [neg_neg]
    exact hu
  · obtain ⟨k, hk, hrate⟩ := hflow w hw
    obtain ⟨C, hC⟩ := hrate (-κ - μ₂) ((hgap _).2 le_rfl)
    refine ⟨k, C, hk, fun t ht x y e => ?_⟩
    rw [neg_neg]
    exact hC t ht x y e

end eigen

section girth

variable {u : V → V → ℝ} {x x' y y' : V}

/-- A walk between the outer ends of three consecutive edges of the cycle that misses one of them is
at least as long as the rest of the cycle. -/
theorem OnCycle.rest_le_len (h1 : OnCycle G x' x) (hG : G.Connected)
    (hcard : Nat.card G.edgeSet ≤ Nat.card V) (hs : ∀ x y, u x y = u y x)
    (hw : ∀ x y, G.Adj x y → 0 < u x y) (h2 : OnCycle G x y) (h3 : OnCycle G y y')
    (h12 : x' ≠ y) (h23 : x ≠ y') (q : G.Walk x' y') (hmiss : s(x, y) ∉ q.edges) :
    cycleLen G u - (u x' x + u x y + u y y') ≤ len u q := by
  classical
  obtain ⟨A, hA⟩ : ∃ A : Finset (Sym2 V), A = {s(x', x), s(x, y), s(y, y')} := ⟨_, rfl⟩
  have hmem : ∀ e, e ∈ A ↔ e = s(x', x) ∨ e = s(x, y) ∨ e = s(y, y') := fun e => by
    rw [hA, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
  have hsum : ∑ e ∈ A, symLen u e = u x' x + u x y + u y y' := by
    have n1 : s(x', x) ∉ ({s(x, y), s(y, y')} : Finset (Sym2 V)) := fun h => by
      rw [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with h | h
      · exact mk_ne_left h1.1.ne h12 h
      · exact mk_ne_right h2.1.ne h23 h
    have n2 : s(x, y) ∉ ({s(y, y')} : Finset (Sym2 V)) := fun h => by
      rw [Finset.mem_singleton] at h
      exact mk_ne_left h2.1.ne h23 h
    rw [hA, Finset.sum_insert n1, Finset.sum_insert n2, Finset.sum_singleton,
      symLen_mk hs x' x, symLen_mk hs x y, symLen_mk hs y y']
    ring
  have hsub : A ⊆ cycleEdges G := fun e he => by
    rcases (hmem e).1 he with h | h | h
    · rw [h]
      exact mem_cycleEdges h1
    · rw [h]
      exact mem_cycleEdges h2
    · rw [h]
      exact mem_cycleEdges h3
  have hrest : ∑ e ∈ cycleEdges G \ A, symLen u e =
      cycleLen G u - (u x' x + u x y + u y y') := by
    have h4 := Finset.sum_sdiff (f := symLen u) hsub
    rw [hsum] at h4
    unfold cycleLen
    linarith
  rw [← hrest]
  refine sum_le_len hs hw q _ fun e he => ?_
  obtain ⟨h4, h5⟩ := Finset.mem_sdiff.1 he
  obtain ⟨a, b, h6, h7⟩ := exists_of_mem_cycleEdges h4
  rw [h6]
  rw [h6, hmem, not_or, not_or] at h5
  exact h1.mem_edges hG hcard h2 h3 h12 h23 q (Or.inr (Or.inl hmiss)) h7 h5.1 h5.2.1 h5.2.2

/-- Positive lengths that are strictly balanced are geodesic: an edge of the cycle is shorter than
half of the cycle, and so shorter than the way around. -/
theorem IsStrictlyBalanced.isGeodesic (hb : IsStrictlyBalanced G u) (hG : IsUnicyclic G)
    (hs : ∀ a b, u a b = u b a) (h0 : ∀ a b, G.Adj a b → 0 < u a b) : IsGeodesic G u := by
  classical
  refine ⟨hs, h0, fun x y e => le_antisymm (pathDist_le_edge h0 e) ?_⟩
  obtain ⟨q, hq⟩ := (isDist_pathDist hG.connected.preconnected h0).exists_path h0 x y
  rw [← hq]
  by_cases hmem : s(x, y) ∈ q.1.edges
  · -- the path uses the edge
    have h1 := sum_le_len hs h0 q.1 {s(x, y)} fun f hf => by
      rw [Finset.mem_singleton.1 hf]
      exact hmem
    rw [Finset.sum_singleton, symLen_mk hs x y] at h1
    exact h1
  · -- otherwise the edge lies on the cycle, and the path uses all other edges of the cycle
    have h1 : OnCycle G x y := ⟨e, ⟨q.1.toDeleteEdge s(x, y) hmem⟩⟩
    obtain ⟨x', h2, hx'⟩ := h1.exists_next
    obtain ⟨y', h3, hy'⟩ := h1.symm.exists_next
    have hT := hb x' x y y' h2.symm h1 h3 hx' hy'.symm
    have hsub : ({s(x, y)} : Finset (Sym2 V)) ⊆ cycleEdges G :=
      Finset.singleton_subset_iff.2 (mem_cycleEdges h1)
    have h4 := Finset.sum_sdiff (f := symLen u) hsub
    rw [Finset.sum_singleton, symLen_mk hs x y] at h4
    have h5 : ∑ f ∈ cycleEdges G \ {s(x, y)}, symLen u f ≤ len u q.1 :=
      sum_le_len hs h0 q.1 _ fun f hf => by
        obtain ⟨h6, h7⟩ := Finset.mem_sdiff.1 hf
        obtain ⟨a, b, h8, h9⟩ := exists_of_mem_cycleEdges h6
        rw [h8] at h7 ⊢
        by_contra h10
        exact h1.not_reachable hG.connected hG.card.le h9
          (fun h11 => h7 (Finset.mem_singleton.2 h11)) (reachable_of_avoid q.1 hmem h10)
    have h6 : ∑ f ∈ cycleEdges G, symLen u f = cycleLen G u := rfl
    rw [h6] at h4
    have p1 := h0 x' x h2.1.symm
    have p2 := h0 y y' h3.1
    linarith

/-- Three consecutive edges `a x`, `x y`, `y y'` of the cycle, and a path `q` from `y'` back to `a`
along the cycle with at most three edges. This is impossible in a strictly balanced graph: `q` lies
in a triple of consecutive edges, so both parts are shorter than half of the cycle. -/
theorem IsStrictlyBalanced.absurd_of_rest (hb : IsStrictlyBalanced G u) (hG : IsUnicyclic G)
    (hu : IsGeodesic G u) {a : V} (q : G.Walk y' a) (c1 : OnCycle G a x) (c2 : OnCycle G x y)
    (c3 : OnCycle G y y') (hq : ∀ v z, s(v, z) ∈ q.edges → OnCycle G v z) (hxq : x ∉ q.support)
    (hyq : y ∉ q.support) (hqn : q.support.Nodup) (hlen : q.length ≤ 3) : False := by
  have hay : a ≠ y := fun h => hyq (by
    rw [← h]
    exact q.end_mem_support)
  have hxy' : x ≠ y' := fun h => hxq (by
    rw [h]
    exact q.start_mem_support)
  -- the rest is longer than half of the cycle
  have hrest := c1.rest_le_len hG.connected hG.card.le hu.symm hu.pos c2 c3 hay hxy' q.reverse
    fun he => by
      rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse] at he
      exact hxq (q.fst_mem_support_of_mem_edges he)
  rw [len_reverse hu.symm] at hrest
  have hT := hb a x y y' c1 c2 c3 hay hxy'
  have p1 := hu.pos a x c1.1
  have p2 := hu.pos x y c2.1
  have p3 := hu.pos y y' c3.1
  cases q with
  | nil =>
    rw [len_nil] at hrest
    linarith
  | @cons _ p _ e₄ q₁ =>
    rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hqn
    rw [SimpleGraph.Walk.support_cons, List.mem_cons, not_or] at hyq
    rw [len_cons] at hrest
    simp only [SimpleGraph.Walk.edges_cons] at hq
    rw [SimpleGraph.Walk.length_cons] at hlen
    have c4 : OnCycle G y' p := hq y' p List.mem_cons_self
    have hyp : y ≠ p := fun h => hyq.2 (by
      rw [h]
      exact q₁.start_mem_support)
    have hy'a : y' ≠ a := fun h => hqn.1 (by
      rw [h]
      exact q₁.end_mem_support)
    cases q₁ with
    | nil =>
      rw [len_nil] at hrest
      have h1 := hb x y y' a c2 c3 c4 hxy' hay.symm
      linarith
    | @cons _ r _ e₅ q₂ =>
      rw [SimpleGraph.Walk.support_cons, List.mem_cons, not_or, List.nodup_cons] at hqn
      rw [len_cons] at hrest
      simp only [SimpleGraph.Walk.edges_cons] at hq
      rw [SimpleGraph.Walk.length_cons] at hlen
      have c5 : OnCycle G p r := hq p r (List.mem_cons_of_mem _ List.mem_cons_self)
      have hy'r : y' ≠ r := fun h => hqn.1.2 (by
        rw [h]
        exact q₂.start_mem_support)
      have hpa : p ≠ a := fun h => hqn.2.1 (by
        rw [h]
        exact q₂.end_mem_support)
      cases q₂ with
      | nil =>
        rw [len_nil] at hrest
        have h1 := hb y y' p a c3 c4 c5 hyp hy'a
        linarith
      | @cons _ z _ e₆ q₃ =>
        rw [len_cons] at hrest
        simp only [SimpleGraph.Walk.edges_cons] at hq
        rw [SimpleGraph.Walk.length_cons] at hlen
        have c6 : OnCycle G r z :=
          hq r z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        cases q₃ with
        | nil =>
          rw [len_nil] at hrest
          have h1 := hb y' p r a c4 c5 c6 hy'r hpa
          linarith
        | cons e₇ q₄ =>
          rw [SimpleGraph.Walk.length_cons] at hlen
          omega

/-- **Theorem 7.6**: a unicyclic graph with a strictly balanced geodesic length function has girth
at least seven. -/
theorem IsStrictlyBalanced.seven_le_girth (hb : IsStrictlyBalanced G u) (hG : IsUnicyclic G)
    (hu : IsGeodesic G u) : 7 ≤ G.girth := by
  classical
  by_contra hlt
  have hac : ¬G.IsAcyclic := fun h1 => by
    obtain ⟨x, y, h⟩ := hG.exists_onCycle
    exact SimpleGraph.isBridge_iff.1
      (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.1 h1 h.1) h.2
  obtain ⟨a, c, hc, hlen⟩ := SimpleGraph.exists_girth_eq_length.2 hac
  have hon : ∀ x y, s(x, y) ∈ c.edges → OnCycle G x y := fun x y he =>
    SimpleGraph.adj_and_reachable_delete_edges_iff_exists_cycle.2 ⟨a, c, hc, he⟩
  have hnod := hc.support_nodup
  have hclen : c.length < 7 := by omega
  clear hlen
  -- the first three edges of the cycle, and the rest `q`
  cases c with
  | nil => exact absurd rfl hc.ne_nil
  | @cons _ x _ e₁ c₁ =>
    cases c₁ with
    | nil => exact absurd rfl e₁.ne
    | @cons _ y _ e₂ c₂ =>
      cases c₂ with
      | nil =>
        have h1 := hc.isCircuit.isTrail.edges_nodup
        rw [SimpleGraph.Walk.edges_cons, List.nodup_cons, SimpleGraph.Walk.edges_cons] at h1
        refine absurd ?_ h1.1
        rw [Sym2.eq_swap]
        exact List.mem_cons_self
      | @cons _ y' _ e₃ q =>
        rw [SimpleGraph.Walk.support_cons, List.tail_cons, SimpleGraph.Walk.support_cons,
          List.nodup_cons, SimpleGraph.Walk.support_cons, List.nodup_cons, List.mem_cons,
          not_or] at hnod
        simp only [SimpleGraph.Walk.edges_cons] at hon
        rw [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_cons,
          SimpleGraph.Walk.length_cons] at hclen
        exact hb.absurd_of_rest hG hu q (hon a x List.mem_cons_self)
          (hon x y (List.mem_cons_of_mem _ List.mem_cons_self))
          (hon y y' (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
          (fun v z he => hon v z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ he)))) hnod.1.2 hnod.2.1 hnod.2.2 (by omega)

/-- **Theorem 7.6** (Corollary E (b)), with the eigenvalues. Let `G` be unicyclic, and let `u` be a
positive eigenvector of `R_G` with the eigenvalue `μ₁` that is strictly balanced. Then the girth is
at least seven, `u` is a geodesic Einstein metric with the constant `-μ₁`, and `μ₁` is the largest
eigenvalue. With the second largest eigenvalue `μ₂`, for all initial lengths `e^{-μ₁ t} w(t)`
converges to a multiple of `u` with the error `O(e^{-(μ₁ - μ₂) t})`. -/
theorem balanced_rate_eigenvalue_paper (hG : IsUnicyclic G) (hs : ∀ a b, u a b = u b a)
    (h0 : ∀ a b, G.Adj a b → 0 < u a b) {μ₁ : ℝ}
    (heig : ∀ a b, G.Adj a b → treeRate G u a b = -μ₁ * u a b) (hb : IsStrictlyBalanced G u) :
    7 ≤ G.girth ∧ IsEinstein G (simpleWalk G) u (-μ₁) ∧ ∃ μ₂ : ℝ, IsTopPair G μ₁ μ₂ ∧
      ∀ w : ℝ → V → V → ℝ, IsSolution G (simpleWalk G) w → ∃ k T C : ℝ, 0 < k ∧ 0 ≤ T ∧
        ∀ t : ℝ, T ≤ t → ∀ a b, G.Adj a b →
          |Real.exp (-μ₁ * t) * w t a b - k * u a b| ≤ C * Real.exp (-(μ₁ - μ₂) * t) := by
  have hu := hb.isGeodesic hG hs h0
  obtain ⟨hE, -, hflow⟩ := balanced_rate_paper hG hu heig hb
  -- two different edges of the cycle
  obtain ⟨x, y, h1⟩ := hG.exists_onCycle
  obtain ⟨z, h2, hzy⟩ := h1.exists_next
  have hne : s(x, y) ≠ s(x, z) := mk_ne_right h1.1.ne' hzy.symm
  obtain ⟨μ₂, htop, hgap⟩ :=
    exists_second_eigenvalue hG.connected hs h0 heig h1.1 h2.1 hne
  rw [neg_neg] at htop
  refine ⟨hb.seven_le_girth hG hu, hE, μ₂, htop, fun w hw => ?_⟩
  obtain ⟨k, T, hk, hT, hrate⟩ := hflow w hw
  obtain ⟨C, hC⟩ := hrate (μ₁ - μ₂) ((hgap _).2 (by rw [neg_neg]))
  exact ⟨k, T, C, hk, hT, hC⟩

end girth

/-! ### The rates on the cycles `C_g`, `g ≥ 5` -/

section sequence

variable {v : ℕ → V} {w : V → V → ℝ}

/-- `v` runs around the cycle `G`: consecutive vertices are adjacent, the girth is a period, and no
vertex occurs twice within a period. -/
structure IsCycleSeq (G : SimpleGraph V) (v : ℕ → V) : Prop where
  adj : ∀ n, G.Adj (v n) (v (n + 1))
  period : ∀ n, v (n + G.girth) = v n
  inj : ∀ i j, i < G.girth → j < G.girth → v i = v j → i = j

theorem IsUnicyclic.not_isAcyclic (hG : IsUnicyclic G) : ¬G.IsAcyclic := fun h1 => by
  obtain ⟨x, y, h⟩ := hG.exists_onCycle
  exact SimpleGraph.isBridge_iff.1
    (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.1 h1 h.1) h.2

/-- A shortest cycle gives such a sequence. -/
theorem IsUnicyclic.exists_cycleSeq (hG : IsUnicyclic G) :
    3 ≤ G.girth ∧ ∃ v : ℕ → V, IsCycleSeq G v := by
  have h3 := SimpleGraph.three_le_girth hG.not_isAcyclic
  obtain ⟨a, c, hc, hlen⟩ := SimpleGraph.exists_girth_eq_length.2 hG.not_isAcyclic
  have hg : 0 < G.girth := by omega
  have hend : c.getVert G.girth = c.getVert 0 := by
    rw [hlen, c.getVert_length, c.getVert_zero]
  refine ⟨h3, fun n => c.getVert (n % G.girth), fun n => ?_, fun n => ?_, fun i j hi hj h => ?_⟩
  · have h1 : n % G.girth < G.girth := Nat.mod_lt n hg
    have h2 : G.Adj (c.getVert (n % G.girth)) (c.getVert (n % G.girth + 1)) :=
      c.adj_getVert_succ (by omega)
    have h4 : (n + 1) % G.girth = (n % G.girth + 1) % G.girth := (Nat.mod_add_mod n G.girth 1).symm
    show G.Adj (c.getVert (n % G.girth)) (c.getVert ((n + 1) % G.girth))
    rcases Nat.lt_or_ge (n % G.girth + 1) G.girth with h5 | h5
    · rw [h4, Nat.mod_eq_of_lt h5]
      exact h2
    · have h6 : n % G.girth + 1 = G.girth := by omega
      rw [h6, hend] at h2
      rw [h4, h6, Nat.mod_self]
      exact h2
  · show c.getVert ((n + G.girth) % G.girth) = c.getVert (n % G.girth)
    rw [Nat.add_mod_right]
  · have h1 : c.getVert (i % G.girth) = c.getVert (j % G.girth) := h
    rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h1
    exact hc.getVert_injOn' (by omega : i ≤ c.length - 1) (by omega : j ≤ c.length - 1) h1

theorem IsCycleSeq.succ (hv : IsCycleSeq G v) (h3 : 3 ≤ G.girth) :
    IsCycleSeq G fun n => v (n + 1) := by
  have h0 : v G.girth = v 0 := by
    have h1 := hv.period 0
    rw [Nat.zero_add] at h1
    exact h1
  refine ⟨fun n => hv.adj (n + 1), fun n => ?_, fun i j hi hj h => ?_⟩
  · show v (n + G.girth + 1) = v (n + 1)
    have h1 : n + G.girth + 1 = n + 1 + G.girth := by omega
    rw [h1]
    exact hv.period (n + 1)
  · have h' : v (i + 1) = v (j + 1) := h
    rcases Nat.lt_or_ge (i + 1) G.girth with h1 | h1
    · rcases Nat.lt_or_ge (j + 1) G.girth with h2 | h2
      · have h4 := hv.inj _ _ h1 h2 h'
        omega
      · have h4 : j + 1 = G.girth := by omega
        rw [h4, h0] at h'
        have h5 := hv.inj _ _ h1 (by omega) h'
        omega
    · have h4 : i + 1 = G.girth := by omega
      rcases Nat.lt_or_ge (j + 1) G.girth with h2 | h2
      · rw [h4, h0] at h'
        have h5 := hv.inj _ _ (by omega) h2 h'
        omega
      · omega

/-- One may start at any vertex of the sequence. -/
theorem IsCycleSeq.shift (hv : IsCycleSeq G v) (h3 : 3 ≤ G.girth) (n : ℕ) :
    IsCycleSeq G fun k => v (n + k) := by
  induction n with
  | zero =>
    have h1 : (fun k => v (0 + k)) = v := funext fun k => by rw [Nat.zero_add]
    rw [h1]
    exact hv
  | succ n ih =>
    have h1 : (fun k => v (n + 1 + k)) = fun k => (fun k => v (n + k)) (k + 1) := funext fun k => by
      show v (n + 1 + k) = v (n + (k + 1))
      have h2 : n + 1 + k = n + (k + 1) := by omega
      rw [h2]
    rw [h1]
    exact ih.succ h3

/-- The sequence does not turn back. -/
theorem IsCycleSeq.ne_two (hv : IsCycleSeq G v) (h3 : 3 ≤ G.girth) (n : ℕ) :
    v (n + 2) ≠ v n := fun h => by
  have h1 := (hv.shift h3 n).inj 2 0 (by omega) (by omega) h
  omega

theorem IsCycleSeq.adj_iff (hv : IsCycleSeq G v) (h3 : 3 ≤ G.girth) (hdeg : ∀ x, G.degree x = 2)
    (n : ℕ) (y : V) : G.Adj (v (n + 1)) y ↔ y = v n ∨ y = v (n + 2) :=
  adj_iff_of_degree_two (hdeg _) (hv.adj n).symm (hv.adj (n + 1)) (hv.ne_two h3 n).symm y

theorem IsCycleSeq.period_mul (hv : IsCycleSeq G v) (r q : ℕ) : v (r + G.girth * q) = v r := by
  induction q with
  | zero => rw [Nat.mul_zero, Nat.add_zero]
  | succ q ih => rw [Nat.mul_succ, ← Nat.add_assoc, hv.period, ih]

/-- Every vertex occurs. -/
theorem IsCycleSeq.exists_eq (hv : IsCycleSeq G v) (h3 : 3 ≤ G.girth) (hG : G.Connected)
    (hdeg : ∀ x, G.degree x = 2) (x : V) : ∃ n, n < G.girth ∧ v n = x := by
  obtain ⟨n, hn⟩ : ∃ n, v n = x := by
    refine forall_of_closed hG (S := fun x => ∃ n, v n = x) ⟨0, rfl⟩ (fun a b ha e => ?_) x
    obtain ⟨n, hn⟩ := ha
    have h1 : n + G.girth = n + G.girth - 1 + 1 := by omega
    have h2 : v (n + G.girth - 1 + 1) = a := by
      rw [← h1, hv.period, hn]
    rw [← h2] at e
    rcases (hv.adj_iff h3 hdeg _ b).1 e with h4 | h4
    · exact ⟨_, h4.symm⟩
    · exact ⟨_, h4.symm⟩
  refine ⟨n % G.girth, Nat.mod_lt n (by omega), ?_⟩
  rw [← hn, ← hv.period_mul (n % G.girth) (n / G.girth), Nat.mod_add_div]

/-- Every edge occurs. -/
theorem IsCycleSeq.exists_edge (hv : IsCycleSeq G v) (h3 : 3 ≤ G.girth) (hG : G.Connected)
    (hdeg : ∀ x, G.degree x = 2) {x y : V} (e : G.Adj x y) :
    ∃ n, n < G.girth ∧ (x = v n ∧ y = v (n + 1) ∨ x = v (n + 1) ∧ y = v n) := by
  obtain ⟨n, hn, hx⟩ := hv.exists_eq h3 hG hdeg x
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · -- `x` is the first vertex
    have h1 : G.girth - 1 + 1 = 0 + G.girth := by omega
    have h2 : v (G.girth - 1 + 1) = x := by rw [h1, hv.period, ← h0, hx]
    have e' := e
    rw [← h2] at e'
    rcases (hv.adj_iff h3 hdeg _ y).1 e' with h4 | h4
    · exact ⟨G.girth - 1, by omega, Or.inr ⟨h2.symm, h4⟩⟩
    · refine ⟨0, by omega, Or.inl ⟨?_, ?_⟩⟩
      · rw [← h0, hx]
      · have h5 : G.girth - 1 + 2 = 0 + 1 + G.girth := by omega
        rw [h4, h5, hv.period]
  · have h1 : n - 1 + 1 = n := by omega
    have e' := e
    rw [← hx, ← h1] at e'
    rcases (hv.adj_iff h3 hdeg _ y).1 e' with h4 | h4
    · refine ⟨n - 1, by omega, Or.inr ⟨?_, h4⟩⟩
      rw [h1, hx]
    · refine ⟨n, hn, Or.inl ⟨hx.symm, ?_⟩⟩
      have h5 : n - 1 + 2 = n + 1 := by omega
      rw [h4, h5]

/-- The length of the cycle. -/
theorem IsCycleSeq.cycleLen_eq (hv : IsCycleSeq G v) (h3 : 3 ≤ G.girth) (hG : IsUnicyclic G)
    (h0 : decorated G = 0) (hs : ∀ a b, w a b = w b a) :
    cycleLen G w = ∑ i ∈ Finset.range G.girth, w (v i) (v (i + 1)) := by
  classical
  obtain ⟨hdeg, hcyc⟩ := cycle_structure hG h0
  have h1 : cycleEdges G = (Finset.range G.girth).image fun i => s(v i, v (i + 1)) :=
    Finset.ext fun e => by
      rw [Finset.mem_image]
      constructor
      · intro he
        obtain ⟨a, b, h2, h4⟩ := exists_of_mem_cycleEdges he
        obtain ⟨n, hn, h5⟩ := hv.exists_edge h3 hG.connected hdeg h4.1
        refine ⟨n, Finset.mem_range.2 hn, ?_⟩
        rw [h2]
        rcases h5 with ⟨h6, h7⟩ | ⟨h6, h7⟩
        · rw [h6, h7]
        · rw [h6, h7]
          exact Sym2.eq_swap
      · rintro ⟨n, -, h2⟩
        rw [← h2]
        exact mem_cycleEdges (hcyc _ _ (hv.adj n))
  have h2 : ∀ i j, i < G.girth → j < G.girth → s(v i, v (i + 1)) = s(v j, v (j + 1)) → i = j :=
    fun i j hi hj h => by
      rcases Sym2.eq_iff.1 h with ⟨h4, -⟩ | ⟨h4, h5⟩
      · exact hv.inj i j hi hj h4
      · -- the other orientation: the sequence would turn back
        exfalso
        rcases Nat.lt_or_ge (j + 1) G.girth with h6 | h6
        · have h7 := hv.inj i (j + 1) hi h6 h4
          rw [h7] at h5
          exact hv.ne_two h3 j h5
        · have h7 : j + 1 = 0 + G.girth := by omega
          rw [h7, hv.period] at h4
          have h8 := hv.inj i 0 hi (by omega) h4
          rw [h8] at h5
          have h9 := hv.inj (0 + 1) j (by omega) hj h5
          omega
  unfold cycleLen
  rw [h1, Finset.sum_image fun i hi j hj h => h2 i j (Finset.mem_range.1 (Finset.mem_coe.1 hi))
    (Finset.mem_range.1 (Finset.mem_coe.1 hj)) h]
  exact Finset.sum_congr rfl fun i _ => symLen_mk hs _ _

/-- The curvature of the edge from `v (n + 1)` to `v (n + 2)`: this is Lemma 7.10 on the cycle. The
distance of `v n` and `v (n + 3)` is the smaller one of the two ways around the cycle. -/
theorem IsCycleSeq.curvature (hv : IsCycleSeq G v) (h3 : 3 ≤ G.girth) (hG : IsUnicyclic G)
    (h0 : decorated G = 0) (h : IsGeodesic G w) (n : ℕ) :
    lly G (simpleWalk G) w (v (n + 1)) (v (n + 2)) * w (v (n + 1)) (v (n + 2)) =
      (3 * w (v (n + 1)) (v (n + 2)) -
        min (w (v n) (v (n + 1)) + w (v (n + 1)) (v (n + 2)) + w (v (n + 2)) (v (n + 3)))
          (cycleLen G w - (w (v n) (v (n + 1)) + w (v (n + 1)) (v (n + 2)) +
            w (v (n + 2)) (v (n + 3))))) / 2 := by
  obtain ⟨hdeg, hcyc⟩ := cycle_structure hG h0
  have c1 : OnCycle G (v n) (v (n + 1)) := hcyc _ _ (hv.adj n)
  have c2 : OnCycle G (v (n + 1)) (v (n + 2)) := hcyc _ _ (hv.adj (n + 1))
  have c3 : OnCycle G (v (n + 2)) (v (n + 3)) := hcyc _ _ (hv.adj (n + 2))
  have n1 : v n ≠ v (n + 2) := (hv.ne_two h3 n).symm
  have n2 : v (n + 1) ≠ v (n + 3) := (hv.ne_two h3 (n + 1)).symm
  have s1 : starLen G w (v (n + 1)) = w (v (n + 1)) (v n) + w (v (n + 1)) (v (n + 2)) :=
    starLen_two (hv.adj_iff h3 hdeg n) n1 w
  have s2 : starLen G w (v (n + 2)) = w (v (n + 2)) (v (n + 1)) + w (v (n + 2)) (v (n + 3)) :=
    starLen_two (hv.adj_iff h3 hdeg (n + 1)) n2 w
  rw [cycle_curvature_paper hG h c1 c2 c3 n1 n2 ((hdeg _).trans (hdeg _).symm),
    c1.dist_eq hG.connected hG.card.le h c2 c3 n1 n2, s1, s2, hdeg (v (n + 1)),
    h.symm (v (n + 1)) (v n), h.symm (v (n + 2)) (v (n + 1)), Nat.cast_ofNat]
  ring

end sequence

section systems

/-! The lengths `a 0, a 1, …` of the edges in cyclic order, as functions of the time: the equations
on `C₅` near the uniform metric, and on `C₆`. -/

/-- If `|x'| ≤ c`, then `x` grows at most linearly. -/
theorem abs_sub_le_of_deriv {x x' : ℝ → ℝ} {c t : ℝ} (ht : 0 ≤ t)
    (hd : ∀ r ∈ Set.Icc 0 t, HasDerivWithinAt x (x' r) (Set.Icc 0 t) r)
    (h : ∀ r ∈ Set.Icc 0 t, |x' r| ≤ c) : |x t - x 0| ≤ c * t := by
  have hl : ∀ r ∈ Set.Icc 0 t, HasDerivWithinAt (fun s => c * s) (c * 1) (Set.Icc 0 t) r :=
    fun r _ => ((hasDerivAt_id' r).const_mul c).hasDerivWithinAt
  have h1 := exp_mul_le (x := fun s => x s + c * s) (x' := fun r => x' r + c * 1) (C := 0) ht
    (fun r hr => (hd r hr).fun_add (hl r hr)) fun r hr => by
      have h2 := (abs_le.1 (h r hr)).1
      show 0 * (x r + c * r) ≤ x' r + c * 1
      rw [zero_mul]
      linarith
  have h2 := exp_mul_le (x := fun s => c * s - x s) (x' := fun r => c * 1 - x' r) (C := 0) ht
    (fun r hr => (hl r hr).fun_sub (hd r hr)) fun r hr => by
      have h2 := (abs_le.1 (h r hr)).2
      show 0 * (c * r - x r) ≤ c * 1 - x' r
      rw [zero_mul]
      linarith
  have h3 : Real.exp (0 * (t - 0)) * (x 0 + c * 0) ≤ x t + c * t := h1
  have h4 : Real.exp (0 * (t - 0)) * (c * 0 - x 0) ≤ c * t - x t := h2
  rw [zero_mul, Real.exp_zero, one_mul] at h3 h4
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The system on `C₅` near the uniform metric. With `P = a₃ - a₅` and `Q = a₁ - a₂` it says
`P' = -2 P + Q / 2` and `Q' = P / 2 - 3 Q / 2`. So `P + (1 + √5) / 2 Q` and `P - (√5 - 1) / 2 Q`
are exponential functions. -/
theorem pentagon_bound {a : ℕ → ℝ → ℝ} (hper : ∀ n s, a (n + 5) s = a n s)
    (hd : ∀ t : ℝ, 0 ≤ t → ∀ n, ∀ r ∈ Set.Icc 0 t, HasDerivWithinAt (a (n + 1))
      (-((3 * a (n + 1) r - (a (n + 3) r + a (n + 4) r)) / 2)) (Set.Icc 0 t) r) (n : ℕ) :
    ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t →
      |a (n + 1) t - a (n + 2) t| ≤ C * Real.exp (-((7 - Real.sqrt 5) / 4) * t) := by
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = Real.sqrt 5 := ⟨_, rfl⟩
  rw [← hs]
  have hs0 : 0 < s := by
    rw [hs]
    exact Real.sqrt_pos.2 (by norm_num)
  have hss : s * s = 5 := by
    rw [hs]
    exact Real.mul_self_sqrt (by norm_num)
  have e0 : ∀ C t : ℝ, C * (t - 0) = C * t := fun C t => by rw [sub_zero]
  -- the derivatives of `P` and `Q`
  have hP : ∀ t : ℝ, 0 ≤ t → ∀ r ∈ Set.Icc 0 t,
      HasDerivWithinAt (fun u => a (n + 3) u - a (n + 5) u)
        (-2 * (a (n + 3) r - a (n + 5) r) + 1 / 2 * (a (n + 1) r - a (n + 2) r))
        (Set.Icc 0 t) r := fun t ht r hr => by
    have d3 : HasDerivWithinAt (a (n + 3)) (-((3 * a (n + 3) r - (a (n + 5) r + a (n + 6) r)) / 2))
      (Set.Icc 0 t) r := hd t ht (n + 2) r hr
    have d5 : HasDerivWithinAt (a (n + 5)) (-((3 * a (n + 5) r - (a (n + 7) r + a (n + 8) r)) / 2))
      (Set.Icc 0 t) r := hd t ht (n + 4) r hr
    have p6 : a (n + 6) r = a (n + 1) r := hper (n + 1) r
    have p7 : a (n + 7) r = a (n + 2) r := hper (n + 2) r
    have p8 : a (n + 8) r = a (n + 3) r := hper (n + 3) r
    have h1 := d3.fun_sub d5
    have h2 : -((3 * a (n + 3) r - (a (n + 5) r + a (n + 6) r)) / 2) -
        -((3 * a (n + 5) r - (a (n + 7) r + a (n + 8) r)) / 2) =
        -2 * (a (n + 3) r - a (n + 5) r) + 1 / 2 * (a (n + 1) r - a (n + 2) r) := by
      rw [p6, p7, p8]
      ring
    rw [h2] at h1
    exact h1
  have hQ : ∀ t : ℝ, 0 ≤ t → ∀ r ∈ Set.Icc 0 t,
      HasDerivWithinAt (fun u => a (n + 1) u - a (n + 2) u)
        (1 / 2 * (a (n + 3) r - a (n + 5) r) - 3 / 2 * (a (n + 1) r - a (n + 2) r))
        (Set.Icc 0 t) r := fun t ht r hr => by
    have d1 := hd t ht n r hr
    have d2 : HasDerivWithinAt (a (n + 2)) (-((3 * a (n + 2) r - (a (n + 4) r + a (n + 5) r)) / 2))
      (Set.Icc 0 t) r := hd t ht (n + 1) r hr
    have h1 := d1.fun_sub d2
    have h2 : -((3 * a (n + 1) r - (a (n + 3) r + a (n + 4) r)) / 2) -
        -((3 * a (n + 2) r - (a (n + 4) r + a (n + 5) r)) / 2) =
        1 / 2 * (a (n + 3) r - a (n + 5) r) - 3 / 2 * (a (n + 1) r - a (n + 2) r) := by ring
    rw [h2] at h1
    exact h1
  -- the two exponential functions
  have hy : ∀ t : ℝ, 0 ≤ t →
      a (n + 3) t - a (n + 5) t + (1 + s) / 2 * (a (n + 1) t - a (n + 2) t) =
        Real.exp (-((7 - s) / 4) * t) *
          (a (n + 3) 0 - a (n + 5) 0 + (1 + s) / 2 * (a (n + 1) 0 - a (n + 2) 0)) :=
    fun t ht => by
      have h1 := eq_exp_of_deriv (C := -((7 - s) / 4))
        (x := fun u => a (n + 3) u - a (n + 5) u + (1 + s) / 2 * (a (n + 1) u - a (n + 2) u)) ht
        fun r hr => by
          have h2 := (hP t ht r hr).fun_add ((hQ t ht r hr).const_mul ((1 + s) / 2))
          have h3 : -2 * (a (n + 3) r - a (n + 5) r) + 1 / 2 * (a (n + 1) r - a (n + 2) r) +
              (1 + s) / 2 * (1 / 2 * (a (n + 3) r - a (n + 5) r) -
                3 / 2 * (a (n + 1) r - a (n + 2) r)) =
              -((7 - s) / 4) *
                (a (n + 3) r - a (n + 5) r + (1 + s) / 2 * (a (n + 1) r - a (n + 2) r)) := by
            linear_combination (-(1 / 8) * (a (n + 1) r - a (n + 2) r)) * hss
          rw [h3] at h2
          exact h2
      rw [e0] at h1
      exact h1
  have hz : ∀ t : ℝ, 0 ≤ t →
      a (n + 3) t - a (n + 5) t - (s - 1) / 2 * (a (n + 1) t - a (n + 2) t) =
        Real.exp (-((7 + s) / 4) * t) *
          (a (n + 3) 0 - a (n + 5) 0 - (s - 1) / 2 * (a (n + 1) 0 - a (n + 2) 0)) :=
    fun t ht => by
      have h1 := eq_exp_of_deriv (C := -((7 + s) / 4))
        (x := fun u => a (n + 3) u - a (n + 5) u - (s - 1) / 2 * (a (n + 1) u - a (n + 2) u)) ht
        fun r hr => by
          have h2 := (hP t ht r hr).fun_sub ((hQ t ht r hr).const_mul ((s - 1) / 2))
          have h3 : -2 * (a (n + 3) r - a (n + 5) r) + 1 / 2 * (a (n + 1) r - a (n + 2) r) -
              (s - 1) / 2 * (1 / 2 * (a (n + 3) r - a (n + 5) r) -
                3 / 2 * (a (n + 1) r - a (n + 2) r)) =
              -((7 + s) / 4) *
                (a (n + 3) r - a (n + 5) r - (s - 1) / 2 * (a (n + 1) r - a (n + 2) r)) := by
            linear_combination (-(1 / 8) * (a (n + 1) r - a (n + 2) r)) * hss
          rw [h3] at h2
          exact h2
      rw [e0] at h1
      exact h1
  -- `Q` is a combination of them, and the second one decays faster
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = a (n + 3) 0 - a (n + 5) 0 +
    (1 + s) / 2 * (a (n + 1) 0 - a (n + 2) 0) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = a (n + 3) 0 - a (n + 5) 0 -
    (s - 1) / 2 * (a (n + 1) 0 - a (n + 2) 0) := ⟨_, rfl⟩
  refine ⟨(|A| + |B|) / s, fun t ht => ?_⟩
  have h1 := hy t ht
  have h2 := hz t ht
  rw [← hA] at h1
  rw [← hB] at h2
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Real.exp (-((7 - s) / 4) * t) := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : ℝ, F = Real.exp (-((7 + s) / 4) * t) := ⟨_, rfl⟩
  have hE0 : 0 < E := by
    rw [hE]
    exact Real.exp_pos _
  have hF0 : 0 < F := by
    rw [hF]
    exact Real.exp_pos _
  have hFE : F ≤ E := by
    rw [hE, hF]
    refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ?_ ht)
    linarith
  rw [← hE] at h1 ⊢
  rw [← hF] at h2
  have h3 : s * (a (n + 1) t - a (n + 2) t) = E * A - F * B := by linarith
  have h4 : s * |a (n + 1) t - a (n + 2) t| ≤ (|A| + |B|) * E := by
    have h5 : s * |a (n + 1) t - a (n + 2) t| = |E * A - F * B| := by
      rw [← h3, abs_mul, abs_of_pos hs0]
    have h6 : |E * A - F * B| ≤ E * |A| + F * |B| := by
      have h7 := abs_add_le (E * A) (-(F * B))
      rw [abs_neg, ← sub_eq_add_neg, abs_mul, abs_mul, abs_of_pos hE0, abs_of_pos hF0] at h7
      exact h7
    have h7 := mul_le_mul_of_nonneg_right hFE (abs_nonneg B)
    linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hs0]
  linarith

/-- The system on `C₆`: the differences of opposite lengths are multiples of `e^{-3t/2}`. -/
theorem hexagon_opposite {a : ℕ → ℝ → ℝ} (hper : ∀ n s, a (n + 6) s = a n s)
    (hd : ∀ t : ℝ, 0 ≤ t → ∀ n, ∀ r ∈ Set.Icc 0 t, HasDerivWithinAt (a (n + 1))
      (-((3 * a (n + 1) r - min (a n r + a (n + 1) r + a (n + 2) r)
        (a (n + 3) r + a (n + 4) r + a (n + 5) r)) / 2)) (Set.Icc 0 t) r) (k : ℕ)
    {t : ℝ} (ht : 0 ≤ t) : a (k + 1) t - a (k + 4) t =
      Real.exp (-(3 / 2) * t) * (a (k + 1) 0 - a (k + 4) 0) := by
  have h1 := eq_exp_of_deriv (C := -(3 / 2)) (x := fun u => a (k + 1) u - a (k + 4) u) ht
    fun r hr => by
      have d1 := hd t ht k r hr
      have d4 : HasDerivWithinAt (a (k + 4)) (-((3 * a (k + 4) r -
          min (a (k + 3) r + a (k + 4) r + a (k + 5) r)
            (a (k + 6) r + a (k + 7) r + a (k + 8) r)) / 2)) (Set.Icc 0 t) r :=
        hd t ht (k + 3) r hr
      have p6 : a (k + 6) r = a k r := hper k r
      have p7 : a (k + 7) r = a (k + 1) r := hper (k + 1) r
      have p8 : a (k + 8) r = a (k + 2) r := hper (k + 2) r
      rw [p6, p7, p8, min_comm] at d4
      have h2 := d1.fun_sub d4
      have h3 : -((3 * a (k + 1) r - min (a k r + a (k + 1) r + a (k + 2) r)
            (a (k + 3) r + a (k + 4) r + a (k + 5) r)) / 2) -
          -((3 * a (k + 4) r - min (a k r + a (k + 1) r + a (k + 2) r)
            (a (k + 3) r + a (k + 4) r + a (k + 5) r)) / 2) =
          -(3 / 2) * (a (k + 1) r - a (k + 4) r) := by ring
      rw [h3] at h2
      exact h2
  rw [sub_zero] at h1
  exact h1

/-- The smaller ones of the two ways around `C₆` for consecutive edges. -/
theorem abs_min_sub_le (a₀ a₁ a₂ a₃ a₄ a₅ : ℝ) :
    |min (a₀ + a₁ + a₂) (a₃ + a₄ + a₅) - min (a₁ + a₂ + a₃) (a₄ + a₅ + a₀)| ≤ |a₃ - a₀| := by
  obtain ⟨b1, b2⟩ := abs_le.1 (le_refl |a₃ - a₀|)
  have m1 := min_le_left (a₀ + a₁ + a₂) (a₃ + a₄ + a₅)
  have m2 := min_le_right (a₀ + a₁ + a₂) (a₃ + a₄ + a₅)
  have m3 := min_le_left (a₁ + a₂ + a₃) (a₄ + a₅ + a₀)
  have m4 := min_le_right (a₁ + a₂ + a₃) (a₄ + a₅ + a₀)
  have m5 : min (a₀ + a₁ + a₂) (a₃ + a₄ + a₅) - |a₃ - a₀| ≤
      min (a₁ + a₂ + a₃) (a₄ + a₅ + a₀) := le_min (by linarith) (by linarith)
  have m6 : min (a₁ + a₂ + a₃) (a₄ + a₅ + a₀) - |a₃ - a₀| ≤
      min (a₀ + a₁ + a₂) (a₃ + a₄ + a₅) := le_min (by linarith) (by linarith)
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The system on `C₆`: the difference `f` of the sums of opposite lengths. The derivative of
`e^{3t/2} f` is the difference of two minima, multiplied by `e^{3t/2}`, and it is bounded. -/
theorem hexagon_sums {a : ℕ → ℝ → ℝ} (hper : ∀ n s, a (n + 6) s = a n s)
    (hd : ∀ t : ℝ, 0 ≤ t → ∀ n, ∀ r ∈ Set.Icc 0 t, HasDerivWithinAt (a (n + 1))
      (-((3 * a (n + 1) r - min (a n r + a (n + 1) r + a (n + 2) r)
        (a (n + 3) r + a (n + 4) r + a (n + 5) r)) / 2)) (Set.Icc 0 t) r) (n : ℕ)
    {f : ℝ → ℝ} (hf : ∀ u, f u = a (n + 1) u + a (n + 4) u - (a (n + 2) u + a (n + 5) u))
    {t : ℝ} (ht : 0 ≤ t) :
    |Real.exp (3 / 2 * t) * f t - f 0| ≤ |a (n + 3) 0 - a (n + 6) 0| * t := by
  obtain ⟨M, hM⟩ : ∃ M : ℝ → ℝ, ∀ r, M r =
      min (a n r + a (n + 1) r + a (n + 2) r) (a (n + 3) r + a (n + 4) r + a (n + 5) r) -
        min (a (n + 1) r + a (n + 2) r + a (n + 3) r) (a (n + 4) r + a (n + 5) r + a n r) :=
    ⟨_, fun _ => rfl⟩
  have h1 : ∀ r ∈ Set.Icc 0 t, HasDerivWithinAt f (-(3 / 2) * f r + M r) (Set.Icc 0 t) r :=
    fun r hr => by
      have d1 := hd t ht n r hr
      have d2 : HasDerivWithinAt (a (n + 2)) (-((3 * a (n + 2) r -
          min (a (n + 1) r + a (n + 2) r + a (n + 3) r)
            (a (n + 4) r + a (n + 5) r + a (n + 6) r)) / 2)) (Set.Icc 0 t) r :=
        hd t ht (n + 1) r hr
      have d4 : HasDerivWithinAt (a (n + 4)) (-((3 * a (n + 4) r -
          min (a (n + 3) r + a (n + 4) r + a (n + 5) r)
            (a (n + 6) r + a (n + 7) r + a (n + 8) r)) / 2)) (Set.Icc 0 t) r :=
        hd t ht (n + 3) r hr
      have d5 : HasDerivWithinAt (a (n + 5)) (-((3 * a (n + 5) r -
          min (a (n + 4) r + a (n + 5) r + a (n + 6) r)
            (a (n + 7) r + a (n + 8) r + a (n + 9) r)) / 2)) (Set.Icc 0 t) r :=
        hd t ht (n + 4) r hr
      have p6 : a (n + 6) r = a n r := hper n r
      have p7 : a (n + 7) r = a (n + 1) r := hper (n + 1) r
      have p8 : a (n + 8) r = a (n + 2) r := hper (n + 2) r
      have p9 : a (n + 9) r = a (n + 3) r := hper (n + 3) r
      rw [p6] at d2
      rw [p6, p7, p8, min_comm] at d4
      rw [p6, p7, p8, p9, min_comm] at d5
      have h2 := (d1.fun_add d4).fun_sub (d2.fun_add d5)
      have h3 : -((3 * a (n + 1) r - min (a n r + a (n + 1) r + a (n + 2) r)
              (a (n + 3) r + a (n + 4) r + a (n + 5) r)) / 2) +
            -((3 * a (n + 4) r - min (a n r + a (n + 1) r + a (n + 2) r)
              (a (n + 3) r + a (n + 4) r + a (n + 5) r)) / 2) -
          (-((3 * a (n + 2) r - min (a (n + 1) r + a (n + 2) r + a (n + 3) r)
              (a (n + 4) r + a (n + 5) r + a n r)) / 2) +
            -((3 * a (n + 5) r - min (a (n + 1) r + a (n + 2) r + a (n + 3) r)
              (a (n + 4) r + a (n + 5) r + a n r)) / 2)) = -(3 / 2) * f r + M r := by
        rw [hf r, hM r]
        ring
      rw [h3] at h2
      exact h2.congr (fun u _ => hf u) (hf r)
  have h2 : ∀ r ∈ Set.Icc 0 t, HasDerivWithinAt (fun u => Real.exp (3 / 2 * u) * f u)
      (Real.exp (3 / 2 * r) * (3 / 2 * 1) * f r +
        Real.exp (3 / 2 * r) * (-(3 / 2) * f r + M r)) (Set.Icc 0 t) r := fun r hr =>
    ((hasDerivAt_id' r).const_mul (3 / 2 : ℝ)).exp.hasDerivWithinAt.fun_mul (h1 r hr)
  have h3 := abs_sub_le_of_deriv (c := |a (n + 3) 0 - a (n + 6) 0|) ht h2 fun r hr => by
    -- the two minima differ by at most `|a (n + 3) - a (n + 6)|`
    have h4 : a (n + 3) r - a n r = Real.exp (-(3 / 2) * r) * (a (n + 3) 0 - a (n + 6) 0) := by
      have h5 : a (n + 3) r - a (n + 6) r =
          Real.exp (-(3 / 2) * r) * (a (n + 3) 0 - a (n + 6) 0) :=
        hexagon_opposite hper hd (n + 2) hr.1
      rw [hper n r] at h5
      exact h5
    have h5 : |M r| ≤ Real.exp (-(3 / 2) * r) * |a (n + 3) 0 - a (n + 6) 0| := by
      have h6 := abs_min_sub_le (a n r) (a (n + 1) r) (a (n + 2) r) (a (n + 3) r) (a (n + 4) r)
        (a (n + 5) r)
      rw [← hM r, h4, abs_mul, abs_of_pos (Real.exp_pos _)] at h6
      exact h6
    have h7 : Real.exp (3 / 2 * r) * (3 / 2 * 1) * f r +
        Real.exp (3 / 2 * r) * (-(3 / 2) * f r + M r) = Real.exp (3 / 2 * r) * M r := by ring
    have h8 : Real.exp (3 / 2 * r) * Real.exp (-(3 / 2) * r) = 1 := by
      have h9 : 3 / 2 * r + -(3 / 2) * r = 0 := by ring
      rw [← Real.exp_add, h9, Real.exp_zero]
    rw [h7, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (3 / 2 * r) * |M r|
        ≤ Real.exp (3 / 2 * r) * (Real.exp (-(3 / 2) * r) * |a (n + 3) 0 - a (n + 6) 0|) :=
          mul_le_mul_of_nonneg_left h5 (Real.exp_pos _).le
      _ = |a (n + 3) 0 - a (n + 6) 0| := by rw [← mul_assoc, h8, one_mul]
  have h4 : |Real.exp (3 / 2 * t) * f t - Real.exp (3 / 2 * 0) * f 0| ≤
      |a (n + 3) 0 - a (n + 6) 0| * t := h3
  rw [mul_zero, Real.exp_zero, one_mul] at h4
  exact h4

/-- The system on `C₆`: consecutive lengths differ by `O((1 + t) e^{-3t/2})`. -/
theorem hexagon_bound {a : ℕ → ℝ → ℝ} (hper : ∀ n s, a (n + 6) s = a n s)
    (hd : ∀ t : ℝ, 0 ≤ t → ∀ n, ∀ r ∈ Set.Icc 0 t, HasDerivWithinAt (a (n + 1))
      (-((3 * a (n + 1) r - min (a n r + a (n + 1) r + a (n + 2) r)
        (a (n + 3) r + a (n + 4) r + a (n + 5) r)) / 2)) (Set.Icc 0 t) r) (n : ℕ) :
    ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t →
      |a (n + 1) t - a (n + 2) t| ≤ C * ((1 + t) * Real.exp (-(3 / 2) * t)) := by
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℝ, ∀ u,
      f u = a (n + 1) u + a (n + 4) u - (a (n + 2) u + a (n + 5) u) := ⟨_, fun _ => rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = |a (n + 3) 0 - a (n + 6) 0| := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = a (n + 1) 0 - a (n + 4) 0 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = a (n + 2) 0 - a (n + 5) 0 := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by
    rw [hc]
    exact abs_nonneg _
  refine ⟨|f 0| + c + (|A| + |B|), fun t ht => ?_⟩
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Real.exp (-(3 / 2) * t) := ⟨_, rfl⟩
  have hE0 : 0 < E := by
    rw [hE]
    exact Real.exp_pos _
  have h1 : a (n + 1) t - a (n + 4) t = E * A := by
    rw [hE, hA]
    exact hexagon_opposite hper hd n ht
  have h2 : a (n + 2) t - a (n + 5) t = E * B := by
    rw [hE, hB]
    exact hexagon_opposite hper hd (n + 1) ht
  have h3 : |f t| ≤ E * (|f 0| + c * t) := by
    have h4 : E * Real.exp (3 / 2 * t) = 1 := by
      have h5 : -(3 / 2) * t + 3 / 2 * t = 0 := by ring
      rw [hE, ← Real.exp_add, h5, Real.exp_zero]
    have h5 : |Real.exp (3 / 2 * t) * f t| ≤ |f 0| + c * t := by
      have h6 := abs_add_le (Real.exp (3 / 2 * t) * f t - f 0) (f 0)
      rw [sub_add_cancel] at h6
      have h7 := hexagon_sums hper hd n hf ht
      rw [← hc] at h7
      linarith
    have h6 := mul_le_mul_of_nonneg_left h5 hE0.le
    rw [abs_mul, abs_of_pos (Real.exp_pos _), ← mul_assoc, h4, one_mul] at h6
    exact h6
  have h4 : 2 * (a (n + 1) t - a (n + 2) t) = f t + (E * A - E * B) := by
    have h5 := hf t
    linarith
  have h5 : |E * A - E * B| ≤ E * (|A| + |B|) := by
    have h6 := abs_add_le (E * A) (-(E * B))
    rw [abs_neg, ← sub_eq_add_neg, abs_mul, abs_mul, abs_of_pos hE0, ← mul_add] at h6
    exact h6
  have h6 : 2 * |a (n + 1) t - a (n + 2) t| ≤ |f t| + |E * A - E * B| := by
    have h7 := abs_add_le (f t) (E * A - E * B)
    rw [← h4, abs_mul, abs_of_pos two_pos] at h7
    exact h7
  rw [← hE]
  -- each of the three terms, multiplied by `E`, is at most itself times `1 + t`
  have k1 := mul_nonneg (mul_nonneg hE0.le (abs_nonneg (f 0))) ht
  have k2 := mul_nonneg hE0.le hc0
  have k3 := mul_nonneg (mul_nonneg hE0.le (add_nonneg (abs_nonneg A) (abs_nonneg B))) ht
  have k4 := abs_nonneg (a (n + 1) t - a (n + 2) t)
  calc |a (n + 1) t - a (n + 2) t| ≤ 2 * |a (n + 1) t - a (n + 2) t| := by linarith
    _ ≤ E * (|f 0| + c * t) + E * (|A| + |B|) := h6.trans (add_le_add h3 h5)
    _ ≤ (|f 0| + c + (|A| + |B|)) * ((1 + t) * E) := by linarith

end systems

section assembly

theorem sum_range_five (f : ℕ → ℝ) :
    ∑ i ∈ Finset.range 5, f i = f 0 + f 1 + f 2 + f 3 + f 4 := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_zero, zero_add]

theorem sum_range_six (f : ℕ → ℝ) :
    ∑ i ∈ Finset.range 6, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
  rw [Finset.sum_range_succ, sum_range_five]

/-- If consecutive functions differ by `O(ψ)`, then so do all of them, up to any index. -/
theorem exists_uniform_bound {a : ℕ → ℝ → ℝ} {ψ : ℝ → ℝ} (hψ : ∀ t : ℝ, 0 ≤ t → 0 ≤ ψ t)
    (h : ∀ n, ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → |a (n + 1) t - a (n + 2) t| ≤ C * ψ t) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → ∀ n, n ≤ N → |a (n + 1) t - a 1 t| ≤ C * ψ t := by
  induction N with
  | zero =>
    refine ⟨0, le_rfl, fun t _ n hn => ?_⟩
    have h1 : n = 0 := by omega
    have h2 : a (0 + 1) t - a 1 t = 0 := sub_self _
    rw [h1, h2, abs_zero, zero_mul]
  | succ N ih =>
    obtain ⟨C, hC, h1⟩ := ih
    obtain ⟨D, h2⟩ := h N
    refine ⟨C + |D|, add_nonneg hC (abs_nonneg D), fun t ht n hn => ?_⟩
    have h3 := mul_nonneg (abs_nonneg D) (hψ t ht)
    rcases Nat.lt_or_ge N n with h4 | h4
    · have h5 : n = N + 1 := by omega
      have h6 := h1 t ht N le_rfl
      have h7 := h2 t ht
      rw [abs_sub_comm] at h7
      have h8 := abs_sub_le (a (N + 2) t) (a (N + 1) t) (a 1 t)
      have h9 := mul_le_mul_of_nonneg_right (le_abs_self D) (hψ t ht)
      rw [h5]
      show |a (N + 2) t - a 1 t| ≤ (C + |D|) * ψ t
      linarith
    · have h5 := h1 t ht n h4
      linarith

/-- If the lengths of consecutive edges of the cycle differ by `O(ψ)` from the time `S` on, then so
do the lengths of all edges. -/
theorem IsCycleSeq.exists_bound {v : ℕ → V} (hv : IsCycleSeq G v) (h3 : 3 ≤ G.girth)
    (hG : IsUnicyclic G) (h0 : decorated G = 0) {w : ℝ → V → V → ℝ} {S : ℝ}
    (hs : ∀ t : ℝ, S ≤ t → ∀ x y, w t x y = w t y x) {ψ : ℝ → ℝ} (hψ : ∀ t : ℝ, 0 ≤ t → 0 ≤ ψ t)
    (h : ∀ n, ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t →
      |w (t + S) (v (n + 1)) (v (n + 2)) - w (t + S) (v (n + 2)) (v (n + 3))| ≤ C * ψ t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, S ≤ t → ∀ x y, G.Adj x y →
      |w t x y - w t (v 1) (v 2)| ≤ C * ψ (t - S) := by
  obtain ⟨hdeg, -⟩ := cycle_structure hG h0
  obtain ⟨C, hC, h1⟩ := exists_uniform_bound (a := fun n t => w (t + S) (v n) (v (n + 1))) hψ h
    (2 * G.girth)
  refine ⟨C, hC, fun t ht x y e => ?_⟩
  obtain ⟨i, hi, h2⟩ := hv.exists_edge h3 hG.connected hdeg e
  have h4 : |w (t - S + S) (v (i + G.girth - 1 + 1)) (v (i + G.girth - 1 + 1 + 1)) -
      w (t - S + S) (v 1) (v 2)| ≤ C * ψ (t - S) :=
    h1 (t - S) (sub_nonneg.2 ht) (i + G.girth - 1) (by omega)
  have h5 : i + G.girth - 1 + 1 = i + G.girth := by omega
  have h6 : i + G.girth + 1 = i + 1 + G.girth := by omega
  rw [h5, h6, hv.period, hv.period, sub_add_cancel] at h4
  rcases h2 with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · rw [hx, hy]
    exact h4
  · rw [hx, hy, hs t ht (v (i + 1)) (v i)]
    exact h4

/-- Let all lengths, multiplied by a positive function `E`, converge to `c > 0`, and let them differ
from the length of one edge by `O(φ)`, after multiplication by `E`. Then the distance to the uniform
metric in Hilbert's projective metric is `O(φ)`. -/
theorem hilbertDist_one_isBigO {w : ℝ → V → V → ℝ}
    (hw : ∀ t : ℝ, 0 ≤ t → ∀ x y, G.Adj x y → 0 < w t x y) {E φ : ℝ → ℝ} (hE0 : ∀ t, 0 < E t)
    {c K T : ℝ} (hc : 0 < c)
    (hlim : ∀ x y, G.Adj x y → Tendsto (fun t => E t * w t x y) atTop (𝓝 c)) {x₀ y₀ : V}
    (e₀ : G.Adj x₀ y₀) (h : ∀ t : ℝ, T ≤ t → ∀ x y, G.Adj x y →
      E t * |w t x y - w t x₀ y₀| ≤ K * φ t) :
    (fun t => hilbertDist G (w t) fun _ _ => 1) =O[atTop] φ := by
  have h1 : ∀ᶠ t in atTop, ∀ e : Edge G, 4 / 5 * c < E t * w t e.1.1 e.1.2 :=
    eventually_all.2 fun e => (hlim _ _ e.2).eventually_const_lt (by linarith)
  have h2 : ∀ᶠ t in atTop, ∀ e : Edge G, E t * w t e.1.1 e.1.2 < 6 / 5 * c :=
    eventually_all.2 fun e => (hlim _ _ e.2).eventually_lt_const (by linarith)
  refine Asymptotics.IsBigO.of_bound |5 * c⁻¹ * K| ?_
  filter_upwards [h1, h2, eventually_ge_atTop (0 : ℝ), eventually_ge_atTop T] with t k1 k2 k3 k4
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = w t x₀ y₀ := ⟨_, rfl⟩
  have hW0 : 0 < W := by
    rw [hW]
    exact hw t k3 x₀ y₀ e₀
  have a1 : 4 / 5 * c < E t * W := by
    rw [hW]
    exact k1 ⟨(x₀, y₀), e₀⟩
  have a2 : E t * W < 6 / 5 * c := by
    rw [hW]
    exact k2 ⟨(x₀, y₀), e₀⟩
  have hEW := mul_pos (hE0 t) hW0
  have hW1 : W⁻¹ * W = 1 := inv_mul_cancel₀ hW0.ne'
  have hc1 : c⁻¹ * c = 1 := inv_mul_cancel₀ hc.ne'
  -- the error relative to the length `W`
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = min (1 / 2) (5 / 4 * c⁻¹ * (K * φ t)) := ⟨_, rfl⟩
  have hb : ∀ x y, G.Adj x y → |W⁻¹ * w t x y - 1| ≤ ε * 1 := fun x y e => by
    have b1 : 4 / 5 * c < E t * w t x y := k1 ⟨(x, y), e⟩
    have b2 : E t * w t x y < 6 / 5 * c := k2 ⟨(x, y), e⟩
    have b3 := h t k4 x y e
    rw [← hW] at b3
    have b4 : |W⁻¹ * w t x y - 1| * (E t * W) = E t * |w t x y - W| := by
      have b5 : W⁻¹ * w t x y - 1 = W⁻¹ * (w t x y - W) := by
        rw [mul_sub, hW1]
      rw [b5, abs_mul, abs_of_pos (inv_pos.2 hW0)]
      calc W⁻¹ * |w t x y - W| * (E t * W) = W⁻¹ * W * (E t * |w t x y - W|) := by ring
        _ = E t * |w t x y - W| := by rw [hW1, one_mul]
    rw [mul_one, hε]
    refine le_min (le_of_mul_le_mul_right ?_ hEW) (le_of_mul_le_mul_right ?_ hEW)
    · have b5 : E t * |w t x y - W| ≤ 2 / 5 * c := by
        have b6 : E t * |w t x y - W| = |E t * w t x y - E t * W| := by
          rw [← mul_sub, abs_mul, abs_of_pos (hE0 t)]
        rw [b6]
        exact abs_le.2 ⟨by linarith, by linarith⟩
      rw [b4]
      linarith
    · have b5 : 0 ≤ K * φ t := (mul_nonneg (hE0 t).le (abs_nonneg _)).trans b3
      have b6 : 0 ≤ 5 / 4 * c⁻¹ * (K * φ t) :=
        mul_nonneg (mul_nonneg (by norm_num) (inv_pos.2 hc).le) b5
      have b7 := mul_le_mul_of_nonneg_left a1.le b6
      have b8 : 5 / 4 * c⁻¹ * (K * φ t) * (4 / 5 * c) = c⁻¹ * c * (K * φ t) := by ring
      rw [b8, hc1, one_mul] at b7
      rw [b4]
      exact b3.trans b7
  have hε0 : 0 ≤ ε := by
    have b1 := hb x₀ y₀ e₀
    rw [mul_one] at b1
    exact (abs_nonneg _).trans b1
  have hε1 : ε ≤ 1 / 2 := by
    rw [hε]
    exact min_le_left _ _
  have hε2 : ε ≤ 5 / 4 * c⁻¹ * (K * φ t) := by
    rw [hε]
    exact min_le_right _ _
  have h3 := abs_hilbertDist_le ⟨x₀, y₀, e₀⟩ (hw t k3) (fun _ _ _ => one_pos) (inv_pos.2 hW0) hε0
    hε1 hb
  have h4 : 4 * ε ≤ |5 * c⁻¹ * K * φ t| := by
    refine le_trans ?_ (le_abs_self _)
    linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, ← abs_mul]
  exact h3.trans h4

/-- The cycle `C_g` has `g` edges. -/
theorem cycleLen_one (hG : IsUnicyclic G) (h0 : decorated G = 0) :
    cycleLen G (fun _ _ => 1) = (G.girth : ℝ) := by
  obtain ⟨h3, v, hv⟩ := hG.exists_cycleSeq
  have h4 : cycleLen G (fun _ _ => 1) = ∑ _i ∈ Finset.range G.girth, (1 : ℝ) :=
    hv.cycleLen_eq h3 hG h0 fun _ _ => rfl
  rw [h4, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]

/-- The constant of the uniform metric on the cycle `C_g`. -/
theorem cycle_constant_eq (hG : IsUnicyclic G) (h0 : decorated G = 0) {κ : ℝ}
    (h : IsEinstein G (simpleWalk G) (fun _ _ => 1) κ) :
    κ = (3 - min 3 ((G.girth : ℝ) - 3)) / 2 := by
  obtain ⟨h3, v, hv⟩ := hG.exists_cycleSeq
  have h1 : lly G (simpleWalk G) (fun _ _ => 1) (v 1) (v 2) * 1 =
      (3 * 1 - min (1 + 1 + 1) (cycleLen G (fun _ _ => 1) - (1 + 1 + 1))) / 2 :=
    hv.curvature h3 hG h0 h.isGeodesic 0
  have h4 : lly G (simpleWalk G) (fun _ _ => 1) (v 1) (v 2) = κ :=
    (h.isEinsteinMetric hG.connected.preconnected).curv _ _ (hv.adj 1)
  have h5 : (1 : ℝ) + 1 + 1 = 3 := by norm_num
  rw [cycleLen_one hG h0, h4, h5, mul_one, mul_one] at h1
  exact h1

/-- On the cycle `C_g`, `g ≥ 5`, the lengths are geodesic from some time on, and `e^{κ t} w(t)`
converges to a constant function. -/
theorem cycle_eventually (hG : IsUnicyclic G) (h0 : decorated G = 0) (h5 : 5 ≤ G.girth)
    {w : ℝ → V → V → ℝ} (hw : IsSolution G (simpleWalk G) w) :
    ∃ κ c T : ℝ, κ = (3 - min 3 ((G.girth : ℝ) - 3)) / 2 ∧ 0 < c ∧ 0 ≤ T ∧
      (∀ t : ℝ, T ≤ t → IsGeodesic G (w t)) ∧ ∀ x y, G.Adj x y →
        Tendsto (fun t => Real.exp (κ * t) * w t x y) atTop (𝓝 c) := by
  obtain ⟨κ, hκ, hflow⟩ := cycle_flow_paper hG h0 (by omega) (by omega)
  obtain ⟨c, hc, hlim⟩ := hflow w hw
  obtain ⟨_, _, -, hgeo⟩ := unicyclic_flow_paper hG (fun h => by omega) fun h => by omega
  obtain ⟨⟨T, hT, hT'⟩, -⟩ := hgeo w hw
  exact ⟨κ, c, T, cycle_constant_eq hG h0 hκ, hc, hT, hT', hlim⟩

/-- The equation for the length of the edge from `v (n + 1)` to `v (n + 2)`. -/
theorem IsCycleSeq.hasDeriv {v : ℕ → V} (hv : IsCycleSeq G v) (h3 : 3 ≤ G.girth)
    (hG : IsUnicyclic G) (h0 : decorated G = 0) {w : ℝ → V → V → ℝ}
    (hw : IsSolution G (simpleWalk G) w) {t r : ℝ} (hr : r ∈ Set.Icc 0 t)
    (hg : IsGeodesic G (w r)) (n : ℕ) :
    HasDerivWithinAt (fun s => w s (v (n + 1)) (v (n + 2)))
      (-((3 * w r (v (n + 1)) (v (n + 2)) -
        min (w r (v n) (v (n + 1)) + w r (v (n + 1)) (v (n + 2)) + w r (v (n + 2)) (v (n + 3)))
          (∑ i ∈ Finset.range G.girth, w r (v (n + i)) (v (n + i + 1)) -
            (w r (v n) (v (n + 1)) + w r (v (n + 1)) (v (n + 2)) +
              w r (v (n + 2)) (v (n + 3))))) / 2)) (Set.Icc 0 t) r := by
  have h1 : HasDerivWithinAt (fun s => w s (v (n + 1)) (v (n + 2)))
      (-(lly G (simpleWalk G) (w r) (v (n + 1)) (v (n + 2)) * w r (v (n + 1)) (v (n + 2))))
      (Set.Icc 0 t) r := hw.deriv_Icc hr (hv.adj (n + 1))
  have h2 : cycleLen G (w r) =
      ∑ i ∈ Finset.range G.girth, w r (v (n + i)) (v (n + i + 1)) :=
    (hv.shift h3 n).cycleLen_eq h3 hG h0 hg.symm
  rw [hv.curvature h3 hG h0 hg n, h2] at h1
  exact h1

/-- **Theorem 7.11 (c)**, the rate for `g = 5`. -/
theorem pentagon_rate (hG : IsUnicyclic G) (h0 : decorated G = 0) (h5 : G.girth = 5)
    {w : ℝ → V → V → ℝ} (hw : IsSolution G (simpleWalk G) w) :
    (fun t => hilbertDist G (w t) fun _ _ => 1) =O[atTop]
      fun t => Real.exp (-(1 - Real.cos (2 * Real.pi / 5)) * t) := by
  obtain ⟨κ, c, T, hκ, hc, hT, hgeo, hlim⟩ := cycle_eventually hG h0 (by omega) hw
  obtain ⟨h3, v, hv⟩ := hG.exists_cycleSeq
  have hκ' : κ = 1 / 2 := by
    have h1 : min 3 (((5 : ℕ) : ℝ) - 3) = 2 := by
      rw [Nat.cast_ofNat]
      have h2 : (5 : ℝ) - 3 = 2 := by norm_num
      rw [h2]
      exact min_eq_right (by norm_num)
    rw [hκ, h5, h1]
    norm_num
  -- from some time on, three consecutive edges are longer than the other two
  have h1 : ∀ᶠ t in atTop, ∀ e : Edge G, 5 / 6 * c < Real.exp (κ * t) * w t e.1.1 e.1.2 :=
    eventually_all.2 fun e => (hlim _ _ e.2).eventually_const_lt (by linarith)
  have h2 : ∀ᶠ t in atTop, ∀ e : Edge G, Real.exp (κ * t) * w t e.1.1 e.1.2 < 7 / 6 * c :=
    eventually_all.2 fun e => (hlim _ _ e.2).eventually_lt_const (by linarith)
  obtain ⟨T', hT'⟩ := eventually_atTop.1 (h1.and h2)
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = max T T' := ⟨_, rfl⟩
  have hS1 : T ≤ S := by
    rw [hS]
    exact le_max_left _ _
  have hS2 : T' ≤ S := by
    rw [hS]
    exact le_max_right _ _
  have hS0 : 0 ≤ S := hT.trans hS1
  have hw' := hw.shift hS0
  have hcons := pentagon_bound (a := fun n t => w (t + S) (v n) (v (n + 1))) (fun n t => by
      have h4 : v (n + 5) = v n := by
        rw [← h5]
        exact hv.period n
      have h6 : v (n + 5 + 1) = v (n + 1) := by
        have h7 : n + 5 + 1 = n + 1 + G.girth := by omega
        rw [h7]
        exact hv.period (n + 1)
      show w (t + S) (v (n + 5)) (v (n + 5 + 1)) = w (t + S) (v n) (v (n + 1))
      rw [h4, h6]) fun t ht n r hr => by
    have hr0 : S ≤ r + S := by linarith [hr.1]
    have h4 := hv.hasDeriv h3 hG h0 hw' hr (hgeo (r + S) (hS1.trans hr0)) n
    obtain ⟨b1, b2⟩ := hT' (r + S) (hS2.trans hr0)
    have hE := Real.exp_pos (κ * (r + S))
    -- the lengths of the five edges
    obtain ⟨p, hp⟩ : ∃ p : ℕ → ℝ, ∀ i, p i = w (r + S) (v (n + i)) (v (n + i + 1)) :=
      ⟨_, fun _ => rfl⟩
    have hsum : ∑ i ∈ Finset.range G.girth, w (r + S) (v (n + i)) (v (n + i + 1)) =
        p 0 + p 1 + p 2 + p 3 + p 4 := by
      rw [h5, sum_range_five, hp 0, hp 1, hp 2, hp 3, hp 4]
    have q0 : w (r + S) (v n) (v (n + 1)) = p 0 := (hp 0).symm
    have q1 : w (r + S) (v (n + 1)) (v (n + 2)) = p 1 := (hp 1).symm
    have q2 : w (r + S) (v (n + 2)) (v (n + 3)) = p 2 := (hp 2).symm
    have hlow : ∀ i, 5 / 6 * c < Real.exp (κ * (r + S)) * p i := fun i => by
      rw [hp i]
      exact b1 ⟨(v (n + i), v (n + i + 1)), hv.adj (n + i)⟩
    have hupp : ∀ i, Real.exp (κ * (r + S)) * p i < 7 / 6 * c := fun i => by
      rw [hp i]
      exact b2 ⟨(v (n + i), v (n + i + 1)), hv.adj (n + i)⟩
    have hmin : min (p 0 + p 1 + p 2) (p 0 + p 1 + p 2 + p 3 + p 4 - (p 0 + p 1 + p 2)) =
        p 3 + p 4 := by
      have h6 : p 0 + p 1 + p 2 + p 3 + p 4 - (p 0 + p 1 + p 2) = p 3 + p 4 := by ring
      rw [h6]
      refine min_eq_right (le_of_mul_le_mul_right ?_ hE)
      have := hlow 0
      have := hlow 1
      have := hlow 2
      have := hupp 3
      have := hupp 4
      linarith
    have h6 : HasDerivWithinAt (fun s => w (s + S) (v (n + 1)) (v (n + 2)))
        (-((3 * w (r + S) (v (n + 1)) (v (n + 2)) -
          min (w (r + S) (v n) (v (n + 1)) + w (r + S) (v (n + 1)) (v (n + 2)) +
              w (r + S) (v (n + 2)) (v (n + 3)))
            (∑ i ∈ Finset.range G.girth, w (r + S) (v (n + i)) (v (n + i + 1)) -
              (w (r + S) (v n) (v (n + 1)) + w (r + S) (v (n + 1)) (v (n + 2)) +
                w (r + S) (v (n + 2)) (v (n + 3))))) / 2)) (Set.Icc 0 t) r := h4
    rw [hsum, q0, q1, q2, hmin, hp 1, hp 3, hp 4] at h6
    exact h6
  obtain ⟨C, -, hbound⟩ := hv.exists_bound h3 hG h0 (S := S)
    (fun t ht => hw.symm t (Set.mem_Ici.2 (hS0.trans ht))) (fun t _ => (Real.exp_pos _).le) hcons
  -- the rate
  have hcos : Real.cos (2 * Real.pi / 5) = (Real.sqrt 5 - 1) / 4 := by
    have h4 : 2 * Real.pi / 5 = 2 * (Real.pi / 5) := by ring
    have h6 : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
    rw [h4, Real.cos_two_mul, Real.cos_pi_div_five]
    linear_combination (1 / 8) * h6
  refine hilbertDist_one_isBigO (fun t ht => hw.pos t (Set.mem_Ici.2 ht))
    (E := fun t => Real.exp (κ * t)) (fun t => Real.exp_pos _) hc hlim (hv.adj 1) (T := S)
    (K := C * Real.exp ((7 - Real.sqrt 5) / 4 * S)) fun t ht x y e => ?_
  have h4 := mul_le_mul_of_nonneg_left (hbound t ht x y e) (Real.exp_pos (κ * t)).le
  have h6 : Real.exp (κ * t) * (C * Real.exp (-((7 - Real.sqrt 5) / 4) * (t - S))) =
      C * Real.exp ((7 - Real.sqrt 5) / 4 * S) *
        Real.exp (-(1 - Real.cos (2 * Real.pi / 5)) * t) := by
    have h7 : κ * t + -((7 - Real.sqrt 5) / 4) * (t - S) =
        (7 - Real.sqrt 5) / 4 * S + -(1 - Real.cos (2 * Real.pi / 5)) * t := by
      rw [hκ', hcos]
      ring
    rw [mul_left_comm, ← Real.exp_add, h7, Real.exp_add, mul_assoc]
  rw [h6] at h4
  exact h4

/-- **Theorem 7.11 (c)**, the rate for `g = 6`. -/
theorem hexagon_rate (hG : IsUnicyclic G) (h0 : decorated G = 0) (h6 : G.girth = 6)
    {w : ℝ → V → V → ℝ} (hw : IsSolution G (simpleWalk G) w) :
    (fun t => hilbertDist G (w t) fun _ _ => 1) =O[atTop]
      fun t => t * Real.exp (-(3 / 2) * t) := by
  obtain ⟨κ, c, S, hκ, hc, hS0, hgeo, hlim⟩ := cycle_eventually hG h0 (by omega) hw
  obtain ⟨h3, v, hv⟩ := hG.exists_cycleSeq
  have hκ' : κ = 0 := by
    have h1 : min 3 (((6 : ℕ) : ℝ) - 3) = 3 := by
      rw [Nat.cast_ofNat]
      have h2 : (6 : ℝ) - 3 = 3 := by norm_num
      rw [h2]
      exact min_eq_right le_rfl
    rw [hκ, h6, h1]
    norm_num
  have hw' := hw.shift hS0
  have hcons := hexagon_bound (a := fun n t => w (t + S) (v n) (v (n + 1))) (fun n t => by
      have h4 : v (n + 6) = v n := by
        rw [← h6]
        exact hv.period n
      have h7 : v (n + 6 + 1) = v (n + 1) := by
        have h8 : n + 6 + 1 = n + 1 + G.girth := by omega
        rw [h8]
        exact hv.period (n + 1)
      show w (t + S) (v (n + 6)) (v (n + 6 + 1)) = w (t + S) (v n) (v (n + 1))
      rw [h4, h7]) fun t ht n r hr => by
    have h4 := hv.hasDeriv h3 hG h0 hw' hr (hgeo (r + S) (by linarith [hr.1])) n
    obtain ⟨p, hp⟩ : ∃ p : ℕ → ℝ, ∀ i, p i = w (r + S) (v (n + i)) (v (n + i + 1)) :=
      ⟨_, fun _ => rfl⟩
    have hsum : ∑ i ∈ Finset.range G.girth, w (r + S) (v (n + i)) (v (n + i + 1)) =
        p 0 + p 1 + p 2 + p 3 + p 4 + p 5 := by
      rw [h6, sum_range_six, hp 0, hp 1, hp 2, hp 3, hp 4, hp 5]
    have q0 : w (r + S) (v n) (v (n + 1)) = p 0 := (hp 0).symm
    have q1 : w (r + S) (v (n + 1)) (v (n + 2)) = p 1 := (hp 1).symm
    have q2 : w (r + S) (v (n + 2)) (v (n + 3)) = p 2 := (hp 2).symm
    have h7 : p 0 + p 1 + p 2 + p 3 + p 4 + p 5 - (p 0 + p 1 + p 2) = p 3 + p 4 + p 5 := by ring
    have h8 : HasDerivWithinAt (fun s => w (s + S) (v (n + 1)) (v (n + 2)))
        (-((3 * w (r + S) (v (n + 1)) (v (n + 2)) -
          min (w (r + S) (v n) (v (n + 1)) + w (r + S) (v (n + 1)) (v (n + 2)) +
              w (r + S) (v (n + 2)) (v (n + 3)))
            (∑ i ∈ Finset.range G.girth, w (r + S) (v (n + i)) (v (n + i + 1)) -
              (w (r + S) (v n) (v (n + 1)) + w (r + S) (v (n + 1)) (v (n + 2)) +
                w (r + S) (v (n + 2)) (v (n + 3))))) / 2)) (Set.Icc 0 t) r := h4
    rw [hsum, q0, q1, q2, h7, hp 0, hp 1, hp 2, hp 3, hp 4, hp 5] at h8
    exact h8
  obtain ⟨C, hC, hbound⟩ := hv.exists_bound h3 hG h0 (S := S)
    (fun t ht => hw.symm t (Set.mem_Ici.2 (hS0.trans ht)))
    (fun t ht => mul_nonneg (add_nonneg zero_le_one ht) (Real.exp_pos _).le) hcons
  refine hilbertDist_one_isBigO (fun t ht => hw.pos t (Set.mem_Ici.2 ht))
    (E := fun t => Real.exp (κ * t)) (fun t => Real.exp_pos _) hc hlim (hv.adj 1) (T := max S 1)
    (K := 2 * C * Real.exp (3 / 2 * S)) fun t ht x y e => ?_
  have k1 : S ≤ t := (le_max_left _ _).trans ht
  have k2 : 1 ≤ t := (le_max_right _ _).trans ht
  have h4 := hbound t k1 x y e
  have h7 : Real.exp (-(3 / 2) * (t - S)) =
      Real.exp (3 / 2 * S) * Real.exp (-(3 / 2) * t) := by
    have h8 : -(3 / 2) * (t - S) = 3 / 2 * S + -(3 / 2) * t := by ring
    rw [h8, Real.exp_add]
  have h8 : Real.exp (κ * t) = 1 := by rw [hκ', zero_mul, Real.exp_zero]
  have h9 : 0 ≤ C * (Real.exp (3 / 2 * S) * Real.exp (-(3 / 2) * t)) :=
    mul_nonneg hC (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le
  have h10 := mul_le_mul_of_nonneg_left (by linarith : 1 + (t - S) ≤ 2 * t) h9
  show Real.exp (κ * t) * |w t x y - w t (v 1) (v 2)| ≤
    2 * C * Real.exp (3 / 2 * S) * (t * Real.exp (-(3 / 2) * t))
  rw [h8, one_mul]
  rw [h7] at h4
  linarith

/-- Let `a (n + 2) = 2 c a (n + 1) - a n`, and let `g ≥ 3` be a period. If `cos (2π / g) < c < 1`,
then `a = 0`. With `c = cos θ`, the vector `(a (n + 1) - c a n, sin θ a n)` turns by the angle
`θ < 2π / g` in every step, so it cannot return after `g` steps. -/
theorem eq_zero_of_rotation {a : ℕ → ℝ} {c : ℝ} {g : ℕ} (h3 : 3 ≤ g) (hper : ∀ n, a (n + g) = a n)
    (hrec : ∀ n, a (n + 2) = 2 * c * a (n + 1) - a n) (hc1 : c < 1)
    (hc2 : Real.cos (2 * Real.pi / g) < c) (n : ℕ) : a n = 0 := by
  -- the angle
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = Real.arccos c := ⟨_, rfl⟩
  have hcm : -1 ≤ c := (Real.neg_one_le_cos _).trans hc2.le
  have hcos : Real.cos θ = c := by
    rw [hθ]
    exact Real.cos_arccos hcm hc1.le
  have hθ0 : 0 < θ := by
    rw [hθ]
    exact Real.arccos_pos.2 hc1
  have hg : (3 : ℝ) ≤ (g : ℝ) := by exact_mod_cast h3
  have hg0 : (0 : ℝ) < (g : ℝ) := by linarith
  have hx0 : 0 ≤ 2 * Real.pi / g := (div_pos (mul_pos two_pos Real.pi_pos) hg0).le
  have hxπ : 2 * Real.pi / g ≤ Real.pi := by
    rw [div_le_iff₀ hg0]
    have h1 := mul_le_mul_of_nonneg_left hg Real.pi_pos.le
    have h2 := Real.pi_pos
    linarith
  have hθ1 : θ < 2 * Real.pi / g := by
    rw [hθ, ← Real.arccos_cos hx0 hxπ]
    exact Real.arccos_lt_arccos (Real.neg_one_le_cos _) hc2 hc1.le
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = Real.sin θ := ⟨_, rfl⟩
  have hs0 : 0 < s := by
    rw [hs]
    exact Real.sin_pos_of_pos_of_lt_pi hθ0 (hθ1.trans_le hxπ)
  have hsc : s * s + c * c = 1 := by
    have h1 := Real.sin_sq_add_cos_sq θ
    rw [hs, ← hcos]
    linarith
  -- the rotation
  have hrot : ∀ n : ℕ, a (n + 1) - c * a n =
        Real.cos (n * θ) * (a 1 - c * a 0) - Real.sin (n * θ) * (s * a 0) ∧
      s * a n = Real.sin (n * θ) * (a 1 - c * a 0) + Real.cos (n * θ) * (s * a 0) := fun n => by
    induction n with
    | zero =>
      rw [Nat.cast_zero, zero_mul, Real.cos_zero, Real.sin_zero]
      constructor
      · show a 1 - c * a 0 = 1 * (a 1 - c * a 0) - 0 * (s * a 0)
        ring
      · ring
    | succ n ih =>
      obtain ⟨h1, h2⟩ := ih
      have h4 : ((n + 1 : ℕ) : ℝ) * θ = n * θ + θ := by
        rw [Nat.cast_add, Nat.cast_one]
        ring
      have h5 : a (n + 1 + 1) = 2 * c * a (n + 1) - a n := hrec n
      rw [h4, Real.cos_add, Real.sin_add, hcos, ← hs]
      constructor
      · have h6 : a (n + 1 + 1) - c * a (n + 1) =
            c * (a (n + 1) - c * a n) - s * (s * a n) := by
          rw [h5]
          linear_combination a n * hsc
        rw [h6, h1, h2]
        ring
      · have h6 : s * a (n + 1) = s * (a (n + 1) - c * a n) + c * (s * a n) := by ring
        rw [h6, h1, h2]
        ring
  -- after `g` steps
  obtain ⟨h1, h2⟩ := hrot g
  have p0 : a g = a 0 := by
    have h4 := hper 0
    rw [Nat.zero_add] at h4
    exact h4
  have p1 : a (g + 1) = a 1 := by
    have h4 := hper 1
    rw [Nat.add_comm 1 g] at h4
    exact h4
  rw [p0, p1] at h1
  rw [p0] at h2
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = a 1 - c * a 0 := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = s * a 0 := ⟨_, rfl⟩
  rw [← hX, ← hY] at h1 h2
  have h4 : Real.cos (g * θ) < 1 := by
    refine lt_of_le_of_ne (Real.cos_le_one _) fun h5 => ?_
    have h6 : 0 < (g : ℝ) * θ := mul_pos hg0 hθ0
    have h7 : (g : ℝ) * θ < 2 * Real.pi := by
      have h8 := (lt_div_iff₀ hg0).1 hθ1
      linarith
    exact h6.ne' ((Real.cos_eq_one_iff_of_lt_of_lt (by linarith) h7).1 h5)
  have h5 : (1 - Real.cos (g * θ)) * (X * X + Y * Y) = 0 := by
    linear_combination X * h1 + Y * h2
  have h6 : X * X + Y * Y = 0 := (mul_eq_zero.1 h5).resolve_left (sub_pos.2 h4).ne'
  have x0 := mul_self_nonneg X
  have y0 := mul_self_nonneg Y
  have hX0 : X = 0 := mul_self_eq_zero.1 (by linarith)
  have hY0 : Y = 0 := mul_self_eq_zero.1 (by linarith)
  have a0 : a 0 = 0 := by
    rw [hY] at hY0
    exact (mul_eq_zero.1 hY0).resolve_left hs0.ne'
  have a1 : a 1 = 0 := by
    rw [hX, a0, mul_zero, sub_zero] at hX0
    exact hX0
  have hzero : ∀ n, a n = 0 ∧ a (n + 1) = 0 := fun n => by
    induction n with
    | zero => exact ⟨a0, a1⟩
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have h7 : a (n + 1 + 1) = 2 * c * a (n + 1) - a n := hrec n
      rw [h7, ih.1, ih.2, mul_zero, sub_zero]
  exact (hzero n).1

/-- On the cycle `C_g`, every negative eigenvalue `μ` of the Ricci matrix is at most
`cos (2π / g) - 1`. The values `a n` of an eigenvector along the cycle satisfy
`a (n + 2) = 2 (1 + μ) a (n + 1) - a n`. -/
theorem cycle_eigenvalue_le (hG : IsUnicyclic G) (h0 : decorated G = 0) {μ : ℝ} {f : V → V → ℝ}
    (hf : IsEigen G μ f) (hμ : μ < 0) : μ ≤ Real.cos (2 * Real.pi / G.girth) - 1 := by
  by_contra hlt
  obtain ⟨h3, v, hv⟩ := hG.exists_cycleSeq
  obtain ⟨hdeg, -⟩ := cycle_structure hG h0
  have hc2 : Real.cos (2 * Real.pi / G.girth) < 1 + μ := by
    have h1 := not_le.1 hlt
    linarith
  -- the values along the cycle
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℝ, ∀ n, a n = f (v n) (v (n + 1)) := ⟨_, fun _ => rfl⟩
  have hper : ∀ n, a (n + G.girth) = a n := fun n => by
    have h1 : n + G.girth + 1 = n + 1 + G.girth := by omega
    rw [ha, ha, h1, hv.period, hv.period]
  have hrec : ∀ n, a (n + 2) = 2 * (1 + μ) * a (n + 1) - a n := fun n => by
    have n1 : v n ≠ v (n + 2) := (hv.ne_two h3 n).symm
    have n2 : v (n + 1) ≠ v (n + 3) := (hv.ne_two h3 (n + 1)).symm
    have s1 : starLen G f (v (n + 1)) = f (v (n + 1)) (v n) + f (v (n + 1)) (v (n + 2)) :=
      starLen_two (hv.adj_iff h3 hdeg n) n1 f
    have s2 : starLen G f (v (n + 2)) = f (v (n + 2)) (v (n + 1)) + f (v (n + 2)) (v (n + 3)) :=
      starLen_two (hv.adj_iff h3 hdeg (n + 1)) n2 f
    have h1 : treeRate G f (v (n + 1)) (v (n + 2)) = -μ * f (v (n + 1)) (v (n + 2)) :=
      hf.eigen _ _ (hv.adj (n + 1))
    unfold treeRate at h1
    rw [s1, s2, hdeg (v (n + 1)), hdeg (v (n + 2)), hf.symm (v (n + 1)) (v n),
      hf.symm (v (n + 2)) (v (n + 1)), Nat.cast_ofNat] at h1
    have p1 : a (n + 1) = f (v (n + 1)) (v (n + 2)) := ha (n + 1)
    have p2 : a (n + 2) = f (v (n + 2)) (v (n + 3)) := ha (n + 2)
    rw [ha n, p1, p2]
    linarith
  have hzero := eq_zero_of_rotation h3 hper hrec (by linarith) hc2
  -- so the eigenvector vanishes
  obtain ⟨x, y, e, hne⟩ := hf.ne_zero
  obtain ⟨n, -, h7⟩ := hv.exists_edge h3 hG.connected hdeg e
  have h8 : f (v n) (v (n + 1)) = 0 := (ha n).symm.trans (hzero n)
  refine hne ?_
  rcases h7 with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · rw [hx, hy]
    exact h8
  · rw [hx, hy, hf.symm (v (n + 1)) (v n)]
    exact h8

/-- **Theorem 7.11 (c)**, the rate for `g ≥ 7`. -/
theorem large_cycle_rate (hG : IsUnicyclic G) (h0 : decorated G = 0) (h7 : 7 ≤ G.girth)
    {w : ℝ → V → V → ℝ} (hw : IsSolution G (simpleWalk G) w) :
    (fun t => hilbertDist G (w t) fun _ _ => 1) =O[atTop]
      fun t => Real.exp (-(1 - Real.cos (2 * Real.pi / G.girth)) * t) := by
  obtain ⟨hdeg, -⟩ := cycle_structure hG h0
  have hstar : ∀ x, starLen G (fun _ _ => 1) x = 2 := fun x => by
    unfold starLen
    rw [Finset.sum_const, G.card_neighborFinset_eq_degree, hdeg x, nsmul_eq_mul, mul_one]
    norm_num
  -- the uniform metric is strictly balanced and an eigenvector with the eigenvalue `0`
  have heig : ∀ a b, G.Adj a b → treeRate G (fun _ _ => 1) a b = -0 * 1 := fun a b _ => by
    have h1 : (2 : ℝ) * 1 - 2 = 0 := by norm_num
    unfold treeRate
    rw [hstar a, hstar b, h1, zero_div, zero_div, add_zero, neg_zero, zero_mul]
  have hb : IsStrictlyBalanced G fun _ _ => 1 := fun a b c d _ _ _ _ _ => by
    have h1 : (7 : ℝ) ≤ (G.girth : ℝ) := by exact_mod_cast h7
    show (1 : ℝ) + 1 + 1 < cycleLen G (fun _ _ => 1) / 2
    rw [cycleLen_one hG h0]
    linarith
  obtain ⟨-, -, μ₂, htop, hrate⟩ := balanced_rate_eigenvalue_paper hG (u := fun _ _ => 1)
    (fun _ _ => rfl) (fun _ _ _ => one_pos) heig hb
  obtain ⟨f, hf⟩ := htop.second
  have hμ := cycle_eigenvalue_le hG h0 hf htop.lt
  obtain ⟨k, T, C, hk, -, h1⟩ := hrate w hw
  have h2 := hilbertDist_isBigO (κ := -0) (q := fun _ _ => 1) hG.exists_adj
    (fun t ht => hw.pos t (Set.mem_Ici.2 ht)) (fun _ _ _ => one_pos) (sub_pos.2 htop.lt) hk h1
  refine h2.trans (Asymptotics.IsBigO.of_bound 1 ?_)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    abs_of_pos (Real.exp_pos _), one_mul]
  refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ?_ ht)
  linarith

/-- **Theorem 7.11 (c)** (Corollary E (c)), the rates. On the cycle `C_g`, `g ≥ 5`, let `w` be a
solution with arbitrary initial lengths. In Hilbert's projective metric, the distance of `w(t)` to
the uniform metric is `O(e^{-γ t})` with `γ = 1 - cos (2π / g)` if `g ≠ 6`, and `O(t e^{-3t/2})` if
`g = 6`. -/
theorem cycle_rate_paper (hG : IsUnicyclic G) (h0 : decorated G = 0) (h5 : 5 ≤ G.girth)
    {w : ℝ → V → V → ℝ} (hw : IsSolution G (simpleWalk G) w) :
    (G.girth ≠ 6 → (fun t => hilbertDist G (w t) fun _ _ => 1) =O[atTop]
      fun t => Real.exp (-(1 - Real.cos (2 * Real.pi / G.girth)) * t)) ∧
    (G.girth = 6 → (fun t => hilbertDist G (w t) fun _ _ => 1) =O[atTop]
      fun t => t * Real.exp (-(3 / 2) * t)) := by
  refine ⟨fun h6 => ?_, fun h6 => hexagon_rate hG h0 h6 hw⟩
  rcases (show G.girth = 5 ∨ 7 ≤ G.girth by omega) with h | h
  · have h1 := pentagon_rate hG h0 h hw
    rw [h, Nat.cast_ofNat]
    exact h1
  · exact large_cycle_rate hG h0 h hw

end assembly

end LLYFlow
