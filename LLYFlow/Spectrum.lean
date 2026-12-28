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
-/
module

public import LLYFlow.Cycles
public import LLYFlow.Rates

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

end LLYFlow
