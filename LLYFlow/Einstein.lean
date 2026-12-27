/-
  Geodesic Einstein metrics are the positive geodesic eigenvectors of the transport map: if
  `T w = ρ w` on the edges, the constant is `κ = 2 (1 - ρ)`, and conversely.
-/
module

public import LLYFlow.TransportMap

@[expose] public section

set_option linter.unusedSectionVars false

namespace LLYFlow

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {p w : V → V → ℝ} {κ : ℝ} {x y : V}

/-- `w` is a geodesic Einstein metric with constant `κ`: every edge is a shortest path between its
ends, and `𝒦(x, y) = κ w(x, y)` on every edge. -/
structure IsEinstein (G : SimpleGraph V) (p w : V → V → ℝ) (κ : ℝ) : Prop where
  symm : ∀ x y, w x y = w y x
  pos : ∀ x y, G.Adj x y → 0 < w x y
  edge : ∀ x y, G.Adj x y → EdgeEinstein G w p κ x y

section distance

theorem pathDist_self (hw : ∀ x y, G.Adj x y → 0 < w x y) (x : V) : pathDist G w x x = 0 := by
  have : Nonempty (G.Walk x x) := ⟨SimpleGraph.Walk.nil⟩
  refine le_antisymm ?_ ?_
  · have h := pathDist_le hw (SimpleGraph.Walk.nil : G.Walk x x)
    rwa [len_nil] at h
  · show 0 ≤ ⨅ q : G.Walk x x, len w q
    exact le_ciInf fun q => len_nonneg hw q

theorem pathDist_triangle (hconn : G.Preconnected) (hw : ∀ x y, G.Adj x y → 0 < w x y)
    (x y z : V) : pathDist G w x z ≤ pathDist G w x y + pathDist G w y z := by
  have h1 : ∀ q₁ : G.Walk x y, pathDist G w x z - len w q₁ ≤ pathDist G w y z := fun q₁ => by
    have : Nonempty (G.Walk y z) := hconn y z
    show pathDist G w x z - len w q₁ ≤ ⨅ q : G.Walk y z, len w q
    refine le_ciInf fun q₂ => ?_
    have h2 := pathDist_le hw (q₁.append q₂)
    rw [len_append] at h2
    linarith
  have h3 : pathDist G w x z - pathDist G w y z ≤ pathDist G w x y := by
    have : Nonempty (G.Walk x y) := hconn x y
    show pathDist G w x z - pathDist G w y z ≤ ⨅ q : G.Walk x y, len w q
    refine le_ciInf fun q₁ => ?_
    have h2 := h1 q₁
    linarith
  linarith

/-- The minimum in the limit-free formula (2.4) is attained. -/
theorem exists_isCurv {d : V → V → ℝ} (hself : ∀ a, d a a = 0) (hsymm : ∀ a b, d a b = d b a)
    (htri : ∀ a b c, d a c ≤ d a b + d b c) (p : V → V → ℝ) (x y : V) :
    ∃ k, IsCurv d p x y k := by
  obtain ⟨A, hA⟩ : ∃ A : Set (V → ℝ), ∀ f, f ∈ A ↔ Admissible d x y f :=
    ⟨{f | Admissible d x y f}, fun _ => Iff.rfl⟩
  have hne : A.Nonempty := by
    refine ⟨fun s => d x s, (hA _).2 ⟨fun a b => ?_, hself x, rfl⟩⟩
    show |d x a - d x b| ≤ d a b
    have h1 := htri x b a
    have h2 := htri x a b
    rw [hsymm b a] at h1
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hcl : IsClosed A := by
    have h : A = (⋂ a, ⋂ b, {f : V → ℝ | |f a - f b| ≤ d a b}) ∩
        ({f : V → ℝ | f x = 0} ∩ {f : V → ℝ | f y = d x y}) := by
      ext f
      rw [hA]
      simp only [Admissible, Lip, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    rw [h]
    refine IsClosed.inter (isClosed_iInter fun a => isClosed_iInter fun b => ?_)
      (IsClosed.inter ?_ ?_)
    · exact isClosed_le ((continuous_apply a).sub (continuous_apply b)).abs continuous_const
    · exact isClosed_eq (continuous_apply x) continuous_const
    · exact isClosed_eq (continuous_apply y) continuous_const
  have hcpt : IsCompact A := by
    refine (isCompact_univ_pi fun s => isCompact_Icc (a := -d x s) (b := d x s)).of_isClosed_subset
      hcl fun f hf => Set.mem_univ_pi.2 fun s => abs_le.1 ?_
    obtain ⟨h1, h2, -⟩ := (hA f).1 hf
    have h3 := h1 x s
    rwa [h2, zero_sub, abs_neg] at h3
  have hcont : Continuous fun f : V → ℝ => lap p f x - lap p f y := by
    unfold lap
    fun_prop
  obtain ⟨f, hf, hmin⟩ := hcpt.exists_isMinOn hne hcont.continuousOn
  refine ⟨lap p f x - lap p f y, ⟨f, (hA f).1 hf, rfl⟩, ?_⟩
  rintro _ ⟨g, hg, rfl⟩
  exact isMinOn_iff.1 hmin g ((hA g).2 hg)

end distance

/-- `T_w(x, y) = d_w(x, y) - 𝒦(x, y) / 2`. -/
theorem transMap_eq (hp : IsKernel p) (hconn : G.Preconnected) (hs : ∀ x y, w x y = w y x)
    (hw : ∀ x y, G.Adj x y → 0 < w x y) {k : ℝ} (hk : IsCurv (pathDist G w) p x y k) :
    transMap G p w x y = pathDist G w x y - 1 / 2 * k := by
  have h := idleness_paper (h := 1 / 2) hp (pathDist_self hw) (pathDist_comm hconn hs hw)
    (pathDist_triangle hconn hw) (by norm_num) (by norm_num) hk
  have hset : {f | Lip (pathDist G w) f} = {f | EdgeLip G w f} := Set.ext fun f =>
    ⟨fun hf a b e => Lip.edge hw hf e, fun hf => EdgeLip.lip hconn hf⟩
  rw [hset] at h
  show sSup ((fun f => mean p (1 / 2) f y - mean p (1 / 2) f x) '' {f | EdgeLip G w f}) = _
  exact h.csSup_eq

/-- An Einstein metric is an eigenvector of the transport map. -/
theorem IsEinstein.transMap_eq (h : IsEinstein G p w κ) (hp : IsKernel p) (hconn : G.Preconnected)
    (e : G.Adj x y) : transMap G p w x y = (1 - κ / 2) * w x y := by
  obtain ⟨h1, h2⟩ := h.edge x y e
  rw [LLYFlow.transMap_eq hp hconn h.symm h.pos h2, h1]
  ring

/-- A positive geodesic eigenvector of the transport map is an Einstein metric. -/
theorem isEinstein_of_transMap (hp : IsKernel p) (hconn : G.Preconnected)
    (hs : ∀ x y, w x y = w y x) (hw : ∀ x y, G.Adj x y → 0 < w x y)
    (hgeo : ∀ x y, G.Adj x y → ∀ q : G.Walk x y, w x y ≤ len w q) {ρ : ℝ}
    (hT : ∀ x y, G.Adj x y → transMap G p w x y = ρ * w x y) :
    IsEinstein G p w (2 * (1 - ρ)) where
  symm := hs
  pos := hw
  edge x y e := by
    have h1 : pathDist G w x y = w x y := by
      refine le_antisymm (pathDist_le_edge hw e) ?_
      have : Nonempty (G.Walk x y) := hconn x y
      show w x y ≤ ⨅ q : G.Walk x y, len w q
      exact le_ciInf fun q => hgeo x y e q
    obtain ⟨k, hk⟩ := exists_isCurv (pathDist_self hw) (pathDist_comm hconn hs hw)
      (pathDist_triangle hconn hw) p x y
    have h2 := transMap_eq hp hconn hs hw hk
    rw [hT x y e, h1] at h2
    have h3 : 2 * (1 - ρ) * w x y = k := by linarith
    refine ⟨h1, ?_⟩
    rw [h3]
    exact hk

/-- The simple random walk on a connected graph with an edge. -/
theorem isKernel_of_connected [DecidableRel G.Adj] (hG : G.Connected) (hE : ∃ x y, G.Adj x y) :
    IsKernel (simpleWalk G) := by
  obtain ⟨x, y, e⟩ := hE
  have : Nontrivial V := ⟨⟨x, y, e.ne⟩⟩
  exact isKernel_simpleWalk fun v => hG.preconnected.degree_pos_of_nontrivial v

end LLYFlow
