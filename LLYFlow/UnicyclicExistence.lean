/-
  Theorem F (Theorem 7.3), parts (i) and (ii). Let `G` be a unicyclic graph of girth `g`, and let
  `k` be the number of its cycle vertices of degree at least three. An Einstein metric exists if and
  only if `(g, k) ≠ (3, 1)`. If also `G ≠ C₃, C₄`, the geodesic Einstein metrics are multiples of a
  single one.

  If there is no nontrivial connected lumpable partition, this is Theorem D. By Lemma 7.2 the other
  graphs are `C₃` and `C₄`, on which the constant lengths are Einstein, and the triangles with trees
  attached at one vertex. There the edge opposite to this vertex has curvature `3/2`, and explicit
  potentials show that the other two edges of the triangle have less in the mean.
-/
module

public import LLYFlow.Flow
public import LLYFlow.Existence
public import LLYFlow.Uniqueness
public import LLYFlow.Unicyclic

@[expose] public section

set_option linter.unusedSectionVars false

namespace LLYFlow

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {x y z : V}

section closure

variable {p w : V → V → ℝ} {κ : ℝ}

/-- `w` is an Einstein metric with constant `κ`, geodesic or not: every edge has the curvature
`κ`. -/
structure IsEinsteinMetric (G : SimpleGraph V) (p w : V → V → ℝ) (κ : ℝ) : Prop where
  symm : ∀ x y, w x y = w y x
  pos : ∀ x y, G.Adj x y → 0 < w x y
  curv : ∀ x y, G.Adj x y → lly G p w x y = κ

theorem IsEinstein.isEinsteinMetric (h : IsEinstein G p w κ) (hconn : G.Preconnected) :
    IsEinsteinMetric G p w κ where
  symm := h.symm
  pos := h.pos
  curv x y e := by
    obtain ⟨h1, h2⟩ := h.edge x y e
    have h3 := isCurv_lly hconn h.symm h.pos p x y
    have h4 : lly G p w x y * pathDist G w x y = κ * w x y := IsLeast.unique h3 h2
    rw [h1] at h4
    exact mul_right_cancel₀ (h.pos x y e).ne' h4

/-- **Lemma 2.8** for Einstein metrics: the distances between the ends of the edges form a geodesic
Einstein metric with the same constant. -/
theorem IsEinsteinMetric.closure (h : IsEinsteinMetric G p w κ) (hconn : G.Preconnected) :
    IsEinstein G p (pathDist G w) κ := by
  have hd := isDist_pathDist hconn h.pos
  have hdd := closure_paper hd h.pos
  have hpos : ∀ x y, G.Adj x y → 0 < pathDist G w x y := fun x y e => hd.pos h.pos e.ne
  have hd' := isDist_pathDist hconn hpos
  have heq : pathDist G (pathDist G w) = pathDist G w := by
    funext x y
    exact le_antisymm (hd'.mono hdd (fun _ _ _ => le_rfl) x y)
      (hdd.mono hd' (fun _ _ _ => le_rfl) x y)
  refine ⟨pathDist_comm hconn h.symm h.pos, hpos, fun x y e => ⟨?_, ?_⟩⟩
  · rw [heq]
  · rw [heq]
    have h1 := isCurv_lly hconn h.symm h.pos p x y
    rw [h.curv x y e] at h1
    exact h1

end closure

section potentials

variable {p w : V → V → ℝ} {κ : ℝ} {f : V → ℝ}

/-- A potential that increases by the length of an edge along the edge bounds its curvature. -/
theorem IsEinstein.le_lap (h : IsEinstein G p w κ) {a b : V} (e : G.Adj a b)
    (hf : Lip (pathDist G w) f) (hab : f b - f a = w a b) :
    κ * w a b ≤ lap p f a - lap p f b := by
  obtain ⟨h1, h2⟩ := h.edge a b e
  have hadm : Admissible (pathDist G w) a b (fun s => f s - f a) := by
    refine ⟨fun u v => ?_, ?_, ?_⟩
    · show |f u - f a - (f v - f a)| ≤ pathDist G w u v
      have h3 : f u - f a - (f v - f a) = f u - f v := by ring
      rw [h3]
      exact hf u v
    · show f a - f a = 0
      exact sub_self _
    · show f b - f a = pathDist G w a b
      rw [h1]
      exact hab
  have h3 : κ * w a b ≤ lap p (fun s => f s - f a) a - lap p (fun s => f s - f a) b :=
    h2.2 ⟨_, hadm, rfl⟩
  rw [lap_sub_const, lap_sub_const] at h3
  exact h3

/-- For every edge there is a potential for which this bound is an equality. -/
theorem IsEinstein.exists_potential (h : IsEinstein G p w κ) {a b : V} (e : G.Adj a b) :
    ∃ f : V → ℝ, Lip (pathDist G w) f ∧ f a = 0 ∧ f b = w a b ∧
      lap p f a - lap p f b = κ * w a b := by
  obtain ⟨h1, ⟨f, ⟨hf, hfa, hfb⟩, hk⟩, -⟩ := h.edge a b e
  exact ⟨f, hf, hfa, hfb.trans h1, hk⟩

variable [DecidableRel G.Adj]

/-- The Laplacian of the simple random walk, with two neighbours written separately. -/
theorem lap_split (hxy : G.Adj x y) (hxz : G.Adj x z) (hyz : y ≠ z) :
    ∃ R : Finset V, (∀ v, v ∈ R ↔ G.Adj x v ∧ v ≠ y ∧ v ≠ z) ∧ ∀ f : V → ℝ,
      lap (simpleWalk G) f x =
        ((f y - f x) + (f z - f x) + ∑ r ∈ R, (f r - f x)) / G.degree x := by
  classical
  have hy : y ∈ G.neighborFinset x := by
    rw [SimpleGraph.mem_neighborFinset]
    exact hxy
  have hz : z ∈ (G.neighborFinset x).erase y := by
    rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset]
    exact ⟨hyz.symm, hxz⟩
  refine ⟨((G.neighborFinset x).erase y).erase z, fun v => ?_, fun f => ?_⟩
  · rw [Finset.mem_erase, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
    exact ⟨fun h => ⟨h.2.2, h.2.1, h.1⟩, fun h => ⟨h.2.2, h.2.1, h.1⟩⟩
  · have h1 : ∑ r ∈ G.neighborFinset x, (f r - f x) = (f y - f x) + (f z - f x) +
        ∑ r ∈ ((G.neighborFinset x).erase y).erase z, (f r - f x) := by
      rw [← Finset.add_sum_erase _ _ hy, ← Finset.add_sum_erase _ _ hz, add_assoc]
    rw [lap_simpleWalk f x (G.neighborFinset x) fun v => by rw [SimpleGraph.mem_neighborFinset], h1,
      SimpleGraph.card_neighborFinset_eq_degree]

end potentials

section constant

variable [DecidableRel G.Adj]

/-- Potentials with the values `0` and `1` are admissible if all edges have length one. -/
theorem edgeLip_one {F : V → ℝ} (h : ∀ v, F v = 0 ∨ F v = 1) :
    EdgeLip G (fun _ _ => 1) F := fun u v _ => by
  show |F u - F v| ≤ 1
  rcases h u with hu | hu <;> rcases h v with hv | hv <;> rw [hu, hv] <;> norm_num

/-- An edge `a b` of a triangle `a b c`, where `a` and `b` have degree two, for constant lengths. -/
theorem edgeEinstein_triangle (hconn : G.Preconnected) {a b c : V}
    (ha : ∀ v, G.Adj a v ↔ v = b ∨ v = c) (hb : ∀ v, G.Adj b v ↔ v = a ∨ v = c) :
    EdgeEinstein G (fun _ _ => 1) (simpleWalk G) (3 / 2) a b := by
  classical
  have e : G.Adj a b := (ha b).2 (Or.inl rfl)
  have hac : G.Adj a c := (ha c).2 (Or.inr rfl)
  have hbc : G.Adj b c := (hb c).2 (Or.inr rfl)
  have hval : ∀ f : V → ℝ, lap (simpleWalk G) f a - lap (simpleWalk G) f b =
      3 / 2 * (f b - f a) := fun f => by
    rw [lap_two f ha hbc.ne, lap_two f hb hac.ne]
    ring
  obtain ⟨F, hFb, hF⟩ : ∃ F : V → ℝ, F b = 1 ∧ ∀ v, v ≠ b → F v = 0 :=
    ⟨fun v => if v = b then 1 else 0, by simp, fun v hv => by simp [hv]⟩
  have h01 : ∀ v, F v = 0 ∨ F v = 1 := fun v => by
    by_cases hv : v = b
    · rw [hv]
      exact Or.inr hFb
    · exact Or.inl (hF v hv)
  refine edgeEinstein_of hconn (fun _ _ _ => one_pos) e (edgeLip_one h01) (hF a e.ne) hFb ?_
    fun f _ h1 h2 => ?_
  · show lap (simpleWalk G) F a - lap (simpleWalk G) F b = 3 / 2 * 1
    rw [hval F, hFb, hF a e.ne, sub_zero]
  · have h3 : f b = 1 := h2
    show 3 / 2 * 1 ≤ lap (simpleWalk G) f a - lap (simpleWalk G) f b
    rw [hval f, h1, h3, sub_zero]

/-- An edge `a b` of a cycle `a b c d`, where `a` and `b` have degree two, for constant lengths. -/
theorem edgeEinstein_square (hconn : G.Preconnected) {a b c d : V} (hac : a ≠ c) (hbd : b ≠ d)
    (ha : ∀ v, G.Adj a v ↔ v = b ∨ v = d) (hb : ∀ v, G.Adj b v ↔ v = a ∨ v = c)
    (hcd : G.Adj c d) : EdgeEinstein G (fun _ _ => 1) (simpleWalk G) 1 a b := by
  classical
  have e : G.Adj a b := (ha b).2 (Or.inl rfl)
  have hval : ∀ f : V → ℝ, lap (simpleWalk G) f a - lap (simpleWalk G) f b =
      (3 * (f b - f a) + f d - f c) / 2 := fun f => by
    rw [lap_two f ha hbd, lap_two f hb hac]
    ring
  obtain ⟨F, hFb, hFc, hF⟩ : ∃ F : V → ℝ, F b = 1 ∧ F c = 1 ∧ ∀ v, v ≠ b → v ≠ c → F v = 0 :=
    ⟨fun v => if v = b then 1 else if v = c then 1 else 0, by simp, by simp,
      fun v h1 h2 => by simp [h1, h2]⟩
  have hFa : F a = 0 := hF a e.ne hac
  have hFd : F d = 0 := hF d hbd.symm hcd.ne'
  have h01 : ∀ v, F v = 0 ∨ F v = 1 := fun v => by
    by_cases h1 : v = b
    · rw [h1]
      exact Or.inr hFb
    · by_cases h2 : v = c
      · rw [h2]
        exact Or.inr hFc
      · exact Or.inl (hF v h1 h2)
  refine edgeEinstein_of hconn (fun _ _ _ => one_pos) e (edgeLip_one h01) hFa hFb ?_
    fun f hf h1 h2 => ?_
  · show lap (simpleWalk G) F a - lap (simpleWalk G) F b = 1 * 1
    rw [hval F, hFa, hFb, hFc, hFd]
    norm_num
  · have h3 : f b = 1 := h2
    have h4 : |f c - f d| ≤ 1 := Lip.edge (fun _ _ _ => one_pos) hf hcd
    have h5 := (abs_le.1 h4).2
    show 1 * 1 ≤ lap (simpleWalk G) f a - lap (simpleWalk G) f b
    rw [hval f, h1, h3]
    linarith

/-- The constant lengths on `C₃` are Einstein. -/
theorem isEinstein_triangle (hG : G.Connected) (hx : ∀ v, G.Adj x v ↔ v = y ∨ v = z)
    (hy : ∀ v, G.Adj y v ↔ v = x ∨ v = z) (hz : ∀ v, G.Adj z v ↔ v = x ∨ v = y) :
    IsEinstein G (simpleWalk G) (fun _ _ => 1) (3 / 2) := by
  have hconn := hG.preconnected
  have hall : ∀ v, v = x ∨ v = y ∨ v = z := fun v => by
    refine forall_of_closed hG (x := x) (S := fun v => v = x ∨ v = y ∨ v = z) (Or.inl rfl)
      (fun a b ha e => ?_) v
    show b = x ∨ b = y ∨ b = z
    rcases ha with h | h | h
    · rw [h] at e
      exact Or.inr ((hx b).1 e)
    · rw [h] at e
      rcases (hy b).1 e with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inr h1)
    · rw [h] at e
      rcases (hz b).1 e with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
  have hx' : ∀ v, G.Adj x v ↔ v = z ∨ v = y := fun v => (hx v).trans or_comm
  have hy' : ∀ v, G.Adj y v ↔ v = z ∨ v = x := fun v => (hy v).trans or_comm
  have hz' : ∀ v, G.Adj z v ↔ v = y ∨ v = x := fun v => (hz v).trans or_comm
  refine ⟨fun _ _ => rfl, fun _ _ _ => one_pos, fun u v e => ?_⟩
  rcases hall u with h | h | h
  · rw [h] at e ⊢
    rcases (hx v).1 e with h1 | h1
    · rw [h1]
      exact edgeEinstein_triangle hconn hx hy
    · rw [h1]
      exact edgeEinstein_triangle hconn hx' hz
  · rw [h] at e ⊢
    rcases (hy v).1 e with h1 | h1
    · rw [h1]
      exact edgeEinstein_triangle hconn hy hx
    · rw [h1]
      exact edgeEinstein_triangle hconn hy' hz'
  · rw [h] at e ⊢
    rcases (hz v).1 e with h1 | h1
    · rw [h1]
      exact edgeEinstein_triangle hconn hz hx'
    · rw [h1]
      exact edgeEinstein_triangle hconn hz' hy'

/-- The constant lengths on `C₄` are Einstein. -/
theorem isEinstein_square (hG : G.Connected) {a b c d : V} (hac : a ≠ c) (hbd : b ≠ d)
    (ha : ∀ v, G.Adj a v ↔ v = b ∨ v = d) (hb : ∀ v, G.Adj b v ↔ v = a ∨ v = c)
    (hc : ∀ v, G.Adj c v ↔ v = b ∨ v = d) (hd : ∀ v, G.Adj d v ↔ v = a ∨ v = c) :
    IsEinstein G (simpleWalk G) (fun _ _ => 1) 1 := by
  have hconn := hG.preconnected
  have hab : G.Adj a b := (ha b).2 (Or.inl rfl)
  have had : G.Adj a d := (ha d).2 (Or.inr rfl)
  have hcb : G.Adj c b := (hc b).2 (Or.inl rfl)
  have hcd : G.Adj c d := (hc d).2 (Or.inr rfl)
  have ha' : ∀ v, G.Adj a v ↔ v = d ∨ v = b := fun v => (ha v).trans or_comm
  have hb' : ∀ v, G.Adj b v ↔ v = c ∨ v = a := fun v => (hb v).trans or_comm
  have hc' : ∀ v, G.Adj c v ↔ v = d ∨ v = b := fun v => (hc v).trans or_comm
  have hd' : ∀ v, G.Adj d v ↔ v = c ∨ v = a := fun v => (hd v).trans or_comm
  refine ⟨fun _ _ => rfl, fun _ _ _ => one_pos, fun u v e => ?_⟩
  rcases mem_square hG ha hb hc hd u with h | h | h | h
  · rw [h] at e ⊢
    rcases (ha v).1 e with h1 | h1
    · rw [h1]
      exact edgeEinstein_square hconn hac hbd ha hb hcd
    · rw [h1]
      exact edgeEinstein_square hconn hac hbd.symm ha' hd hcb
  · rw [h] at e ⊢
    rcases (hb v).1 e with h1 | h1
    · rw [h1]
      exact edgeEinstein_square hconn hbd hac hb ha hcd.symm
    · rw [h1]
      exact edgeEinstein_square hconn hbd hac.symm hb' hc had.symm
  · rw [h] at e ⊢
    rcases (hc v).1 e with h1 | h1
    · rw [h1]
      exact edgeEinstein_square hconn hac.symm hbd hc hb' had
    · rw [h1]
      exact edgeEinstein_square hconn hac.symm hbd.symm hc' hd' hab
  · rw [h] at e ⊢
    rcases (hd v).1 e with h1 | h1
    · rw [h1]
      exact edgeEinstein_square hconn hbd.symm hac hd ha' hcb.symm
    · rw [h1]
      exact edgeEinstein_square hconn hbd.symm hac.symm hd' hc' hab.symm

end constant

section obstruction

variable [DecidableRel G.Adj] {w : V → V → ℝ} {κ : ℝ}

/-- An upper bound for the curvature of the edge `x z` of a triangle `x y z` in which `x` and `y`
have degree two. The potential is `w x z ∓ d(z, ·)`, with the minus sign at `x` and `y`. -/
theorem curv_le_of_two (h : IsEinstein G (simpleWalk G) w κ) (hconn : G.Preconnected)
    (hx : ∀ v, G.Adj x v ↔ v = y ∨ v = z) (hy : ∀ v, G.Adj y v ↔ v = x ∨ v = z) :
    κ * w x z ≤ w x z - w y z / 2 + (w x z + w y z) / G.degree z := by
  classical
  have hxy : G.Adj x y := (hx y).2 (Or.inl rfl)
  have hxz : G.Adj x z := (hx z).2 (Or.inr rfl)
  have hyz : G.Adj y z := (hy z).2 (Or.inr rfl)
  have hdist := isDist_pathDist hconn h.pos
  have hd : ∀ a b, G.Adj a b → pathDist G w a b = w a b := fun a b e => (h.edge a b e).1
  have hcomm := pathDist_comm hconn h.symm h.pos
  obtain ⟨F, hFx, hFy, hF⟩ : ∃ F : V → ℝ, F x = 0 ∧ F y = w x z - w y z ∧
      ∀ v, v ≠ x → v ≠ y → F v = w x z + pathDist G w z v :=
    ⟨fun v => if v = x then 0 else if v = y then w x z - w y z else w x z + pathDist G w z v,
      by simp, by simp [hxy.ne'], fun v h1 h2 => by simp [h1, h2]⟩
  have hFz : F z = w x z := by rw [hF z hxz.ne' hyz.ne', hdist.self h.pos, add_zero]
  -- the triangle is geodesic
  have ht1 : w x z ≤ w x y + w y z := by
    have h1 := pathDist_triangle hconn h.pos x y z
    rw [hd x z hxz, hd x y hxy, hd y z hyz] at h1
    exact h1
  have ht2 : w y z ≤ w x y + w x z := by
    have h1 := pathDist_triangle hconn h.pos y x z
    rw [hd y z hyz, hd y x hxy.symm, hd x z hxz, h.symm y x] at h1
    exact h1
  have hkey : ∀ u v, G.Adj u v → (u = x ∨ u = y) → |F u - F v| ≤ w u v := fun u v e hu => by
    rcases hu with hu | hu
    · rw [hu] at e ⊢
      rcases (hx v).1 e with hv | hv
      · rw [hv, hFx, hFy]
        exact abs_le.2 ⟨by linarith, by linarith⟩
      · rw [hv, hFx, hFz, zero_sub, abs_neg, abs_of_pos (h.pos x z hxz)]
    · rw [hu] at e ⊢
      rcases (hy v).1 e with hv | hv
      · rw [hv, hFy, hFx, h.symm y x]
        exact abs_le.2 ⟨by linarith, by linarith⟩
      · have h1 : w x z - w y z - w x z = -w y z := by ring
        rw [hv, hFy, hFz, h1, abs_neg, abs_of_pos (h.pos y z hyz)]
  have hFL : EdgeLip G w F := fun u v e => by
    by_cases hu : u = x ∨ u = y
    · exact hkey u v e hu
    · by_cases hv : v = x ∨ v = y
      · rw [abs_sub_comm, h.symm u v]
        exact hkey v u e.symm hv
      · rw [not_or] at hu hv
        have h1 : w x z + pathDist G w z u - (w x z + pathDist G w z v) =
            pathDist G w z u - pathDist G w z v := by ring
        have h2 := pathDist_triangle hconn h.pos z u v
        have h3 := pathDist_triangle hconn h.pos z v u
        have h4 := hd u v e
        rw [hcomm v u] at h3
        rw [hF u hu.1 hu.2, hF v hv.1 hv.2, h1]
        exact abs_le.2 ⟨by linarith, by linarith⟩
  have h1 := h.le_lap hxz (hFL.lip hconn) (by rw [hFz, hFx, sub_zero])
  obtain ⟨R, hR, hlap⟩ := lap_split hxz.symm hyz.symm hxy.ne
  rw [lap_two F hx hyz.ne, hlap F, hFx, hFy, hFz] at h1
  have h2 : 0 ≤ ∑ r ∈ R, (F r - w x z) := Finset.sum_nonneg fun r hr => by
    obtain ⟨-, h4, h5⟩ := (hR r).1 hr
    have h6 := hdist.nonneg h.pos z r
    rw [hF r h4 h5]
    linarith
  -- the other neighbours of `z` only lower the bound
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (w x z + w y z) / G.degree z := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = (∑ r ∈ R, (F r - w x z)) / G.degree z := ⟨_, rfl⟩
  have h3 : (0 - w x z + (w x z - w y z - w x z) + ∑ r ∈ R, (F r - w x z)) / (G.degree z : ℝ) =
      u - t := by
    rw [ht, hu]
    ring
  have h4 : 0 ≤ u := by
    rw [hu]
    exact div_nonneg h2 (Nat.cast_nonneg _)
  rw [h3] at h1
  rw [← ht]
  linarith

/-- A triangle with trees attached at exactly one vertex has no geodesic Einstein metric. -/
theorem not_isEinstein_of_two (hconn : G.Preconnected) (hx : ∀ v, G.Adj x v ↔ v = y ∨ v = z)
    (hy : ∀ v, G.Adj y v ↔ v = x ∨ v = z) (hz : 3 ≤ G.degree z) :
    ¬IsEinstein G (simpleWalk G) w κ := fun h => by
  classical
  have hxy : G.Adj x y := (hx y).2 (Or.inl rfl)
  have hxz : G.Adj x z := (hx z).2 (Or.inr rfl)
  have hyz : G.Adj y z := (hy z).2 (Or.inr rfl)
  have ha := h.pos x z hxz
  have hb := h.pos y z hyz
  have hc := h.pos x y hxy
  -- the edge `x y` has curvature `3/2`
  obtain ⟨f, -, hfx, hfy, hk⟩ := h.exists_potential hxy
  rw [lap_two f hx hyz.ne, lap_two f hy hxz.ne, hfx, hfy] at hk
  have hκ : κ = 3 / 2 := by
    refine mul_right_cancel₀ hc.ne' ?_
    linarith
  -- the other two have less in the mean
  have h1 := curv_le_of_two h hconn hx hy
  have h2 := curv_le_of_two h hconn hy hx
  have hD : (3 : ℝ) ≤ G.degree z := by exact_mod_cast hz
  have h3 : (w x z + w y z) / (G.degree z : ℝ) ≤ (w x z + w y z) / 3 :=
    div_le_div_of_nonneg_left (add_pos ha hb).le (by norm_num) hD
  rw [add_comm (w y z) (w x z)] at h2
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (w x z + w y z) / G.degree z := ⟨_, rfl⟩
  rw [hκ, ← ht] at h1 h2
  rw [← ht] at h3
  linarith

end obstruction

section theoremF

variable [DecidableRel G.Adj]

/-- **Lemma 7.2.** If the simple random walk of a tree or a unicyclic graph has a nontrivial
connected lumpable partition, then the graph is `C₄`, or it has girth three and `k ≤ 1`. -/
theorem lumpable_unicyclic_paper (hG : G.Connected) (hcard : Nat.card G.edgeSet ≤ Nat.card V)
    (h : ∃ s : Setoid V, IsNontrivialLumpable G (simpleWalk G) s) :
    G.girth = 3 ∧ decorated G ≤ 1 ∨ G.girth = 4 ∧ decorated G = 0 := by
  rcases lumpable_cases hG hcard h with ⟨x, y, z, hx, hy⟩ | ⟨a, b, c, d, hac, hbd, ha, hb, hc, hd⟩
  · have hyz : G.Adj y z := (hy z).2 (Or.inr rfl)
    exact Or.inl ⟨girth_of_triangle ((hx y).2 (Or.inl rfl)) ((hx z).2 (Or.inr rfl)) hyz.symm,
      (decorated_of_two hG hcard hx hy).1⟩
  · exact Or.inr ⟨girth_eq_four hG hac hbd ha hb hc hd, decorated_of_four hG hac hbd ha hb hc hd⟩

/-- **Theorem F (i)** (Theorem 7.3 (i)). A unicyclic graph of girth `g` with `k` cycle vertices of
degree at least three carries an Einstein metric, geodesic or not, if and only if
`(g, k) ≠ (3, 1)`. -/
theorem unicyclic_exists_iff_paper (hG : IsUnicyclic G) :
    (∃ (w : V → V → ℝ) (κ : ℝ), IsEinsteinMetric G (simpleWalk G) w κ) ↔
      ¬(G.girth = 3 ∧ decorated G = 1) := by
  have hconn := hG.connected.preconnected
  constructor
  · rintro ⟨w, κ, h⟩ ⟨hg, hk⟩
    obtain ⟨x, y, z, hx, hy, hz⟩ := exists_of_three_one hG hg hk
    exact not_isEinstein_of_two hconn hx hy hz (h.closure hconn)
  · intro hne
    obtain ⟨w, κ, h⟩ : ∃ (w : V → V → ℝ) (κ : ℝ), IsEinstein G (simpleWalk G) w κ := by
      by_cases hl : ∃ s : Setoid V, IsNontrivialLumpable G (simpleWalk G) s
      · rcases lumpable_cases hG.connected hG.card.le hl with
          ⟨x, y, z, hx, hy⟩ | ⟨a, b, c, d, hac, hbd, ha, hb, hc, hd⟩
        · -- the third vertex of the triangle has degree two as well
          have hxy : G.Adj x y := (hx y).2 (Or.inl rfl)
          have hxz : G.Adj x z := (hx z).2 (Or.inr rfl)
          have hyz : G.Adj y z := (hy z).2 (Or.inr rfl)
          have h1 := two_le_degree hxz.symm hyz.symm hxy.ne
          have h2 : ¬3 ≤ G.degree z := fun h2 => hne ⟨girth_of_triangle hxy hxz hyz.symm,
            (decorated_of_two hG.connected hG.card.le hx hy).2 h2⟩
          exact ⟨_, _, isEinstein_triangle hG.connected hx hy
            (adj_iff_of_degree_two (by omega) hxz.symm hyz.symm hxy.ne)⟩
        · exact ⟨_, _, isEinstein_square hG.connected hac hbd ha hb hc hd⟩
      · exact einstein_exists_paper hG.connected hG.exists_adj hl
    exact ⟨w, κ, h.isEinsteinMetric hconn⟩

/-- **Theorem F (ii)** (Theorem 7.3 (ii)). If `(g, k) ≠ (3, 1)` and the unicyclic graph is not `C₃`
or `C₄`, that is, `(g, k)` is not `(3, 0)` or `(4, 0)`, then there is a geodesic Einstein metric,
and all others are positive multiples of it. -/
theorem unicyclic_unique_paper (hG : IsUnicyclic G) (h3 : ¬(G.girth = 3 ∧ decorated G ≤ 1))
    (h4 : ¬(G.girth = 4 ∧ decorated G = 0)) :
    ∃ (w : V → V → ℝ) (κ : ℝ), IsEinstein G (simpleWalk G) w κ ∧
      ∀ (v : V → V → ℝ) (κ' : ℝ), IsEinstein G (simpleWalk G) v κ' →
        κ' = κ ∧ ∃ c : ℝ, 0 < c ∧ ∀ x y, G.Adj x y → v x y = c * w x y := by
  classical
  have hno : ¬∃ s : Setoid V, IsNontrivialLumpable G (simpleWalk G) s := fun hl =>
    (lumpable_unicyclic_paper hG.connected hG.card.le hl).elim h3 h4
  have h1 : G.edgeFinset.card = Fintype.card V := SimpleGraph.edgeFinset_card.trans
    (Nat.card_eq_fintype_card.symm.trans (hG.card.trans Nat.card_eq_fintype_card))
  have h2 := hG.three_le_card
  obtain ⟨w, κ, hw⟩ := einstein_exists_paper hG.connected hG.exists_adj hno
  exact ⟨w, κ, hw, fun v κ' hv =>
    einstein_unique_sparse_paper hG.connected hG.exists_adj hno (by omega) hv hw⟩

end theoremF

end LLYFlow
