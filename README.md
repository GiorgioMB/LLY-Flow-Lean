# LLY-Flow-Lean

A Lean 4 formalization of Theorems A to D, Corollary E and Theorem F of

> Giorgio Micaletto. *The Lin–Lu–Yau Ricci flow without surgery: order, convergence, and Einstein metrics on quotient graphs.* 2026.

Theorem G of the paper is not formalized yet; see [Not formalized](#not-formalized).

It has no `sorry` and declares no axioms. CI builds it and checks that the theorems below depend only on
`propext`, `Classical.choice`, and `Quot.sound`.

**To compare the formalization with the paper, start with [`LLYFlow/Theorems.lean`](LLYFlow/Theorems.lean).** It
states Theorems A to D, Corollary E and Theorem F in the form of Section 1.3 of the paper, with one Lean theorem for
each and two for Theorem A, and it lists the definitions that a reader has to check.

```bash
lake exe cache get
lake build
```

## Results

| Paper | Lean | File |
|---|---|---|
| Theorems A to D, Corollary E and Theorem F, in the form of Section 1.3 | `theoremA`, `theoremA_general` (the other flows), `theoremB`, `theoremC`, `theoremD`, `corollaryE`, `theoremF` | `Theorems.lean` |
| Formula (2.1): the distance is Lipschitz in the lengths, with the constant `n - 1` | `pathDist_lipschitz_paper` | `FinitePlans.lean` |
| Lemma 2.1: `W₁ = d - h 𝒦` for idleness `1 - h ≥ 1/2` | `idleness_W1_paper`; for the dual problem `idleness_paper`, the lower bound `idleness_le_W1_paper` | `Duality.lean`, `LimitFree.lean` |
| The curvature `lly` is the limit that defines the Lin–Lu–Yau curvature | `lly_tendsto_paper`, `lly_eq_ollivier_paper` | `Duality.lean` |
| Section 2.2: the transport map is the transport distance, `T_w(x, y) = W₁(μ_x, μ_y)` for idleness `1/2`, also for lengths that may be zero | `transMap_eq_W1_paper` | `Duality.lean` |
| Lemma 2.3 (i): the transport map is a minimum of finitely many linear functions, with rational coefficients if the probabilities are rational; it is Lipschitz with the constant `n - 1` | `transMap_minimum_paper`, `transMap_lipschitz_paper`; for positive lengths `transMap_linear_paper` | `FinitePlans.lean` |
| Lemma 2.3 (i): the transport map is monotone, superadditive and positively homogeneous, also for lengths that may be zero | `isSuperlinear_transMap`; monotonicity `transport_mono_paper` | `Existence.lean`, `LimitFree.lean` |
| Lemma 2.3 (ii) | `transport_cone_paper` | `LimitFree.lean` |
| Lemma 2.4 (i), (ii): the Lipschitz constant `4 (n - 1)` of `κ_w d_w`, and the lower bounds | `curvature_lipschitz_paper`, `curvature_lower_paper`; for the simple random walk `curvature_lower_simple_paper` | `FinitePlans.lean` |
| Lemma 2.6 (superadditivity) | `superadditive_paper` | `LimitFree.lean` |
| Lemma 2.7 (cooperativity) | `cooperativity_paper` | `LimitFree.lean` |
| Section 2.4: for every solution of (1.1), the lengths divided by their sum solve the normalized flow (2.5) | `normalized_of_solution_paper` | `Exponential.lean` |
| Lemma 2.8 (metric closure) | `closure_paper`, `isGeodesic_closure`; for Einstein metrics `IsEinsteinMetric.closure`, `IsEinstein.isEinsteinMetric` | `Distance.lean`, `Shadow.lean`, `UnicyclicExistence.lean` |
| Inequality (3.1), behind Theorem 3.1 | `path_rate_paper` | `LimitFree.lean` |
| Theorem A, existence and uniqueness of the flow on `[0, ∞)` | for the simple random walk `flow_exists_unique_simple_paper`; for every random walk, fixed (`IsKernel.isLipWalk`) or length-dependent, `flow_exists_unique_paper` | `FlowExistence.lean` |
| Theorem A: the ratios `w_e / d_w(x, y)` do not increase | `no_surgery_paper` | `Flow.lean` |
| Theorem A: a shortest path remains one | `no_surgery_geodesic_paper` | `Flow.lean` |
| Theorem A: `κ ≤ 2` and `w_e(t) ≥ e^{-2t} w_e(0)` | `lly_le_two_paper`, `no_surgery_lower_paper` | `Flow.lean` |
| Theorem 3.4, existence and uniqueness for Ollivier's curvature | `flow_exists_unique_ollivier_paper` | `FlowOllivier.lean` |
| Theorem 3.4, existence and uniqueness for the normalized flows | `normalized_exists_unique_paper`, `normalized_exists_unique_ollivier_paper` | `FlowNormalized.lean` |
| Theorem 3.4: the normalized flows keep the total length one | `normalized_total_paper`, `normalized_total_ollivier_paper` | `FlowNormalized.lean` |
| Theorem 3.4, the ratios for the normalized flow and for Ollivier's curvature | `no_surgery_normalized_paper`, `no_surgery_ollivier_paper` | `Flow.lean` |
| Theorem 3.4, the example: transition probabilities proportional to `γ(w_xy)` | `isLipWalk_gammaWalk_paper`; for `γ(r) = r` and `γ(r) = 1 / r` `isLipWalk_gammaWalk_id`, `isLipWalk_gammaWalk_inv` | `FlowWalks.lean` |
| Corollary 3.5 (a), (b): with these random walks an edge meets the exit condition only if it does so from the beginning, and no ratio exceeds its initial value | for the flow (1.1) `gammaWalk_flow_paper`, for the normalized flow `gammaWalk_normalized_paper` | `FlowWalks.lean` |
| Corollary 3.5 (c): in the geodesic cone the modified flow `w' = -κ d` coincides with (1.1) | `modified_flow_paper`, `IsFlow.modified` | `FlowWalks.lean` |
| Proposition 3.3 (discrete time) | `discrete_time_paper`, `discrete_geodesic_paper` | `Discrete.lean` |
| Theorem B (Theorem 4.2), for every fixed random walk | `flow_homogeneous_paper`, `flow_order_paper`, `flow_strict_paper`, `hilbert_antitone_paper`, `thompson_antitone_paper`, `einstein_constant_paper` | `Order.lean` |
| Corollary 4.3 | `hilbert_einstein_paper`; for the largest and the smallest ratio `maxRatio_flow_le` with the solution `IsEinstein.isSolution`; the lower bound for the normalized lengths `normalized_lower_paper` | `Order.lean`, `Exponential.lean` |
| Remark 4.6: Theorems B, C and D for Ollivier's curvature with idleness at least `1/2` | `ollivier_eq_paper`, `ollivier_of_solution_paper`, `solution_of_ollivier_paper`, `ollivier_einstein_paper`, `ollivier_homogeneous_paper`, `ollivier_order_paper`, `ollivier_strict_paper`, `ollivier_hilbert_paper`, `ollivier_thompson_paper`, `ollivier_hilbert_einstein_paper`, `ollivier_converges_paper`, `ollivier_geodesic_converges_paper`, `ollivier_curvature_converges_paper`, `ollivier_degenerates_paper`, `ollivier_collapse_paper`, `ollivier_attraction_paper`, `ollivier_rate_paper` | `Ollivier.lean` |
| Lemma 5.1 (recurrent trajectories), for an abstract map in place of `T` | `IsTraj.proportional`; a geodesic solution of (1.1) solves (4.1) by `IsSolution.isTraj` | `ConeFlow.lean`, `Order.lean` |
| Lemma 5.2 (accumulation points) | `accumulation_paper`; for an abstract map in place of `T` `Returns.self`, `IsTraj.eigen`; a geodesic eigenvector of `T` is an Einstein metric by `isEinstein_of_edgeMap` | `Exponential.lean`, `ConeFlow.lean`, `Dichotomy.lean` |
| Lemma 5.3 (shadowing), with a different factor | `exists_shadow`, `exists_excess_le` | `Convergence.lean` |
| Theorem C (Theorem 5.4), for every fixed random walk | `flow_converges_paper`, `flow_degenerates_paper`; for geodesic initial lengths `geodesic_converges`, and with the bound for the distance of the limit to an Einstein metric `flow_converges_dist_paper` | `Convergence.lean`, `Dichotomy.lean` |
| Corollary 5.5 (a dynamical existence criterion), for every fixed random walk | `einstein_iff_trajectory_paper` | `Exponential.lean` |
| Lemma 6.1 (zeros of the transport map) | `isNontrivialLumpable_zeroGraph` | `Lumpable.lean` |
| Theorem D(i), existence of an Einstein metric | `einstein_exists_paper`; for every fixed random walk `exists_isEinstein` | `Existence.lean` |
| Theorem D(i), the collapse of the edges within the classes | `collapse_paper` | `Convergence.lean` |
| Theorem D(ii), uniqueness | `einstein_unique_paper`, `einstein_unique_sparse_paper`; for every fixed random walk `isEinstein_unique` | `Uniqueness.lean` |
| Theorem D(iii) (Proposition 6.5), with the exponential rate | `attraction_rate_paper`; `einstein_multiple_paper`, `attraction_paper` | `Exponential.lean`, `Convergence.lean` |
| Lemma 6.4 (uniqueness from one irreducible linear piece) | `one_sided_paper` | `Comparison.lean` |
| Lemma 7.2 (lumpable partitions of trees and unicyclic graphs) | `lumpable_unicyclic_paper` | `UnicyclicExistence.lean` |
| Corollary E (a) (Corollary 7.1): trees, the rate `λ₁ - λ₂` | `tree_rate_eigenvalue_paper`; `tree_rate_paper`, `tree_flow_paper` | `Spectrum.lean`, `Rates.lean`, `FlowExamples.lean` |
| Corollary 7.1, uniqueness of the Einstein metric on trees | `tree_unique_paper` | `FlowExamples.lean` |
| Corollary E (b) (Theorem 7.6): strictly balanced unicyclic graphs, the rate `λ₁ - λ₂`, girth at least 7 | `balanced_rate_eigenvalue_paper`; `balanced_rate_paper` | `Spectrum.lean`, `Rates.lean` |
| Corollary E (c) (Theorem 7.11): the cycles `C₃`, `C₄`, and `C_g` with `g ≥ 5` | `triangle_flow_paper`, `square_flow_paper` (the curvature is `square_curvature`, the list of the Einstein metrics `square_einstein_iff_paper`), `cycle_flow_paper`, with the rates `cycle_rate_paper` | `Complete.lean`, `SmallGraphs.lean`, `Cycles.lean`, `Spectrum.lean` |
| Corollary E (d) (Theorem 7.12): the triangle with a pendant leaf | `triangle_leaf_solution_paper`, `triangle_leaf_rate_paper`; the curvature is `leaf_triangle_side`, `leaf_triangle_leaf`, `leaf_triangle_base`, its limits are `triangle_leaf_curvature_paper` | `SmallGraphs.lean` |
| Theorem F (i): a unicyclic graph carries an Einstein metric if and only if `(g, k) ≠ (3, 1)` | `unicyclic_exists_iff_paper` | `UnicyclicExistence.lean` |
| Theorem F (ii), uniqueness | `unicyclic_unique_paper` | `UnicyclicExistence.lean` |
| Theorem F (iii), the position of the metric in the geodesic cone | `unicyclic_interior_paper`, `unicyclic_tie_paper` | `UnicyclicPosition.lean` |
| Theorem F (iii): exponential convergence on unicyclic graphs | `unicyclic_rate_paper`; `unicyclic_flow_paper` | `Cycles.lean`, `FlowExamples.lean` |
| Theorem 7.3: for `(g, k) = (3, 1)` one edge collapses, and the other normalized lengths converge to positive limits | `triangle_collapse_paper`, `triangle_limits_paper` | `Collapse.lean` |
| Remark 5.6 (b): on a complete graph with `n` vertices, `κ = n / (n - 1)` for all lengths | `lly_complete_paper` | `Complete.lean` |
| The flow on a complete graph is `e^{-n t / (n - 1)} w₀` | `complete_flow_paper`, `triangle_flow_paper` | `Complete.lean` |
| Lemma 7.4 (the tree formula on the geodesic cone) | `tree_formula_le_paper`, `tree_formula_iff_paper`, `tree_formula_bridge_paper` | `TreeFormula.lean` |
| Corollary 7.5 (the balanced regime) | `balanced_off_cycle_paper`, `balanced_cycle_paper`, `unbalanced_cycle_paper`, `balanced_regime_paper` | `Balanced.lean` |
| Lemma 7.10 (curvature of suns), for all edges of the cycle whose ends have the same degree | `leaf_curvature_paper`, `cycle_curvature_paper` | `Sun.lean` |
| Lemma 1 of the supplement (certificates) | `certificate_lower_paper`, `certificate_paper` | `Certificate.lean` |
| Proposition 7.14 for `B_{g,q}`, `g ≥ 6`, `q = 2, 3, 4`: an unbalanced Einstein metric exists | `broom_einstein_paper` | `BroomEinstein.lean` |

## How the statements relate to the paper

**Lengths and distance.** Edge lengths are functions `w : V → V → ℝ`, of which only the values on edges
matter. `pathDist G w` is the infimum of the lengths of the walks. `IsDist G w d` says that `d x y` is the
least length of a walk from `x` to `y`; `isDist_pathDist` proves it for `pathDist G w`, if the graph is
connected and the edges have positive lengths. It is a hypothesis in nine of the statements above: in
`transport_mono_paper`, `transport_cone_paper`, `cooperativity_paper`, `closure_paper`, `path_rate_paper`,
`discrete_time_paper`, `discrete_geodesic_paper`, `certificate_lower_paper` and `certificate_paper`. In
Lemma 2.1, `d` is any symmetric function with `d x x = 0` that satisfies the triangle inequality, and in
Lemma 2.6 it is any function. All other statements that need a distance use `pathDist`.

**`W₁`.** The infimum of the cost over couplings, as in
[BF-OR-Lean](https://github.com/GiorgioMB/BF-OR-Lean). The triangle inequality is proved by gluing
couplings (`W1_triangle`). Kantorovich duality (`exists_coupling_le`) is proved by separating convex sets.
It is used for Lemma 2.1, for the finite minimum in Lemma 2.3 (i), for `transMap_eq_W1_paper`, for
Ollivier's curvature in Remark 4.6, and for the exponential rate in Theorem D(iii). All other results do
without it.

**The transport map.** `transMap G p w x y` is defined by the dual problem: it is the supremum of the
differences of the integrals of `f` against `μ_y` and `μ_x`, for the measures of idleness `1/2`, over all `f`
that change by at most `w e` along every edge `e`. By `transMap_eq_W1_paper` this is the transport distance.

**Curvature.** `IsCurv d p x y k` says that `k` is the least value in the limit-free formula (2.4) for the
walk with transition probabilities `p`, and `lly G p w` is this value divided by the distance. By
`lly_tendsto_paper` it is the Lin–Lu–Yau curvature. The results hold for every random walk (`IsKernel`); the
simple random walk is one (`isKernel_simpleWalk`). In Proposition 3.3 the measures are arbitrary and
the curvature is `1 - W₁ / d`.

**Theorem A.** `IsFlow G κ w I` says that on the time interval `I` the lengths `w t` are symmetric and
positive on the edges and solve `w' = -κ w`; at an end of `I` the derivative is one-sided. The curvature is
`lly G p w`. `flow_exists_unique_paper` gives a solution on `[0, ∞)` for all initial lengths, and every
solution with the same initial lengths agrees with it on the edges. The random walk `p w` may depend on the
lengths. `IsLipWalk G p` says that it is Lipschitz in them on every box `[m, M]` with `0 < m`, which is the
same as locally Lipschitz. The theorems `no_surgery_..._paper` hold for every solution, on every interval,
and for a random walk that depends on the time and on the lengths in any way.

The proof follows the paper, with two changes. The ratio is the largest of the functions `w_e / ℓ(q)`,
where `q` runs over the paths from `x` to `y`. The paper differentiates it almost everywhere; here its
difference quotients are bounded directly. The paper extends the maximal solution. Mathlib has a local
existence theorem for differential equations, but no maximal solutions, so here the vector field is cut
off outside a box, and the a priori bounds show that the solution stays inside the box (`Orthant.lean`).

**Theorem 3.4.** For Ollivier's curvature the transition measures `ν w` satisfy the same condition as
`p w`. A random walk `p w` at idleness `α` has the measures `lazyMeasure (p w) (1 - α)`, and
`IsLipWalk.lazy` says that they satisfy it. `edgeSum G f` is the sum of `f` over the edges, so
`edgeSum G w₀ = 1` says that the total length is one, and `normRate G κ` is `κ` minus the sum of `κ w`.
`gammaWalk G γ` is the random walk with transition probabilities proportional to `γ(w_xy)`. It satisfies the
condition if `γ` is positive and locally Lipschitz on `(0, ∞)`.

**Corollary 3.5.** The statements on `gammaWalk` contain existence and uniqueness, and the exit condition and the
threshold as separate assertions. The modified flow `w' = -κ d` is written as `w' = -ρ w` with `ρ = κ d / w`
(`modifiedRate`), so that it is an `IsFlow`; `modifiedRate_mul` says that this is the same. Part (c) holds for every
random walk that is locally Lipschitz in the lengths. The paper states it for `γ(r) = r`.

**Theorems B and C.** `IsSolution G p w` says that `w` solves the flow (1.1) on `[0, ∞)`. The statements are
about pairs of solutions instead of the time-`t` maps. The abstract part is about the equation
`w' = 2 (T(w) - w)` for a monotone, superadditive and homogeneous map `T` (`ConeFlow.lean`). The argument for
convergence is that of Li and Münch in the proof of their convergence theorem (arXiv:2407.00314, Theorem 2),
carried over to continuous time. For initial lengths outside the geodesic cone, the metric closure of the
solution is compared with geodesic solutions (`Shadow.lean`). Lemma 5.2 for the flow (`accumulation_paper`) is
deduced from Theorem C, because its argument is part of the proof of `IsTraj.tendsto`. In Corollary 5.5, that the
upper limit or the infimum of the smallest normalized length is positive is written as follows: for some `δ > 0`,
every edge has at least the length `δ` times the total length, at arbitrarily late times or at all times.

**Theorem D.** `IsEinstein G p w κ` says that `w` is symmetric, positive on the edges and geodesic, and
that `𝒦(x, y) = κ w(x, y)` on every edge. A partition of the vertices is a `Setoid V`, and
`IsNontrivialLumpable G p s` says that its classes are connected, that the walk `p` from any two vertices
of a class steps into each class with the same probability, and that the partition is not one of the
two trivial ones. If the simple random walk of a connected graph has no such partition, an Einstein metric exists
(`einstein_exists_paper`). It is unique up to scaling if the graph does not contain two edge-disjoint
spanning trees (`einstein_unique_paper`), for instance if `|E| ≤ 2|V| - 3` (`einstein_unique_sparse_paper`).
The proof of existence differs from the paper and does not use the flow: the transport map, defined
through its dual problem (`TransportMap.lean`), has an eigenvector on the simplex by compactness
(`Eigenvector.lean`), and its zeros would define a partition. No fixed-point theorem and no
Kantorovich duality are needed.

**Theorem D(iii).** The proof of the rate follows the paper: a small deviation from the Einstein metric `u`
evolves like a large one on a smaller scale, so by compactness the oscillation of `w / u` is halved after a fixed
time (`Halving.lean`). The paper uses the cones of linearity of Lemma 2.4 (iii). Here it is proved that the
transport map is linear on short segments that start at `u`, because finitely many transport plans suffice for
all lengths: an optimal plan with the smallest support is determined by its support (`FinitePlans.lean`). The
theorem gives one rate for all solutions.

**Rates.** The theorems on rates in the other files bound `|e^{κ t} w(t) - c u|` on the edges. `Theorems.lean` states
them as the paper does: `O(e^{-γ t})` for the distance of `w(t)` to `u` in Hilbert's projective metric, and in
Corollary E (d), where an edge collapses, for the normalized lengths. The links are `hilbertDist_isBigO`
(`Exponential.lean`) and `triangle_leaf_normalized` (`SmallGraphs.lean`).

**Corollary E.** `IsTopPair G μ₁ μ₂` says that `μ₁` and `μ₂` are the two largest eigenvalues of `R_G`: `μ₁` is
simple, `μ₂ < μ₁`, and no other eigenvalue is larger than `μ₂`. An eigenvector (`IsEigen`) is a symmetric function
on the edges. The rates come from an energy estimate: the component of `e^{κ t} w` along `u` does not change, and the
norm of the rest decays at the rate of the spectral gap. On `C_g` with `g ≥ 7` this rate is `1 - cos (2π / g)`: along
the cycle an eigenvector turns by a fixed angle in every step, and it has to return after `g` steps. On `C₅` and `C₆`
the differences of the lengths are controlled directly by their equations. The paper does this for `C₆` and uses the
spectrum for `C₅`. `square_flow_paper` is about one edge of `C₄`; by symmetry this covers all four. `square_einstein_iff_paper` assumes only that the lengths are positive, so it also
says that all lengths `(a, b, a, b)` on `C₄` are geodesic.

**Lemma 6.4.** `C` is the geodesic cone and `K` the curvature–length vector. The positive left
eigenvector of `A`, which the paper takes from the Perron–Frobenius theorem, and the equality of the
two Einstein constants, which is Theorem 4.2 (iv), are hypotheses.

**Theorem F** (Theorem 7.3). `IsUnicyclic G` says that `G` is connected and has as many edges as
vertices. The girth `g` is `G.girth`, and `k` is `decorated G`, the number of vertices of degree at
least three that lie on a cycle. In (i) an Einstein metric (`IsEinsteinMetric`) need not be geodesic; in
(ii) and (iii) it is (`IsEinstein`). The graphs `C₃` and `C₄`, which are excluded in (ii), are described
by `(g, k) = (3, 0)` and `(4, 0)`. In (iii) the metric lies in the interior of the geodesic cone if
every path that competes with an edge is longer than the edge. The proofs follow the paper. All facts on
the cycle come from one: if an edge of the cycle is removed, a tree remains, so two edges of the cycle
together separate the ends of each of them. For the triangle, explicit potentials take the place of
formula (7.1). If `(g, k) = (3, 1)`, the lengths of the edges that do not collapse solve the equation of the flow on
the tree without the collapsing edge, for the same random walk. So Theorem C gives their limits. The paper uses an
irreducible linear system instead.

**Theorem 7.11 (a) and Remark 5.6 (b).** A graph is complete if any two different vertices are adjacent, and
`C₃` is the complete graph with three vertices. The curvature is the same for all lengths, geodesic or
not. The statement on the flow is about (1.1) for all initial lengths. The time-`t` map `Φ_t` of (4.1) is a
different map outside the geodesic cone.

**Lemma 7.4.** `IsGeodesic G w` says that `w` lies in the geodesic cone, and `treeRate G w x y` is the
right-hand side `τ` of the tree formula, which is `-(R_G w)(x, y)`. The curvature times the length of the
edge is `lly G (simpleWalk G) w x y * w x y`. No duality is used: the potential for the case of equality
is McShane's extension (`exists_lip_max`).

**Corollary 7.5.** `OnCycle G x y` says that the edge `x y` lies on the cycle, and `cycleLen G w` is the length
`L` of the cycle. The edges `x' x`, `x y`, `y y'` are consecutive, so `T = w x' x + w x y + w y y'`. The tree
formula holds at every edge off the cycle, not only at the edges of the leaves. The girth may be three;
then `T = L`, and no edge of the cycle is balanced. `OnCycle.dist_eq` says that `d(x', y')` is the smaller
one of `T` and `L - T`.

**Lemma 7.10.** The formula holds for every unicyclic graph and every edge of the cycle whose ends have the
same degree, so trees may be attached instead of leaves. The proof bounds the potentials directly. The
paper computes the transport distance.

**Proposition 7.14.** `broom g q` is the graph `B_{g,q}`, the cycle `C_g` with a vertex `h` joined to one
cycle vertex and `q` leaves at `h`, and `simpleWalk` is its simple random walk. The theorem covers every
`g ≥ 6` and `q = 2, 3, 4`. The distance is `pathDist`, the infimum of the lengths of the walks. The cycle lengths are
multiples of `μ^{j-1} + μ^{g-j}`, where `μ` is a root of one polynomial (`BroomMetric.lean`), and an
explicit potential on each type of edge gives its curvature (`BroomCurvature.lean`, `BroomCycle.lean`).

## Not formalized

- Theorem G and the results behind it: Theorem 6.7, Lemma 6.8, Theorem 6.9, Example 6.10 and Remark 6.11.
- Lemma 2.4 (iii) beyond short segments, and the explicit constant in Lemma 5.3.
- Proposition 4.1 for comparison functions that are not solutions.
- The statement on almost all random walks in Section 6, Proposition 6.5 (iii), and Corollary 7.8.
- Proposition 7.14 beyond the family above, including the uniqueness of the metric.
- Lemma 2 of the supplement.
- Of the remarks, only Remark 4.6 for idleness at least `1/2` and Remark 5.6 (b) are formalized.

## Layout

| File | Contents |
|---|---|
| `LLYFlow/Theorems.lean` | Theorems A to D, Corollary E and Theorem F in the form of the paper; the definitions to check |
| `LLYFlow/Transport.lean` | couplings, cost, `W₁`, gluing, the triangle inequality |
| `LLYFlow/Distance.lean` | length of a walk, shortest-path distance, metric closure |
| `LLYFlow/Discrete.lean` | Proposition 3.3 |
| `LLYFlow/LimitFree.lean` | the Laplacian, the limit-free formula, Lemmas 2.1, 2.3, 2.6, 2.7 and (3.1) |
| `LLYFlow/Comparison.lean` | Lemma 6.4 |
| `LLYFlow/Certificate.lean` | Lemma 1 of the supplement |
| `LLYFlow/PathDist.lean` | distance as an infimum over walks; Einstein metrics from potentials |
| `LLYFlow/Eigenvector.lean` | eigenvectors of monotone, superadditive, homogeneous maps |
| `LLYFlow/TransportMap.lean` | the transport map `T` and its properties |
| `LLYFlow/Einstein.lean` | Einstein metrics as eigenvectors of `T`; the minimum in (2.4) is attained |
| `LLYFlow/Lumpable.lean` | lumpable partitions, Lemma 6.1 |
| `LLYFlow/Existence.lean`, `Uniqueness.lean` | Theorem D(i) and D(ii) |
| `LLYFlow/Flow.lean` | the flow in continuous time: Theorem A for a given solution |
| `LLYFlow/Orthant.lean` | global solutions of differential equations in the positive orthant |
| `LLYFlow/FlowGlobal.lean` | the flow as such an equation; existence and uniqueness from a priori bounds |
| `LLYFlow/FlowCurvature.lean` | Lipschitz estimates and a priori bounds for a general curvature |
| `LLYFlow/FlowExistence.lean` | Theorem A, existence and uniqueness |
| `LLYFlow/FlowOllivier.lean`, `FlowNormalized.lean` | the same for Ollivier's curvature and for the normalized flows |
| `LLYFlow/FlowWalks.lean` | random walks that depend on the lengths: the example in Theorem 3.4, Corollary 3.5 |
| `LLYFlow/Unicyclic.lean` | cycles in unicyclic graphs, the numbers `g` and `k`, the proof of Lemma 7.2 |
| `LLYFlow/UnicyclicExistence.lean` | Theorem F (i) and (ii) |
| `LLYFlow/UnicyclicPosition.lean` | Theorem F (iii) |
| `LLYFlow/Complete.lean` | complete graphs and `C₃`: Remark 5.6 (b), Theorem 7.11 (a) |
| `LLYFlow/TreeFormula.lean` | the geodesic cone and the tree formula: Lemma 7.4 |
| `LLYFlow/Balanced.lean` | the length of the cycle, distances around it, Corollary 7.5 |
| `LLYFlow/Sun.lean` | Lemma 7.10 |
| `LLYFlow/Broom.lean` | the graphs `B_{g,q}`, their edge lengths and Laplacians |
| `LLYFlow/BroomCurvature.lean`, `BroomCycle.lean` | curvature of every edge of `B_{g,q}` |
| `LLYFlow/BroomMetric.lean` | the lengths of the Einstein metric, from a root of a polynomial |
| `LLYFlow/BroomEinstein.lean` | Proposition 7.14 for `B_{g,q}` |
| `LLYFlow/ConeFlow.lean` | the flow of a monotone, superadditive, homogeneous map: order and convergence |
| `LLYFlow/Order.lean` | Theorem B |
| `LLYFlow/Shadow.lean`, `Dichotomy.lean`, `Convergence.lean` | Theorem C, the collapse in Theorem D(i), Theorem D(iii) without the rate |
| `LLYFlow/Duality.lean` | Kantorovich duality, Lemma 2.1 for `W₁` |
| `LLYFlow/FinitePlans.lean`, `Halving.lean`, `Exponential.lean` | Theorem D(iii) with the exponential rate; in `FinitePlans.lean` also the rest of Lemmas 2.3 (i) and 2.4 (i), (ii), and in `Exponential.lean` the lower bound in Corollary 4.3, Lemma 5.2 and Corollary 5.5 |
| `LLYFlow/Ollivier.lean` | Remark 4.6 |
| `LLYFlow/FlowExamples.lean`, `Rates.lean`, `Spectrum.lean` | trees and unicyclic graphs, Corollary E (a) and (b); in `Spectrum.lean` also the rates on `C_g`, `g ≥ 5` |
| `LLYFlow/SmallGraphs.lean`, `Cycles.lean` | Corollary E (c) and (d) |
| `LLYFlow/Collapse.lean` | Theorem 7.3 for `(g, k) = (3, 1)` |
