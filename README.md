# LLY-Flow-Lean

A Lean 4 formalization of the finite-dimensional core of

> Giorgio Micaletto. *The Lin–Lu–Yau Ricci flow without surgery.* 2026.

It is written for the Lean version in `lean-toolchain` and the Mathlib commit in
`lake-manifest.json`, which are those of [BF-OR-Lean](https://github.com/GiorgioMB/BF-OR-Lean). It has
no `sorry` and declares no axioms. CI builds it and checks that the theorems below depend only on
`propext`, `Classical.choice`, and `Quot.sound`.

```bash
lake exe cache get
lake build
```

## Results

| Paper | Lean | File |
|---|---|---|
| Lemma 2.1, for the dual problem | `idleness_paper` | `LimitFree.lean` |
| Lemma 2.1, the lower bound for `W₁` | `idleness_le_W1_paper` | `LimitFree.lean` |
| Lemma 2.3 (i), monotonicity | `transport_mono_paper` | `LimitFree.lean` |
| Lemma 2.3 (ii) | `transport_cone_paper` | `LimitFree.lean` |
| Lemma 2.6 (superadditivity) | `superadditive_paper` | `LimitFree.lean` |
| Lemma 2.7 (cooperativity) | `cooperativity_paper` | `LimitFree.lean` |
| Lemma 2.8 (metric closure) | `closure_paper` | `Distance.lean` |
| Inequality (3.1), behind Theorem 3.1 | `path_rate_paper` | `LimitFree.lean` |
| Proposition 3.3 (discrete time) | `discrete_time_paper`, `discrete_geodesic_paper` | `Discrete.lean` |
| Lemma 6.2 (one-sided comparison) | `one_sided_paper` | `Comparison.lean` |
| Lemma 8.1 (certificates) | `certificate_lower_paper`, `certificate_paper` | `Certificate.lean` |
| Theorem F for all `g ≥ 6`: existence, unbalanced | `theoremF_paper` | `TheoremF.lean` |

## How the statements relate to the paper

**Lengths and distance.** Edge lengths are functions `w : V → V → ℝ`, of which only the values on edges
matter. `IsDist G w d` says that `d x y` is the least length of a walk from `x` to `y`; it is a
hypothesis wherever a distance is used.

**`W₁`.** The infimum of the cost over couplings, as in BF-OR-Lean. The triangle inequality is proved by
gluing couplings (`W1_triangle`); no duality is used.

**Curvature.** `IsCurv d p x y k` says that `k` is the least value in the limit-free formula (2.4) for the
walk with transition probabilities `p`. The results hold for every random walk (`IsKernel`); the
simple random walk is one (`isKernel_simpleWalk`). In Proposition 3.3 the measures are arbitrary and
the curvature is `1 - W₁ / d`.

**Lemma 6.2.** `C` is the geodesic cone and `K` the curvature–length vector. The positive left
eigenvector of `A`, which the paper takes from the Perron–Frobenius theorem, and the equality of the
two Einstein constants, which is Theorem 4.2 (iv), are hypotheses.

**Theorem F.** `broom g q` is the graph `B_{g,q}` and `simpleWalk` its simple random walk. The theorem
gives an Einstein metric for every `g ≥ 6` and `q = 2, 3, 4`, not only for `g ≤ 60`, and uses no
certificates. The distance is `pathDist`, the infimum of the lengths of the walks. The cycle lengths are
multiples of `μ^{j-1} + μ^{g-j}`, where `μ` is a root of one polynomial (`BroomMetric.lean`), and an
explicit potential on each type of edge gives its curvature (`BroomCurvature.lean`, `BroomCycle.lean`).

## Not formalized

The continuous-time statements: Theorem 3.1 beyond inequality (3.1), the order structure of the flow
(Theorem 4.2), the dichotomy (Theorem 5.4) and global attraction (Proposition 6.3, Theorem 6.4). Also
Kantorovich duality, which gives the other inequality in Lemma 2.1; the existence of a shortest
walk and of the minimum in (2.4). Of Theorem F, uniqueness and convergence are not formalized, nor
are the cases `g = 4, 5`, whose certificates are checked by `verify_certificates.py` in the repository of
the numerics.

## Layout

| File | Contents |
|---|---|
| `LLYFlow/Transport.lean` | couplings, cost, `W₁`, gluing, the triangle inequality |
| `LLYFlow/Distance.lean` | length of a walk, shortest-path distance, metric closure |
| `LLYFlow/Discrete.lean` | Proposition 3.3 |
| `LLYFlow/LimitFree.lean` | the Laplacian, the limit-free formula, Lemmas 2.1, 2.3, 2.6, 2.7 and (3.1) |
| `LLYFlow/Comparison.lean` | Lemma 6.2 |
| `LLYFlow/Certificate.lean` | Lemma 8.1 |
| `LLYFlow/PathDist.lean` | distance as an infimum over walks; Einstein metrics from potentials |
| `LLYFlow/Broom.lean` | the graphs `B_{g,q}`, their edge lengths and Laplacians |
| `LLYFlow/BroomCurvature.lean`, `BroomCycle.lean` | curvature of every edge of `B_{g,q}` |
| `LLYFlow/BroomMetric.lean` | the lengths of the Einstein metric, from a root of a polynomial |
| `LLYFlow/TheoremF.lean` | Theorem F for `g ≥ 6` |
