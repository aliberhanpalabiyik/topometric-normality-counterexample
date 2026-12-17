# Proof guide and reproduction

[Two-page paper](paper/Topometric.pdf) · [Source](paper/Topometric.tex) · [Lean proof](Topometric.lean) · [Replay and axiom audit](Verify.lean)

## Reading the theorem

The declarations in [the main file](Topometric.lean) belong to the namespace `TopometricCounterexample`. The theorem [`counterexample`](Topometric.lean#L368-L375) uses explicit witnesses `Point` and `F`. Its statement includes countability, infinitude, completeness, the exact set of nonzero distances, the failure of topometric normality and the optimal common gap. There are no assumptions about an abstract group, a pre-existing non-normal space or a separation principle.

The language of the example has only the metric. Consequently its automorphisms are exactly the surjective isometries, represented by mathlib's `Point ≃ᵢ Point`. The block permutations construct elements of the full group. No classification of its other elements is needed.

| Step in the paper | What the formalization checks |
| --- | --- |
| The two copies of the naturals | [`Point`, `countable`, `infinite`](Topometric.lean#L21-L33) encode the two copies by even and odd numbers. The injection $i\mapsto a_i$ proves infinitude. |
| The metric | [`d`, `nonzeroDistances`, `distance_spectrum`](Topometric.lean#L35-L81) verify the metric axioms and prove that the nonzero distances are exactly $1/2$ and $1$. The pairs $(a_0,a_1)$ and $(a_0,b_0)$ realize the two values. |
| Completeness and discreteness | [`bounded`, `close_eq`, `complete`, `open_point`](Topometric.lean#L83-L105) show that distances are at most one, distances below one half force equality, Cauchy sequences are eventually constant and singletons are open. |
| Two structures on the group | [`G`, `pointwise`, `U`, `eval_le`, `uniformMetric`](Topometric.lean#L109-L136) use the topology induced by evaluation into the product and the supremum of all coordinate distances. The uniform metric is a separate definition, so continuity always uses the pointwise topology. |
| Topometric compatibility | [`sublevel_closed`, `refines`](Topometric.lean#L139-L156) establish closed sublevels in the product and refinement of the pointwise topology, as in [Definition 0.1](https://math.hawaii.edu/home/jla/187-698-1-PB.pdf#page=2). |
| The two transpositions | [`blocks`, `flipB`, `f`, `v`, `one`, `F`](Topometric.lean#L160-L175) implement the two permutations on disjoint blocks. The map $f_n$ uses both swaps and $v_n$ uses only the swap on $B$. |
| The closed set | [`marker`](Topometric.lean#L177-L179) gives $f_n(a_0)=a_{n+1}$. In [`closed_F`](Topometric.lean#L192-L209), prescribing the image of $a_0$ singles out one index. Prescribing one further value forces agreement with that same $f_n$ at an arbitrary point. |
| Limit and distances | [`conv`](Topometric.lean#L181-L190) proves pointwise convergence by eventual equality at each point. [`moves_a`, `moves_b`, `near`, `far`](Topometric.lean#L211-L236) use $a_0$ and $b_{2(n+1)}$ to establish the exact uniform distances $1/2$ and $1$. |
| Definition of normality | [`radiusSet`, `Normal`](Topometric.lean#L241-L252) follow [Definitions 1.1–1.2](https://math.hawaii.edu/home/jla/187-698-1-PB.pdf#page=4). The first clause uses a strictly positive common lower bound on cross-distances. The second uses a real infimum only for nonempty sets. Under the extended-distance convention, finite-radius neighbourhoods of the empty set are empty and hence closed. |
| Failure of normality | [`exact_distance`, `identity_distance`, `identity_mem_closure`, `neighborhood_fails`, `not_normal`](Topometric.lean#L255-L283) put the identity in the closure of the inclusive half-radius neighbourhood while its distance from the set is one. This violates clause (ii). |
| Upper bound on the gap | [`closed_one`, `lipschitz_gap`](Topometric.lean#L287-L314) prove closedness of the identity singleton and pass to the limit using the closed superlevel set $\{g : d_{\mathbb R}(\varphi(e),\varphi(g))\ge r-1/2\}$. |
| Individual gaps | [`displacement` through `individual_gap`](Topometric.lean#L316-L338) show that $g\mapsto d(gx,x)$ is continuous and $1$-Lipschitz. Choosing $x=b_{2(n+1)}$ gives a unit gap for each $f_n$ separately. |
| Optimal common gap | [`witness` through `sharp_gap`](Topometric.lean#L340-L364) use $x=a_0$ for all $n$. The statement `IsGreatest gaps (1 / 2)` includes attainment and the upper bound. |

## Lean toolchain and checks

Use Git and [Elan](https://github.com/leanprover/elan). The [toolchain file](lean-toolchain) selects Lean 4.24.0. The [manifest](lake-manifest.json) pins mathlib [v4.24.0](https://github.com/leanprover-community/mathlib4/tree/f897ebcf72cd16f89ab4577d0c826cd14afaafc7) and its transitive dependencies. Keep the manifest in place. A fresh checkout needs network access to the public dependencies.

From the repository root, run

```sh
lake build Cache.Main
lake env lean --run .lake/packages/mathlib/Cache/Main.lean get Mathlib.Topology.MetricSpace.Isometry Mathlib.Topology.MetricSpace.Cauchy Mathlib.Topology.MetricSpace.Sequences Mathlib.Logic.Equiv.Basic Mathlib.Tactic.Linarith Mathlib.Tactic.NormNum
lake build
lake env lean --trust=0 -DwarningAsError=true Topometric.lean
lake env lean --trust=0 -DwarningAsError=true --run Verify.lean
```

The cache command runs mathlib's own downloader through Lean's interpreter. This avoids compiling the native downloader with Clang on Windows. The six module arguments are the six mathlib imports of [Topometric.lean](Topometric.lean#L1-L6). The mathlib cache is an optimization. Lake can build missing dependencies from source.

1. `lake build` creates the project's compiled module.
2. The direct source check uses trust level zero and treats warnings as errors. It prints the axiom dependencies of [seventeen declarations](Topometric.lean#L377-L393).
3. [Verify.lean](Verify.lean) reads the compiled module, loads only its dependencies into a fresh environment and uses `Lean.Environment.replay` to submit the module's safe, nonpartial declarations to Lean's kernel. It checks that the key declarations are present, rejects local axiom declarations and audits transitive axiom dependencies of the replayed declarations. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

The replay checks the project's declarations against the pinned imports. It does not replay all of Lean and mathlib or certify the translation of the published question. The table above is provided for that last comparison.

## Paper

Use pdfLaTeX with AMS packages, MathPazo, Latin Modern, microtype, geometry, xcolor and hyperref. The local build used TeX Live 2025. From the repository root, run

```sh
cd paper
pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode Topometric.tex
pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode Topometric.tex
```

The second pass resolves references. The result should have two pages with no missing glyphs, undefined citations or overfull boxes. The TeX source suppresses timestamps and the PDF trailer identifier. Different TeX distributions or font versions can produce different bytes.
