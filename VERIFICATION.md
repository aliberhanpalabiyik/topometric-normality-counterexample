# Proof guide and reproduction

[Two-page paper](paper/Topometric.pdf) · [Source](paper/Topometric.tex) · [Lean proof](Topometric.lean) · [Replay and axiom audit](Verify.lean)

## Reading the theorem

Everything in [the main file](Topometric.lean) is in the namespace `TopometricCounterexample`. The construction fixes a particular space and a particular closed set. The theorem [`counterexample`](Topometric.lean#L313-L318) proves all the conclusions for these witnesses. There are no assumptions about an abstract group, a pre-existing non-normal space or a separation principle.

The language of the example has only the metric. Consequently its automorphisms are exactly the surjective isometries, represented by mathlib's `Point ≃ᵢ Point`. The block permutations construct elements of the full group. No classification of its other elements is needed.

| Step in the paper | What the formalization checks |
| --- | --- |
| The space | [`Point`, `d`, `bounded`, `close_eq`, `complete`, `open_point`](Topometric.lean#L21-L83) implement the two disjoint copies of the naturals, injection into the naturals, metric axioms, diameter bound, eventual constancy of Cauchy sequences and discrete topology. |
| Two structures on the group | [`G`, `pointwise`, `U`, `eval_le`, `uniformMetric`](Topometric.lean#L87-L114) use the topology induced by evaluation into the product and the supremum of all coordinate distances. The uniform metric is a separate definition, so continuity always uses the pointwise topology. |
| Topometric compatibility | [`sublevel_closed`, `refines`](Topometric.lean#L117-L134) give closed sublevels in the product and show that strict uniform distance below one half forces equality. These are the conditions in [Definition 0.1](https://math.hawaii.edu/home/jla/187-698-1-PB.pdf#page=2). |
| The two transpositions | [`blocks`, `flipB`, `f`, `v`, `one`, `F`](Topometric.lean#L138-L153) use the same zero-based indexing as the article. The image of the distinguished point under the nth element is the point with index n + 1 in the first block. |
| The closed set | [`marker`, `closed_F`](Topometric.lean#L155-L187) first prescribe the image of the distinguished point. This forces a unique index. Prescribing one further value forces agreement at any point. |
| Limit and distances | [`conv`](Topometric.lean#L159-L168) proves pointwise convergence by eventual equality at each point. [`near`, `far`](Topometric.lean#L189-L204) give the bound on each pair of maps and distance one to the identity. |
| Definition of normality | [`radiusSet`, `Normal`](Topometric.lean#L209-L219) follow [Definitions 1.1–1.2](https://math.hawaii.edu/home/jla/187-698-1-PB.pdf#page=4). The infimum over a nonempty set is real. Empty sets can be omitted from the second condition because their finite-radius neighbourhoods are empty. Positive separation in the first condition is expressed by a strictly positive common lower bound. |
| Failure of normality | [`exact_distance`, `identity_distance`, `identity_mem_closure`, `neighborhood_fails`, `not_normal`](Topometric.lean#L222-L250) put the identity in the closure of the inclusive half-radius neighbourhood while its distance from the set is one. This violates clause (ii). |
| Upper bound on the gap | [`closed_one`, `lipschitz_gap`](Topometric.lean#L254-L281) show that the identity singleton is closed and use continuity at the identity. Lean passes to the limit by taking a closed sublevel condition on the real difference. |
| Attainment | [`witness` through `sharp_gap`](Topometric.lean#L284-L310) evaluate displacement at the distinguished point. `IsGreatest` asserts both attainment and the upper bound. |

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
2. The direct source check uses trust level zero and treats warnings as errors. It prints the axiom dependencies of thirteen declarations.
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
