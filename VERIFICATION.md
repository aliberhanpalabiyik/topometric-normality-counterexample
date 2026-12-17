# Proof guide and reproduction

[Four-page paper](paper/Topometric.pdf) · [Line-by-line comparison](CORRESPONDENCE.md) · [Source](paper/Topometric.tex) · [Lean proof](Topometric.lean) · [Replay and axiom audit](Verify.lean)

## Reading the theorem

The declarations in [the main file](Topometric.lean) belong to the namespace `TopometricCounterexample`. The theorem [`counterexample`](Topometric.lean#L368-L375) uses explicit witnesses `Point` and `F`. Its statement includes countability, infinitude, completeness, the exact set of nonzero distances, the failure of topometric normality and the optimal common gap. There are no assumptions about an abstract group, a pre-existing non-normal space or a separation principle.

The language of the example has only the metric. Consequently its automorphisms are exactly the surjective isometries, represented by mathlib's `Point ≃ᵢ Point`. The block permutations construct elements of the full group. No classification of its other elements is needed.

The [line-by-line comparison](CORRESPONDENCE.md) follows all four pages, with links to the corresponding lines of the manuscript and Lean source. In particular, see [the closed set and the neighbourhood](CORRESPONDENCE.md#page-3) and [the two orders of quantification](CORRESPONDENCE.md#page-4).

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

The replay checks the project's declarations against the pinned imports. It does not replay all of Lean and mathlib or certify the translation of the published question. The [comparison](CORRESPONDENCE.md) records the mathematical interpretation of the checked statements.

## Paper

Use pdfLaTeX with AMS packages, MathPazo, Latin Modern, microtype, geometry, xcolor and hyperref. The local build used TeX Live 2025. From the repository root, run

```sh
cd paper
pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode Topometric.tex
pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode Topometric.tex
```

The second pass resolves references. The result should have four pages with no missing glyphs, undefined citations or overfull boxes. The TeX source suppresses timestamps and the PDF trailer identifier. Different TeX distributions or font versions can produce different bytes.
