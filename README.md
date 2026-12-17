# An automorphism group that is not topometrically normal

**Ali Berhan Palabıyık** · [Paper (PDF)](paper/Topometric.pdf) · [LaTeX](paper/Topometric.tex) · [Main theorem in Lean](Topometric.lean#L313-L318) · [Proof guide and verification](VERIFICATION.md)

In [*Lipschitz functions on topometric spaces*, Question 2.10](https://math.hawaii.edu/home/jla/187-698-1-PB.pdf#page=12), Itaï Ben Yaacov asks whether the automorphism group of every metric structure is topometrically normal. We give a negative answer using a countable complete metric space with just two positive distances.

In its full isometry group, a sequence of isometries converges pointwise to the identity $e$. Every term has uniform distance at most $1/2$ from the same pointwise closed set $F$, while the limit has distance $1$. Thus

$$
e \in \overline{B(F,1/2)}\setminus B(F,1/2),\qquad
B(F,1/2)=\{g : d_{\mathrm u}(g,F)\le 1/2\}.
$$

The closure is taken for pointwise convergence. The same example gives a sharp bound. Among real-valued functions continuous for pointwise convergence and 1-Lipschitz for the uniform metric, the largest possible common lower bound for $|\varphi(e)-\varphi(f)|$ over $f\in F$ is $1/2$. Evaluating how far an isometry moves one specified point attains the bound.

## Verify the proof

Install [Elan](https://github.com/leanprover/elan) and Git. From the repository root, run the following commands. The first two prepare the relevant mathlib cache.

```sh
lake build Cache.Main
lake env lean --run .lake/packages/mathlib/Cache/Main.lean get Mathlib.Topology.MetricSpace.Isometry Mathlib.Topology.MetricSpace.Cauchy Mathlib.Topology.MetricSpace.Sequences Mathlib.Logic.Equiv.Basic Mathlib.Tactic.Linarith Mathlib.Tactic.NormNum
lake build
lake env lean --trust=0 -DwarningAsError=true Topometric.lean
lake env lean --trust=0 -DwarningAsError=true --run Verify.lean
```

[Verification details](VERIFICATION.md) include the proof correspondence, axiom checks, kernel replay and PDF build. The [workflow](.github/workflows/verify.yml) runs the Lean checks and rebuilds the note.

## Reference

Itaï Ben Yaacov, [*Lipschitz functions on topometric spaces*](https://doi.org/10.4115/jla.2013.5.8), Journal of Logic & Analysis **5** (2013), no. 8, 1–21. The separate question about dual Banach spaces is outside the scope of this note.

## AI disclosure

At the author's direction, OpenAI Codex developed the construction, drafted the paper and wrote and tested the Lean proofs. The formal statements and their correspondence with the paper are available for independent review.
