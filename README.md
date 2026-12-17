# An automorphism group that is not topometrically normal

**Ali Berhan Palabıyık** · [Paper (PDF)](paper/Topometric.pdf) · [LaTeX](paper/Topometric.tex) · [Main theorem in Lean](Topometric.lean#L368-L375) · [Line-by-line comparison](CORRESPONDENCE.md) · [Verification](VERIFICATION.md)

In [*Lipschitz functions on topometric spaces*, Question 2.10](https://math.hawaii.edu/home/jla/187-698-1-PB.pdf#page=12), Itaï Ben Yaacov asks whether the automorphism group of every metric structure is topometrically normal. We give a negative answer using a countably infinite complete metric space whose only nonzero distances are $1/2$ and $1$.

In the full isometry group, a sequence $v_n$ converges pointwise to the identity $e$. We construct a pointwise closed set $F=\{f_n:n\ge 0\}$ with $d_{\mathrm u}(v_n,f_n)=1/2$ and $d_{\mathrm u}(e,f_n)=1$ for every $n$. Thus

$$
e \in \overline{B(F,1/2)}\setminus B(F,1/2),\qquad
B(F,1/2)=\{g : d_{\mathrm u}(g,F)\le 1/2\}.
$$

The closure is taken for pointwise convergence. The example also shows what changes when we pass from points to closed sets. Consider real-valued functions that are continuous for pointwise convergence and $1$-Lipschitz for the uniform metric.

- For [each $f_n$ separately](Topometric.lean#L331-L338), such a function can separate $e$ and $f_n$ by the full distance $1$. The point whose displacement we measure depends on $n$.
- For [one function working for all of $F$](Topometric.lean#L340-L364), the largest common gap is $1/2$. Measuring the displacement of the same point $a_0$ attains this bound.

## Verify the proof

Install [Elan](https://github.com/leanprover/elan) and Git. From the repository root, run the following commands. The first two prepare the relevant mathlib cache.

```sh
lake build Cache.Main
lake env lean --run .lake/packages/mathlib/Cache/Main.lean get Mathlib.Topology.MetricSpace.Isometry Mathlib.Topology.MetricSpace.Cauchy Mathlib.Topology.MetricSpace.Sequences Mathlib.Logic.Equiv.Basic Mathlib.Tactic.Linarith Mathlib.Tactic.NormNum
lake build
lake env lean --trust=0 -DwarningAsError=true Topometric.lean
lake env lean --trust=0 -DwarningAsError=true --run Verify.lean
```

The [line-by-line comparison](CORRESPONDENCE.md) links each mathematical claim to the paper and the relevant Lean declarations. It distinguishes the general results cited in the introduction from the proof for this particular space. [Verification details](VERIFICATION.md) cover the axiom checks, kernel replay and PDF build. The [workflow](.github/workflows/verify.yml) runs the Lean checks and rebuilds the note.

## Reference

Itaï Ben Yaacov, [*Lipschitz functions on topometric spaces*](https://doi.org/10.4115/jla.2013.5.8), Journal of Logic & Analysis **5** (2013), no. 8, 1–21. The separate question about dual Banach spaces is outside the scope of this note.

## AI disclosure

At the author's direction, OpenAI Codex developed the construction, drafted the paper and wrote and tested the Lean proofs. The formal statements and their correspondence with the paper are available for independent review.
