# Uniqueness of snowflake exponents for embeddings between $L_p$ spaces

Siyuan Li

The [paper](main.pdf) ([LaTeX source](main.tex)) proves that for $2<q\le p<\infty$ and $0<\alpha<q/p$, the $\alpha$-snowflake of real $\ell_q$ admits no bi-Lipschitz embedding into any real $L_p$ space. Applied to a copy of $\ell_q$ in $L_q(\mathbb R)$, this excludes every exponent below $q/p$. For $q<p$, [Naor's maximum-exponent theorem](https://annals.math.princeton.edu/2016/184-3/p09) supplies the other bound and [Mendel and Naor](https://arxiv.org/pdf/math/0406349#page=29) give the isometry at the endpoint. For $q=p$, only the identity exponent $1$ is possible.

The resulting uniqueness statement for $L_q(\mathbb R)$ into $L_p(\mathbb R)$ answers [Naor and Schechtman, Question 1.9](https://doi.org/10.1017/fmp.2016.1). The special case $X=\ell_4(\mathbb N;\mathbb R)$ and $\alpha=1/2$ answers [Naor, Question 36](https://arxiv.org/pdf/1905.01280v2#page=29) and [Eskenazis, Bourbaki 1188, Question 1](https://www.bourbaki.fr/TEXTES/Exp1188-Eskenazis.pdf#page=12).

## Guide to the proof

Section 2 averages a map on a finite torus over all but one coordinate. The one-step differences are then controlled together by Bessel's inequality. Applying the Mazur map allows a squared-norm estimate along paths to bound the original long differences.

Section 3 treats equal exponents using finite grids. For the half-snowflake of $\ell_4$, the distortion is at least $c n^{1/24}$ on the grid $\{0,\ldots,2\lceil n^{1/3}\rceil\}^{2n}$. Here $n$ is half the ambient dimension of the grid.

Section 4 introduces sparse random half-turns. The average has small mean increments on individual axes. Subtracting it leaves a map of bounded radius to which Section 2 applies. The new restriction $\alpha\ge q/p$ is proved independently of the earlier maximum-exponent theorem.

## Formal verification

The [Lean 4 project](lean/README.md) proves the original Banach-space existence statement in full. [Snow.answer and Snow.exists_snowflake](lean/Snow.lean) give the concrete witness and the existential assertion. Every map and every finite distortion bound are quantified. The proof uses finite truncations of the actual infinite-dimensional target.

The formal proof uses a different choice of grid and step size. Its bound at $n=L^8$ and $m=L^3$ is $L\le524800D^4$ for any hypothetical global embedding of distortion $D$. The general exponents, the sharper grid bound in Section 3 and the uniqueness argument in Section 4 are paper results.

## Reproduction

The root checksum list covers the distributed files, including the PDF. Recompilation may change the PDF metadata. Run the integrity check before rebuilding. The paper uses a single source file with an inline bibliography.

~~~sh
sha256sum -c SHA256SUMS
pdflatex -halt-on-error main.tex
pdflatex -halt-on-error main.tex
~~~

With Lean managed by elan and network access for the pinned dependencies and caches, run

~~~sh
cd lean
sha256sum -c SHA256SUMS
lake exe cache get
lake build Snow
lake env lean Audit.lean
~~~

[Audit.lean](lean/Audit.lean) prints the key statements and axiom dependencies. The only expected axioms are `propext`, `Classical.choice` and `Quot.sound`.

## Disclosure

Siyuan Li set the research goals and acceptance criteria. OpenAI Codex with GPT models developed the proofs, drafted the manuscript, wrote the Lean code and performed internal AI reviews. No independent human peer review is claimed.
