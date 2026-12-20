# The half-snowflake of real $\ell_4$ does not embed into itself

This is a standalone Lean project for the existence problem in [Naor, Question 36](https://arxiv.org/pdf/1905.01280v2#page=29) and [Eskenazis, Question 1](https://www.bourbaki.fr/TEXTES/Exp1188-Eskenazis.pdf#page=12). The declarations in [Snow.lean](Snow.lean) prove the result for a fixed space and then package it as an existential statement.

For $X=\ell_4(\mathbb N;\mathbb R)$, every real $D\ge1$ and every map $f:X\to X$, there are distinct $x,y\in X$ for which at least one of the following inequalities fails.

$$
 \|x-y\|_4^{1/2}\le\|f(x)-f(y)\|_4\le D\|x-y\|_4^{1/2}.
$$

A common positive factor on both sides is removed by rescaling the values of $f$. The project also verifies completeness, infinite dimensionality and the strict range of the exponent.

## Reproduction

Use [Lean 4.33.1](lean-toolchain) and the Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474` pinned by [lakefile.toml](lakefile.toml). The [manifest](lake-manifest.json) records the transitive dependencies. With elan installed, run these commands in this directory. The initial setup requires network access for the toolchain, dependencies and caches.

~~~sh
sha256sum -c SHA256SUMS
lake exe cache get
lake build Snow
lake env lean Audit.lean
~~~

The local checksum list covers all 18 Lean source files and the three toolchain and dependency files. [Audit.lean](Audit.lean) displays the statements and reports the axioms used by `Snow.obstruction`, `Snow.scale_bound`, `Snow.answer` and `Snow.exists_snowflake`. The expected list in each case is `propext`, `Classical.choice` and `Quot.sound`.

## Proof map

| Step | Sources |
| --- | --- |
| The sequence space, finite truncation and infinite dimension | [Basic](Snow/Basic.lean), [Space](Snow/Space.lean) |
| A cycle traversing a square, and a finite product of cycles in the source | [Cycle](Snow/Cycle.lean), [Input](Snow/Input.lean) |
| Bounds on the finite array obtained from a hypothetical embedding | [Data](Snow/Data.lean), [Realize](Snow/Realize.lean) |
| Coordinate-deleted averages, signs and the scalar Mazur map | [Shift](Snow/Shift.lean), [Jensen](Snow/Jensen.lean), [Bessel](Snow/Bessel.lean), [Mazur](Snow/Mazur.lean) |
| Short and long differences | [Short](Snow/Short.lean), [Long](Snow/Long.lean), [Path](Snow/Path.lean), [Travel](Snow/Travel.lean) |
| Contradiction and conversion to the normalized metric statement | [Combine](Snow/Combine.lean), [Statement](Snow/Statement.lean), [Snow](Snow.lean) |

The argument uses Boolean steps and a path of $2m$ unit increments. A common finite set of target coordinates retains at least half the fourth-power distance for all pairs in the finite image. The estimates force $nm^2\le256nA+262144m^3A$ with $n=L^8$, $m=L^3$ and $A=2D^4L^4$. Thus $L\le524800D^4$ for every positive integer $L$, an impossibility. The other exponents and stronger finite-grid rates in the [paper](../main.pdf) are outside this formalization.

Siyuan Li set the research goals and acceptance criteria. OpenAI Codex with GPT models developed the arguments, wrote the code and performed internal AI reviews. No independent human peer review is claimed.
