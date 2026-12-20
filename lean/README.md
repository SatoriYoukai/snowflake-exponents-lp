# Lean proofs of the snowflake obstruction

The first Lean 4 proof establishes the full existence statement in [Naor, Question 36](https://arxiv.org/pdf/1905.01280v2#page=29) and [Eskenazis, Question 1](https://www.bourbaki.fr/TEXTES/Exp1188-Eskenazis.pdf#page=12). Two extensions prove Theorem 1 of the [paper](../main.pdf) and its consequence for source $L_q(\mathbb R)$. The paper's formalization note describes the first release. The subsequent developments are included here without changing the paper.

## Statements

[Snow.answer and Snow.exists_snowflake](Snow.lean) prove the concrete case of the half-snowflake of real $\ell_4$ and the Banach-space existence claim, including completeness, infinite dimensionality and the strict exponent range.

[SnowGeneral.theorem_one](SnowGeneral.lean) treats all real $2<q\le p<\infty$ and $0<\alpha<q/p$. For every measure space $(\Omega,\mu)$, every finite $D\ge1$ and every function $f:\ell_q(\mathbb N;\mathbb R)\to L_p(\Omega,\mu;\mathbb R)$, there are distinct $x,y$ for which at least one of the bounds

$$
 \|x-y\|_q^\alpha\le\|f(x)-f(y)\|_p\le D\|x-y\|_q^\alpha
$$

fails. Rescaling the target eliminates any common positive factor in these bounds. No finiteness or $\sigma$-finiteness hypothesis is made on $\mu$.

[SnowLebesgue.theorem_one_line](SnowLebesgue.lean) proves the same assertion with $L_q(\mathbb R)$ as the source and Lebesgue measure on the line. The previously known maximum-exponent theorem, the isometry at $\alpha=q/p$ and the sharper grid rate in Theorem 3 lie outside this formalization.

## Reproduction

Use [Lean 4.33.1](lean-toolchain) and the Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474` pinned by [lakefile.toml](lakefile.toml). The [manifest](lake-manifest.json) records the transitive dependencies. With elan installed, run these commands in this directory. Initial setup requires network access for the toolchain, dependencies and caches.

~~~sh
sha256sum -c SHA256SUMS
lake exe cache get
lake build Snow SnowGeneral SnowLebesgue
lake env lean Audit.lean
lake env lean GeneralAudit.lean
lake env lean LebesgueAudit.lean
~~~

The local checksum list covers all Lean source files, including the three audit files, and the three toolchain and dependency files. [Audit.lean](Audit.lean) checks the original proof. [GeneralAudit.lean](GeneralAudit.lean) checks Theorem 1. [LebesgueAudit.lean](LebesgueAudit.lean) checks the transfer to source $L_q(\mathbb R)$. The only expected axioms are `propext`, `Classical.choice` and `Quot.sound`.

## Passing to the Lebesgue space on the line

[SnowLebesgue.sequence_isometry](SnowLebesgue.lean) constructs an isometry $J$ for every real $q\ge1$. For a sequence $x$ indexed by the nonnegative integers, put $Jx(t)=x_k$ on $[k,k+1)$ and $Jx(t)=0$ for $t<0$. The unit intervals are disjoint and each has measure one, so

$$
 \int_{\mathbb R}|Jx(t)-Jy(t)|^q\,dt
 =\sum_{k=0}^{\infty}|x_k-y_k|^q=\|x-y\|_q^q.
$$

For any map $F$ from $L_q(\mathbb R)$ to the target, Theorem 1 applied to $F\circ J$ gives a pair violating the snowflake bounds. Their images under $J$ remain distinct and have the same distance, so they witness the violation for $F$.

## How the extension proves Theorem 1

The code uses the directional averaging idea from Section 2. For the second averaging step it replaces the independent random mask of Section 4 by a fixed number of steps of a lazy random walk. The proof first works with scalar functions and then integrates one linear inequality in pairwise costs.

Fix positive integers $m,n$. Write $T=(\mathbb Z/(4m))^n$ and $\tau_j x=x+2m e_j$. For $f:T\to\mathbb R$, the functions in [Basic](SnowGeneral/Basic.lean) are

$$
 Sf(x)=\mathbb E_j\frac{f(x)+f(\tau_j x)}2,\qquad
 \Gamma f(x)=\mathbb E_j|f(\tau_j x)-f(x)|^p.
$$

All the finite averages here are uniform. In [Lazy](SnowGeneral/Lazy.lean), the scalar midpoint inequality and Jensen give

$$
 2^{-p}\Gamma f\le S(|f|^p)-|Sf|^p,\qquad
 \Gamma(Sf)\le S(\Gamma f).
$$

Iterating and centering at $f(x)$ gives the bound

$$
 (k+1)\Gamma(S^kf)(x)
 \le 2^p S^{k+1}\bigl(|f(\,\cdot\,)-f(x)|^p\bigr)(x).
$$

For $g=f-S^kf$, let $g_j$ average $g$ over steps in $\{0,1\}^n$ with the $j$th step set to zero. [Torus](SnowGeneral/Torus.lean) bounds the average $p$th power of $g_j(\tau_j x)-g_j(x)$ by a constant depending only on $p$ times $(m^2/n)\mathbb E_x|g(x)|^p$. The [second-moment estimate](SnowGeneral/Moment.lean) uses uncentered Bessel, and the [Mazur estimates](SnowGeneral/Mazur.lean) control the change of powers. Each half-turn takes $2m$ steps of length one.

The resulting [scalar inequality](SnowGeneral/Scalar.lean) uses three linear functionals of a cost matrix $d$ from [Energy](SnowGeneral/Energy.lean).

- $H(d)$ averages $d(\tau_j x,x)$ over $x,j$.
- $W_k(d)$ averages $S^k(d(\,\cdot\,,x))(x)$ over $x$.
- $B(d)$ averages the cost of a Boolean step with one uniformly chosen coordinate set to zero.

For $d(x,y)=|f(x)-f(y)|^p$ the estimate is

$$
 H(d)\le\frac{a_p}{k+1} W_{k+1}(d)
       +\frac{b_p m^2}{n}W_k(d)+c_p B(d),
$$

where $a_p,b_p,c_p$ are positive constants depending only on $p$. [Transfer](SnowGeneral/Transfer.lean) integrates the scalar inequality entry by entry. The matrix is finite dimensional. Every entry of its integral equals the $p$th power of the corresponding $L_p$ distance. [Lift](SnowGeneral/Lift.lean) applies this to the displayed bound.

[Source](SnowGeneral/Source.lean), [Input](SnowGeneral/Input.lean) and [Realize](SnowGeneral/Realize.lean) place a product of square boundaries in real $\ell_q$ with side length one. A candidate embedding of distortion $D$ would give

$$
 H(d)\ge1,\qquad W_k(d)\le D^p(2k)^r,\qquad
 B(d)\le D^p(2n/m^q)^r,\qquad r=\alpha p/q.
$$

[Param](SnowGeneral/Param.lean) first chooses $k$ large because $r<1$, then puts $n=Lm^2$ with a large fixed integer $L$, then chooses $m$ large because $q>2$. All three terms become smaller than $1/3$, contradicting the lower bound.

## The original proof for real $\ell_4$

[Space](Snow/Space.lean) verifies the sequence-space facts and obtains a common finite truncation of the target retaining at least half the fourth-power distance for every pair in a finite image. [Cycle](Snow/Cycle.lean) and [Input](Snow/Input.lean) construct the source grid. [Short](Snow/Short.lean), [Long](Snow/Long.lean) and [Travel](Snow/Travel.lean) compare the short and long differences.

[Combine](Snow/Combine.lean) forces $nm^2\le256nA+262144m^3A$ with $n=L^8$, $m=L^3$ and $A=2D^4L^4$. Hence $L\le524800D^4$ for every positive integer $L$, an impossibility. [Statement](Snow/Statement.lean) returns to the metric formulation.

Siyuan Li set the research goals and acceptance criteria. OpenAI Codex with GPT models developed the arguments, wrote the code and performed internal AI reviews. No independent human peer review is claimed.
