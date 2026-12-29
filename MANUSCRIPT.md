# Domination polynomials of trees: gap nine and a new order bound

Kangsu Kim (KΛRMA Research)  
ORCID 0009-0003-3133-8151  
KARMA082@proton.me

## Abstract

Every tree of domination gap nine has a unimodal domination polynomial; this is the first gap left open by Schaller [3]. For every gap g, a tree of order n with a nonunimodal domination polynomial satisfies n ≤ min(g² − g/2, 63g²/64). The bound is an explicit combination of Schaller's structural inequalities and holds for all gaps at once. For gap nine, Lean checks integer certificates for all 460 parameter triples at orders 40 through 77, and the enumerations of Schaller [3] and Imanov [4] cover the smaller orders.

## The question and the bound
In a finite simple tree let $d_i$ count sets of $i$ vertices meeting every closed neighborhood. The domination polynomial is $\sum d_i z^i$. Unimodality means nondecreasing coefficients up to a mode and nonincreasing coefficients afterwards. Write $a=\gamma$ and $G=\Gamma$ for the smallest and largest sizes of inclusion-minimal dominating sets, and $g=G-a$.

Alikhani and Peng [1] conjectured that the domination polynomial of every graph is unimodal. Counterexamples have been reported, among them bipartite graphs [5,6]. For trees, Beaton and Schoonhoven [2, Corollary 17] proved unimodality for g≤2, Hong [7] for all forests with g≤4, and Schaller [3] for g≤8. Heilman's unrefereed report [8] describes a proof for all trees with at least N0 vertices, where N0 is a computable constant far beyond the reach of enumeration. The bound proved here is explicit for every g and does not use that report.

Schaller [3, Corollary 4.2] bounded the order of a counterexample by $g^2-4$, or $g^2-6$ when $3\nmid g$.

**Theorem 1.** If a tree of order $n$ and domination gap $g$ has a nonunimodal domination polynomial, then $n\le\min(g^2-g/2,63g^2/64)$.

After rounding down, the new bound is smaller than Schaller's at g=9 and at every g≥12. The two agree at g=11 (115), and at g=10 Schaller's bound 94 is the better one.

**Theorem 2.** Every tree of domination gap nine has a unimodal domination polynomial.

Theorem 2 combines the 460 certificates, checked in Lean, with Schaller's tree reduction and his enumeration through order 28 [3] and Imanov's enumeration for orders 29 to 39 [4].

We prove Theorem 1 by an explicit linear combination of Schaller's inequalities. The proof for all gaps uses no enumeration. For $g<4$ use [3, Section 5], and for $4\le g\le8$ use [3, Corollary 4.2], since both improvements over $g^2$ are then at most four.

## Localizing a hypothetical failure
Assume $g\ge9$ and $n>g^2-\Delta$ where $\Delta=\max(g/2,g^2/64)$. Exclude stars as in [3, Section 7.1]. Choose $d_{j-2}>d_{j-1}\le d_j$ as there. Set

```math
c=2j-n-1,\quad t=n+1-j,\quad r=c+j-2a,\quad b=2g-r,\quad
\delta=r-g,\quad P=rb-3t.
```

By [3, (6), (7), (13)] and the proof of [3, Corollary 4.2], we have

```math
2a+g\le n\le2G,\qquad 3t<rb,\qquad n\le g^2-2-\delta(\delta-1)-P.
```

The third inequality is the display in the proof of [3, Corollary 4.2]. Since $r\equiv t\pmod2$, $P$ is even and at least two. Thus $P+\delta(\delta-1)<\Delta-2$. Since $P\ge2$, $\delta(\delta-1)<\Delta-4$. If $|\delta|\ge g/4$ then $\delta(\delta-1)\ge g^2/16-g/4>\Delta-4$, a contradiction.

Now $3t>g^2-\Delta+2-g/4$ and $\Delta\le g^2/16$, so $t\ge25$ and $t\ge g^2/4$. Also $c=n+1-2t>g^2/3-\Delta+1>5g/4$, so $2a-j=c-r>0$. For $0\le u\le2g$, $M=t+r-u$ is positive. Moreover $M/t\le1+r/t\le3/2$. For $g=9$ use $r\le11$ and $t\ge25$, and for $g\ge10$ use $r/t<5/g$. For $g\ge17$ this gives $M/t\le4/3$.

In particular $7\le b<5g/4$ and $2(j-2-G)=t-b-4>0$. Since $2a>j$ and $j-2>G$, the variables at sizes $j-2$, $j-1$ and $j$ are exactly those with $0\le u\le2g$, where $u=i+x-2a$ for critical count $x$ at size $i$.

Choose

```math
q=\max(2,\lceil g/20\rceil),\quad
\theta=\max\{(g-3)/(2g),g/61\},\quad
\lambda=\begin{cases}3(g-3)/(2(g-2))&g\le16,\\g/8&g\ge17.\end{cases}
```

Then $\theta\le2q/5$ and $P<\theta b$. For the latter, the margin over $g/2-2-\delta(\delta-1)$ using the first choice inside the maximum is $1/2+\delta(\delta-1-(g-3)/(2g))>0$ for integer $\delta$, checking $\delta=1$ separately. Against $g^2/64-2-\delta(\delta-1)$ the second margin is $3g^2/3904+2+\delta^2-(1+g/61)\delta>0$ by completing the square.

## The rows used
Use the notation of [3, Section 7]. $N_{i,x}$ counts dominating sets with $x$ critical vertices, whose removal destroys domination. Top, middle and bottom mean sizes $j$, $j-1$ and $j-2$. Write $v=2g-u$. A deletion incidence $I_{i,x,d}$ goes from $(i,x)$ to $(i-1,x+d)$, hence to $u'=u+d-1$. Sum only over admissible incidences. Write $O$ for the outgoing sum and $J$ for the incoming sum at the indicated variable, with subscripts restricting $d$. Put $N=N_{i,x}$ and $M_i=i-x$. The following rows are equalities to zero or nonnegative forms, as indicated:

```math
\begin{aligned}
D_{i,u}&=O-M_iN=0,& E_{i,u}&=J-(n-i)N=0,\\
A_{i,u}&=O_{d>0}-2\max(0,3a-i-2x,2-x)N\ge0,\\
F_{i,u}&=(M_i-2)_+N-\sum_d(d-1)_+ I_{i,x,d}\ge0,\\
Z_{i,u}&=2vN-J_{d=0}\ge0.
\end{aligned}
```

$D,A,F,E,Z$ are [3, (16), (17), (18), (19), (20)] in this order. Rows (17) and (28) use that the tree is not a star. Row (14) is $T=\sum_x N_{j,x}-\sum_x N_{j-1,x}\ge0$. The target (15) is $f=\sum_x(x-c+2)N_{j-1,x}<0$. Write $q_0=\max(0,n-3a+2)$, $z=2a-j+q+2$. The packing row (28) at $i=j-2$ is

```math
Q=\sum_{x\le z}\big[(u_{j-2}-n+2a)N_{j-2,x}
+(3u_{j-1}-2q_0)N_{j-1,x}+3u_j N_{j,x}\big]\ge0,
```

where $u_i=i+x-2a$ and absent terms vanish. The bound $q\le2g/9$ puts this threshold in range, and $j-2\ge a$, $j+1\le n$.

The completion variables $Y_{h,m,w}$ of [3, Section 7] count dominating sets of size $h$ containing all the unmatched leaves of the fixed maximum matching in [3, Lemma 7.2], with $m$ of those leaves removable and $w$ critical vertices. The certificate method is that of [3, (29)].

## Multipliers
Set $B=t-3+r-b-\theta>0$, $\eta=\lambda(g-q)/(t+1)$, and $\kappa_v=2v/(t-2v)$ for $v\le4$, zero otherwise. Here $B>0$ because $r-b>-g/2$, $t\ge g^2/4$ and $\theta\le2q/5\le4g/45$. Also $t\ge25>2v$ for $v\le4$. Define

```math
H(u)=\begin{cases}
2\lambda(g-q)/(3t)&u=0,\\
\lambda(g-7q+6)/(2t)&1\le u<q,\\
-3\lambda u/t&q\le u\le q+1,\\
0&u\ge q+2.
\end{cases}
```

$H$ is nonincreasing on $0\le u\le q+1$, because $g+17q\ge18$ and $g-7q+6>0$. Put $k_u={\bf1}_{u\le q+2}H(\min(u,q+1))-\kappa_v$, $m_u={\bf1}_{v\ge4}$, $s_0=3$, $s_u=2$ for $u>0$. Subtract the following combination from $tf$, using $x$ at the row's own size. All inequality multipliers are nonnegative.

```math
\begin{aligned}
&tBT+\lambda Q-\eta\sum_{u\le q}E_{j-2,u}
+\eta\sum_{u<q}(D_{j-1,u}+F_{j-1,u}/s_u)\\
&+\sum_u[-B-(x-c+2)-H(u)+\kappa_v]E_{j-1,u}
+\sum_{v\le4}(1+\kappa_v)Z_{j-1,u}\\
&+\sum_u[(B+x-c+3+k_u-m_u)D_{j,u}+m_u A_{j,u}].
\end{aligned}
```

We show that every residual coefficient is nonnegative. This suffices since all variables are nonnegative and multiplying by a common positive denominator clears the rational weights.

## Checking the coefficients
First use just $tBT$, the parts $B+x-c+3$ of the top deletion rows and $-B-(x-c+2)$ of the middle extension rows. Write $y=x-c=u-r$ at size $j$, so $M_j=t-y=M$. The middle set coefficients cancel. Subtraction leaves $d-1$ on top incidences and

```math
(y+3)(t-y)-By=(u-\theta)v+\theta b-P
```

on top sets, by $y^2=rb+(b-r)y-uv$. The combination $(1+\kappa_v)Z+\kappa_v E$ at size $j-1$ for $v\le4$ has zero set coefficient and gives $-1$ on incoming $d=0$, $\kappa_v$ otherwise.

At size $j-2$ for $u\le q$, subtracting $\lambda Q$ contributes $\lambda(n-2a-u)\ge(t+1)\eta$, covering the extension row. At size $j-1$ with $u<q$ the outgoing residual is $\eta({\bf1}_{u'\le q}-1+(d-1)_+/s_u)$. If $u'>q$, then $d-1\ge q+1-u\ge s_u$. For $u\ge q$ only a nonnegative extension contribution remains on these incidences.

For $u<q$ the middle set receives $\eta(M'-(M'-2)/s_u)\ge\lambda(g-q)(1-1/s_u)$ with $M'=t+r-2-u\ge t+1$. Subtracting the packing row contributes at least $-3\lambda u$ up to $q+1$, zero beyond. Together these terms cover $tH(u)$ throughout.

On top incidences start with $d-1+H(u')$. When $v'=2g-u'\le4$ add one for $d=0$ or subtract $\kappa_{v'}$ otherwise. The result is at least $k_u-m_u{\bf1}_{d=0}$. Indeed for $d=0$ we have $u'=u-1$ and $u>0$. For $u\le q+2$ use $H(u-1)\ge H(\min(u,q+1))$, and for $v\le3$ the extra one cancels the loss. Elsewhere $m_u=1$ suffices. For $d=1$ use $u'=u$, with $H(q+2)=0\ge H(q+1)$. For $d\ge2$ the two possible losses are disjoint and

```math
H(0)+\max(3\lambda(q+1)/t,8/(t-8))\le1.
```

For $g\le16$ use $H(0)=(g-3)/t$, $3\lambda(q+1)\le27/2$ and $t\ge\max(25,g^2/4)$. For $g\ge17$ use $q\le2g/17$, $H(0)\le1/3$ and $3\lambda(q+1)/t\le9/34$.

The matched-set coefficient uses $2\max(0,3a-j-2x,2-x)\ge M-3u$. Since $\theta b>P$, it remains to prove

```math
(u-\theta)v+k_uM-3m_u u-3\lambda u{\bf1}_{u\le q+2}\ge0.\tag{*}
```

At $u=0$ we have $H(0)M\ge2\lambda(g-q)/3$. To see that $2\lambda(g-q)/3\ge2g\theta$, for $g\le16$ use $q=2$ and note that both sides equal $g-3$. For $g\ge17$ use $q\le2g/17$. The left side is at least $5g^2/68$, which exceeds $g-3$ and $2g^2/61$.

For $1\le u<q$, $M\ge t$ and $H(u)\ge0$. If $\theta=(g-3)/(2g)$ use $(u-\theta)v\ge uv/2\ge3(1+\lambda)u$ by $q\le2g/9$. Otherwise $g\ge17$, and $g-7q+6\ge32g/61$ by checking $q=2$ and using $q\le g/20+1$ for larger $q$. Thus $H(u)M\ge2g\theta$ and $uv$ covers the rest.

For $q\le u\le q+2$ it suffices that $(1-\theta/u)(2g-u)\ge3+3\lambda(1+M/t)$. For $g\ge17$ we have $\theta/u\le2/5$ and $u\le2g/17+2$, so the left side is at least $18g/17$. The right side is at most $3+7g/8$, and $18g/17-7g/8=25g/136>3$. For $g\le16$ the left is concave on $[2,4]$ with endpoint values $3(g-1/g)/2$ and $7g/4-11/4-3/(2g)$. Both endpoint values increase with $g$. Both exceed $177/14$ at nine and $3+45/4$ thereafter, covering the right side.

Finally let $u>q+2$. If $v\ge5$ then $(u-\theta)v\ge3u$. If $v=4$ then $M=t-b+v\le t$ because $b\ge7$, and $u-4\theta=2g-4-4\theta\ge12>8t/(t-8)$. If $v\le3$ then $m_u=0$ and $u-\theta\ge2t/(t-2v)$, also sufficient when $v=0$. This proves (*). All other columns, including completion variables, have zero residual. Hence $tf\ge0$, a contradiction. This proves Theorem 1.

## Gap nine and the remaining question
Schaller's bound gives $n\le77$ at gap nine. Theorem 1 already gives $n\le76$. We keep $n=77$, so the finite computation does not depend on it. For $40\le n\le77$ enumerate $a\ge2$, $2a+9\le n\le2a+18$, $a+2\le j<n$, $c\ge3$, $4\le r<18$, $3t<r(18-r)$. These are precisely the 460 triples of (13) in this window. For each, use sizes from $\max(a,j-p)$ through $\min(n,j+p-1)$ at depth $p$ and all rows (14) through (28) of [3]. The exact matrix is specified in the accompanying Model module.

Each certificate gives $K>0$ and integer row multipliers. Subtracting their combination from $Kf$ leaves nonnegative coefficients, with unrestricted equality multipliers and nonnegative inequality multipliers. Thus $f<0$ is impossible. There are 262 certificates at depth one, 196 at two and two at three, the last for $(40,14,26)$ and $(41,14,26)$. Of 422,056 coefficients, 247,775 are positive and 174,281 vanish.

Lean proves the census of 460 triples and infeasibility for the integer systems. Schaller [3] supplies the tree reduction and enumeration through order 28. Imanov [4] enumerated all 205,683,441,527,953 trees with at most 39 vertices and reports that all of them have unimodal domination polynomials. We use this for orders 29 through 39. This proves Theorem 2. The general bound is a separate paper proof.

At gap ten the older nondivisibility bound still gives $n\le94$, leaving 905 candidate triples for orders 40 through 94 before further exclusions. The finite cases for gaps at least ten remain open here. Schaller [3, Section 10] shows that rows (14) to (28) alone cannot exclude every triple at large gaps.

## Checking the certificates

Run `python -I -B -X utf8 verify.py` in the unpacked archive. The option `--force-fail` changes one input in memory and should give exit status 1.

## AI use

Large language models (Claude Opus, Gemini, and GPT/Codex) were used in proof search, exact-integer verification, Lean 4 formalization, and drafting. I directed the research, set the verification standards, reviewed all results, and take full responsibility for the content.

## References
[1] S. Alikhani and Y.-H. Peng. Introduction to domination polynomial of a graph. Ars Combinatoria 114 (2014), 257-266. [arXiv:0905.2251](https://arxiv.org/abs/0905.2251).

[2] I. Beaton and S. Schoonhoven. On the unimodality of nearly well-dominated trees. [arXiv:2411.02288](https://arxiv.org/abs/2411.02288).

[3] M. Schaller. Unimodality of Domination Polynomials of Trees with Small Domination Gaps. [arXiv:2612.35698v1](https://arxiv.org/abs/2612.35698v1).

[4] Y. Imanov. Domination polynomials of all trees with at most 39 vertices, programs and complete results. Zenodo, [doi:10.5281/zenodo.24569605](https://doi.org/10.5281/zenodo.24569605).

[5] S. J. Silverman. Domination polynomials need not be unimodal. Zenodo, [doi:10.5281/zenodo.21587252](https://doi.org/10.5281/zenodo.21587252) (2026).

[6] Evidence Press. How many peaks can a bounded-degree domination polynomial have? Zenodo, [doi:10.5281/zenodo.24733204](https://doi.org/10.5281/zenodo.24733204) (2026).

[7] C. Hong. Unimodality of domination polynomials of forests with upper domination gap at most four. https://github.com/ARTHONG1/domination-polynomial-verification (2026).

[8] S. Heilman (contributor). Domination polynomials: finite counterexamples and eventual tree unimodality. [hexagon:2612.00651v1](https://hexagonmath.org/2612.00651v1) (2026).
