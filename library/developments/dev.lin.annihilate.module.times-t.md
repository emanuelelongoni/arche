---
id: dev.lin.annihilate.module.times-t
title: What if polynomials are the scalars?
status: draft
commission: the reading "what-if-polynomials-scalars" of the inquiry "annihilate" in docs/proposals/levels (issue 1297)
checks: dev.lin.annihilate.module.times-t/checks/
mathematics: dev.lin.annihilate.module.times-t/mathematics.yaml
raised: 2026-12-27
mathematics-changed: no
assumes: []
---

Here are two sentences. The first is about a finite abelian group, written with $+$.

*For each element $x$ there is a smallest whole number $n \ge 1$ with $n\,x = 0$. If $m\,x = 0$ for a whole number $m$, then $n$ divides $m$.*

The second is about an [operator][^operator] $T$ on a space of finite dimension.

*For each vector $v$ there is a monic polynomial $\mu$ of smallest degree with $\mu(T)\,v = 0$. If $h(T)\,v = 0$ for a polynomial $h$, then $\mu$ divides $h$.*

Read "polynomial" for "whole number", and the first sentence becomes the second. Is this only a likeness? Or are the two sentences one?

[^operator]: A linear map from a vector space to itself. For $f(t) = a_0 + a_1t + \dots + a_mt^m$ one puts $f(T) = a_0 + a_1T + \dots + a_mT^m$. A polynomial is *monic* if its highest coefficient is $1$.

:::write guess short | Translate a sentence
In a finite abelian group there is an element $x$ such that every $m$ with $m\,x = 0$ sends *all* elements to $0$. What would this say about an operator?
:::

## What is $t$ times a vector?

A [module over a ring][^module] is like a vector space, but the scalars come from a ring. Every abelian group is a module over the integers, and there is no choice: $3x$ must be $x + x + x$.

[^module]: An abelian group with a multiplication by the elements of the ring, for which the usual rules hold: $r(x + y) = rx + ry$, $(r + s)x = rx + sx$, $(rs)x = r(sx)$ and $1x = x$. See [What does it mean that a ring acts?](/read/dev.mod.first.action.what-a-ring-does)

Now take the ring $K[t]$ of the polynomials over a field $K$. Let $V$ be a vector space over $K$. We want to multiply vectors by polynomials, and a constant $c$ shall act as the number $c$.

:::pause
Somebody tells you what $t\,v$ is, for every $v$. Must $v \mapsto t\,v$ be a linear map? And what is then $(3t^2 + 2)\,v$?
+++
$t(v + w) = tv + tw$ is one of the rules. And $t(cv) = (tc)v = (ct)v = c(tv)$ for a number $c$. So it is linear. Call this operator $T$. Then $t^2v = t(tv) = T^2v$, and $(3t^2 + 2)\,v = 3T^2v + 2v$. Nothing is left to choose.
:::

So the only choice is an operator. And every operator $T$ is allowed: if one puts $p\,v = p(T)\,v$, the rules hold, because $(p + q)(T) = p(T) + q(T)$ and $(pq)(T) = p(T)\,q(T)$.

:::atom mod.operator.structure | Operators and module structures over polynomials are the same thing
Let $V$ be a vector space over a field $K$.

1. Let $T$ be an operator on $V$. With $p\,v = p(T)\,v$ the space $V$ becomes a module over $K[t]$, called $V_T$. Constants act as before, and $t\,v = T(v)$.
2. Suppose that $V$ is a module over $K[t]$ in which constants act as before. Then $T(v) = t\,v$ defines an operator on $V$, and $p\,v = p(T)\,v$ for every $p \in K[t]$ and $v \in V$.
3. These two ways are inverse to each other.
:::

:::aloud
$K[t]$ | K t, or: the polynomials in t over K
$V_T$ | V T
:::

*A space with an operator is one object: a module over $K[t]$.* The polynomials leave one place open, [the value of $t$](/read/dev.ring.free.universal.what-goes-for-x), and any operator may go there. (The operators on $V$ form a *$K$-algebra*: a ring whose elements can also be multiplied by numbers of $K$, in a way that fits with its product. A homomorphism of $K$-algebras out of $K[t]$ is fixed by the image of $t$, and every image is possible.)

::drills scalars

## The same words in two languages

Modules have [submodules, linear maps and quotients][^sub]. What are these for $V_T$?

[^sub]: A submodule is a subgroup that is closed under multiplication by scalars. A map $f$ between modules is linear if $f(x + y) = f(x) + f(y)$ and $f(rx) = rf(x)$. An isomorphism is a bijective linear map. In the quotient $M/N$ two elements count as equal if their difference lies in $N$.

:::pause
Let $U$ be a subspace of $V$. When is it closed under multiplication by all polynomials? And when does a linear map $P \colon V \to W$ respect multiplication by all polynomials, if $W$ has the operator $S$?
+++
It is enough to look at $t$, because everything else is made of constants and $t$. So $U$ must be [invariant][^invariant]: $T(U) \subseteq U$. (Then the quotient is the space $V/U$ with the operator $v + U \mapsto Tv + U$.) And $P$ must satisfy $P(Tv) = S(Pv)$ for all $v$, that is, $PT = SP$.
:::

[^invariant]: See [What does a kept subspace look like in the matrix?](/read/dev.lin.invariant.blocks.deck-of-cards)

:::atom mod.operator.maps | Maps of polynomial modules commute with the operators
Let $T$ be an operator on a vector space $V$ over $K$, and $S$ an operator on a vector space $W$ over $K$. A map $f \colon V \to W$ is $K[t]$-linear from $V_T$ to $W_S$ if and only if it is $K$-linear and

$$f(T(v)) = S(f(v)) \qquad \text{for all } v \in V .$$
:::

:::atom lin.annihilate.submodules | What an operator looks like when polynomials are the scalars
Let $T$ be an operator on a vector space $V$ over a field $K$, and let $V_T$ be the module over $K[t]$ of this page.

(a) The submodules of $V_T$ are exactly the subspaces of $V$ that are invariant under $T$. For $v \in V$ the submodule of all multiples $f\,v$ with $f \in K[t]$ is the cyclic subspace $\{f(T)v : f \in K[t]\}$.

(b) Let $S$ be an operator on a vector space $W$ over $K$. The modules $V_T$ and $W_S$ are isomorphic if and only if there is a bijective linear map $P \colon V \to W$ with $PT = SP$.

(c) Let $A$ and $B$ be $n$ by $n$ matrices over $K$. The modules that they define on $K^n$ are isomorphic if and only if $A$ and $B$ are similar.

(d) $V$ has finite dimension if and only if $V_T$ is generated by finitely many elements and there is a polynomial $f \ne 0$ with $f(T) = 0$.
:::

Part (c) changes a question about matrices into a question about modules. Are two matrices [similar][^similar], that is, the same operator in two bases? *Are two modules isomorphic?*

[^similar]: $B = PAP^{-1}$ for an invertible matrix $P$.

::drills translate

## One generator

The multiples of one element $x$ of an abelian group are $0, x, 2x, 3x, \dots$ and their negatives. If $x$ has the finite order $n$, they behave like the [remainders modulo $n$][^walk]. Now say the same about a vector.

[^walk]: ![six]
  An element of order $6$: each arrow adds $x$, and after six steps one is back at $0$. See [What can one element generate?](/read/dev.mod.first.cyclic.one-element)

:::pause
Let $\mu_v$ be the smallest equation of $v$, as in the opening. When do two polynomials $p$ and $q$ give the same vector, $p\,v = q\,v$?
+++
Exactly if $(p - q)\,v = 0$, that is, if $\mu_v$ divides $p - q$. In the same way $m\,x = m^\prime\,x$ exactly if $n$ divides $m - m^\prime$. So the multiples of $v$ behave like the polynomials modulo $\mu_v$.
:::

:::atom lin.cyclic.quotient | A cyclic subspace is the polynomials with some of them identified
Let $T$ be a linear operator on a vector space $V$ over a field $K$, of any dimension, and let $v \in V$. The polynomials $p$ with $p(T)v = 0$ form an ideal $\operatorname{ann}(v)$ of $K[t]$. The map

$$\begin{aligned} K[t]/\operatorname{ann}(v) &\to \langle v \rangle_T, \\ p + \operatorname{ann}(v) &\mapsto p(T)v, \end{aligned}$$

onto the cyclic subspace $\langle v \rangle_T = \{p(T)v : p \in K[t]\}$ is well defined, and it is an isomorphism of $K[t]$-modules. Multiplication by $t$ on the left corresponds to $T$ on the right.
:::

:::aloud
$\operatorname{ann}(v)$ | the annihilator of v
$\langle v \rangle_T$ | the span of v under T
:::

(An *ideal* is a submodule of the ring itself. In finite dimension $\operatorname{ann}(v)$ consists of the multiples of $\mu_v$. One writes $(f)$ for the ideal of all multiples of $f$.)

This is why the word *cyclic* is used for groups and for subspaces. A space of finite dimension $n \ge 1$ [that one vector carries](/read/dev.lin.annihilate.cyclic.move-the-list) is, up to isomorphism, $K[t]$ modulo one polynomial of degree $n$, and the operator is multiplication by $t$. In the basis $1, t, \dots, t^{n-1}$ its matrix is the companion matrix.

::live lin-annihilate/two-columns

::drills generator

## The dictionary

| Abelian groups | Operators |
|---|---|
| the ring $\mathbb{Z}$ | the ring $K[t]$ |
| finite | of finite dimension |
| subgroup | invariant subspace |
| homomorphism | linear map with $PT = SP$ |
| order of $x$ | $\mu_v$ |
| smallest $n \ge 1$ with $nx = 0$ for all $x$ | $\mu_T$ |
| number of elements | $\chi_T$ |
| cyclic group, $\mathbb{Z}/n$ | cyclic subspace, $K[t]/(\mu_v)$ |

Here [$\mu_T$ and $\chi_T$][^two] belong to the whole operator. Why does $\chi_T$ stand beside the number of elements? The group $\mathbb{Z}/n$ has $n$ elements, and multiplication by $t$ on $K[t]/(f)$ has the characteristic polynomial $f$, for monic $f$ of degree at least $1$.

[^two]: $\mu_T$ is the monic polynomial of smallest degree with $\mu_T(T) = 0$, and $\chi_T(t) = \det(t - T)$ is the characteristic polynomial.

Try it. In a finite abelian group the smallest $n \ge 1$ that sends all elements to $0$ divides the number of elements.

:::pause
What does this become on the right? And what becomes of the sentence that you translated at the beginning?
+++
$\mu_T$ divides $\chi_T$: this is [the theorem of Cayley and Hamilton](/read/dev.lin.annihilate.own.four-zeros). And the sentence at the beginning says that there is a vector $v$ with $\mu_v = \mu_T$. For if $h\,v = 0$ implies $h(T) = 0$, then $\mu_T$ divides $\mu_v$, and the other direction always holds. In finite dimension [this is true](/read/dev.lin.annihilate.cyclic.move-the-list). It is true for groups too, and the problem "One proof, read twice" contains the main step for both.
:::

A dictionary proves nothing. But often one proof works on both sides, because in both rings [one can divide with remainder](/read/dev.lin.annihilate.equation.one-more-than-itself). *Then one proves one theorem about modules, and reads it twice.*

At the beginning of this inquiry [two proofs stood side by side](/read/dev.lin.annihilate.equation.one-more-than-itself), one about an element of a group and one about an operator. Now they have one trunk. Let $R$ be $\mathbb{Z}$ or $K[t]$, and let $x$ be an element of a module over $R$ with $r\,x = 0$ for some $r \ne 0$. In a finite group there is always such an $r$, because the multiples $x, 2x, 3x, \dots$ cannot all be different. In finite dimension there is one, because the vectors $v, Tv, T^2v, \dots$ cannot all be independent.

::proofs one-trunk

So the two sentences at the beginning are one, read over two rings. Only the reason why some $r \ne 0$ gives $r\,x = 0$ is given for each ring separately. (And the operator itself? The operators on $V$ form a module too, with $p \cdot A = p(T)A$. Take the identity as $x$. Then $p \cdot x = 0$ says $p(T) = 0$.)

The most beautiful example is still to come: every finite abelian group is a direct sum of cyclic groups, and the same theorem over $K[t]$ gives a normal form for every matrix.

::drills dictionary

:::write whole-proof proof | Reading an operator as a module
Let $T$ be an operator on a vector space $V$ over a field $K$, and let $V_T$ be $V$ as a module over $K[t]$, with $f\,v = f(T)v$. Prove without looking back:

(a) A subset $U$ of $V$ is a submodule of $V_T$ if and only if it is a subspace with $T(U) \subseteq U$.

(b) Let $S$ be an operator on $W$. A $K$-linear map $P \colon V \to W$ is $K[t]$-linear from $V_T$ to $W_S$ if and only if $PT = SP$.

(c) $V$ has finite dimension if and only if $V_T$ is generated by finitely many elements and $f(T) = 0$ for some $f \ne 0$.
+++ hint
(c) Let $v_1, \dots, v_m$ generate the module. Replace the polynomials in front of them by their remainders modulo $f$.
+++
(a) A submodule is closed under sums, under constants and under $t$. So it is a subspace with $T(U) \subseteq U$. Conversely, such a subspace is closed under $T, T^2, \dots$, and so under each $f(T)$.

(b) If $P$ is $K[t]$-linear, then $P(Tv) = P(t\,v) = t\,P(v) = S(Pv)$. Conversely, let $PT = SP$. Then $PT^i = S^iP$ for each $i$, one step at a time. As $P$ is $K$-linear, $Pf(T) = f(S)P$ for each polynomial $f$, and this says $P(f\,v) = f\,P(v)$.

(c) Let $V$ have the finite dimension $n$. A basis generates $V$ already with constants. And $I, T, \dots, T^{n^2}$ are $n^2 + 1$ elements of a space of dimension $n^2$, so there is a relation. Conversely let $v_1, \dots, v_m$ generate $V_T$, and let $f(T) = 0$ with $f \ne 0$ of degree $d$. Each vector is $g_1(T)v_1 + \dots + g_m(T)v_m$. Divide $g_j = q_jf + r_j$. Then $g_j(T) = r_j(T)$, where $r_j$ is $0$ or of degree less than $d$. So the $md$ vectors $T^iv_j$ with $0 \le i < d$ span $V$.
:::

:::recall guess
This was your translation:
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- A vector space with an operator is the same as a module over $K[t]$. The variable $t$ acts as the operator.
- Submodules are the invariant subspaces. The $K[t]$-linear maps are the $K$-linear maps $P$ with $PT = SP$. Similar matrices give isomorphic modules, and only these do.
- The multiples of one vector form the module $K[t]/\operatorname{ann}(v)$, just as the multiples of one element of order $n$ form $\mathbb{Z}/n$.
- Abelian groups and operators have a common dictionary, because both are modules. Often one proof serves both, because $\mathbb{Z}$ and $K[t]$ both allow division with remainder.
:::

## Problems

:::write one-proof proof | One proof, read twice
Let $R$ be $\mathbb{Z}$ or $K[t]$, and let $M$ be a module over $R$. For $x \in M$ let $a \ne 0$ be such that $r\,x = 0$ exactly if $a$ divides $r$. For $y \in M$ let $b \ne 0$ be such that $r\,y = 0$ exactly if $b$ divides $r$. Suppose that $a$ and $b$ are coprime.

(a) Show that $r(x + y) = 0$ exactly if $ab$ divides $r$.

(b) Read this for $R = \mathbb{Z}$, and then for $R = K[t]$. Which two theorems are these?
+++ hint
(a) If $r(x + y) = 0$, multiply by $b$.
+++
(a) $ab$ sends $x$ and $y$ to $0$. So it sends $x + y$ to $0$, and so does every multiple of $ab$. Conversely let $r(x + y) = 0$. Multiply by $b$: $rb\,x = -r\,b\,y = 0$. So $a$ divides $rb$, and as $a$ and $b$ are coprime, $a$ divides $r$. In the same way $b$ divides $r$. Now write $r = as$. As $b$ divides $as$ and is coprime to $a$, it divides $s$. So $ab$ divides $r$.

(b) For $\mathbb{Z}$: if two elements of an abelian group have coprime orders $a$ and $b$, their sum has the order $ab$. This is known from [the orders of commuting elements](/read/dev.grp.foundations.order-of-commuting-product.two-orders). For $K[t]$: if $\mu_v$ and $\mu_w$ are coprime, then $\mu_{v+w} = \mu_v\mu_w$. *Both rings are commutative, and only one more property was used: if $a$ divides $rb$ and is coprime to $b$, it divides $r$.*
:::

:::write divisors-and-subspaces proof | Counting the invariant subspaces
Let $T$ be an operator on a space of finite dimension over $K$ with a cyclic vector $v$, that is, $V_T$ consists of the multiples of $v$. Let $f = \mu_v$.

(a) For each monic divisor $g$ of $f$ let $U_g$ be the set of all multiples of $g\,v$. Show that these are all of the invariant subspaces, each exactly once.

(b) How many invariant subspaces has the derivative on the real polynomials of degree at most $3$? And the diagonal matrix with $1, 2, 3$ over $\mathbb{R}$?

(c) Which theorem about the group $\mathbb{Z}/n$ is this? And why does the count by divisors fail for the identity on $\mathbb{R}^2$?
+++ hint
(a) Let $U$ be invariant. Look at all polynomials $p$ with $p\,v \in U$, and take a monic one of smallest degree.
+++
(a) $U_g$ is a submodule. Let $U$ be any submodule, and let $g$ be a monic polynomial of smallest degree with $g\,v \in U$. (There is one, for $f\,v = 0 \in U$.) Let $p\,v \in U$, and divide: $p = qg + r$. Then $r\,v \in U$, so $r = 0$ by the choice of $g$. As every vector is $p\,v$ for some $p$, the subspace $U$ consists exactly of the multiples of $g\,v$. And $p\,v \in U$ exactly if $g$ divides $p$. For $p = f$ we see that $g$ divides $f$. Now start with a monic divisor $g$ of $f$. If $p\,v \in U_g$, then $p\,v = qg\,v$ for some $q$, so $f$ divides $p - qg$. As $g$ divides $f$, it divides $p$. So $g$ is the monic polynomial of smallest degree with $g\,v \in U_g$, and different $g$ give different $U_g$.

(b) For the derivative $v = x^3$ is cyclic, with $f = t^4$. The monic divisors are $1, t, t^2, t^3, t^4$. So there are $5$: the polynomials of degree at most $3$, $2$, $1$, $0$, and $\{0\}$. For the diagonal matrix $v = (1, 1, 1)$ is cyclic, with $f = (t - 1)(t - 2)(t - 3)$. Each factor may be taken or left, so there are $8$.

(c) The subgroups of $\mathbb{Z}/n$ belong to the divisors of $n$, [one for each](/read/dev.grp.foundations.subgroups-of-cyclic.every-divisor). The identity on $\mathbb{R}^2$ has no cyclic vector, and every line is invariant. So there are infinitely many. *In the same way, for a prime number $\ell$, the group $\mathbb{Z}/\ell \times \mathbb{Z}/\ell$ has more subgroups than $\ell^2$ has divisors.*
:::
