---
id: dev.mod.scalars.one-module.forget-the-operator
title: Can one module know its whole ring?
status: draft
commission: the reading "what-one-module-knows" of the inquiry "modules-first" in docs/proposals/levels/designs/modules-first.yaml
mathematics: dev.mod.scalars.one-module.forget-the-operator/mathematics.yaml
assumes: []
raised: 2026-12-28
mathematics-changed: yes
---

Take the matrix

$$T = \begin{pmatrix} 1 & 1 & 0 \\ 0 & 1 & 0 \\ 0 & 0 & 1 \end{pmatrix}$$

with entries modulo $3$. There are $3^9 = 19683$ matrices of this size, and $243$ of them commute with $T$. Somebody writes these $243$ on a sheet and gives it to you. They do not say which matrix they started from.

Can you find out? The matrix $T$ itself commutes with all of them, for that is why they are on the sheet. So does every polynomial in $T$, such as $T^2 + 2T + 1$. But perhaps other matrices do as well.

:::write guess line
Which matrices commute with everything that commutes with $T$? Only the polynomials in $T$, or more? Guess before you calculate.
:::

## By hand

Write $T = 1 + E$, where $E$ has a single $1$, in the first row and the second column, and $0$ elsewhere. A matrix $B$ commutes with $T$ exactly if $BE = EB$. Now $BE$ has the first column of $B$ as its second column, and $EB$ has the second row of $B$ as its first row. [Compare the two][^compare]:

[^compare]: $\begin{pmatrix} 0 & b_{11} & 0 \\ 0 & b_{21} & 0 \\ 0 & b_{31} & 0 \end{pmatrix} = \begin{pmatrix} b_{21} & b_{22} & b_{23} \\ 0 & 0 & 0 \\ 0 & 0 & 0 \end{pmatrix}$

$$b_{11} = b_{22} , \qquad b_{21} = b_{23} = b_{31} = 0 .$$

So the matrices on the sheet are

$$B = \begin{pmatrix} p & q & x \\ 0 & p & 0 \\ 0 & y & z \end{pmatrix}$$

with any $p, q, x, y, z$. That makes $3^5 = 243$.

:::pause
Which matrices $C$ commute with all of these? Three well-chosen $B$ are enough. Try the one with $z = 1$, the one with $q = 1$ and the one with $x = 1$, all other letters $0$.
+++
Let $z = 1$, and the rest $0$. This $B$ keeps the third coordinate and forgets the others. $C$ commutes with it only if $c_{13} = c_{23} = c_{31} = c_{32} = 0$.

The one with $q = 1$ is $E$. As before $c_{21} = 0$ and $c_{11} = c_{22}$.

Let $x = 1$, and the rest $0$. Then $CB$ has the first column of $C$ in third place, and $BC$ has the third row of $C$ in first place. So $c_{11} = c_{33}$.

What remains is $C = c_{11} + c_{12}E$, and this is $(c_{11} - c_{12}) + c_{12}T$, a polynomial in $T$.
:::

There are nine such matrices. So the sheet with the $243$ matrices knows the ring of all polynomials in $T$. It does not know $T$ itself, for $1 + 2E$ or $E$ would have given the same sheet. Is this luck?

::live mod-scalars/sheet

## Say it with modules

A vector space $V$ with an operator $T$ is [a module over the polynomials][^kt], where $t$ acts as $T$. The matrices that commute with $T$ are the linear maps of this module to itself. So we have an additive map $C$ of a module $M$ that commutes with all linear maps $M \to M$, and we ask whether it is multiplication by an element of the ring.

[^kt]: A polynomial $f$ acts on $v$ as $f(T)v$. Linear maps between such modules are the linear maps of spaces that commute with the operators. [More about this](/read/dev.lin.annihilate.module.times-t).

If one asks this for a rule on *all* modules at once, [the answer is yes][^rules]. The proof asks the ring what becomes of $1$, and carries the answer to every element $m$ of every module by the linear map $x \mapsto xm$. But now there is only one module, and the ring is not there to be asked.

[^rules]: Let $t_M : M \to M$ be given for all $R$-modules, with $f(t_M(m)) = t_N(f(m))$ for all linear $f$. Then $t_M(m) = rm$ with $r = t_R(1)$. [Which rules work on all modules at once?](/read/dev.mod.scalars.rules.endless-factorials)

What can play the part of $1$? We need an element $v$ of $M$ that can be sent to each $m$ in $M$ by a linear map. Suppose that there is a linear map $u : M \to R$ with $u(v) = 1$. Then $x \mapsto u(x)m$ is a linear map from $M$ to $M$, [through the ring and back][^detour], and it sends $v$ to $1 \cdot m = m$.

[^detour]: ![detour]
  From $M$ into the ring by $u$, and back to $M$ by $r \mapsto rm$. The element $v$ goes to $1$ and then to $m$.

:::pause
Let $C$ be additive and commute with all linear maps $M \to M$, and let $u(v) = 1$. Find $r$ with $C(m) = rm$ for all $m$.
+++
Let $f(x) = u(x)m$. Then $C(m) = C(f(v)) = f(C(v)) = u(C(v))\,m$. So $r = u(C(v))$, and this does not depend on $m$.
:::

Sometimes one element is not enough, but several do the work together.

:::atom mod.scalars.one-module | One module can know its ring
Let $R$ be a ring with $1$ and $M$ a left $R$-module. Suppose that there are linear maps $u_1, \dots, u_n : M \to R$ and elements $m_1, \dots, m_n$ of $M$ with

$$u_1(m_1) + \dots + u_n(m_n) = 1 .$$

Let $C : M \to M$ be an additive map that commutes with every linear map $M \to M$. Then there is exactly one $r$ in $R$ with $C(m) = rm$ for all $m$ in $M$.
:::

We say then that $M$ *knows* its ring $R$: the maps that commute with all linear maps of $M$ are multiplications by elements of $R$, and different elements give different maps. If the values of linear maps from $M$ to $R$ add up to $1$ as in the theorem, we say that they *reach* $1$.

:::pause
Prove it. Which linear maps from $M$ to $M$ do you use? Where do you need that $C$ is additive?
+++
Fix $m$, and let $f_i(x) = u_i(x)m$. These are linear, and $\sum f_i(m_i) = \sum u_i(m_i)\,m = m$. So
$$\begin{aligned} C(m) &= \sum C(f_i(m_i)) = \sum f_i(C(m_i)) \\ &= \sum u_i(C(m_i))\,m = rm \end{aligned}$$
with $r = \sum u_i(C(m_i))$. At the first equality sign $C$ was pulled into a sum.

There is only one $r$. If $sm = 0$ for all $m$ in $M$, then $s = s\sum u_i(m_i) = \sum u_i(sm_i) = 0$. Apply this to the difference $s$ of two such elements.
:::

::drills reach

## Why it was no luck

Let $V \ne 0$ be a space of finite dimension over a field $K$, with an operator $T$. As a module over all polynomials it never reaches $1$. For $f(T) = 0$ for some polynomial $f \ne 0$, and so $f$ kills every value of every linear map $V \to K[t]$, while it does not kill $1$. But this only means that too many scalars are there. Let $\mu$ be [the monic polynomial of least degree][^minimal] with $\mu(T) = 0$, and take the ring $R = K[t]/(\mu)$. [It acts on $V$ too][^quotient], with the same linear maps. And two polynomials that differ by a multiple of $\mu$ now count as one, as they should.

[^minimal]: *Monic* means that the highest coefficient is $1$. For the matrix of the opening $\mu = (t - 1)^2$.

[^quotient]: If an ideal $I$ kills all of $M$, then $M$ is a module over $R/I$. [More about it](/read/dev.mod.first.cyclic.one-element).

We look for a vector $v$ and a linear map $u : V \to R$ with $u(v) = 1$.

*The vector.* If $u(v) = 1$, then a polynomial that kills $v$ kills $1$ in $R$, so it is a multiple of $\mu$. So $v$ must not be killed by anything less than $\mu$. [There is always such a vector](/read/dev.lin.annihilate.cyclic.move-the-list). In the opening $e_2$ is one. Then the multiples $f(T)v$ form an invariant subspace $W$ that looks just like $R$, with $v$ in the place of $1$.

*The map.* It is enough to find an invariant subspace $C$ with $V = W \oplus C$. Then the projection to $W$ along $C$ commutes with $T$, and with $W \cong R$ it gives $u$. An invariant subspace [need not have an invariant complement](/read/dev.lin.invariant.blocks.deck-of-cards). But this $W$ has one. The reason is a trick with a functional.

:::pause
In the opening $v = e_2$ and $W$ is spanned by $e_2$ and $Te_2 = e_1 + e_2$. Let $\varphi$ read off the first coordinate. Which vectors $x$ satisfy $\varphi(T^ix) = 0$ for all $i \ge 0$? Why do they form an invariant subspace?
+++
$\varphi(x) = x_1$ and $\varphi(Tx) = x_1 + x_2$. Both are $0$ exactly for the multiples of $e_3$. For these, all further $T^ix = x$ have the first coordinate $0$ too. So $C$ is spanned by $e_3$, and $V = W \oplus C$.

If $x$ satisfies all the conditions, then so does $Tx$, because the conditions for $Tx$ are among those for $x$.
:::

In general let $k$ be the degree of $\mu$. Then $v, Tv, \dots, T^{k-1}v$ is a basis of $W$. Choose a functional $\varphi$ on $V$ that is $0$ at $v, \dots, T^{k-2}v$ and $1$ at $T^{k-1}v$. This is possible, since independent vectors [belong to a basis](/read/dev.lin.bases.existence.always-a-basis). Let $C$ be the set of all $x$ with $\varphi(T^ix) = 0$ for all $i \ge 0$.

- $C$ is invariant.
- $C$ is large. As $T^k$ is a combination of $1, T, \dots, T^{k-1}$, the first $k$ conditions imply all others. [Each lowers the dimension by at most one][^conditions], so $\dim C \ge \dim V - k$.
- $C$ meets $W$ only in $0$. An element of $W$ other than $0$ is $g(T)v$ with $g \ne 0$ of some degree $j < k$. Apply $T$ to it $k - 1 - j$ times. Now $T^{k-1}v$ appears with the highest coefficient of $g$, and otherwise only lower powers. So $\varphi$ does not vanish there.

[^conditions]: See [How much must two subspaces share?](/read/dev.lin.dimension.meeting.forced-to-share)

As $\dim W = k$, the dimensions leave no gap, and $V = W \oplus C$. So $V$ reaches $1$ as a module over $R$, and $V$ knows $R$.

:::atom mod.scalars.double-commutant | What commutes with all that commutes with an operator
Let $V$ be a vector space of finite dimension over a field $K$, and let $T$ and $S$ be operators on $V$. The following say the same.

(a) $S$ commutes with every operator that commutes with $T$.

(b) $S = p(T)$ for a polynomial $p$ with coefficients in $K$.
:::

:::recall guess
Only the polynomials in $T$ commute with everything that commutes with $T$. This holds for every matrix over every field.
:::

::drills twice

## Where one is out of reach

*Two columns together.* Let $R$ be the ring of all matrices with two rows and two columns over a field $K$, acting on the columns $K^2$. A linear map $u : K^2 \to R$ has only values of rank at most $1$, so a single value is never the identity. But let $u_1(x)$ be the matrix with $x$ as first column and $0$ as second, and $u_2(x)$ the one with $x$ as second column. Then $u_1(e_1) + u_2(e_2) = 1$. So the columns know the ring of all matrices.

*Too few scalars.* Now let only the triangular matrices $\begin{pmatrix} a & b \\ 0 & d \end{pmatrix}$ act on the same columns. Which linear maps $K^2 \to K^2$ commute with all of them? Only the multiples of the identity, as before. And *every* matrix commutes with those. So if one starts with the triangular matrices and [commutes twice][^clouds], one does not come back to them. One ends with all matrices.

[^clouds]: ![clouds]
  An arrow leads to the matrices that commute with all of those where it begins. Above it goes from the polynomials in $T$ to the sheet and back. Below it goes from the triangular matrices to the multiples of $1$, and from there to all matrices.

:::pause
Why can the triangular ring not be reached? Show that $u(e_1)$ is a multiple of $E_{12}$ and $u(e_2)$ a multiple of $E_{22}$, for each linear map $u$ from the columns to the triangular matrices. ($E_{ij}$ has a $1$ in row $i$ and column $j$ and $0$ elsewhere.)
+++
$e_2 = E_{22}e_2$, so $u(e_2) = E_{22}u(e_2)$. This matrix has only its second row, and as it is triangular, it is $cE_{22}$. And $e_1 = E_{12}e_2$, so $u(e_1) = E_{12}\,cE_{22} = cE_{12}$. All values have the first column $0$, so no sum of values is $1$.
:::

::live mod-scalars/two-by-two

*The fractions.* Every additive map $f : \mathbb{Q} \to \mathbb{Q}$ is multiplication by a fraction, and so any two of them commute. Halving is one. It commutes with all additive maps and is not multiplication by an integer. So $\mathbb{Q}$ does not know the integers.

:::pause no
One might think that $M$ knows $R$ as soon as no element of $R$ except $0$ kills all of $M$. Is this true?
+++
[It is not](/atom/mod.scalars.false-faithful). No integer except $0$ kills $\mathbb{Q}$. The proof stops at its first line, because every additive map $u : \mathbb{Q} \to \mathbb{Z}$ is $0$: the integer $u(x) = n\,u(\frac xn)$ is divisible by every $n \ge 1$. So $1$ is far out of reach.
:::

Even if $1$ is out of reach, a module may still know its ring. Take the group $M$ of all fractions whose denominators, in lowest terms, [are not divisible by the square of a prime][^squarefree]. Here too every additive map $M \to \mathbb{Z}$ is $0$. But every additive map $M \to M$ is multiplication by an integer.

[^squarefree]: Such as $\frac1{30}$ or $\frac56$, but not $\frac14$. If $x$ is in $M$ and the prime $p$ does not divide its denominator, then $\frac xp$ is in $M$, so $p$ divides $u(x)$. This holds for infinitely many $p$, so $u(x) = 0$. An additive map $f$ of $M$ to itself is multiplication by $c = f(1)$. If a prime $p$ divided the denominator of $c$, then $f(\frac1p) = \frac cp$ would have a denominator divisible by $p^2$.

::drills integers

:::write whole-proof proof | Through the ring and back
Let $R$ be a ring with $1$, $M$ a left $R$-module, $v$ in $M$ and $u : M \to R$ linear with $u(v) = 1$. Let $C : M \to M$ be a map that commutes with every linear map $M \to M$. Prove that there is exactly one $r$ in $R$ with $C(m) = rm$ for all $m$. Did you need that $C$ is additive? Then find $u$ and $v$ for the abelian group $M = \mathbb{Z}/2 \oplus \mathbb{Z}/4$ as a module over $\mathbb{Z}/4$, and say which maps commute with all additive maps $M \to M$.
+++ hint
$x \mapsto u(x)m$.
+++
For $m$ in $M$ the map $f(x) = u(x)m$ is linear, since $f(sx) = u(sx)m = s\,u(x)m$, and $f(v) = m$. So $C(m) = C(f(v)) = f(C(v)) = u(C(v))\,m$. With $r = u(C(v))$ this is $C(m) = rm$. If $rm = r'm$ for all $m$, then $r - r' = (r - r')u(v) = u((r - r')v) = u(0) = 0$. That $C$ is additive was not needed here, because there was only one summand.

For $M = \mathbb{Z}/2 \oplus \mathbb{Z}/4$ let $u(x, y) = y$ and $v = (0, 1)$. The additive maps of $M$ are its $\mathbb{Z}/4$-linear maps. So the maps that commute with all of them are the multiplications by $0, 1, 2, 3$. These are four different maps, since $1$ is reached.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- If a proof asks a module that is no longer there, look for something that can play its part. Here it is an element that a linear map sends to $1$.
- A linear map to the ring, followed by $r \mapsto rm$, sends an element to any place one likes.
- What commutes with everything that commutes with an operator on a space of finite dimension is a polynomial in this operator.
- For a ring generated by several operators this may fail, as the triangular matrices show.
- That only $0$ kills a module is not enough for the module to know its ring.
:::

## Problems

:::write who-knows proof | Which groups know the integers?
Which additive maps commute with *all* additive maps $M \to M$? Does one of them come from no integer?

(a) $M = \mathbb{Z} \oplus \mathbb{Z}/2$

(b) $M = \mathbb{Z}/m \oplus \mathbb{Z}/n$, where $m, n \ge 1$ and $m$ divides $n$

(c) the group $M$ of all fractions whose denominators are powers of $2$

(d) the direct sum $M$ of all $\mathbb{Z}/p$, one for each prime number $p$
+++ hint
(d) What can an additive map do to the elements that $p$ kills?
+++
(a) Only the multiplications by integers. The projection to $\mathbb{Z}$ has the value $1$ at $(1, 0)$, so the theorem applies with $R = \mathbb{Z}$.

(b) Only the multiplications by integers, and there are $n$ different ones. $M$ is a module over $\mathbb{Z}/n$, and the projection to $\mathbb{Z}/n$ has the value $1$ at $(0, 1)$.

(c) If $f$ is additive and $c = f(1)$, then $2^kf(\frac a{2^k}) = f(a) = ac$. So $f$ is multiplication by $c$. All additive maps are multiplications by elements of $M$, and they commute with each other. So all of them qualify, and halving comes from no integer.

(d) The summand $\mathbb{Z}/p$ consists of the elements that $p$ kills. So each additive map sends it to itself, and there it is multiplication by a remainder $r_p$. Conversely the remainders may be chosen as one likes, one for each $p$, and all these maps commute. Take $r_2 = 0$ and $r_p = 1$ for all other $p$. An integer $N$ that does the same would have $N - 1$ divisible by all odd primes, so $N = 1$. But $1$ does not act as $0$ on $\mathbb{Z}/2$.
:::

:::write count proof | More on the sheet, fewer polynomials
Let $T$ be an operator on a space $V$ of finite dimension $n \ge 1$, whose minimal polynomial has the degree $n$. Show that every operator that commutes with $T$ is a polynomial in $T$. Then let $T$ be the diagonal matrix with $1, 1, 2$ on the diagonal, over the rational numbers. Find all matrices that commute with $T$, and all that commute with these.
+++ hint
In the first part there is a vector $v$ with $W = V$.
+++
There is a vector $v$ that is killed only by multiples of the minimal polynomial. So $v, Tv, \dots, T^{n-1}v$ are independent, and they are a basis of $V$. Let $S$ commute with $T$. Then $Sv = p(T)v$ for some polynomial $p$. So $S(T^iv) = T^iSv = T^ip(T)v = p(T)(T^iv)$. Thus $S$ and $p(T)$ agree on a basis, and $S = p(T)$.

For the diagonal matrix, $B$ commutes with $T$ exactly if it keeps the two eigenspaces. So it consists of a block with two rows and two columns and a single entry, and these matrices form a space of dimension $5$. What commutes with all of them also commutes with $T$, so it consists of such blocks too. The first block commutes with all matrices of its size, so it is a multiple of the identity. So these are the diagonal matrices with $a, a, b$. Each is a polynomial in $T$, namely $(2a - b) + (b - a)T$.
:::

:::write circle-of-remainders proof | The fractions modulo one know more
Let $C = \mathbb{Q}/\mathbb{Z}$ be the group of the fractions, where two count as equal if they differ by an integer. Show that any two additive maps $C \to C$ commute. Is each of them multiplication by an integer?
+++ hint
Where can $\frac1n$ go?
+++
Let $h : C \to C$ be additive. As $n$ kills $\frac1n$, it kills $h(\frac1n)$, so $h(\frac1n) = \frac{r_n}n$ for some integer $r_n$. So $h$ multiplies every fraction with the denominator $n$ by $r_n$. Let $h'$ be another additive map, with integers $r_n'$. Then $h(h'(\frac kn)) = \frac{r_nr_n'k}n = h'(h(\frac kn))$.

Not every $h$ is multiplication by an integer. For example let $h(x) = 0!\,x + 1!\,x + 2!\,x + \cdots$, a sum in which only finitely many terms are not $0$ for each $x$. [No integer does the same](/read/dev.mod.scalars.rules.endless-factorials) on all clocks, and the clock with $n$ hours lies in $C$ as the multiples of $\frac1n$.
:::
