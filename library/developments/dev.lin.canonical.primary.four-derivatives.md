---
id: dev.lin.canonical.primary.four-derivatives
title: How do the factors of a polynomial split a space?
status: draft
commission: the reading "how-factors-polynomial-split-space" of the inquiry "canonical" in docs/proposals/levels (issue 1651)
checks: dev.lin.canonical.primary.four-derivatives/checks/
mathematics: dev.lin.canonical.primary.four-derivatives/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

A function $y$ from $\mathbb{R}$ to $\mathbb{R}$ comes back after four derivatives:

$$y^{(4)} = y .$$

That is all you are told. Do not try to find $y$. Add half of its second derivative to one half of it, and take the same away from the other half:

$$p = \tfrac12(y + y^{\prime\prime}), \qquad q = \tfrac12(y - y^{\prime\prime}) .$$

:::pause
Calculate $p^{\prime\prime}$ and $q^{\prime\prime}$. What have you found out about $y$?
+++
$p^{\prime\prime} = \frac12(y^{\prime\prime} + y^{(4)}) = \frac12(y^{\prime\prime} + y) = p$, and $q^{\prime\prime} = \frac12(y^{\prime\prime} - y) = -q$. And $p + q = y$. So $y$ is the sum of two functions that satisfy much simpler equations: one comes back after two derivatives, and the other comes back with the opposite sign.
:::

Nobody has solved anything, and already the problem has fallen into two smaller ones.

:::aloud
$y^{\prime\prime}$ | y double prime, or: the second derivative of y
$y^{(4)}$ | the fourth derivative of y
:::

:::write guess line | Write your guess
Where do the two halves come from? And would the same trick take $y^{\prime\prime} = 2y^\prime - y$ apart, which says $(D - 1)(D - 1)y = 0$ for the derivative $D$?
:::

## The recipe

Let $D$ be the derivative. It is [an operator][^operator] on the space of all solutions, and there $D^4 - 1 = 0$. The polynomial has two factors, $t^4 - 1 = (t^2 - 1)(t^2 + 1)$. And

$$p = \tfrac12(D^2 + 1)y, \qquad q = -\tfrac12(D^2 - 1)y .$$

[^operator]: A linear map from a space to itself. If $y^{(4)} = y$, then $y^\prime$ satisfies the same equation, so $D$ keeps this space.

So each part is made with one of the factors. *The part that the first factor kills is made with the second one.* This is no surprise: apply $D^2 - 1$ to $p$, and you get $\frac12(D^4 - 1)y = 0$. The real question is why the two parts add up to $y$. The reason is an equation between polynomials, in which no function occurs:

$$1 = \tfrac12(t^2 + 1) - \tfrac12(t^2 - 1) .$$

For which other factors is there such an equation? You know the answer from whole numbers. The numbers $4$ and $3$ have no common factor, and $1 = 4 - 3$. In general $1 = ax + by$ has a solution in integers, which may be negative, [exactly if $a$ and $b$ are coprime](/read/dev.nt.division.linear-equation.reached-from-two). The reason is division with remainder, and polynomials over a field have it too. So [the same is true for them][^bezout].

[^bezout]: Two polynomials $f$ and $g$ over a field are *coprime* if only constants divide both. Then there are polynomials $a$ and $b$ with $af + bg = 1$. One finds them by dividing with remainder again and again, as for numbers.

:::pause
Let $T$ be an operator with $f(T)g(T) = 0$, where $f$ and $g$ are coprime, and let $af + bg = 1$. Write any vector $v$ as a sum of a part that $f(T)$ kills and a part that $g(T)$ kills.
+++
Put $T$ into the equation and apply both sides to $v$:

$$v = b(T)g(T)v + a(T)f(T)v .$$

Polynomials in one operator commute. So $f(T)$ sends the first part to $b(T)f(T)g(T)v = 0$, and $g(T)$ kills the second.
:::

Is there only one way? Let $x$ be killed by both factors. The equation $x = b(T)g(T)x + a(T)f(T)x$ now says $x = 0$. So the two kernels have only $0$ in common, and [a sum of two such parts can be written in only one way][^one-way].

[^one-way]: If $x + y = x^\prime + y^\prime$ with $x, x^\prime$ in the one kernel and $y, y^\prime$ in the other, then $x - x^\prime = y^\prime - y$ lies in both. So it is $0$. One says that the space is the *direct sum* of the two, and writes $\oplus$.

:::atom lin.operator.coprime-kernels | Coprime polynomials split a kernel
Let $T$ be a linear map from a vector space $V$ over a field $K$ to itself, and let $f, g \in K[t]$ be coprime. Then

$$\ker (fg)(T) = \ker f(T) \oplus \ker g(T) .$$

$T$ maps each of the three subspaces into itself. The space $V$ may have infinite dimension.
:::

For the last sentence about $T$: if $f(T)x = 0$, then $f(T)Tx = Tf(T)x = 0$.

:::aloud
$U \oplus W$ | U plus W, or: the direct sum of U and W
:::

*One equation for $1$ has done everything.* It made the parts, it showed that they add up, and it showed that there is no other choice.

::drills recipe

## Where the recipe stops

Now take $y^{\prime\prime} = 2y^\prime - y$, that is $(D - 1)(D - 1)y = 0$. The two factors are equal. No combination of $t - 1$ and $t - 1$ is the constant $1$, since all of them are $0$ at $t = 1$.

Can one perhaps still write every vector as a sum of vectors from the two kernels? The [picture][^shear] says no.

[^shear]: ![shear]
  On the left an operator that kills nothing but keeps two lines: $(T - 1)(T - 2) = 0$, and the vector $v$ has a part on each line. On the right the shear, with $(T - 1)(T - 1) = 0$. The two lines have become one, and $v$ does not lie on it.

:::pause
Let $T = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$ on the real plane. Find the kernel of $T - 1$. Is the plane the sum of $\ker(T - 1)$ and $\ker(T - 1)$?
+++
$T - 1$ sends $(x, y)$ to $(y, 0)$. Its kernel is the line $y = 0$. A line plus the same line is a line, and not the plane.
:::

Turn two lines towards each other, and see what becomes of the recipe.

::live lin-canonical/own-cut

So this way of cutting separates different irreducible factors, and it keeps all copies of one factor together. *It does not say that the piece of one factor cannot be cut further by other means.* For two copies of the shear, side by side, each plane is kept, although there is only the factor $t - 1$.

## One piece for each factor

Let $V$ have finite dimension. Then $T$ satisfies some equation, and the smallest one is [the minimal polynomial][^minimal] $\mu_T$. Factor it, and collect equal factors:

$$\mu_T = p_1^{e_1} p_2^{e_2} \cdots p_k^{e_k}$$

with different monic irreducible polynomials $p_i$. The powers $p_1^{e_1}, \dots, p_k^{e_k}$ have no common factors, so one can cut off one after the other.

[^minimal]: The monic polynomial of the smallest degree with $\mu_T(T) = 0$. It divides every polynomial that gives $0$ at $T$. See [What does one equation tell about an operator?](/read/dev.lin.annihilate.equation.one-more-than-itself)

:::atom lin.operator.primary | The primary decomposition
Let $T$ be an operator on a vector space $V$ of finite dimension over a field $K$. Let $f = p_1^{e_1} \cdots p_k^{e_k}$ be a polynomial with $f(T) = 0$, where $p_1, \dots, p_k$ are different monic irreducible polynomials and all $e_i \ge 1$. Put $V_i = \ker p_i(T)^{e_i}$. Then

(a) $V = V_1 \oplus \cdots \oplus V_k$, and $T$ maps each $V_i$ into itself,

(b) if $f$ is the minimal polynomial of $T$, then $p_i^{e_i}$ is the minimal polynomial of the restriction of $T$ to $V_i$, and $V_i \ne \{0\}$.
:::

:::pause
Prove (b). On $V_i$ the power $p_i^{e_i}$ gives $0$. So the minimal polynomial there is $p_i^{d_i}$ with $d_i \le e_i$. Why can no $d_i$ be smaller than $e_i$?
+++
The product $p_1^{d_1} \cdots p_k^{d_k}$ gives $0$ on every $V_i$, and so on $V$. So $\mu_T = p_1^{e_1} \cdots p_k^{e_k}$ divides it, and $d_i \ge e_i$ for all $i$. As $e_i \ge 1$, the minimal polynomial on $V_i$ is not $1$. So $V_i$ is not $\{0\}$.
:::

How large are the pieces? On $V_i$ the characteristic polynomial has [the same irreducible factors as the minimal one](/read/dev.lin.annihilate.own.four-zeros). So it is a power of $p_i$. The characteristic polynomials of the pieces are multiplied to give $\chi_T$. *So $\dim V_i$ is the degree of $p_i$ times its exponent in $\chi_T$.*

Try it with the four derivatives. Over $\mathbb{R}$ we have $t^4 - 1 = (t - 1)(t + 1)(t^2 + 1)$. So every solution is a sum of three:

- a function with $r^\prime = r$. These are the multiples of $e^x$.
- a function with $s^\prime = -s$. These are the multiples of $e^{-x}$.
- a function with $q^{\prime\prime} = -q$. These are [the combinations of $\cos x$ and $\sin x$][^cosine].

[^cosine]: Subtract from $q$ the combination with the same value and the same derivative at $0$. The rest $g$ has $g^{\prime\prime} = -g$ and $g(0) = g^\prime(0) = 0$. The derivative of $g^2 + (g^\prime)^2$ is $2gg^\prime + 2g^\prime g^{\prime\prime} = 0$. So $g^2 + (g^\prime)^2$ is constant, and it is $0$ at $0$.

So $y = ae^x + be^{-x} + c\cos x + d\sin x$, and there are no other solutions. The hard work was one line about $t^4 - 1$.

Give a solution its four numbers at $0$, and it is known.

::live lin-canonical/own-return

::drills pieces

You have met this theorem before, in another dress. A number modulo $12$ is known from its remainders modulo $3$ and modulo $4$, and [the same equation $1 = 4 - 3$ puts it together again](/read/dev.ring.crt.pair.which-remainders-occur). There a ring falls apart, and here a space on which polynomials act. It is one theorem.

## A number and a small rest

Suppose now that all irreducible factors have degree one, as always over $\mathbb{C}$. Then the pieces are $V_i = \ker(T - \lambda_i)^{e_i}$. On such a piece $T$ is nearly a multiplication by the number $\lambda_i$. What is left is $N = T - \lambda_i$, and $N^{e_i} = 0$.

Do this on all pieces at once. Let $D$ be the operator that multiplies each vector of $V_i$ by $\lambda_i$, for every $i$, and let $N = T - D$. Then $D$ has a basis of eigenvectors, and $N$ is nilpotent.

:::pause
Why do $D$ and $N$ commute?
+++
On each piece $D$ is multiplication by a number, and $N$ keeps the piece. So on the piece they commute, and the pieces together give all of $V$.
:::

That they commute makes this useful. Take $A = \begin{pmatrix} 3 & 1 \\ -1 & 1 \end{pmatrix}$. Its characteristic polynomial is $t^2 - 4t + 4 = (t - 2)^2$. So $D = 2I$, and $N = A - 2I = \begin{pmatrix} 1 & 1 \\ -1 & -1 \end{pmatrix}$ has $N^2 = 0$. In the expansion of $(2I + N)^k$ only two terms are left:

$$A^k = 2^kI + k\,2^{k-1}N .$$

:::atom lin.operator.jordan-chevalley | A diagonalisable part and a nilpotent part
Let $T$ be an operator on a vector space of finite dimension over a field $K$, and suppose that its minimal polynomial is a product of linear factors over $K$. There is exactly one pair of operators $D$ and $N$ with

$$T = D + N, \qquad DN = ND,$$

where $D$ is diagonalisable and $N$ is nilpotent.
:::

*Exactly one pair.* Let $D^\prime + N^\prime$ be another one. Then $D^\prime$ commutes with $N^\prime$ and with itself, and so with $T$. Hence $D^\prime$ and $N^\prime$ keep each piece $V_i$. On $V_i$ we have $\lambda_i + N = D^\prime + N^\prime$, so

$$D^\prime - \lambda_i = N - N^\prime .$$

:::pause
The right side is nilpotent, because [$N$ and $N^\prime$ commute][^commute]. The left side is diagonalisable on $V_i$. What follows?
+++
If $D^\prime v = \mu v$ with $v \ne 0$ in $V_i$, then $v$ is an eigenvector of the nilpotent operator $D^\prime - \lambda_i$ with the eigenvalue $\mu - \lambda_i$. But a nilpotent operator has only the eigenvalue $0$. So $\mu = \lambda_i$ for every eigenvalue, and $D^\prime$ is multiplication by $\lambda_i$ on $V_i$. That is $D$.
:::

[^commute]: $N^\prime = T - D^\prime$ commutes with $T$, and on $V_i$ the operator $N$ is $T - \lambda_i$. If two nilpotent operators commute, expand $(N - N^\prime)^m$. For large $m$ every term contains a high power of one of them. And an operator with a basis of eigenvectors has one on each kept subspace too: [When is there a basis of eigenvectors?](/read/dev.lin.invariant.diagonal.twice-is-nothing)

::drills disturbed

:::write whole-proof proof | The splitting
Let $T$ be an operator on a vector space $V$ over a field, of any dimension, and let $f$ and $g$ be coprime polynomials. Prove without looking back that every vector $v$ with $f(T)g(T)v = 0$ is $x + y$ with $f(T)x = 0$ and $g(T)y = 0$, and that $x$ and $y$ are determined by $v$.
+++ hint
Write down the one equation between polynomials that you need.
+++
There are polynomials $a, b$ with $af + bg = 1$. Put $x = b(T)g(T)v$ and $y = a(T)f(T)v$. Then $x + y = v$. As polynomials in $T$ commute, $f(T)x = b(T)f(T)g(T)v = 0$ and $g(T)y = a(T)f(T)g(T)v = 0$.

Let also $v = x^\prime + y^\prime$ with $f(T)x^\prime = 0$ and $g(T)y^\prime = 0$. Then $z = x - x^\prime = y^\prime - y$ is killed by $f(T)$ and by $g(T)$. So $z = a(T)f(T)z + b(T)g(T)z = 0$.
:::

:::recall guess
This was your guess about the two halves:
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- If $f$ and $g$ are coprime, an equation $af + bg = 1$ writes every vector that $f(T)g(T)$ kills as a sum of two parts. The part that $f(T)$ kills is made with $g(T)$.
- Repeated copies of one factor cannot be separated in this way. The shear is the example.
- In finite dimension there is one kept piece for each irreducible factor of the minimal polynomial. Its dimension can be read from the characteristic polynomial.
- If all these factors have degree one, $T$ is a diagonalisable operator plus a nilpotent one that commutes with it, and there is only one such pair.
- Before you solve an equation, ask whether it falls apart.
:::

## Problems

::problem x.lin.operator.cube

:::write double-root proof | The equation that does not split
Let $D$ be the derivative, and let $n \ge 1$. We look for the functions $y$ from $\mathbb{R}$ to $\mathbb{R}$ that can be differentiated $n$ times and satisfy $(D - \lambda)^ny = 0$, for a real number $\lambda$.

(a) Write $y = e^{\lambda x}u$. Show that $(D - \lambda)y = e^{\lambda x}u^\prime$.

(b) Find all solutions, and the dimension of the space that they form.

(c) Solve $y^{\prime\prime} = 2y^\prime - y$ with $y(0) = 0$ and $y^\prime(0) = 1$.
+++ hint
(b) Which functions have the $n$-th derivative $0$?
+++
(a) Every $y$ can be written so, with $u = e^{-\lambda x}y$. The product rule gives $y^\prime = \lambda e^{\lambda x}u + e^{\lambda x}u^\prime$.

(b) Use (a) $n$ times: $(D - \lambda)^ny = e^{\lambda x}u^{(n)}$. This is $0$ exactly if $u^{(n)} = 0$, that is, if $u$ is a polynomial of degree less than $n$. So the solutions are $e^{\lambda x}(c_0 + c_1x + \dots + c_{n-1}x^{n-1})$, and the dimension is $n$.

(c) Here $\lambda = 1$ and $n = 2$, so $y = e^x(c_0 + c_1x)$. The conditions give $c_0 = 0$ and $c_1 = 1$. So $y = xe^x$. *A double root brings a factor $x$. Together with the splitting this solves every such equation whose polynomial is a product of real factors $t - \lambda$.*
:::

:::write twelve-hours proof | Twelve hours
Let $A$ be a commutative group, written with $+$, and let $m$ and $n$ be coprime whole numbers with $mna = 0$ for every $a \in A$. (Here $ka$ is $a + a + \dots + a$ with $k$ terms, and $(-k)a = -(ka)$.)

(a) Show that every $a$ is $x + y$ with $mx = 0$ and $ny = 0$, in exactly one way.

(b) Do this for the hour $5$ on a clock with twelve hours, with $m = 3$ and $n = 4$.

(c) Compare your proof with the one for operators. What takes the place of $T$, and what takes the place of the polynomials?
+++ hint
$1 = 4 - 3$.
+++
(a) Choose integers $r, s$, one of which may be negative, with $rm + sn = 1$. Put $x = sna$ and $y = rma$. Then $x + y = a$, and $mx = s(mna) = 0$ and $ny = r(mna) = 0$. If $a = x^\prime + y^\prime$ is another such sum, then $z = x - x^\prime = y^\prime - y$ satisfies $mz = 0$ and $nz = 0$. So $z = rmz + snz = 0$.

(b) $1 = 4 - 3$, so $x = 4 \cdot 5 = 20$, which is $8$ on the clock, and $y = -3 \cdot 5 = -15$, which is $9$. Indeed $8 + 9 = 17$ is $5$. And $3 \cdot 8 = 24$ and $4 \cdot 9 = 36$ are both $0$ on the clock.

(c) The integers take the place of the polynomials. They act on $A$ as polynomials in $T$ act on $V$. There is no $T$: it was only the way in which polynomials act. *The proof uses a commutative ring in which $1$ is a combination of two elements, and something on which this ring acts. Such a thing is called a [module](/read/dev.lin.annihilate.module.times-t).*
:::
