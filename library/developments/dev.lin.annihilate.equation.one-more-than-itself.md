---
id: dev.lin.annihilate.equation.one-more-than-itself
title: What does one equation tell about an operator?
status: draft
commission: the reading "what-one-equation-tell" of the inquiry "annihilate" in docs/proposals/levels (issue 1297)
checks: dev.lin.annihilate.equation.one-more-than-itself/checks/
mathematics: dev.lin.annihilate.equation.one-more-than-itself/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

Somebody has a linear map $T$ of a real vector space to itself. You are not told what it does. You are not even told what the space is, or whether its dimension is finite. You are told one thing only: applying $T$ twice is the same as applying it once and adding the vector itself. In short,

$$T^2 = T + 1 .$$

(Here $1$ is the identity. A linear map of a vector space to itself is called an *operator*.)

:::write guess line | Write your guess
Can $T$ be undone? If so, how? And which numbers can be [eigenvalues][^eigen] of $T$?
:::

[^eigen]: A number $\lambda$ is an eigenvalue of $T$ if $Tv = \lambda v$ for some $v \ne 0$. See [Which lines does a map keep?](/read/dev.lin.invariant.lines.ten-times)

## Only the equation

:::pause
For a number with $x^2 = x + 1$ you would write $x(x - 1) = 1$. Does this work for $T$?
+++
Yes. $T(T - 1) = T^2 - T = 1$, and also $(T - 1)T = 1$. So $T$ is invertible, and its inverse is $T - 1$. To get $v$ back from $w = Tv$, apply $T$ once more and subtract: $Tw - w = v$.
:::

It works because only one operator occurs. Powers of $T$ commute with each other, so polynomials in $T$ can be multiplied like [polynomials in a variable][^variable].

[^variable]: For $f(t) = a_0 + a_1t + \dots + a_mt^m$ one puts $f(T) = a_0 + a_1T + \dots + a_mT^m$. Then $(gh)(T) = g(T)h(T)$. What this means in general is told in [the reading on polynomials](/read/dev.ring.free.universal.what-goes-for-x).

:::pause
Let $Tv = \lambda v$ with $v \ne 0$. What does the equation say about $\lambda$?
+++
$T^2v = \lambda^2v$. So $\lambda^2v = \lambda v + v$, and as $v \ne 0$, $\lambda^2 = \lambda + 1$. Only two numbers are possible, $\frac{1 + \sqrt5}{2}$ and $\frac{1 - \sqrt5}{2}$. Both do occur: on a line, multiplication by such a number satisfies the equation.
:::

High powers are easy too. $T^3 = T^2 + T = 2T + 1$, then $T^4 = 2T^2 + T = 3T + 2$, and so on. The Fibonacci numbers appear: $T^n = F_nT + F_{n-1}$ for $n \ge 1$, with $F_0 = 0$ and $F_1 = 1$. For if this holds for $n$, then $T^{n+1} = F_n(T + 1) + F_{n-1}T = F_{n+1}T + F_n$.

All this holds in every real vector space, of any dimension, for every operator with this equation. *One knows nothing else about the operator, and already one can calculate with it.*

::live lin-annihilate/own-rule

::drills equation

## The shortest equation

If $f(T) = 0$ for a polynomial $f \ne 0$, we say that $f$ is an equation of $T$. An operator can have many equations. If $f$ is one, so is $qf$ for every polynomial $q \ne 0$. Is there a smallest one, from which all others come?

You know this question from whole numbers. If $g$ is an element of a group with $g^{12} = 1$ and $g^{18} = 1$, then $g^6 = 1$. The smallest positive exponent of this kind [divides all others](/read/dev.grp.foundations.order-of-power.come-back), and the proof is [division with remainder][^order]. Polynomials over a field can be divided with remainder too.

[^order]: Let $n$ be the smallest exponent $\ge 1$ with $g^n = 1$, and let $g^k = 1$. Divide: $k = qn + r$ with $0 \le r < n$. Then $g^r = 1$, and as $r < n$, $r = 0$.

:::pause
Let $\mu$ be a polynomial of smallest degree with $\mu \ne 0$ and $\mu(T) = 0$. Let $h(T) = 0$. Show that $\mu$ divides $h$.
+++
Divide: $h = q\mu + r$, where $r = 0$ or $r$ has a smaller degree than $\mu$. Then $r(T) = h(T) - q(T)\mu(T) = 0$. If $r$ were not $0$, it would be an equation of smaller degree. So $r = 0$.
:::

We may divide $\mu$ by its highest coefficient, so that this becomes $1$. Such polynomials are called *monic*. Then $\mu$ is unique, because two such polynomials divide each other and so differ only by a constant factor.

:::atom lin.annihilate.equation | What one polynomial equation says about an operator
Let $T$ be an operator on a vector space $V$ over a field $K$, of any dimension. Suppose that $f(T) = 0$ for some polynomial $f \in K[t]$ with $f \ne 0$.

(a) Every eigenvalue of $T$ in $K$ is a root of $f$.

(b) If $f(0) \ne 0$, then $T$ is bijective, and $T^{-1} = g(T)$ for some polynomial $g$ that is $0$ or has a smaller degree than $f$.

(c) There is exactly one monic polynomial $\mu_T$ such that, for every $h \in K[t]$, the equation $h(T) = 0$ holds if and only if $\mu_T$ divides $h$. It is called the *minimal polynomial* of $T$. The eigenvalues of $T$ in $K$ are exactly the roots of $\mu_T$ in $K$.

(d) The following are equivalent: $T$ is injective; $T$ is surjective; $\mu_T(0) \ne 0$.
:::

:::aloud
$\mu_T$ | mu T, or: the minimal polynomial of T
$f(T)$ | f of T
:::

In (a) only one direction holds: a root of $f$ need not be an eigenvalue. The identity satisfies $(t - 1)(t - 2)$, but $2$ is not an eigenvalue. For the *smallest* equation both directions hold.

:::pause
Let $\mu_T = (t - \lambda)q$. Why is $\lambda$ an eigenvalue?
+++
$q$ has a smaller degree than $\mu_T$, so $q(T) \ne 0$. So there is a vector $u$ with $v = q(T)u \ne 0$. And $(T - \lambda)v = \mu_T(T)u = 0$.
:::

For (b) proceed as with $T^2 = T + 1$: write $f = c + t\,h$ with $c = f(0) \ne 0$. Then $T\,h(T) = -c$, so $T^{-1} = -\frac1c\,h(T)$.

And (d) is a surprise. In infinite dimension "injective" and "surjective" are [two different things](/read/dev.lin.dimension.equal.two-for-one). But for an operator that satisfies an equation they are the same, as in finite dimension. For if $\mu_T(0) \ne 0$, use (b). If $\mu_T(0) = 0$, then $\mu_T = t\,q$ with $q(T) \ne 0$, and $T\,q(T) = 0 = q(T)\,T$. By the first equation $T$ sends some vector $\ne 0$ to $0$. By the second $q(T)$ is $0$ on the image of $T$, so the image is not the whole space.

::drills shortest

## Nothing more the second time

The equation $P^2 = P$ says that the second time nothing more happens. What do such operators look like?

:::pause
Let $P^2 = P$. Write any vector $v$ as $Pv + (v - Pv)$. What does $P$ do with the two parts?
+++
$P(Pv) = Pv$, so $P$ keeps the first part. And $P(v - Pv) = Pv - P^2v = 0$, so it sends the second part to $0$. There is no other way to take $v$ apart like this: if $w$ lies in the image and in the kernel, then $w = Pw = 0$.
:::

So $P$ [shifts each vector][^projection] onto the image, along the kernel. Such an operator is called a *projection*.

[^projection]: ![projection]
  The vector $v$ and its two parts. $P$ keeps the part $Pv$ and forgets the other. The pale lines are parallel to the image and to the kernel.

:::atom lin.annihilate.eg-projection | Operators that do nothing the second time
Let $P$ be an operator on a vector space $V$ over a field, of any dimension, with $P^2 = P$. Then $V$ is the direct sum of the image and the kernel of $P$. On the image $P$ is the identity, and on the kernel it is $0$.

If $V \ne \{0\}$, the minimal polynomial is $t$ for $P = 0$, it is $t - 1$ for $P = 1$, and it is $t^2 - t$ in all other cases.

If $V$ has finite dimension, the trace of $P$ is the dimension of the image, read as an element of the field.
:::

For the trace, take a basis of the image and a basis of the kernel together: the matrix has ones and zeros on the diagonal and nothing else.

Now write $P^2 = P$ as $P(P - 1) = 0$. For a number it would follow that $P$ is $0$ or $1$. For an operator this is wrong: both factors can be other than $0$, and still the product is $0$. *In an equation between operators one may not cancel a factor only because it is not $0$.*

::live lin-annihilate/own-projection

::drills projection

## No equation at all

In finite dimension there is always an equation. The operators on a space of dimension $n$ form a space of dimension $n^2$. So among $1, T, T^2, \dots, T^{n^2}$ there is a relation. In infinite dimension this argument fails.

:::atom lin.annihilate.false-always | Does every operator satisfy an equation?
For every operator $T$ on a vector space over a field $K$ there is a polynomial $f \ne 0$ in $K[t]$ with $f(T) = 0$.
:::

This is false. Let $T$ multiply the polynomials in $K[t]$ by $t$. Then $f(T)$ is multiplication by $f$, and it sends $1$ to $f$. So $f(T) = 0$ only for $f = 0$.

Now look at single vectors. Let $D$ be the derivative on the rational polynomials in $x$.

:::pause
Which equation does a single polynomial of degree $d$ satisfy? Is there one for all of them together?
+++
$D^{d+1}$ sends it to $0$, so $t^{d+1}$ is an equation for it. But there is none for all. Suppose that $c_0 + c_1D + \dots + c_mD^m = 0$. Apply it to $1$: this gives $c_0 = 0$. Apply it to $x$: this gives $c_1 = 0$. Apply it to $x^2$: this gives $2c_2 = 0$, and so on. So all $c_k$ are $0$.
:::

So this claim is false too:

:::atom lin.annihilate.false-vector-by-vector | If every vector satisfies an equation, does the operator?
Let $T$ be an operator on a vector space $V$ over a field $K$. Suppose that for every $v \in V$ there is a polynomial $f \ne 0$ in $K[t]$ with $f(T)v = 0$. Then there is one polynomial $f \ne 0$ with $f(T)v = 0$ for all $v \in V$.
:::

For the derivative each vector has its own equation, but the degrees grow without end.

::drills none

## One proof, twice

Let $g$ be an element of finite order in a group, and let $T$ be an operator that satisfies an equation. The smallest exponent of $g$ and the smallest equation of $T$ divide all others, and the two proofs can be laid side by side.

::proofs one-division

Three things are used on each side. There is a solution other than $0$. One can divide with remainder. And differences and multiples of solutions are solutions again. *Where all three hold, a smallest solution other than $0$ divides all others.*

:::write whole-proof proof | The minimal polynomial and the eigenvalues
Let $T$ be an operator on a vector space $V$ over a field $K$, of any dimension, and suppose that $f(T) = 0$ for some polynomial $f \ne 0$. Prove without looking back:

(a) There is exactly one monic polynomial $\mu$ that divides precisely those polynomials $h$ with $h(T) = 0$.

(b) The eigenvalues of $T$ are exactly the roots of $\mu$ in $K$.
+++ hint
(a) Take a monic polynomial of smallest degree with $\mu(T) = 0$, and divide by it with remainder. (b) If $\mu = (t - \lambda)q$, what do you know about $q(T)$?
+++
(a) Among the polynomials other than $0$ that give $0$ at $T$ take one of smallest degree, and divide it by its highest coefficient. Call it $\mu$. If $\mu$ divides $h$, then $h(T) = 0$. Conversely let $h(T) = 0$ and $h = q\mu + r$ with $r = 0$ or $\deg r < \deg\mu$. Then $r(T) = 0$, and so $r = 0$ by the choice of $\mu$. If $\mu'$ is another monic polynomial with this property, then $\mu$ and $\mu'$ divide each other. So they have the same degree and differ by a constant factor, and this is $1$ because both are monic.

(b) Let $Tv = \lambda v$ with $v \ne 0$. Then $T^iv = \lambda^iv$ for all $i$, so $0 = \mu(T)v = \mu(\lambda)v$, and $\mu(\lambda) = 0$. Conversely let $\mu(\lambda) = 0$. Then $\mu = (t - \lambda)q$, and $q$ has a smaller degree. So $q(T) \ne 0$, and there is $u$ with $v = q(T)u \ne 0$. Now $(T - \lambda)v = \mu(T)u = 0$.
:::

:::recall guess
This was your guess about the operator with $T^2 = T + 1$:
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- With one operator, or with polynomials in it, one can multiply out as with numbers. But one may not cancel a factor only because it is not $0$.
- If $f(T) = 0$ and $f(0) \ne 0$, solve the equation for the constant term. This gives the inverse as a polynomial in $T$.
- If $T$ satisfies an equation, there is a smallest one, $\mu_T$. It divides all others, and its roots in the field are exactly the eigenvalues.
- $P^2 = P$ means: $P$ leaves each vector of its image where it is, and every vector is the sum of one in the image and one in the kernel.
- In finite dimension every operator satisfies some equation. In infinite dimension there may be none, even if each single vector has one.
:::

## Problems

:::write two-projections proof | Adding two projections
Let $P$ and $Q$ be projections on the same vector space over a field.

(a) Suppose that $PQ = QP = 0$. Show that $P + Q$ is a projection.

(b) Suppose that $P + Q$ is a projection. Show that $PQ + QP = 0$. If $2 \ne 0$ in the field, show also that $PQ = QP = 0$.

(c) Show by an example that $PQ = 0$ need not follow if $2 = 0$ in the field.
+++ hint
(b) Multiply $PQ + QP = 0$ by $P$ from the left, and then from the right.
+++
(a) $(P + Q)^2 = P^2 + PQ + QP + Q^2 = P + Q$.

(b) $(P + Q)^2 = P + Q$ gives $PQ + QP = 0$. Multiply by $P$ from the left: $PQ + PQP = 0$. From the right: $PQP + QP = 0$. So $PQ = -PQP = QP$. With $PQ + QP = 0$ this gives $2PQ = 0$, and as $2 \ne 0$, $PQ = 0 = QP$.

(c) Take $P = Q = 1$ on a line. Then $P + Q = 2 = 0$ is a projection, but $PQ = 1$.
:::

:::write counting-by-projection proof | Counting with a projection
Let $G$ be a finite group with $N$ elements that acts on a finite set $X$. Let $V$ be the real vector space of all functions $f : X \to \mathbb{R}$. For $g \in G$ let $(gf)(x) = f(g^{-1}x)$. This is linear in $f$, and $g(hf) = (gh)f$. Put

$$P = \frac1N\sum_{g \in G} g .$$

(a) Show that $gP = P$ for every $g \in G$, and that $P$ is a projection onto the space of those $f$ with $gf = f$ for all $g \in G$.

(b) What is the dimension of this space? And what is the trace of a single $g$? Use the basis of the functions that are $1$ at one point and $0$ at the others.

(c) Compare the two sides of $\operatorname{tr} P = \frac1N\sum\operatorname{tr} g$. Which theorem on group actions do you get?
+++ hint
(b) When is $gf = f$ for all $g$? Which entries on the diagonal of the matrix of $g$ are $1$?
+++
(a) If $h$ runs through the group, so does $gh$. So $gP = \frac1N\sum gh = P$. Hence $P^2 = \frac1N\sum gP = P$. Each $Pf$ satisfies $g(Pf) = Pf$. And if $gf = f$ for all $g$, then $Pf = f$. So the image is the space of these $f$.

(b) $gf = f$ for all $g$ means that $f$ is constant on each orbit. So the dimension is the number of orbits. The element $g$ sends the function that is $1$ at $x$ to the one that is $1$ at $gx$. So on the diagonal of its matrix there is a $1$ for each $x$ with $gx = x$, and $0$ otherwise. The trace of $g$ is the number of points that $g$ fixes.

(c) The trace of a projection is the dimension of its image. So

$$\text{number of orbits} = \frac1N\sum_{g \in G} |X^g| ,$$

where $|X^g|$ is the number of points that $g$ fixes.

This is the lemma for [counting orbits](/read/dev.grp.actions.burnside.counting-orbits), often called Burnside's lemma. *Its proof here consists of two ways to read one trace.*
:::
