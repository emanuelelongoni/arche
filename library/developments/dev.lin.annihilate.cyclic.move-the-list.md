---
id: dev.lin.annihilate.cyclic.move-the-list
title: When does one vector carry the whole operator?
status: draft
commission: the reading "when-one-vector-carry-whole" of the inquiry "annihilate" in docs/proposals/levels (issue 1297)
checks: dev.lin.annihilate.cyclic.move-the-list/checks/
mathematics: dev.lin.annihilate.cyclic.move-the-list/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

Here is a list of numbers that never ends:

$$0,\ 1,\ 5,\ 19,\ 65,\ 211,\ \dots$$

From the third on, each number is $5$ times the one before it, minus $6$ times the one before that: $19 = 5 \cdot 5 - 6 \cdot 1$. Now move the list one place to the left:

$$1,\ 5,\ 19,\ 65,\ 211,\ \dots$$

Of course the new list follows the same rule. And here is a third list that follows it, with another beginning: $2, 5, 13, 35, 97, \dots$ Take $-5$ times the first list plus $2$ times the second. You get the third one, in all of its places.

:::write guess line | Write your guess
Take any list that follows this rule, whatever its first two numbers are. Can it always be made from the first two lists? And is there a formula for the number in place $1000$ of the first list?
:::

## Moving is an operator

The lists $x = (x_0, x_1, x_2, \dots)$ of real numbers form a vector space, of infinite dimension. Let $S$ move a list one place to the left: $(Sx)_m = x_{m+1}$. This is an operator, the *shift*. The rule $x_{m+2} = 5x_{m+1} - 6x_m$ for all $m \ge 0$ says

$$S^2x = 5Sx - 6x, \qquad (S^2 - 5S + 6)\,x = 0 .$$

So the lists that follow the rule are the kernel $W$ of $S^2 - 5S + 6$.

:::pause
What is the dimension of $W$? Why do the first list $e = (0, 1, 5, \dots)$ and $Se = (1, 5, 19, \dots)$ form a basis?
+++
The first two numbers can be chosen freely, and they decide all others. So the dimension is $2$. The list $e$ begins with $0, 1$ and the list $Se$ with $1, 5$. Neither is a multiple of the other, so they are independent, and they form a basis. (And $Se$ lies in $W$, because $S$ commutes with $S^2 - 5S + 6$.)
:::

This answers the first question. *One list, and the same list moved once: every other is a combination of these two.* For the second question use the polynomial $t^2 - 5t + 6 = (t - 2)(t - 3)$.

:::pause
Which lists satisfy $Sx = 2x$, and which $Sx = 3x$? Write $e$ with them.
+++
$Sx = 2x$ says $x_{m+1} = 2x_m$. These are the multiples of $1, 2, 4, 8, \dots$ In the same way the others are the multiples of $1, 3, 9, 27, \dots$ Both lists lie in $W$, because $S^2 - 5S + 6 = (S - 3)(S - 2) = (S - 2)(S - 3)$. And they are independent. So they form a basis too, and $e_m = 3^m - 2^m$, for this is right for $m = 0$ and $m = 1$. In place $1000$ stands $3^{1000} - 2^{1000}$.
:::

Will $S$ satisfy a smaller equation on $W$? No. An operator that keeps $W$ has there its own [minimal polynomial][^minimal], and already the one vector $e$ needs degree $2$.

:::atom lin.annihilate.eg-recurrence | A recurrence is an equation for the shift
Let $K$ be a field, let $k \ge 1$ and $f = t^k + a_{k-1}t^{k-1} + \dots + a_0$ in $K[t]$. The sequences in $K$ with $x_{m+k} = -a_{k-1}x_{m+k-1} - \dots - a_0x_m$ for all $m \ge 0$ form the kernel $W$ of $f(S)$, and $\dim W = k$.

Let $e \in W$ be the solution that begins with $k - 1$ zeros and then a $1$. Then $e, Se, \dots, S^{k-1}e$ is a basis of $W$. The minimal polynomial and the characteristic polynomial of $S$ on $W$ are both $f$.
:::

::live lin-annihilate/own-list

::drills recurrence

## What one vector reaches

Now let $T$ be any operator on a space $V$, and $v$ a vector. Apply $T$ again and again: $v, Tv, T^2v, \dots$ Which subspace do these vectors span?

:::atom lin.cyclic.image | The smallest kept subspace that contains a given vector
Let $T$ be a linear operator on a vector space $V$ over a field $K$, of any dimension, and let $v \in V$. The subspace spanned by $v, Tv, T^2v, \dots$ consists of all vectors $p(T)v$ with polynomials $p$. It is $T$-invariant, and every $T$-invariant subspace that contains $v$ contains it.
:::

(*$T$-invariant* means that $T$ maps the subspace into itself.) It is called the *cyclic subspace* of $v$. If it is all of $V$, then $v$ is a *cyclic vector*.

How large is it? Like the operator itself, each vector has a smallest equation. Let $V$ have finite dimension, and let $\mu_v$ be the monic polynomial of smallest degree with $\mu_v(T)v = 0$.

:::pause
Let $k$ be the degree of $\mu_v$. Why are $v, Tv, \dots, T^{k-1}v$ a basis of the cyclic subspace?
+++
A relation between them would be an equation for $v$ of smaller degree. So they are independent. And for any polynomial $p$ divide $p = q\mu_v + r$. Then $p(T)v = r(T)v$, and $r$ is $0$ or has a degree less than $k$. So they span. This also shows: if $p(T)v = 0$, then $r(T)v = 0$, so $r = 0$, and $\mu_v$ divides $p$.
:::

So $v$ is cyclic exactly if $\mu_v$ has the degree $n = \dim V$. But $\mu_v$ divides the minimal polynomial $\mu_T$, and this divides the characteristic polynomial $\chi_T$. So a cyclic vector can exist only if $\mu_T = \chi_T$. *And if these two are equal, there is one.* For some vector has the whole $\mu_T$ as its own equation, as part (c) says.

[^minimal]: The monic polynomial of smallest degree with $\mu_T(T) = 0$. That it divides $\chi_T$ is the theorem of Cayley and Hamilton. See [Why does an operator satisfy its own polynomial?](/read/dev.lin.annihilate.own.four-zeros)

:::atom lin.annihilate.vector | One vector can know the whole equation
Let $T$ be an operator on a vector space $V$ of finite dimension $n$ over a field $K$. For $v \in V$ let $\mu_v$ be the monic polynomial of least degree with $\mu_v(T)v = 0$. For $v = 0$ it is the constant $1$.

(a) A polynomial $h$ satisfies $h(T)v = 0$ if and only if $\mu_v$ divides $h$. In particular $\mu_v$ divides $\mu_T$. The vectors $v, Tv, T^2v, \dots$ span a subspace of dimension $\deg\mu_v$.

(b) If $\mu_v$ and $\mu_w$ are coprime, then $\mu_{v+w} = \mu_v\mu_w$.

(c) There is a vector $v \in V$ with $\mu_v = \mu_T$.

(d) There is a vector $v$ for which $v, Tv, \dots, T^{n-1}v$ is a basis of $V$ if and only if $\mu_T = \chi_T$.
:::

:::aloud
$\mu_v$ | mu v
$T^{n-1}v$ | T to the n minus one, applied to v
:::

The heart is (b). Think of an operator with the eigenvalues $1$ and $2$ on the plane, and eigenvectors $v$ and $w$. Alone each of them stays on its line. But $v + w$ goes to $v + 2w$, and these two span the plane. *If the equations of two vectors have no common factor, their sum knows both.* The map shows how (c) follows. Read it from the ground upwards. You will write out both proofs below.

::proofs sum-of-witnesses

::live lin-annihilate/own-reach

::drills reach

## The matrix that belongs to one vector

Let $v$ be a cyclic vector, and take the basis $v, Tv, \dots, T^{n-1}v$. What is the matrix of $T$?

Each basis vector goes to the next one. Only the last one has nowhere new to go: $T^nv$ [is a combination of the others][^chain]. Which one, the equation $\mu_v(T)v = 0$ tells us. If $\mu_v = t^n + a_{n-1}t^{n-1} + \dots + a_0$, then $T^nv = -a_0v - a_1Tv - \dots - a_{n-1}T^{n-1}v$.

[^chain]: ![chain]
  For $n = 3$: the first two steps each give a new vector. The third one leads back into the span of the three (the box).

:::atom lin.charpoly.companion | The companion matrix of a polynomial
Let $K$ be a field, let $k \ge 1$, and let $f(t) = t^k + a_{k-1}t^{k-1} + \dots + a_1t + a_0$ be a polynomial over $K$. Let $C$ be the $k$ by $k$ matrix with

$$\begin{aligned} Ce_i &= e_{i+1} \quad (1 \le i < k), \\ Ce_k &= -a_0e_1 - a_1e_2 - \dots - a_{k-1}e_k, \end{aligned}$$

where $e_1, \dots, e_k$ are the unit columns. It is called the *companion matrix* of $f$. Then $\chi_C = f$ and $\mu_C = f$.
:::

The reason is again one vector. The columns $e_1, Ce_1, \dots, C^{k-1}e_1$ are the unit columns, so $e_1$ is cyclic, and its smallest equation is $f$. It divides $\mu_C$, which divides $\chi_C$. All three are monic, and $\chi_C$ has the degree $k$ too. So they are equal.

For $f = t^3 - t - 1$ this is the matrix that stood at the beginning of [Which triangles can be reached?](/read/dev.lin.invariant.flag.point-line-plane) So *every* polynomial with highest coefficient $1$ and degree at least $1$ is the characteristic polynomial of some matrix, and one can write this matrix down at once.

::live lin-annihilate/own-reach show=matrix

::drills companion

## Who commutes with it?

Polynomials in $T$ commute with $T$. If $T$ has a cyclic vector, nothing else does.

:::pause
Let $v$ be cyclic, and let $A$ be an operator with $AT = TA$. Suppose you know only the one vector $Av$. Why do you know all of $A$?
+++
$A(T^iv) = T^i(Av)$. So $A$ is known on $v, Tv, T^2v, \dots$, and these span $V$. More exactly: $Av = f(T)v$ for some polynomial $f$, because $v$ is cyclic. Then $A$ and $f(T)$ agree at each $T^iv$, and so $A = f(T)$.
:::

:::atom lin.operator.commutant | What commutes with an operator that has a cyclic vector
Let $T$ be an operator on a vector space $V$ over a field $K$. Suppose $T$ has a *cyclic vector*, that is, a vector $v$ for which $v, Tv, T^2v, \dots$ span $V$. Then every operator $S$ on $V$ with $ST = TS$ is a polynomial in $T$. In particular any two operators that commute with $T$ commute with each other.
:::

Without a cyclic vector this can fail.

:::atom lin.operator.false-commutant | Is everything that commutes with an operator a polynomial in it?
If $S$ and $T$ are operators on a vector space of finite dimension and $ST = TS$, then $S$ is a polynomial in $T$.
:::

This is false in every dimension from $2$ on. The identity commutes with every operator, but the polynomials in it are only its multiples, and there are other operators.

::drills commute

:::write whole-proof proof | A vector that knows the whole equation
Let $T$ be an operator on a space $V$ of finite dimension over a field. You may use: the polynomials $h$ with $h(T)v = 0$ are exactly the multiples of $\mu_v$. Prove without looking back:

(a) If $\mu_v$ and $\mu_w$ are coprime, then $\mu_{v+w} = \mu_v\mu_w$.

(b) There is a vector $v$ with $\mu_v = \mu_T$.
+++ hint
(a) Let $h(T)(v + w) = 0$, and apply $\mu_w(T)$. (b) Write $\mu_T = p_1^{e_1}\cdots p_k^{e_k}$ with different monic irreducible $p_i$. Look for a vector $v_i$ with $\mu_{v_i} = p_i^{e_i}$. Is $(\mu_T/p_i)(T)$ equal to $0$?
+++
(a) The product $\mu_v\mu_w$ gives $0$ at $v$ and at $w$, and so at $v + w$. Conversely let $h(T)(v + w) = 0$. Apply $\mu_w(T)$. As $\mu_w(T)w = 0$, this gives $(\mu_wh)(T)v = 0$. So $\mu_v$ divides $\mu_wh$, and as it is coprime to $\mu_w$, it divides $h$. In the same way $\mu_w$ divides $h$. As the two are coprime, their product divides $h$.

(b) If $\mu_T = 1$, then $V = \{0\}$, and $v = 0$ will do. Otherwise write $\mu_T = p_1^{e_1}\cdots p_k^{e_k}$ as in the hint. $\mu_T$ does not divide $\mu_T/p_i$. So $(\mu_T/p_i)(T) \ne 0$, and there is $u_i$ with $(\mu_T/p_i)(T)u_i \ne 0$. Put $v_i = (\mu_T/p_i^{e_i})(T)u_i$. Then $p_i^{e_i}(T)v_i = \mu_T(T)u_i = 0$, but $p_i^{e_i-1}(T)v_i = (\mu_T/p_i)(T)u_i \ne 0$. So $\mu_{v_i}$ divides $p_i^{e_i}$, but not $p_i^{e_i-1}$, and it is $p_i^{e_i}$. Powers of different irreducible polynomials are coprime. So by (a), used again and again, $v = v_1 + \dots + v_k$ has $\mu_v = p_1^{e_1}\cdots p_k^{e_k} = \mu_T$.
:::

:::recall guess
This was your guess about the lists:
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- A rule like $x_{m+2} = 5x_{m+1} - 6x_m$ is a polynomial equation for the shift. Its solutions form a space, and one of them with its first shifts gives a basis: as many lists as the rule is long.
- The vectors $v, Tv, T^2v, \dots$ span the smallest invariant subspace that contains $v$. If $V$ has finite dimension, the dimension of this subspace is the degree of $\mu_v$.
- In finite dimension some vector has $\mu_v = \mu_T$. A cyclic vector exists exactly if $\mu_T = \chi_T$.
- In the basis $v, Tv, \dots, T^{n-1}v$ the matrix of $T$ is the companion matrix: ones directly below the diagonal, $-a_0, \dots, -a_{n-1}$ in the last column, and zeros elsewhere.
- If $T$ has a cyclic vector, only the polynomials in $T$ commute with $T$.
:::

## Problems

:::write field-from-a-matrix proof | A field made of matrices
Let $T$ be an operator on a space $V$ of finite dimension $n \ge 1$ over a field $K$, and suppose that $\chi_T$ is irreducible over $K$.

(a) Show that every vector $v \ne 0$ is cyclic.

(b) Show that every polynomial in $T$ is $0$ or invertible, and that the inverse is a polynomial in $T$ too. So the polynomials in $T$ form a field. It contains $K$, as the multiples of the identity.

(c) What do you get for the quarter turn of the real plane? And how many elements has this field for $\begin{pmatrix} 0 & 1 \\ 1 & 1 \end{pmatrix}$ over the field with two elements?
+++ hint
(b) Let $f(T) \ne 0$. What is $\mu_T$? What is a greatest common divisor of $f$ and $\mu_T$?
+++
(a) $\mu_v$ divides $\chi_T$, and it is not $1$ because $v \ne 0$. So $\mu_v = \chi_T$ has the degree $n$, and $v, Tv, \dots, T^{n-1}v$ is a basis.

(b) $\mu_T$ divides $\chi_T$ and is not $1$, so $\mu_T = \chi_T$ is irreducible. Let $f(T) \ne 0$. Then $\mu_T$ does not divide $f$. As it is irreducible, the two are coprime, and there are polynomials $g, h$ with $gf + h\mu_T = 1$. Put $T$ for $t$: $g(T)f(T) = 1$. Sums and products of polynomials in $T$ are polynomials in $T$, and they commute. So they form a field.

(c) The quarter turn $J$ has $\chi_J = t^2 + 1$, which is irreducible over $\mathbb{R}$. The field consists of the matrices $a + bJ$ with $J^2 = -1$: these are the complex numbers. The second matrix has $t^2 + t + 1$, which has no root in the field with two elements and so is irreducible. By division with remainder each polynomial in $T$ is $a + bT$ with $a, b \in \{0, 1\}$. These are different, so the field has $4$ elements. *An irreducible equation of degree at least $2$ over $K$ has made a larger field, and its elements are matrices over $K$.*
:::

:::write shift-and-derivative proof | From $x$ to $x + 1$, written with derivatives
Let $V$ be the space of the real polynomials $f(x)$ of degree at most $n$, so that $\dim V = n + 1$. Let $D$ be the derivative, and let $E$ be the step $(Ef)(x) = f(x + 1)$.

(a) Show that $x^n$ is a cyclic vector for $D$.

(b) Show that $E$ commutes with $D$. So $E = c_0 + c_1D + \dots + c_nD^n$ with real numbers $c_k$.

(c) Find the numbers $c_k$, by applying both sides to the polynomials $x^k$ and putting $x = 0$. Write the result as a formula for $f(x + 1)$. Do you know it?
+++ hint
(c) What is $D^jx^k$ at $x = 0$?
+++
(a) $D^kx^n$ is a multiple of $x^{n-k}$ with a factor that is not $0$, for $0 \le k \le n$. These are $n + 1$ polynomials of different degrees, so they are independent, and $\dim V = n + 1$.

(b) The derivative of $f(x + 1)$ is $f^\prime(x + 1)$. So $DE = ED$. By (a) and the theorem on what commutes with $T$, the operator $E$ is a polynomial in $D$. As $D^{n+1} = 0$, powers up to $D^n$ are enough.

(c) At $x = 0$ the polynomial $D^jx^k$ is $k!$ for $j = k$ and $0$ otherwise. And $Ex^k = (x + 1)^k$ is $1$ there. So $c_kk! = 1$, and

$$\begin{aligned} f(x + 1) &= f(x) + f^\prime(x) + \frac{f^{\prime\prime}(x)}{2} \\ &\quad + \dots + \frac{f^{(n)}(x)}{n!} . \end{aligned}$$

This is Taylor's formula for polynomials, with the step $1$. *Nobody had to know it. The step commutes with the derivative, so only the numbers $c_k$ were missing, and the values at $0$ gave them.*
:::
