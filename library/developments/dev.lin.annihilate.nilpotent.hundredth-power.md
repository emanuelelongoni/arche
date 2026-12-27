---
id: dev.lin.annihilate.nilpotent.hundredth-power
title: What do the powers of a nilpotent matrix show?
status: draft
commission: the reading "what-powers-nilpotent-matrix-show" of the inquiry "annihilate" in docs/proposals/levels (issue 1297)
checks: dev.lin.annihilate.nilpotent.hundredth-power/checks/
mathematics: dev.lin.annihilate.nilpotent.hundredth-power/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

Somebody took a real matrix $A$ of size two and multiplied it by itself, again and again. The hundredth power came out as $0$. All four entries are $0$.

You are not told what $A$ was, or at which step the zeros appeared.

:::write guess line | Write your guess
Could the zeros have come only at the hundredth power? How late can the first power come that is $0$? And what if the entries of $A$ are remainders modulo $4$?
:::

## Begin with size two

You have what you need: $A^2 = (\operatorname{tr}A)\,A - (\det A)\,I$ for [every matrix of size two](/read/dev.lin.annihilate.own.four-zeros). Try it yourself before you read on.

::problem x.lin.charpoly.two-by-two

So over a field the zeros are there after two steps, or they never come. Modulo $4$ it can take longer, because there $2 \ne 0$ but $2 \cdot 2 = 0$. The latest is the fourth power. For the remainders modulo $2$ form a field, so all entries of $A^2$ are even, and then $A^4 = 0$ modulo $4$. The matrix $\begin{pmatrix} 0 & 1 \\ 2 & 0 \end{pmatrix}$ needs all four steps. From now on the entries lie in a field.

::live lin-annihilate/own-powers

## Every size

A square matrix $A$ is called *nilpotent* if $A^k = 0$ for some $k \ge 1$. The simplest examples have [zeros on and below the diagonal][^diagonals].

[^diagonals]: ![diagonals]
  A matrix of size four with such zeros, and its next powers. A large dot is a place where a number other than $0$ may stand, and a small dot is a $0$.

:::pause
Let $A$ be nilpotent, of size $n$, with $A^{1000} = 0$. What can its [minimal polynomial][^minimal] be? And the characteristic polynomial? What follows for $A^n$?
+++
$t^{1000}$ gives $0$ at $A$, so $\mu_A$ divides $t^{1000}$. So $\mu_A = t^m$ for some $m$. The characteristic polynomial $\chi_A(t) = \det(tI - A)$ has [the same irreducible factors](/read/dev.lin.annihilate.own.four-zeros) and has degree $n$. So $\chi_A = t^n$. And $A$ satisfies its own polynomial: $A^n = 0$.
:::

[^minimal]: The monic polynomial $\mu_A$ of smallest degree with $\mu_A(A) = 0$. It divides every polynomial that gives $0$ at $A$. See [What does one equation tell about an operator?](/read/dev.lin.annihilate.equation.one-more-than-itself)

:::atom lin.charpoly.nilpotent | Nilpotent matrices and their characteristic polynomial
Let $A$ be an $n$ by $n$ matrix over a field. The following are equivalent.

(a) $A^k = 0$ for some $k \ge 1$, that is, $A$ is nilpotent.

(b) $\chi_A(t) = t^n$.

(c) $A^n = 0$, where for $n = 0$ this holds trivially.
:::

*The size says how long one has to wait.* If the power $n$ is not $0$, no later one is.

::drills nilpotent

If $n \ge 1$, then $0$ is an eigenvalue of a nilpotent matrix, and the only one. The converse holds if $\chi_A$ is a product of factors $t - \lambda$ over the field, as over the complex numbers. In general it needs care. The real matrix

$$\begin{pmatrix} 0 & -1 & 0 \\ 1 & 0 & 0 \\ 0 & 0 & 0 \end{pmatrix}$$

has no real eigenvalue except $0$, but it turns a plane, and no power of it is $0$. Its other eigenvalues, $i$ and $-i$, are not real.

## Traces of the powers

If $A$ is nilpotent, so is $A^k$ for each $k \ge 1$. And $\chi_A = t^n$ says that [the trace is $0$][^trace]. So all the numbers $\operatorname{tr}(A), \operatorname{tr}(A^2), \operatorname{tr}(A^3), \dots$ are $0$. Can one go back?

[^trace]: The coefficient of $t^{n-1}$ in $\chi_A$ is $-\operatorname{tr}A$. This was seen in [Which lines does a map keep?](/read/dev.lin.invariant.lines.ten-times)

:::pause
Suppose that all these traces are $0$, and that $A$ is *invertible*, of size $n \ge 1$. Write down $\chi_A(A) = 0$, and take the trace of every term. What remains?
+++
$A^n + c_{n-1}A^{n-1} + \dots + c_1A + c_0I = 0$. The traces of $A, A^2, \dots, A^n$ are $0$, and the trace of $I$ is $n$. So $c_0 \cdot n = 0$. But $c_0 = \pm\det A \ne 0$. This is impossible if $n \ne 0$ in the field.
:::

"If $n \ne 0$ in the field": modulo $3$ the number $3$ is $0$. The smallest $p \ge 1$ for which $1 + 1 + \dots + 1$, with $p$ terms, is $0$ in the field is called the *characteristic* of the field. It is a prime number. If there is no such $p$, as for the rational, the real and the complex numbers, one says that the characteristic is $0$.

:::atom lin.charpoly.false-traces-every-field | Do vanishing traces of powers mean nilpotent over every field?
Let $A$ be an $n$ by $n$ matrix over a field. If $\operatorname{tr}(A^k) = 0$ for every $k \ge 1$, then $A$ is nilpotent.
:::

In characteristic $p$ this can fail. All powers of the identity matrix of size $p$ are $I$, with the trace $p \cdot 1 = 0$. But $I$ is not $0$. In characteristic $0$ it is true.

:::atom lin.charpoly.nilpotent-traces | Nilpotent matrices recognised by traces
Let $K$ be a field of characteristic $0$ and let $A$ be an $n$ by $n$ matrix over $K$. Then $A$ is nilpotent if and only if $\operatorname{tr}(A^k) = 0$ for $k = 1, 2, \dots, n$.
:::

We have seen why, in characteristic $0$, an invertible matrix of size at least $1$ cannot have all these traces $0$. A general $A$ is made of two parts, one nilpotent and one invertible. You will take it apart yourself below, in "From the traces to the powers".

::live lin-annihilate/own-powers show=traces

::drills traces

## An equation that has no solution

In 1925 [physicists](https://doi.org/10.1007/BF01328531) needed two quantities $A$ and $B$, for the place and the momentum of a particle, for which the order of multiplication matters:

$$AB - BA = I$$

(up to a constant factor). They calculated with matrices. Are there such matrices?

:::pause
Remember that [$AB$ and $BA$ have the same trace][^abba]. Take the trace on both sides.
+++
The left side has the trace $0$, and the right side has the trace $n$. In characteristic $0$ this is impossible for $n \ge 1$.
:::

[^abba]: Both are the sum of all products $a_{ij}b_{ji}$. More is true: they have the same characteristic polynomial. See [What does an eigenvalue depend on?](/read/dev.lin.invariant.field.quarter-turn)

:::atom lin.charpoly.commutator | The identity matrix is not a commutator
Let $K$ be a field of characteristic $0$ and let $n \ge 1$. There are no $n$ by $n$ matrices $A$ and $B$ over $K$ with $AB - BA = I$.
:::

*One number forbids an equation between matrices.* So the matrices of the physicists had to be infinite. And in infinite dimension there is a solution that you know from school.

:::atom lin.charpoly.false-never-a-commutator | Is the identity never a commutator of linear maps?
If $V \ne \{0\}$ is a vector space over a field, there are no linear maps $A, B \colon V \to V$ with $AB - BA = \mathrm{id}_V$.
:::

This is false. On the real polynomials let $A$ be the derivative, and let $B$ multiply by $x$.

:::pause
Calculate $ABf - BAf$ for a polynomial $f$. Now let the coefficients be remainders modulo $3$, take only $1, x, x^2$, and count $x^3$ as $0$. (This does no harm, because the derivative of $x^3$ is $3x^2 = 0$.) Which matrices of size three do you get?
+++
$(xf)' - xf' = f + xf' - xf' = f$. So $AB - BA$ is the identity.

In the basis $1, x, x^2$:

$$A = \begin{pmatrix} 0 & 1 & 0 \\ 0 & 0 & 2 \\ 0 & 0 & 0 \end{pmatrix}, \quad B = \begin{pmatrix} 0 & 0 & 0 \\ 1 & 0 & 0 \\ 0 & 1 & 0 \end{pmatrix}$$

$AB$ has the diagonal $1, 2, 0$, and $BA$ has the diagonal $0, 1, 2$. All other entries are $0$. The difference has the diagonal $1, 1, -2$. And modulo $3$ the number $-2$ is $1$. So here $AB - BA = I$ has a solution of size three, as $3 = 0$.
:::

::live lin-annihilate/own-commutator

::drills commutator

:::write whole-proof proof | From the traces to the powers
Let $K$ be a field of characteristic $0$, let $A$ be an $n$ by $n$ matrix over $K$, and let $\operatorname{tr}(A^k) = 0$ for $k = 1, \dots, n$. Prove that $A$ is nilpotent, in these steps.

(a) $K^n$ is the direct sum of $V_0 = \ker A^n$ and $V_1 = \operatorname{im} A^n$, and $A$ maps both into themselves.

(b) $A$ is nilpotent on $V_0$ and invertible on $V_1$.

(c) $V_1 = \{0\}$.
+++ hint
(a) The kernels of $I, A, A^2, \dots$ become larger until two neighbours are equal, and then they stay the same. So $\ker A^n = \ker A^{2n}$. (c) Apply the theorem of Cayley and Hamilton to $A$ on $V_1$, and take traces.
+++
(a) If $\ker A^i = \ker A^{i+1}$, then $A^{i+2}x = 0$ gives $Ax \in \ker A^{i+1} = \ker A^i$, so $A^{i+1}x = 0$. So from there on all kernels are the same. Before that the dimension grows by at least $1$ in each step, and it is at most $n$. So $\ker A^n = \ker A^{2n}$. Let $x = A^ny$ lie in $V_0$. Then $A^{2n}y = 0$, so $A^ny = 0$, and $x = 0$. So $V_0$ and $V_1$ have only $0$ in common, and their dimensions add up to $n$. Hence $K^n$ is their direct sum. $A$ commutes with $A^n$, so it maps both into themselves.

(b) On $V_0$ we have $A^n = 0$. If $x \in V_1$ and $Ax = 0$, then $x \in V_0 \cap V_1 = \{0\}$. So $A$ is injective on $V_1$, and in finite dimension this means invertible.

(c) Let $d = \dim V_1$, and suppose that $d \ge 1$. In a basis made of a basis of $V_0$ and one of $V_1$, the trace of $A^k$ is the sum of the traces on the two parts. On $V_0$ it is $0$, because $A$ is nilpotent there. So on $V_1$ the traces of $A^k$ are $0$ too, for $1 \le k \le d$. Let $t^d + c_{d-1}t^{d-1} + \dots + c_0$ be the characteristic polynomial of $A$ on $V_1$. Put $A$ into it and take the trace: $c_0d = 0$. But $c_0 = \pm\det \ne 0$, as $A$ is invertible on $V_1$, and $d \ne 0$ in $K$. This is a contradiction. So $V_1 = \{0\}$, and $A^n = 0$.
:::

:::recall guess
This was your guess about the matrix of size two:
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Over a field, a nilpotent matrix of size $n$ has $A^n = 0$ and $\chi_A = t^n$.
- In a ring with a number $a \ne 0$ whose square is $0$, such as $2$ modulo $4$, it can take more than $n$ steps.
- In characteristic $0$ a matrix of size $n$ is nilpotent exactly if the traces of $A, A^2, \dots, A^n$ are $0$. In characteristic $p$ the identity matrix of size $p$ shows that this can fail.
- $AB$ and $BA$ have the same trace. So $AB - BA = I$ has no solution in matrices of size at least $1$ in characteristic $0$.
- The derivative and multiplication by $x$ satisfy this equation, in infinite dimension.
:::

## Problems

:::write one-plus-nilpotent proof | One plus a nilpotent matrix
Let $N$ be a nilpotent $n$ by $n$ matrix over a field $K$, and let $U = I + N$.

(a) Show that $U$ is invertible, and write its inverse as a sum.

(b) Let $K$ have the characteristic $p > 0$. Show that $U^{p^k} = I$ if $p^k \ge n$. So in the group of invertible matrices the order of $U$ is a power of $p$.

(c) Let $K$ have the characteristic $0$, and let $N \ne 0$. Show that $U$ has infinite order.
+++ hint
(a) $(1 - x)(1 + x + x^2 + \dots + x^{n-1}) = 1 - x^n$. (c) Expand $(I + N)^m$. Which polynomial in $N$ is $0$?
+++
(a) $N^n = 0$. So $(I + N)(I - N + N^2 - \dots \pm N^{n-1}) = I \pm N^n = I$.

(b) $I$ and $N$ commute, and in characteristic $p$ we have $(I + N)^p = I + N^p$, because all other binomial coefficients are divisible by $p$. Do this $k$ times: $(I + N)^{p^k} = I + N^{p^k} = I$, because $p^k \ge n$.

(c) Suppose that $(I + N)^m = I$ with $m \ge 1$. Then $mN + \binom m2N^2 + \dots + N^m = 0$. Let $j$ be the largest number with $N^j \ne 0$. As $N \ne 0$, $j \ge 1$. Multiply by $N^{j-1}$: only $mN^j = 0$ remains. But $m \ne 0$ in $K$ and $N^j \ne 0$, a contradiction. *So the same matrix with entries $0$ and $1$ has order $p$ modulo $p$, and infinite order over the rational numbers: take $U = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$.*
:::

:::write commutator-that-commutes proof | A commutator that commutes
Let $A$ and $B$ be matrices of size $n$ over a field of characteristic $0$, and let $C = AB - BA$. Suppose that $C$ commutes with $A$. Show that $C$ is nilpotent.
+++ hint
Write $C^k = C^{k-1}(AB - BA)$, and move $A$ to the left of $C^{k-1}$.
+++
Let $k \ge 1$, and put $D = C^{k-1}B$. As $C$ commutes with $A$,

$$C^k = C^{k-1}AB - C^{k-1}BA = AD - DA .$$

So $\operatorname{tr}(C^k) = 0$ for every $k \ge 1$. By the theorem on traces $C$ is nilpotent. *If $C$ were the identity, it would commute with $A$ and so be nilpotent, which is false for $n \ge 1$. So this contains the theorem that $AB - BA = I$ is impossible.*
:::

:::write waiting-tasks proof | Tasks that wait for each other
There are $n \ge 1$ tasks, and some must wait for others. Let the entry of $A$ in the place $(x, y)$ be $1$ if $y$ has to wait directly for $x$, and $0$ otherwise. Read $A$ as a matrix of rational numbers. A *circle* is a chain of at least one step that ends where it began. If the waiting goes round in a circle, the work can never be done.

(a) What does the entry $(x, y)$ of $A^k$ count?

(b) Show that these are equivalent: there is no circle; $A$ is nilpotent; $\operatorname{tr}(A) = \operatorname{tr}(A^2) = \dots = \operatorname{tr}(A^n) = 0$.

(c) Suppose that there is no circle. Show that the tasks can be numbered so that every task waits only for tasks with smaller numbers. What does the matrix look like then?
+++ hint
(b) What does the trace of $A^k$ count? (c) Which task can be done first?
+++
(a) The chains $x = z_0, z_1, \dots, z_k = y$ in which each task waits directly for the one before it. This follows by induction on $k$ from the rule for products of matrices.

(b) The trace of $A^k$ counts the chains of length $k$ that come back to their beginning. If there is no circle, there is none for any $k \ge 1$, and all traces are $0$. Then $A$ is nilpotent by the theorem of this page. If $A$ is nilpotent, all $\operatorname{tr}(A^k)$ with $k \ge 1$ are $0$. These are numbers of closed chains, and so there is no circle.

(c) Some task waits for none. Otherwise go from a task to one that it waits for, and on from there: as there are only $n$ tasks, one comes back to an earlier one, and this is a circle. Give this task the number $1$, take it away, and go on with the others. In this order $A$ has zeros on and below the diagonal. *Modulo $2$ the traces would not be enough: two tasks that each wait for themselves give $A = I$, with the trace $2 = 0$.*
:::
