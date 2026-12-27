---
id: dev.lin.annihilate.own.four-zeros
title: Why does an operator satisfy its own polynomial?
status: draft
commission: the reading "why-operator-satisfy-own-polynomial" of the inquiry "annihilate" in docs/proposals/levels (issue 1297)
checks: dev.lin.annihilate.own.four-zeros/checks/
mathematics: dev.lin.annihilate.own.four-zeros/mathematics.yaml
raised: 2026-12-27
mathematics-changed: no
assumes: []
---

Write down four numbers, any four, as a matrix $A$ of size two. Add the two numbers on the diagonal: this is the trace $s$. Calculate the determinant $d$. Now form

$$A^2 - s\,A + d\,I .$$

For $A = \begin{pmatrix} 1 & 2 \\ 3 & 4 \end{pmatrix}$ this is

$$\begin{pmatrix} 7 & 10 \\ 15 & 22 \end{pmatrix} - \begin{pmatrix} 5 & 10 \\ 15 & 20 \end{pmatrix} - \begin{pmatrix} 2 & 0 \\ 0 & 2 \end{pmatrix} .$$

You get four zeros. Try your own numbers: it is always so.

::live lin-annihilate/own-zeros

And $t^2 - s\,t + d$ is the [characteristic polynomial][^charpoly] $\chi_A(t) = \det(tI - A)$. So the matrix is a root of its own polynomial.

[^charpoly]: Its roots in the field are the eigenvalues of $A$. See [Which lines does a map keep?](/read/dev.lin.invariant.lines.ten-times)

:::write guess short | Write your guess
Somebody says: "This is clear. In $\det(tI - A)$ put $A$ for $t$. This gives $\det(A - A) = \det 0 = 0$." Do you believe it?
:::

## The same words for another function

One can test an argument by using its words in another place.

:::pause
Take the trace in place of the determinant. Let $A = \begin{pmatrix} 1 & 0 \\ 0 & 0 \end{pmatrix}$ and $f(t) = \operatorname{tr}(tI - A)$. What is $f(A)$? What would the argument say?
+++
$f(t) = (t - 1) + t = 2t - 1$. So $f(A) = 2A - I = \begin{pmatrix} 1 & 0 \\ 0 & -1 \end{pmatrix}$. But the argument says: put $A$ for $t$, and get $\operatorname{tr}(A - A) = 0$.
:::

So the words also prove something false. They mix up two things. In $\det(tI - A)$ the letter $t$ stands for a *number* on the diagonal. In $f(A)$ one calculates the polynomial first, and then puts a *matrix* for $t$. One result is a number, the other is a matrix.

:::atom lin.charpoly.false-substitution | Can one put the matrix for the variable inside the determinant?
Let $\varphi$ be a function that assigns to each $n$ by $n$ matrix over a commutative ring a scalar, given by one polynomial in the entries, with $\varphi(0) = 0$. For a matrix $A$ let $f(t) = \varphi(tI - A)$. Then $f(A) = 0$, because putting $A$ for $t$ gives $\varphi(A - A) = \varphi(0) = 0$.
:::

For the determinant the result will turn out to be true. But the reason must use something that belongs to the determinant.

::drills substitution

## Polynomials with matrices in them

What the determinant has, and the trace has not, is the [adjugate][^adjugate]. For every square matrix $M$ over a commutative ring there is a matrix $\operatorname{adj}(M)$ with $M\operatorname{adj}(M) = \det(M)\,I$.

[^adjugate]: Its entries are, up to the sign, determinants of the parts that remain when one row and one column are removed. See [What does a determinant say where one cannot divide?](/read/dev.lin.det.division.one-in-five)

:::aloud
$\operatorname{adj}(M)$ | the adjugate of M
:::

Take $M = tI - A$. Its entries are polynomials in $t$, and polynomials form a commutative ring. So there is a matrix $B(t)$ of polynomials with

$$(tI - A)\,B(t) = \chi_A(t)\,I .$$

The entries of $B(t)$ are determinants of size $n - 1$, up to the sign. The entries of $tI - A$ have degree at most $1$. So the degree of the entries of $B(t)$ is at most $n - 1$. Now sort by powers of $t$:

$$B(t) = B_0 + B_1t + \dots + B_{n-1}t^{n-1},$$

where the $B_i$ are matrices without $t$.

:::pause
Let $n = 3$ and $\chi_A(t) = t^3 + c_2t^2 + c_1t + c_0$. Compare the coefficients of $t^3$, $t^2$, $t$ and $1$ on both sides. Which four equations do you get?
+++
$$\begin{aligned} B_2 &= I \\ B_1 - AB_2 &= c_2I \\ B_0 - AB_1 &= c_1I \\ -AB_0 &= c_0I \end{aligned}$$
:::

On the right stand the coefficients of $\chi_A$, one below the other. We want $A^3 + c_2A^2 + c_1A + c_0I$. So multiply the first equation from the left by $A^3$, the second by $A^2$, the third by $A$. [Then add all four][^cancel].

[^cancel]: ![cancel]
  The four equations after multiplying. The terms that are joined cancel, and nothing remains on the left.

On the left everything cancels. On the right stands $\chi_A(A)$. So it is $0$. For any other size it is the same.

:::atom lin.charpoly.cayley-hamilton | The Cayley–Hamilton theorem
Let $A$ be an $n$ by $n$ matrix over a commutative ring $R$, with characteristic polynomial $\chi_A(t) = t^n + c_{n-1}t^{n-1} + \dots + c_0$. Then

$$A^n + c_{n-1}A^{n-1} + \dots + c_1A + c_0I = 0 .$$
:::

An operator $T$ on a space of finite dimension has a matrix $A$ in each basis, and always the same characteristic polynomial. The matrix of $\chi_T(T)$ is $\chi_T(A) = 0$. So the theorem holds for operators too: $\chi_T(T) = 0$.

::drills theorem

## What one can do with it

Over a field we knew already that there is some equation: among the $n^2 + 1$ matrices $I, A, \dots, A^{n^2}$ [there must be a relation](/read/dev.lin.annihilate.equation.one-more-than-itself). Now we have one that can be written down without searching, and its degree is only $n$.

The inverse comes from it at once. In our example $A^2 - 5A = 2I$. So $A \cdot \frac12(A - 5I) = I$.

And high powers become easy. Divide $t^m$ by $\chi_A$ with remainder: $t^m = q\,\chi_A + r$. Then $A^m = r(A)$, and $r$ has a degree less than $n$.

:::pause
Let $A$ be a real matrix with $\chi_A = (t - 2)(t - 3)$. The remainder has the form $r = at + b$. How do you find $a$ and $b$ without dividing?
+++
Put $t = 2$ and $t = 3$ into $t^m = q\,\chi_A + at + b$. At both numbers $\chi_A$ is $0$. So $2a + b = 2^m$ and $3a + b = 3^m$. This gives $a = 3^m - 2^m$ and $b = 3 \cdot 2^m - 2 \cdot 3^m$. So

$$A^m = (3^m - 2^m)A + (3 \cdot 2^m - 2 \cdot 3^m)I .$$
:::

::live lin-annihilate/own-zeros show=use

::drills use

## How far from the smallest?

From here on the entries lie in a field. Then there is a smallest equation, the [minimal polynomial](/read/dev.lin.annihilate.equation.one-more-than-itself) $\mu_A$. It divides every polynomial that gives $0$ at $A$. So it divides $\chi_A$. How much can be missing?

:::pause
For numbers $t^i - a^i$ is divisible by $t - a$. In the same way $t^iI - A^i = (tI - A)(t^{i-1}I + t^{i-2}A + \dots + A^{i-1})$. What do you get if you use this for each term of $\mu_A(t)I - \mu_A(A)$? And what is $\mu_A(A)$?
+++
$\mu_A(A) = 0$. So $\mu_A(t)\,I = (tI - A)\,Q(t)$ with some matrix $Q(t)$ of polynomials. Now take determinants on both sides: $\mu_A(t)^n = \chi_A(t) \cdot \det Q(t)$. So $\chi_A$ divides a power of $\mu_A$.
:::

:::atom lin.charpoly.minimal-divides | The minimal and the characteristic polynomial have the same irreducible factors
Let $A$ be an $n$ by $n$ matrix over a field $K$, with characteristic polynomial $\chi_A$ and minimal polynomial $\mu_A$. Then

(a) $\mu_A$ divides $\chi_A$,

(b) $\chi_A$ divides $\mu_A^{\,n}$.

So an irreducible polynomial over $K$ divides one of them if and only if it divides the other. In particular they have the same roots in $K$.
:::

So no factor can be missing. Only its exponent can be smaller. This makes the search short. If $\chi_A = (t - 2)^2(t - 3)$, there are two candidates, $(t - 2)(t - 3)$ and $\chi_A$ itself. Calculate $(A - 2I)(A - 3I)$. If it is $0$, the first one is the minimal polynomial. If not, it is the second.

::drills smallest

## Two proofs

[A triangle](/read/dev.lin.invariant.flag.point-line-plane) gives a second proof. Compare what the two proofs need.

::proofs two-proofs

The left proof is a calculation. It works over every commutative ring, but one does not see *why* a vector becomes $0$. The right proof shows it. Take the factors in the right order, the last entry on the diagonal first: then each one pushes what is left one step down. For this it needs a field that contains all roots, and so perhaps a larger one.

:::write whole-proof proof | The matrix in its own polynomial
Let $A$ be an $n$ by $n$ matrix over a commutative ring, $n \ge 1$, with $\chi_A(t) = c_0 + c_1t + \dots + c_nt^n$ and $c_n = 1$. Prove without looking back that $c_0I + c_1A + \dots + c_nA^n = 0$.

You may use that $M\operatorname{adj}(M) = \det(M)\,I$ for every square matrix $M$ over a commutative ring.
+++ hint
Take $M = tI - A$, and write its adjugate as $B_0 + B_1t + \dots + B_{n-1}t^{n-1}$.
+++
The entries of $tI - A$ lie in the commutative ring of polynomials in $t$. Let $B(t)$ be its adjugate. Its entries are, up to the sign, determinants of size $n - 1$ of parts of $tI - A$, so they are polynomials of degree at most $n - 1$. Write $B(t) = B_0 + B_1t + \dots + B_{n-1}t^{n-1}$ with matrices $B_i$ over the given ring, and put $B_{-1} = B_n = 0$.

Compare the coefficients of $t^i$ in $(tI - A)B(t) = \chi_A(t)I$. This gives $B_{i-1} - AB_i = c_iI$ for $i = 0, 1, \dots, n$. Multiply this from the left by $A^i$, and add:

$$\begin{aligned} \sum_{i=0}^n c_iA^i &= \sum_{i=0}^n (A^iB_{i-1} - A^{i+1}B_i) \\ &= B_{-1} - A^{n+1}B_n = 0 . \end{aligned}$$

Everything else cancels, because each term $A^{i+1}B_i$ with $0 \le i \le n - 1$ occurs once with each sign.
:::

:::recall guess
This was what you thought about the quick argument:
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- $\chi_A(A) = 0$ for every square matrix over a commutative ring. For size two this says $A^2 = (\operatorname{tr}A)\,A - (\det A)\,I$.
- One may not put $A$ for $t$ inside the determinant. An argument whose words also prove something false is no proof.
- The proof compares coefficients in $(tI - A)B(t) = \chi_A(t)I$ and adds up, so that everything cancels.
- To calculate $A^m$, divide $t^m$ by $\chi_A$. Only the remainder counts.
- Over a field $\mu_A$ divides $\chi_A$, and both have the same irreducible factors. Only the exponents can differ.
:::

## Problems

::problem x.lin.annihilate.finite-field

:::write adjugate-is-a-polynomial proof | What commutes with the adjugate
Let $A$ be an $n$ by $n$ matrix over a commutative ring, $n \ge 1$, with $\chi_A(t) = t^n + c_{n-1}t^{n-1} + \dots + c_0$. Use the matrices $B_i$ of this page.

(a) Calculate $B_{n-1}, B_{n-2}, \dots$ one after the other. What is $B_0$?

(b) Show that $\operatorname{adj}(A)$ is a polynomial in $A$.

(c) Conclude: whatever commutes with $A$ commutes with $\operatorname{adj}(A)$. Why is this clear without any calculation if $A$ is invertible?
+++ hint
(b) Put $t = 0$ in $B(t) = \operatorname{adj}(tI - A)$. What happens to an adjugate if all entries change their sign?
+++
(a) $B_{n-1} = I$, then $B_{n-2} = AB_{n-1} + c_{n-1}I = A + c_{n-1}I$, then $B_{n-3} = A^2 + c_{n-1}A + c_{n-2}I$, and so on. At the end $B_0 = A^{n-1} + c_{n-1}A^{n-2} + \dots + c_1I$.

(b) $B_0 = B(0) = \operatorname{adj}(-A)$. The entries of the adjugate are determinants of size $n - 1$ up to the sign, so $\operatorname{adj}(-A) = (-1)^{n-1}\operatorname{adj}(A)$. Hence

$$\begin{aligned} (-1)^{n-1}\operatorname{adj}(A) &= A^{n-1} + c_{n-1}A^{n-2} \\ &\quad + \dots + c_1I . \end{aligned}$$

(c) What commutes with $A$ commutes with every polynomial in $A$. If $A$ is invertible, then $\operatorname{adj}(A) = \det(A)\,A^{-1}$. And from $AC = CA$ follows $CA^{-1} = A^{-1}C$. *The formula in (b) gives the same without an inverse.*
:::

:::write walks proof | Counting walks
Some points are joined by lines, at most one between two different points, and no point is joined to itself. A *walk* of length $m$ has $m$ steps, each along a line, and it may use a line more than once. Let $A$ be the matrix with the entry $1$ in the place $(x, y)$ if $x$ and $y$ are joined, and $0$ otherwise. Let there be $n$ points.

(a) Show that the entry of $A^m$ in the place $(x, y)$ is the number of walks of length $m$ from $x$ to $y$.

(b) Fix $x$ and $y$, and let $w_m$ be this number. Show that there are integers $c_0, \dots, c_{n-1}$, the same for all $x$ and $y$, with $w_{m+n} = -(c_{n-1}w_{m+n-1} + \dots + c_0w_m)$ for all $m \ge 0$.

(c) Now let each of the $n \ge 2$ points be joined to every other. Then there is a rule that uses only the two numbers before, however large $n$ is. Find it, and find the number of walks of length $m$ from a point back to itself.
+++ hint
(b) Multiply the equation of this page by $A^m$. (c) Calculate $A^2$. How many walks of length two lead from $x$ to $y$?
+++
(a) For $m = 0$ only the walk that stays at its point counts, and $A^0 = I$. A walk of length $m + 1$ from $x$ to $y$ is a walk of length $m$ from $x$ to some $z$, and then a line from $z$ to $y$. So the number is the sum over $z$ of the entry $(x, z)$ of $A^m$ times the entry $(z, y)$ of $A$. This is the entry of $A^{m+1}$.

(b) Let $t^n + c_{n-1}t^{n-1} + \dots + c_0$ be the characteristic polynomial of $A$. Its coefficients are integers. Multiply $A^n + c_{n-1}A^{n-1} + \dots + c_0I = 0$ by $A^m$, and look at the entry $(x, y)$.

(c) From $x$ to a different $y$ there are $n - 2$ walks of length two, and from $x$ back to $x$ there are $n - 1$. So $A^2 = (n - 2)A + (n - 1)I$, that is, $(A - (n - 1)I)(A + I) = 0$. So $w_{m+2} = (n - 2)w_{m+1} + (n - 1)w_m$. As on this page, let $r = at + b$ be the remainder of $t^m$ after division by $(t - n + 1)(t + 1)$. This works for every polynomial that gives $0$ at $A$. Then $(n - 1)a + b = (n - 1)^m$ and $-a + b = (-1)^m$. The diagonal of $A$ is $0$. So the diagonal of $A^m = aA + bI$ consists of $b$, and

$$b = \frac{(n - 1)^m + (n - 1)(-1)^m}{n} .$$
:::
