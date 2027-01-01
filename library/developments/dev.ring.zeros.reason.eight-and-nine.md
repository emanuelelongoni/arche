---
id: dev.ring.zeros.reason.eight-and-nine
title: How does one prove that equations have no solution?
status: draft
commission: the reading "when-is-there-a-reason" of the inquiry "nullstellensatz" in docs/proposals/levels/designs/nullstellensatz.yaml
mathematics: dev.ring.zeros.reason.eight-and-nine/mathematics.yaml
assumes: []
raised: 2026-12-30
mathematics-changed: yes
---

Is there a number $x$ with
$$x^2=2\qquad\text{and}\qquad x^3=3\;?$$
Among the real numbers there is none, for the square root of $2$ is about $1.41$ and the third root of $3$ is about $1.44$. But perhaps there is one among other numbers, in some field that you have never seen?

No. Take the third power of the first equation and the square of the second. Then $x^6=8$ and $x^6=9$, and so $0=1$. In a field this is false. Now nobody has to search any more.

:::write guess line
Take any system of polynomial equations that has no solution. Can one always calculate $0=1$ from it? Guess, and say in which numbers you look for solutions.
:::

## What a reason is

Write each equation in the form $f=0$. What may one calculate from $f_1=0$ and $f_2=0$? One may multiply an equation by any polynomial, and one may add equations. Everything one gets in this way has the form
$$g_1f_1+g_2f_2=0$$
with polynomials $g_1$ and $g_2$. In our example
$$\begin{aligned}x^6-8&=(x^2-2)(x^4+2x^2+4),\\ x^6-9&=(x^3-3)(x^3+3).\end{aligned}$$
The difference is $1$. So with $g_1=x^4+2x^2+4$ and $g_2=-(x^3+3)$ we have $g_1f_1+g_2f_2=1$.

An equation $g_1f_1+\dots+g_mf_m=1$ is a *reason* why there is no solution. If you insert a solution, the left side is $0$. Anybody can check it by multiplying out, also somebody who does not know how it was found.

:::pause
Find a reason for $xy=1$, $x^2=0$.
+++
From $xy=1$ follows $x^2y^2=1$, and $x^2=0$. In the exact form:
$$y^2\cdot x^2-(xy+1)(xy-1)=1 .$$
:::

::live ring-zeros/reason

How does one *find* a reason? One calculates with the equations, but only by adding them and by multiplying them by polynomials, and one writes down for each new equation how it comes from the given ones. When a number other than $0$ stands on the left side, divide by it, and there is the reason. Not every step that one is used to is allowed. From $x^2=0$ one concludes $x=0$ in a field, but $x$ is no multiple of $x^2$. [For linear equations](/read/dev.lin.systems.obstruction.no-solution) this is elimination, and numbers are enough as factors. In general the factors are polynomials.

A reason speaks about all fields at once that contain the coefficients. If there is one, then there is no solution in *any* of them.

If there *are* solutions, one can ask what else follows from the equations. [This is another story](/read/dev.ring.zeros.remember.forgotten-powers), with the same hero.

::drills reasons

## Is there always a reason?

:::pause no
"If a system has no solution in the field $K$ that I like, then there is a reason." Is this right for $K=\mathbb R$?
+++
No. $x^2+1=0$ has no real solution. If $(x^2+1)\,g=1$ held for a polynomial $g$, one could insert $x=i$ and get $0=1$.
:::

So one must look for solutions in a field where at least every polynomial in *one* unknown that is not constant has a root. Such a field is called algebraically closed. [The complex numbers are one](/read/dev.ana.complex.fundamental-algebra.unseen-roots), and [every field lies in one](/read/dev.fld.adjoin.one-root-each.one-round).

:::atom ring.comm.weak-nullstellensatz | Hilbert's theorem on zeros, weak form
Let $K$ be an algebraically closed field.

- If $f_1,\dots,f_m\in K[X_1,\dots,X_n]$ have no common zero in $K^n$, then there are polynomials $g_i$ with $g_1f_1+\dots+g_mf_m=1$.
- The maximal ideals of $K[X_1,\dots,X_n]$ are the ideals $(X_1-a_1,\dots,X_n-a_n)$ with $(a_1,\dots,a_n)\in K^n$.
:::

It is often called by its German name, *Nullstellensatz*. Hilbert published it in 1893.

:::recall guess
Over an algebraically closed field: *yes, always.* Over other fields not. There a system can have its solutions somewhere outside, and then there is no reason.
:::

For one unknown one can prove it now.

:::write onevariable proof | One unknown
Let $f_1,f_2\in K[X]$ be not both $0$ and have no common zero in the algebraically closed field $K$. Find $g_1,g_2$ with $g_1f_1+g_2f_2=1$.
+++ hint
Euclid's algorithm works for polynomials in one unknown. What does it give?
+++
Division with remainder, repeated, gives a greatest common divisor $d$ and polynomials with $h_1f_1+h_2f_2=d$. A zero of $d$ would be a zero of both. So $d$ has no zero in $K$. As $K$ is algebraically closed, $d$ is a constant, and it is not $0$. Divide by it.
:::

For two unknowns there is no such algorithm with division: $X$ and $Y$ have the greatest common divisor $1$, but $g_1X+g_2Y=1$ is impossible, for they have the common zero $(0,0)$.

::drills closed

## Make a solution

How should one prove the theorem for many unknowns? Let us turn it round. *If there is no reason, we make a solution.*

Let $J$ be the set of all combinations $g_1f_1+\dots+g_mf_m$. It is an ideal, and we assume that $1\notin J$. We claim that $J$ lies in a maximal ideal $\mathfrak m$. The ring of polynomials in $n$ unknowns [is Noetherian](/read/dev.ring.noether.hilbert.the-lowest-first), and in such a ring [every family of ideals that is not empty has a member that lies in no other one](/read/dev.ring.noether.finish.what-is-missing). Take the ideals that contain $J$ and not $1$. One of them is $J$ itself.

:::write make proof | A solution out of nothing
Let $L=K[X_1,\dots,X_n]/\mathfrak m$. Show that $L$ is a field that contains $K$, and find a common zero of $f_1,\dots,f_m$ in $L^n$.
+++ hint
You need $n$ elements of $L$. Which ones offer themselves?
+++
The quotient by a maximal ideal is a field. The map $K\to L$ is injective, since a constant other than $0$ is a unit and does not lie in $\mathfrak m$.

Let $a_i$ be the class of $X_i$. Then for each polynomial $f$ the element $f(a_1,\dots,a_n)$ is the class of $f$. For $f_j\in J\subseteq\mathfrak m$ this class is $0$. So $(a_1,\dots,a_n)$ is a common zero.
:::

This is a proof for *every* field $K$ of the following sentence: either there is a reason, or there is a solution in some field that contains $K$. We have not calculated anything. The unknowns themselves, looked at modulo $\mathfrak m$, are the solution.

:::pause
What does this construction give for $K=\mathbb R$ and $x^2+1=0$?
+++
$\mathfrak m=(X^2+1)$, and $L=\mathbb R[X]/(X^2+1)$. The class of $X$ has the square $-1$. This is the field of the complex numbers, and the solution is $i$.
:::

For the theorem one thing is missing. We need the solution in $K$, not in a larger field $L$. If $K$ is algebraically closed, *why should $L$ be equal to $K$?* The field $L$ is made from $K$ and $n$ elements by adding and multiplying alone, without dividing. [That this is a strong restriction is a story of its own](/read/dev.ring.zeros.denominators.one-denominator).

:::pause
Let the $f_i$ have rational coefficients and no common zero in $\mathbb C^n$. Then there is a reason with complex coefficients. Why is there also one with rational coefficients?
+++
Fix how large the degrees of the $g_i$ may be. Then $\sum g_if_i=1$ is a system of *linear* equations for the coefficients of the $g_i$, with rational numbers in it. [Elimination](/read/dev.lin.systems.how-many-solutions) uses only rational operations. If there is a complex solution, it does not end in a contradiction, and then there is a rational solution.
:::

## A puzzle as a system of equations

[Four points are joined, each with each][^kfour]. Colour them with three colours so that joined points get different colours. This cannot work, as three colours are not enough for four different ones. But let us look at the reason.

[^kfour]: ![kfour]
  Four points, each joined to each. Every pair of them needs two different colours.

Take as colours the three complex numbers with $a^3=1$. For two of them
$$(a-b)(a^2+ab+b^2)=a^3-b^3=0 .$$
So $a\ne b$ gives $a^2+ab+b^2=0$. And for $a=b$ this sum is $3a^2\ne0$. So *different* has become an equation.

:::pause
Which system of equations says that a graph can be coloured with three colours? What does the theorem say about a graph for which this is impossible?
+++
One unknown $x_v$ for each point, with $x_v^3=1$. For each line between $u$ and $v$ the equation $x_u^2+x_ux_v+x_v^2=0$. A solution is a colouring.

If the graph cannot be coloured, then $1$ is a combination of these polynomials. So for each graph there is either a colouring or a reason, and both can be checked by multiplying and adding.
:::

[Graphs that need more colours](/read/dev.comb.graphs.colouring.how-few-colours) can be large and tricky. The equations do not make them easy. The question then is how long the reason is.

::drills colours

## How long is a reason?

The equations $x^3=0$ and $xy^2=1$ are short. Here is a reason. From $xy^2=1$ follows $x^3y^6=1$, and $x^3=0$. So $g_1=y^6$ and
$$y^6\cdot x^3+(1+xy^2+x^2y^4)(1-xy^2)=1 .$$

:::write length line
Is there a reason in which $g_1$ has a smaller degree than $6$? Guess.
:::

:::write steep proof | Go along the second curve
Let $g_1x^3+g_2\,(1-xy^2)=1$ with any polynomials $g_1,g_2$. Show that $y$ occurs in $g_1$ at least with the exponent $6$.
+++ hint
Insert $x=\frac1{t^2}$ and $y=t$.
+++
Then $1-xy^2=0$, and $g_1\left(\frac1{t^2},t\right)\cdot\frac1{t^6}=1$. So $g_1\left(\frac1{t^2},t\right)=t^6$. A term $x^iy^j$ of $g_1$ becomes $t^{j-2i}$. To get $t^6$ one needs a term with $j-2i=6$, so with $j\ge6$.
:::

:::recall length
No. The degree $6$ is needed. With $d$ in place of $3$ the same argument gives $d(d-1)$.
:::

:::atom ring.zeros.steep | Two small equations with a long reason
Let $f_1=x^d$ and $f_2=1-xy^{d-1}$ with $d\ge1$. They have no common zero in any field. If $g_1f_1+g_2f_2=1$, then some term $x^iy^j$ of $g_1$ has $j\ge d(d-1)$. (A term without $y$ has $j=0$.) There is such an equation with $g_1=y^{d(d-1)}$.
:::

Here the product $g_1f_1$ has the degree $d^2$. János Kollár proved in 1988 that it never has to be worse: for polynomials of degree at most $d$ in $n$ unknowns, with $n\ge2$ and $d\ge3$, there is always a reason in which all products $g_if_i$ have at most the degree $d^n$, if there is one at all. We do not prove this. It means that one can *decide* whether there is a reason, and so whether there is a solution in an algebraically closed field that contains $K$. One leaves out each $f_i$ that is $0$, writes down the linear equations for the coefficients of the $g_i$ up to this degree and solves them. For this one must be able to calculate exactly in $K$ and to see whether a number is $0$, as with fractions. For many unknowns there are too many of them for any computer.

::drills length

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- A reason is an equation $\sum g_if_i=1$. Whoever has it knows that there is no solution in any field that contains the coefficients, and anybody can check it.
- Over an algebraically closed field there is always a solution or a reason. Over $\mathbb R$ there may be neither.
- If there is no reason, one makes a solution: the unknowns themselves modulo a maximal ideal that contains all $f_i$. It lies in a field that contains $K$, and this field may be larger than $K$.
- Colourings of graphs are solutions of polynomial equations.
- To find a reason of a given degree is linear algebra. The degree can be much larger than the degrees of the equations.
:::

## Problems

::problem x.ring.zeros.four-vertices

:::write books proof | Keep the books
Take the equations $x^2=y$, $xy=2$, $y^2=1$. Write them as $f_1=x^2-y$, $f_2=xy-2$ and $f_3=y^2-1$.

1. Show that there is no solution in the rational numbers. Which equations for $x$ alone do you find?
2. Write $x^3-2$ and $2x-1$ as combinations of $f_1,f_2,f_3$.
3. Write a number other than $0$ as a combination, with integer coefficients.
4. In which fields could there be a solution? Find one there.
+++ hint
For the second part: $x\cdot x^2=xy$. And calculate $x^4$ in two ways.
+++ hint
For the third part use that $2x-1$ divides $8x^3-1$.
+++
1. $x^3=xy=2$, and $x^4=y^2=1$. So $1=x\cdot x^3=2x$, and $x=\frac12$. But then $x^3=\frac18$ and not $2$.

2. $x^3-2=xf_1+f_2$. And $2x-1=yf_1-xf_2+f_3$. Multiply out to check.

3. $8x^3-1=(4x^2+2x+1)(2x-1)$. So
$$\begin{aligned}15&=(8x^3-1)-8(x^3-2)\\&=(4x^2+2x+1)(yf_1-xf_2+f_3)\\&\quad-8\,(xf_1+f_2) .\end{aligned}$$

4. Only where $15=0$, so in characteristic $3$ or $5$. Modulo $3$ take $x=2$, $y=1$. Modulo $5$ take $x=3$, $y=4$. So the combination with integers tells where one has to look, and here both prime numbers work. [The same can be done](/read/dev.ring.zeros.denominators.one-denominator) for all finite systems with integer coefficients that have no complex solution. There is a reason with rational coefficients, and multiplying by a common denominator one gets an integer $N\ne0$ as a combination with integer coefficients. A solution in a field of characteristic $p$ is possible only if $p$ divides $N$.
:::
