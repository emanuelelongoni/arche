---
id: dev.lin.systems.how-many-solutions
title: How many solutions does a system of linear equations have?
status: draft
commission: reading 5 in docs/vision/maps/iteration-1.md
checks: dev.lin.systems.how-many-solutions/checks/
mathematics: dev.lin.systems.how-many-solutions/mathematics.yaml
raised: 2026-12-27
mathematics-changed: no
assumes:
  - {atom: lin.pivot.product, capability: apply}
  - {atom: lin.pivot.invertible, capability: read}
  - {atom: lin.maps.linear, capability: read}
  - {atom: lin.coords.basis, capability: read}
---

Here are three equations for three unknown numbers.

$$x + y + z = 3, \qquad y - z = 0, \qquad x + 2y = 3 .$$

:::pause
Choose $z = 0$, then $z = 1$, then $z = 2$. Which solutions $(x, y, z)$ do you find?
+++
The second equation says $y = z$, and then the first gives $x = 3 - 2z$. So one finds $(3, 0, 0)$, $(1, 1, 1)$ and $(-1, 2, 2)$. The third equation holds as well, since $(3 - 2z) + 2z = 3$.
:::

There is a solution for every value of $z$, and if $z$ grows by $1$, the solution changes by $(-2, 1, 1)$. How is it possible that three equations leave so much freedom? Add the first two. You get $x + 2y = 3$, and that is the third. It tells us nothing new.

Now change one number: let the third equation say $x + 2y = 4$. The first two still give $x + 2y = 3$. So there is no solution at all.

In space each equation describes a plane, and [the picture explains both cases][^planes].

[^planes]: ![planes]
  Three planes, seen along the direction $(-2, 1, 1)$, so that each looks like a line, and a line in this direction looks like a dot. On the left they have a line in common. On the right any two of them meet, in three parallel lines, and no point lies on all three.

:::pause
We changed only a right side, and went from infinitely many solutions to none. Is there a right side for which this system has exactly one solution?
+++
No. We shall see that the right side decides whether there are solutions. How many there are, if there are any, it does not decide.
:::

:::write guess short | A guess
We have met a system with infinitely many solutions and one with none. Which numbers of solutions can a system of linear equations with rational coefficients have? Can it have exactly two? Give a reason if you see one.
:::

## Subtract two solutions

Let $K$ be a field, for instance the rational numbers. [A system][^system] of $m$ equations for $n$ unknowns is one equation $Av = b$. Here $A$ is a matrix with $m$ rows and $n$ columns, $b$ is the column of the right sides, and the column $v$ is wanted.

[^system]: In the example the matrix has the rows $(1, 1, 1)$, $(0, 1, -1)$ and $(1, 2, 0)$. The unknowns are the entries of $v$. This is [a system of linear equations](/atom/lin.systems.system).

Suppose that $u$ and $v$ are both solutions. Subtract: $A(u - v) = b - b = 0$. The right side has disappeared. So $u - v$ solves the *homogeneous* system, the one with zeros on the right. Let $N$ be the set of all $k$ with $Ak = 0$. Conversely, a solution remains a solution if an element of $N$ is added to it.

:::atom grp.actions.eg-linear-equation-as-a-torsor | All solutions from one
Let $Av_0 = b$. Then the solutions of $Av = b$ are exactly the columns $v_0 + k$ with $k$ in $N$, and different $k$ give different solutions.
:::

A system therefore has no solution, or as many as $N$ has elements. The set $N$ does not depend on $b$.

::live lin-systems/own-system

:::note
![shift]
The solutions of $x - 2y = 0$ are a line $N$ through $0$. The solutions of $x - 2y = 3$ are the same line, moved by one of them, $v$. Each arrow is a copy of $v$.
:::

::drills one-solution

## Can there be exactly two?

Let $u$ and $v$ be two different solutions. Then $v - u$ is in $N$, and so is every multiple of it. So two solutions can bring others with them.

:::atom lin.systems.line | Two solutions give a whole line
Let $u \neq v$ be solutions of one system over $K$. Then $u + t(v - u)$ is a solution for every $t$ in $K$, and different $t$ give different solutions.
:::

The second part holds since $(t - t')(v - u)$ is not $0$ if $t \neq t'$ and $v \neq u$.

Over the rational numbers there are infinitely many $t$. So a system there has no solution, or one, or infinitely many. Exactly two is impossible.

:::recall guess
Did you exclude two? What was your reason, and where does it use that the numbers are rational?
:::

But there are finite fields. If $p$ is a prime number, the remainders modulo $p$ form [a field with $p$ elements](/atom/ring.residues.prime-field), written $\mathbb{F}_p$. Over $\mathbb{F}_p$ there are only $p$ numbers $t$.

:::pause
Take the equations $x + y + z = 0$, $\ y - z = 1$, $\ x + 2y = 1$ over $\mathbb{F}_p$. How many solutions are there?
+++
There are $p$. The third equation is the sum of the first two. The second gives $y = z + 1$, and then the first gives $x = -2z - 1$. So there is one solution for each $z$ in $\mathbb{F}_p$. For $p = 2$ they are $(1, 1, 0)$ and $(1, 0, 1)$.
:::

Here the solutions are a line, and over $\mathbb{F}_p$ [a line has only $p$ points][^line].

[^line]: ![line]
  All pairs $(x, y)$ over $\mathbb{F}_5$. The five filled ones solve $x + 2y = 1$.

:::aloud
$\mathbb{F}_p$ | F p, or: the field with p elements
:::

So exactly two is possible after all. It happens when the solutions form a line, and the line has only two points.

## Making the equations simple

How does one find $N$, and one solution? One replaces the equations by simpler ones with the same solutions. Three changes are harmless, because each can be undone: exchange two equations, multiply an equation by a number other than $0$, add a multiple of one equation to another. For example

$$2x + 4y = 6, \qquad 3x + 5y = 8 .$$

Divide the first equation by $2$: it becomes $x + 2y = 3$. Subtract this three times from the second: $-y = -1$. So $y = 1$, and then $x = 1$.

In terms of matrices, each such change multiplies $A$ and $b$ from the left by [an invertible matrix][^change].

[^change]: Its rows say how the new equations are made from the old ones. Here $\begin{pmatrix} 1/2 & 0 \\ 0 & 1 \end{pmatrix}$ divides the first equation by $2$, and then $\begin{pmatrix} 1 & 0 \\ -3 & 1 \end{pmatrix}$ subtracts it three times from the second.

:::atom lin.systems.same-solutions | Changes that can be undone
Let $P$ be an invertible $m$ by $m$ matrix. Then $Av = b$ and $(PA)v = Pb$ have the same solutions.
:::

For one gets from the first equation to the second by multiplying with $P$ from the left, and back by multiplying with $P^{-1}$.

Now take the three equations from the beginning, with any right sides.

$$x + y + z = b_1, \qquad y - z = b_2, \qquad x + 2y = b_3 .$$

From the third equation subtract the first two. Then subtract the second from the first. What is left is

$$x + 2z = b_1 - b_2, \qquad y - z = b_2, \qquad 0 = b_3 - b_1 - b_2 .$$

Everything can be read off here. The last equation is the condition for a solution. If it holds, choose $z$ as you like, and the other two equations give $x$ and $y$.

What made this so easy? The unknown $x$ occurs in one equation only, with the coefficient $1$, and so does $y$. Here is the matrix that we have reached:

$$\begin{pmatrix} 1 & 0 & 2 \\ 0 & 1 & -1 \\ 0 & 0 & 0 \end{pmatrix} .$$

In each row that is not zero, look at the first entry that is not $0$, the *pivot* of the row. A matrix is [*reduced*](/atom/lin.pivot.reduced) if

- each pivot is a $1$,
- each pivot is the only nonzero entry of its column,
- each pivot stands further to the right than the one above it, and
- the zero rows come last.

The unknowns whose columns have no pivot are *free*. In the example $z$ is free.

[Every matrix over a field](/atom/ring.sets.elimination) can be made reduced by the three changes. Take the first column that is not zero, bring a row with a nonzero entry there to the top, divide the row by this entry, and use it to clear the rest of the column. Then go on in the same way with the rows below, but clear each new column in the rows above as well. At the end one reads off the answer.

:::atom lin.systems.read-off | Reading off the solutions
Let $R$ be a reduced matrix with $n$ columns, whose first $s$ rows are nonzero and whose other rows are zero.

- $Rv = c$ has a solution exactly when $c_i = 0$ for every $i > s$.
- In that case the $n - s$ free unknowns can be chosen in any way, and each choice gives exactly one solution.
:::

::drills read-off

## What the number of pivots means

There are many ways to simplify a system. Could someone else, working in another order, end with a different number of free unknowns?

No. The free unknowns are coordinates on $N$: they can be anything, and together they determine the solution of $Av = 0$. So their number is the [dimension](/atom/lin.systems.rank) of $N$, and $N$ was there before we began to calculate.

The number of pivots has a meaning of its own as well. The right sides that are reached, that is, the columns $Av$, form a subspace of $K^m$, the *image*. Its dimension is called the *rank* of $A$.

:::atom lin.systems.pivots-count-rank | Pivots, rank and free unknowns
Let $A$ have $n$ columns and rank $r$. However $A$ is made reduced, there are $r$ pivots, and

$$\dim N = n - r .$$

In particular $r$ is at most the number of rows and at most the number of columns.
:::

This comes from two counts of $\dim N$. It is the number of free unknowns, which is $n$ minus the number of pivots. And it is $n - r$, because [the dimensions of $N$ and of the image add up to $n$](/atom/grp.linear.rank-nullity).

::drills rank

If there are more unknowns than equations, then $r \le m < n$, and at least one unknown is free. So $Av = 0$ has a solution other than $0$.

## Over a finite field one can count

Let $K$ have $q$ elements. A space of dimension $d$ has $q^d$ elements, because each of its elements is given by $d$ coordinates.

:::atom lin.systems.count | How many are reached, and how often
Let $K$ have $q$ elements, and let $A$ have $m$ rows, $n$ columns and rank $r$. Then $q^r$ of the $q^m$ right sides have a solution, and each of these has exactly $q^{n-r}$ solutions.
:::

[Sort the $q^n$ columns $v$ by the value of $Av$][^sort]. There are $q^r$ piles of $q^{n-r}$ columns each, and this is the equation $q^n = q^r \cdot q^{n-r}$.

[^sort]: ![piles]
  The three equations over $\mathbb{F}_2$. Below are the eight right sides $b_1 b_2 b_3$, and above each its solutions. Four are reached, each by two columns $v$, which are drawn as the two dots above it.

:::pause
Take any matrix over a field with $q$ elements, and choose the right side at random. How many solutions are there on average?
+++
Each of the $q^n$ columns $v$ solves exactly one system, the one with the right side $Av$. So [the average is $q^n / q^m = q^{n-m}$](/atom/lin.systems.average-solutions), whatever the matrix is. With as many equations as unknowns it is $1$.
:::

::live lin-systems/own-system show=all

::drills count

## How to show that there is no solution

To convince someone that a system has a solution, show them one. What can you show if there is none?

Take the first example, with $4$ on the right of the third equation. Add the first two equations and subtract the third. The left sides cancel, and what remains is $0 = -1$. This settles it.

How often each equation is taken can be written as a row, here $\ell = (1, 1, -1)$. Then $\ell A$ is the combination of the left sides, and $\ell b$ is the same combination of the right sides. We found $\ell A = 0$ and $\ell b = -1$. Does every system without solutions give itself away like this?

:::atom lin.systems.obstruction | Without a solution there is a contradiction
The system $Av = b$ has no solution exactly when there is a row $\ell$ of $m$ numbers of $K$ with $\ell A = 0$ and $\ell b \neq 0$.
:::

If there is such a row, divide it by the number $\ell b$: now the equations add up to $0 = 1$, and there is no solution. Conversely, suppose that there is none. Make the matrix reduced. Then one of the zero rows has a right side that is not $0$. And [the changes that led to it][^record] tell us which combination of the original equations it is.

[^record]: In $R = PA$ each row of $R$ is a combination of the rows of $A$. Its coefficients stand in the same row of $P$.

::drills contradiction

## As many equations as unknowns

One often hears that a system with as many equations as unknowns has exactly one solution. We have already seen three equations for three unknowns with no solution, and with infinitely many. Even two equations can go wrong in both ways.

:::atom lin.systems.false-square-means-one.witness | Too much or too little
The system $x + y = 0$, $x + y = 1$ has no solution. The system $x + y = 0$, $x + y = 0$ has more than one, for example $(0, 0)$ and $(1, -1)$.
:::

But for such systems, one of the two properties gives the other.

::drills square

Everything depends on the rank. The set $N$ is $\lbrace 0 \rbrace$ exactly when $n - r = 0$. And the image is all of $K^n$ exactly when its dimension $r$ is $n$. With $n$ equations for $n$ unknowns, therefore, two things happen together or not at all: every right side has a solution, and none has a second one.

## What did we use?

To subtract two solutions we used only that $A(u + k) = Au + Ak$. So this part holds in other places too. Modulo $12$ the equation $4x = 4$ has the solutions $1, 4, 7, 10$. They arise from the solution $1$ by adding $0, 3, 6, 9$, which are the solutions of $4x = 0$. It is the same with every map $f$ for which $f(u + k) = f(u) + f(k)$, that is, with [every homomorphism](/atom/grp.homs.fibres-of-homomorphism).

Division came in when we made the equations simple, and a pivot equal to $1$. Modulo $12$ one cannot divide by $4$, and the count of solutions is not what we found for fields. There it would be a power of the number of elements, and $4$ is not a power of $12$. Among the integers it is worse. The equation $2x = 0$ has only the solution $0$, and still $2x = 1$, one equation for one unknown, has none.

## What to take with you

- Ask two questions, one after the other: is there a solution, and what may be added to it?
- Count pivots, not equations.
- To show that there is no solution, look for a combination of the equations that says $0 = 1$.

:::write whole-proof proof | Two proofs, with nothing in front of you
Let $A$ be a matrix with $m$ rows and $n$ columns over a field $K$, and let $N$ be the set of all $k$ with $Ak = 0$.

(a) Let $v_0$ be a solution of $Av = b$. Prove that the solutions of $Av = b$ are exactly the columns $v_0 + k$ with $k$ in $N$.

(b) Let $K$ have $q$ elements. Prove that the average number of solutions of $Av = b$, taken over all $b$ in $K^m$, is $q^{n-m}$.
+++ hint
In (a) subtract two solutions. In (b) do not ask how many solutions one $b$ has. Ask how many $b$ belong to one $v$.
+++
(a) If $k$ is in $N$, then $A(v_0 + k) = Av_0 + Ak = b + 0 = b$. Conversely, let $Av = b$ and put $k = v - v_0$. Then $Ak = b - b = 0$, so $k$ is in $N$, and $v = v_0 + k$.

(b) Each of the $q^n$ columns $v$ in $K^n$ solves exactly one of the systems, the one with the right side $b = Av$. So all systems together have $q^n$ solutions. There are $q^m$ right sides. So the average is $q^n / q^m = q^{n-m}$.
:::

## Problems

Two people may simplify the same system in different ways. The first problem asks whether they must arrive at the same matrix. If both began with $A$, they hold $PA$ and $QA$ with invertible $P$ and $Q$, so the rows of each matrix are combinations of the rows of the other.

::problem x.lin.pivot.unique

::problem x.lin.systems.zero-margins
