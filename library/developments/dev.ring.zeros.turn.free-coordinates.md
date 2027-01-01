---
id: dev.ring.zeros.turn.free-coordinates
title: How many free coordinates has a set of solutions?
status: draft
commission: the reading "how-many-coordinates-free" of the inquiry "nullstellensatz" in docs/proposals/levels/designs/nullstellensatz.yaml
mathematics: dev.ring.zeros.turn.free-coordinates/mathematics.yaml
assumes: []
raised: 2026-12-30
mathematics-changed: yes
---

Three complex numbers satisfy the one equation
$$xy+yz+zx=1 .$$
Can one choose two of them freely? If $x$ and $y$ are given, then $z\,(x+y)=1-xy$. For $x+y\ne0$ there is exactly one $z$. For $x+y=0$ there is none, or, if also $xy=1$, every $z$ will do.

So no equation holds between $x$ and $y$ alone. But some pairs $(x,y)$ are missing, and over some pairs there are infinitely many points.

:::write guess line
Can one measure something else, two numbers $u$ and $v$ calculated from $x,y,z$, such that *every* pair $(u,v)$ occurs, and each only finitely often? Guess. If you think yes, try to find them.
:::

## Turn, and all is well

For a curve in the plane [it was enough to turn the lamp](/read/dev.ring.over.projection.missing-point). Let us do the same here. Put $u=x-z$ and $v=y-z$. So the point is projected in the direction $(1,1,1)$. Then $x=u+z$ and $y=v+z$.

:::pause
Insert this into $xy+yz+zx=1$ and sort by powers of $z$. How many points lie over a pair $(u,v)$?
+++
$$3z^2+2(u+v)\,z+uv-1=0 .$$
The coefficient of $z^2$ is the constant $3$. So over every pair there are two values of $z$, or one value that counts twice.
:::

:::recall guess
Yes. $u=x-z$ and $v=y-z$ are such numbers. Every pair of complex numbers occurs, and over each lie one or two points.
:::

What did we need? The highest power of $z$ got the value of the terms of degree $2$ at the direction $(1,1,1)$, and this is $1+1+1=3$. A direction is good if the top terms are not $0$ there. For the direction $(0,0,1)$ they are $0$, and this is why $x$ and $y$ were a bad choice.

:::write good proof | Nearly every direction is good
Let $K$ be an infinite field and $F$ a polynomial in $X_1,\dots,X_n$ that is not $0$ and has only terms of degree $m$. Show that there are $c_1,\dots,c_{n-1}\in K$ with $F(c_1,\dots,c_{n-1},1)\ne0$.
+++ hint
Is $F(X_1,\dots,X_{n-1},1)$ the zero polynomial? And can a polynomial that is not $0$ be $0$ at all points?
+++
Different terms of degree $m$ stay different if one inserts $X_n=1$, because the exponent of $X_n$ can be found again from the others. So $F(X_1,\dots,X_{n-1},1)$ is a polynomial other than $0$.

For $n=1$ it is a constant other than $0$, and we are done. For $n\ge2$ there is at least one point of $K^{n-1}$ at which it is not $0$. For one unknown this holds because it has only finitely many roots. For more unknowns sort by powers of the last one. Some coefficient is not the zero polynomial, and by induction it is not $0$ for a suitable choice of the first unknowns. Then only finitely many values of the last one are forbidden.
:::

::drills turning

## One equation after the other

Now let there be many equations. Or, in the language of rings, let $A\ne0$ be a commutative ring that contains the field $K$ and is generated over $K$ by finitely many elements $x_1,\dots,x_n$. For now let $K$ be infinite. We look for elements $y_1,\dots,y_d$ that are free, so that no equation holds between them, and over which everything is integral.

:::pause
What should one do if no equation holds between $x_1,\dots,x_n$? And if there is one, $f(x_1,\dots,x_n)=0$?
+++
In the first case take the $x_i$ themselves. In the second case turn: with $u_i=x_i-c_ix_n$ for $i<n$ and good $c_i$, the element $x_n$ is integral over $K[u_1,\dots,u_{n-1}]$. So $A=B[x_n]$ is integral over the ring $B=K[u_1,\dots,u_{n-1}]$ inside it. Perhaps $B=A$, but the list of generators has become shorter: it has $n-1$ members. Ask the same question about $B$ and this list.
:::

After at most $n$ rounds this ends. Let us do it once by hand.

:::write rounds proof | Two rounds
Take the two equations $xy=z$ and $xz=y$ for three complex numbers.

1. Put $x=u+y$. Which monic equation for $y$ over $\mathbb C[u,z]$ do you get?
2. Now find an equation between $u$ and $z$ alone. Is it monic in $z$?
3. How many coordinates are free? Find all solutions, and see how many points lie over a number $u$.
+++ hint
The second equation becomes $(z-1)\,y=-uz$. Multiply the first one by $(z-1)^2$.
+++
1. $y^2+uy-z=0$.

2. The hint gives $u^2z^2-u^2z(z-1)-z(z-1)^2=0$, and this is
$$z\,\big((z-1)^2-u^2\big)=0 .$$
It is monic in $z$ of degree $3$. So $z$ is integral over $\mathbb C[u]$, and then so are $y$ and $x=u+y$.

3. One, namely $u=x-y$. From $z=0$, $z=1-u$ and $z=1+u$ one gets three lines: the points $(u,0,0)$, the points $(1,\,1-u,\,1-u)$ and the points $(-1,\,-1-u,\,1+u)$. These are all solutions, for $x\cdot xy=y$ means $(x^2-1)\,y=0$. Over each $u$ lies one point of each line. These are three different points, except for $u=1$ and $u=-1$. There two of them are equal, and two points are left. For $x$ itself this would be wrong: over $x=1$ lies a whole line.
:::

In general one goes on in the same way with $B$ and the shorter list. [Integral over integral is integral](/atom/ring.comm.integral-closure), so in the end everything is integral over the last ring.

:::atom ring.comm.normalisation | Noether's normalisation lemma
Let $K$ be a field, and let the commutative ring $A\ne0$ contain $K$ and be generated over $K$ by $x_1,\dots,x_n$. Then there are $d\le n$ and elements $y_1,\dots,y_d\in A$ that satisfy no polynomial equation with coefficients in $K$ except the trivial one, such that $A$ is integral over $K[y_1,\dots,y_d]$.
:::

For an infinite field [the $y_i$ can be linear combinations of the $x_i$](/atom/ring.comm.normalisation-linear). The name honours Emmy Noether, who proved it in 1926.

:::pause
Let $A$ be the ring of the polynomial functions on a set of complex points. What are $d$ and $y_1,\dots,y_d$ for the circle $x^2+y^2=1$, for the two lines $xy=0$, for the three axes in space, and for finitely many points, at least one?
+++
For the circle $d=1$ and $y_1=x$. For $xy=0$ take $y_1=x-y$: then $x=y_1+y$ gives $y^2+y_1y=0$. For the axes take $y_1=x+y+z$. Each of the coordinates satisfies $X(X-y_1)=0$, for on each axis at most one coordinate is not $0$, and it is then $y_1$. For finitely many points $d=0$. For a coordinate has only finitely many values $a$ there, and it satisfies the monic equation $\prod_a(X-a)=0$ with constant coefficients.
:::

*The number $d$ says how many coordinates are free.* It does not depend on the choices: [it is the dimension of $A$](/atom/ring.comm.dimension), the length of the longest chains of prime ideals.

::drills rounds

## Too few directions

Over a finite field there are only finitely many directions. Perhaps all are bad.

:::pause
Let $K=\mathbb F_2$, the field with the two elements $0$ and $1$. Take the curve $xy(x+y)=1$. Which directions are there, and why is each of them bad?
+++
The top form $xy(x+y)$ is $0$ at $(1,0)$, at $(0,1)$ and at $(1,1)$. There are no other directions over $\mathbb F_2$.
:::

One has to be cleverer: [use a curve instead of a straight ray][^bent]. Put $u=x-y^e$ with a large exponent $e$, so $x=u+y^e$. A term $x^iy^j$ becomes $(u+y^e)^iy^j$, with the highest power $y^{ei+j}$.

[^bent]: ![bent]
  Instead of parallel lines one takes the parallel curves $x=u+y^2$. Here are some of them for the hyperbola $xy=1$. The far ends of its arms no longer come to rest.

:::write digits proof | Every term gets its own exponent
Let $f\ne0$ be a polynomial in $x$ and $y$, and let $e\ge2$ be larger than all exponents that occur in $f$. Show that the numbers $ei+j$ are different for different terms $x^iy^j$ of $f$. Conclude that $f(u+y^e,y)$ has a constant other than $0$ as its first coefficient in $y$.
+++ hint
Think of numbers with two digits.
+++
$i$ and $j$ are both smaller than $e$. So $ei+j$ is the number with the digits $i$ and $j$ in base $e$. Different digits give different numbers.

So among the highest powers that the terms bring there is one that is the largest, and no other term can cancel it. Its coefficient is the coefficient of this term in $f$. It is a constant.
:::

::live ring-zeros/weights

With more unknowns one takes $u_i=x_i-x_n^{e^i}$, and numbers with $n$ digits. This works over every field. But the degree in $x_n$ can become higher than after a turn, and then the bound for the number of points above a point is higher too.

:::pause
Do it for $xy(x+y)=1$ over $\mathbb F_2$. Is $e=2$ enough, although the exponent $2$ occurs? Which equation do you get for $y$?
+++
The terms are $x^2y$ and $xy^2$. With $e=2$ they get the exponents $5$ and $4$. These are different, so it is enough. With $x=u+y^2$ and because of $1+1=0$ one gets
$$y^5+y^4+u^2y+uy^2=1 .$$
It is monic in $y$.
:::

::drills digits

## No complex curve fits into a box

The real circle $x^2+y^2=1$ is bounded, and it has infinitely many points. What about complex points?

:::write bounded proof | Infinite means unbounded
Let $V\subseteq\mathbb C^n$ be the set of the solutions of a system of polynomial equations, and let $V$ be infinite. Show that $V$ is unbounded.
+++ hint
Let $A$ be the ring of the polynomials on $V$. What can you say about $d$? Which values does $y_1$ take on $V$?
+++
Two polynomials count as equal in $A$ if they have the same values on $V$. Normalise $A$. If $d=0$, each coordinate satisfies a monic equation with constant coefficients. So each coordinate has only finitely many values, and $V$ is finite.

So $d\ge1$. As $A$ is integral over $\mathbb C[y_1,\dots,y_d]$, no point is missing: for every $c\in\mathbb C$ there is a point of $V$ with $y_1=c$ and $y_2=\dots=y_d=0$. So the polynomial $y_1$ takes all complex values on $V$. A polynomial is bounded on a bounded set. So $V$ is unbounded.
:::

In the last step a point of $A$ is a maximal ideal, [and it belongs to a point of $V$](/read/dev.ring.zeros.denominators.one-denominator). Here the Nullstellensatz is used, and here the complex numbers are needed.

:::atom ring.zeros.unbounded | Complex solution sets are finite or unbounded
Let $V\subseteq\mathbb C^n$ be the set of the common zeros of some polynomials. If $V$ is infinite, it is unbounded.
:::

:::pause
Find complex points of the circle $x^2+y^2=1$ that are as far away as you like.
+++
For every real $t>1$ take $x=t$ and $y=i\sqrt{t^2-1}$. Then $x^2+y^2=t^2-(t^2-1)=1$, and the distance from the origin is at least $t$.
:::

::drills box

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Over an infinite field a polynomial that is not constant becomes monic in one unknown after a suitable turn, if one also divides by a constant. Bad are only the directions in which the top terms are $0$.
- Repeating this, one finds $d$ free elements over which everything is integral. This holds for every commutative ring $A\ne0$ that contains a field and is generated over it by finitely many elements. For a system with solutions over an algebraically closed field, every choice of values of the free elements occurs, and only finitely often.
- The number $d$ is the dimension.
- Over a finite field all directions can be bad. Then one uses $x-y^e$ with a large $e$, and each term gets its own exponent like a number with digits.
- The set of *all* complex solutions of a system of polynomial equations is finite or unbounded.
:::

## Problems

::problem x.ring.zeros.sphere

:::write avoid proof | One equation in many unknowns
Let $n\ge2$, and let $f$ be a complex polynomial in $n$ unknowns that is not constant.

1. Show that $f=0$ has infinitely many solutions.
2. Let $g$ be another polynomial that is $0$ at no solution of $f=0$. Show that $g$ is a unit in $\mathbb C[X_1,\dots,X_n]/(f)$. Give an example in which $g$ is not constant on $f=0$.
3. Find a real polynomial in two unknowns with exactly one real zero. What goes wrong in the first part?
+++ hint
For the first part turn, and divide by a constant, so that $f$ is monic in $x_n$. For the second one use a reason.
+++
1. After a turn $f$ is, up to a constant factor, monic in $x_n$ with a degree of at least $1$. For all values of the $n-1\ge1$ other coordinates there is an $x_n$. These are infinitely many points.

2. $f$ and $g$ have no common zero, so $af+bg=1$. In the quotient $bg=1$. For $f=xy-1$ and $g=x$ the function $g$ is not constant.

3. $x^2+y^2$. It is monic in $y$, but for a real $x\ne0$ the equation $y^2=-x^2$ has no real root.
:::
