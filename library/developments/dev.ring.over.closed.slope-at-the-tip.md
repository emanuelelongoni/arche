---
id: dev.ring.over.closed.slope-at-the-tip
title: Which fractions belong to a curve?
status: draft
commission: the reading "which-fractions-belong" of the inquiry "integral" in docs/proposals/levels/designs/integral.yaml
mathematics: dev.ring.over.closed.slope-at-the-tip/mathematics.yaml
assumes: []
raised: 2026-12-30
mathematics-changed: yes
---

Two numbers $x$ and $y$ satisfy $y^2=x^3$. The curve has [a sharp tip][^cusp] at $(0,0)$. Look at the fraction $s=\frac yx$. It is the slope of the line from the tip to the point $(x,y)$. At the tip itself it says $\frac00$.

[^cusp]: ![cusp]
  The curve $y^2=x^3$. The slope of the line from the tip to a point goes to $0$ if the point goes to the tip.

:::write guess line
Is there a value that one should give to $\frac yx$ at the tip? And is there a polynomial in $x$ and $y$ that has the same values as $\frac yx$ at all other points of the curve? Guess.
:::

## A fraction with a value everywhere

From $y^2=x^3$ follows $\left(\frac yx\right)^2=x$. So $s^2=x$ and $s^3=\frac yx\cdot x=y$. The point can be calculated from the slope:
$$x=s^2,\qquad y=s^3 .$$
Every number $s$ gives a point of the curve, and different numbers give different points. The number $s=0$ gives the tip. So the only sensible value of the slope at the tip is $0$.

Now the second question. A polynomial in $x$ and $y$ becomes a polynomial in $s$ if one inserts $s^2$ and $s^3$. Which ones does one get?

:::pause
Write down the powers of $s$ that are products of powers of $s^2$ and $s^3$. Which one is missing?
+++
$1,\;s^2,\;s^3,\;s^4,\;s^5=s^2s^3,\;s^6,\dots$ From $s^2$ on there is everything. Only $s$ itself is missing.
:::

So the polynomials in $x$ and $y$ are, on this curve, the polynomials in $s$ without the term of degree $1$. The slope itself is not among them.

:::recall guess
The value at the tip should be $0$. And there is *no* such polynomial. The slope is a fraction that has a sensible value at every point of the curve, and still it is no polynomial in $x$ and $y$.
:::

How could one have noticed this without knowing $s$ before? By the equation $s^2-x=0$. It is monic, so [$s$ is integral over the ring of the curve](/read/dev.ring.over.projection.missing-point), and its values cannot run away.

:::atom ring.comm.ufd-closed | Integrally closed
A ring without zero divisors is called *integrally closed* if every fraction of its elements that is integral over it belongs to it. Every ring with unique factorisation is integrally closed.
:::

:::write roottest proof | The rational root test in disguise
Let $A$ have unique factorisation, and let the fraction $\frac pq$ in lowest terms satisfy a monic equation with coefficients in $A$. Show that $\frac pq\in A$.
+++ hint
Multiply by $q^n$. What does a prime factor of $q$ divide?
+++
From $\left(\frac pq\right)^n+a_1\left(\frac pq\right)^{n-1}+\dots+a_n=0$ follows
$$p^n=-q\,(a_1p^{n-1}+\dots+a_nq^{n-1}) .$$
A prime factor of $q$ would divide $p^n$, and so $p$. But $\frac pq$ is in lowest terms. So $q$ has no prime factor. It is a unit, and $\frac pq\in A$.
:::

So $K[x]$, $K[x,y]$ and $\mathbb Z$ are integrally closed. The ring of our curve is not. Then it has no unique factorisation either. This one can see: $x\cdot x\cdot x=y\cdot y$, and neither $x$ nor $y$ is a product of simpler elements.

::drills slope

## Two branches

Now take $y^2=x^2(x+1)$. This curve [crosses itself][^node] at $(0,0)$. The slope $t=\frac yx$ satisfies $t^2=x+1$. So it is integral too.

[^node]: ![node]
  The curve $y^2=x^2(x+1)$. Through the double point run two branches with the slopes $1$ and $-1$.

:::pause
Calculate $x$ and $y$ from $t$. Which $t$ belong to the point $(0,0)$? What should the value of $t$ be there?
+++
$x=t^2-1$ and $y=tx=t^3-t$. The point $(0,0)$ belongs to $t=1$ and to $t=-1$. So there is no one value. There are two, one for each branch.
:::

So $t$ is a function on the curve with *one* value at every other point and two values at the double point. This is why it is no polynomial in $x$ and $y$: a polynomial has one value at one point.

:::write gluing proof | Which polynomials in t belong to the curve?
Let $1+1\ne0$ in $K$. Show that a polynomial $p(t)$ is a polynomial in $x=t^2-1$ and $y=t^3-t$ if and only if $p(1)=p(-1)$.
+++ hint
Subtract a constant such that $p(1)=p(-1)=0$. Then divide by $t^2-1$.
+++
$x$ and $y$ are both $0$ for $t=1$ and $t=-1$. So every polynomial in $x$ and $y$ has the same value at both places.

Let $p(1)=p(-1)=c$. Then $p-c$ is a multiple of $t^2-1$. It is a combination of the products $(t^2-1)t^n$. For $n=2m$ this is $x(x+1)^m$, and for $n=2m+1$ it is $y(x+1)^m$.
:::

*So the curve is a line with two of its points glued together.* The fraction $t$ undoes the gluing.

And the curve with the tip? There one has to compare with $s$. A polynomial $p(s)$ belongs to the curve if it has no term of degree $1$, that is if $p'(0)=0$. This is a gluing too, of two points that have come infinitely near to each other.

::live ring-over/fraction

::drills branches

## The closure

Let $A$ be a ring without zero divisors. Take all fractions of its elements that are integral over $A$. Sums and products of such fractions are again integral. So they form a ring, the *integral closure* of $A$.

:::pause
What is the integral closure of the ring of the curve $y^2=x^3$?
+++
$K[s]$. It contains the slope $s$, and $s$ is integral. And $K[s]$ has unique factorisation, so it is integrally closed. A fraction that is integral over the ring of the curve is integral over $K[s]$, so it lies in $K[s]$.
:::

In the same way $K[t]$ belongs to the curve that crosses itself. In both cases the closure is the ring of a line, a curve without a tip and without a double point.

Does the closure always consist of the fractions that stay bounded? We know one half. If a fraction is integral, then over the complex numbers its values stay bounded near each point of the curve. The other half is also true for curves, and it needs more theory. We do not use it.

:::pause no
"If a fraction on a complex curve is not a polynomial in $x$ and $y$, then it runs away somewhere." Is this right?
+++
No. The slope at the tip is such a fraction, and it goes to $0$ there. It holds for curves whose ring is integrally closed.
:::

## Count what is missing

On the curve $y^2=x^3$ one power of $s$ was missing. Take two other exponents: $x=s^a$ and $y=s^b$, where $a$ and $b$ have no common factor. The point satisfies $x^b=y^a$.

:::pause
Let $a=3$ and $b=5$. Which powers $s^n$ are products of powers of $s^3$ and $s^5$? Which ones are missing?
+++
$n=3i+5j$ is possible for $0,3,5,6,8,9,10,\dots$ Missing are $1,2,4,7$. From $8$ on nothing is missing.
:::

This is an old question in a new place. [Which amounts can one pay](/read/dev.nt.division.linear-equation.reached-from-two) with coins of the values $3$ and $5$?

:::atom ring.over.two-powers | What two powers miss
Let $a,b\ge1$ have no common factor, and let $A=K[s^a,s^b]$. The integral closure of $A$ is $K[s]$. The powers $s^n$ that do not lie in $A$ are the ones for which $n$ cannot be paid with coins $a$ and $b$. There are $\frac{(a-1)(b-1)}2$ of them.
:::

:::write halves proof | Exactly half is missing
Let $a,b\ge2$ have no common factor, and let $c=ab-a-b$. It is known that for each integer $n$ exactly one of $n$ and $c-n$ can be paid. Derive the number $\frac{(a-1)(b-1)}2$. Why is $s$ a fraction of elements of $A$?
+++ hint
No negative amount can be paid. So what about the amounts above $c$?
+++
A negative number cannot be paid. So every $n>c$ can be paid, for $c-n<0$ cannot. The numbers $0,1,\dots,c$ form pairs $n,\,c-n$, and in each pair exactly one can be paid. So $c+1$ is even, and half of these numbers is missing: $\frac{c+1}2=\frac{(a-1)(b-1)}2$.

There are integers $u,v$ with $ua+vb=1$. So $s=(s^a)^u(s^b)^v$. One of the exponents may be negative, and then this is a fraction.
:::

For $a=2$ and $b=3$ one power is missing, and for the double point one condition $p(1)=p(-1)$ is needed. *The number of conditions that a polynomial in the parameter has to satisfy measures how bad the point is.*

::drills coins

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- A fraction can have a sensible value at every point of a curve and still not be a polynomial in the coordinates.
- One notices this by a monic equation. A ring that contains all its integral fractions is called integrally closed.
- Unique factorisation makes a ring integrally closed. This is the test for rational roots.
- At a double point the slope has two values. The curve is a line with two points glued together.
- For $x=s^a$, $y=s^b$ the missing powers are the amounts that two coins cannot pay.
:::

## Problems

::problem x.ring.over.node

:::write three proof | Is a tip in space better?
Look at the curve of all $(s^3,s^4,s^5)$ in three dimensions.

1. Which powers of $s$ are no polynomials in the coordinates?
2. Show that no two of the three coordinates are enough to get the same ring.
3. For which sets of missing exponents can there be such a ring? Show: if $s^m$ and $s^n$ are not missing, then $s^{m+n}$ is not missing. Can exactly $\{1,3\}$ be missing? And exactly $\{2\}$?
+++ hint
For the second part look for the smallest exponents that one cannot do without.
+++
1. $s$ and $s^2$. All exponents from $3$ on are sums of $3$, $4$ and $5$.

2. None of $3$, $4$, $5$ is a sum of the others, for the smallest sum is $6$. So each of the three is needed.

3. The product of two polynomials in the coordinates is one too. $\{1,3\}$ is possible: $2$ and $5$ generate $2,4,5,6,\dots$ But $\{2\}$ is not possible: if $s$ is not missing, then $s^2$ is not missing either. In general the exponents that are left have to contain $0$, and with $m$ and $n$ also $m+n$. This is also enough, for then the combinations of these powers form a ring.
:::
