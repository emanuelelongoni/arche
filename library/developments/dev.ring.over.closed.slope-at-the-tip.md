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
Is there a value that one should give to $\frac yx$ at the tip? And is there a polynomial in $x$ and $y$ that has the same values as $\frac yx$ at all other points of the curve? Take real numbers, or numbers from any other infinite field $K$. Guess.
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

So the polynomials in $x$ and $y$ become, on this curve, the polynomials in $s$ without the term of degree $1$. The slope itself is not among them. [Nothing is lost if one calculates with $s$][^same]. So we may say that the ring of the curve is $K[s^2,s^3]$, inside $K[s]$. This holds over every field $K$.

[^same]: In the ring of the curve two polynomials in $x$ and $y$ count as equal if their difference is a multiple of $y^2-x^3$. With $y^2=x^3$ each of them can be written as $a(x)+y\,b(x)$. Inserting $s$ gives $a(s^2)+s^3b(s^2)$. The first part has only even powers of $s$, the second only odd ones. So this is $0$ only if $a=b=0$. Different elements of the ring stay different.

:::recall guess
The value at the tip should be $0$. And there is *no* such polynomial $P$. For $P(s^2,s^3)-s$ would be $0$ for all $s\ne0$, so for infinitely many numbers, and it would be the polynomial $0$. But in it $s$ has the coefficient $-1$. (Over a field with $q$ elements $y\,x^{q-2}$ has the same values as the slope: for $s\ne0$ it is $s\cdot s^{2(q-1)}=s$, and at the tip it is $0$. But only the values are equal. As a polynomial in $s$ the slope is missing there too.) The slope is a fraction that has a sensible value at every point of the curve, and still it is no polynomial in $x$ and $y$.
:::

How could one have noticed that the slope has a sensible value, without knowing $s$ before? By the equation $s^2-x=0$. It is monic, so [$s$ is integral over the ring of the curve](/read/dev.ring.over.projection.missing-point), and over the complex numbers its values stay bounded near each point of the curve. Here the equation says $|s|^2=|x|$. So $s$ comes near to $0$ if $x$ does. That $s$ does not belong to the ring is another matter. For this we needed the missing term.

:::atom ring.comm.ufd-closed | Integrally closed
Let a ring be commutative, with $1\ne0$ and without zero divisors. It is called *integrally closed* if every fraction of its elements that is integral over it belongs to it. Every such ring with unique factorisation is integrally closed.
:::

From here on all rings are of this kind.

:::write roottest proof | The rational root test in disguise
Let $A$ have unique factorisation, and let the fraction $\frac pq$ in lowest terms satisfy a monic equation with coefficients in $A$. Show that $\frac pq\in A$.
+++ hint
Multiply by $q^n$. What does a prime factor of $q$ divide?
+++
From $\left(\frac pq\right)^n+a_1\left(\frac pq\right)^{n-1}+\dots+a_n=0$ follows
$$p^n=-q\,(a_1p^{n-1}+\dots+a_nq^{n-1}) .$$
A prime factor of $q$ would divide $p^n$, and so $p$. But $\frac pq$ is in lowest terms. So $q$ has no prime factor. It is a unit, and $\frac pq\in A$.
:::

So $\mathbb Z$ and $K[X]$ are integrally closed, for both have unique factorisation. The same holds for $K[X,Y]$ with two free letters $X$ and $Y$. For [if a ring $A$ has unique factorisation, then $A[Y]$ has it too](/atom/ring.content.inheritance), and here $A=K[X]$. The ring $K[s^2,s^3]$ of our curve is not. Then it has no unique factorisation either. This one can see: $x\cdot x\cdot x=y\cdot y$. And neither $x=s^2$ nor $y=s^3$ is a product of two elements without an inverse. For each such element other than $0$ has at least the degree $2$ in $s$, and so a product of two has at least the degree $4$. Also $x$ and $y$ do not differ only by a unit.

::drills slope

## Two branches

Now take $y^2=x^2(x+1)$, over a field in which $1+1\ne0$. We keep this condition for this curve. It [crosses itself][^node] at $(0,0)$. The slope $t=\frac yx$ satisfies $t^2=x+1$. So it is integral too.

[^node]: ![node]
  The curve $y^2=x^2(x+1)$. Through the double point run two branches with the slopes $1$ and $-1$.

:::pause
Calculate $x$ and $y$ from $t$. Which $t$ belong to the point $(0,0)$? What should the value of $t$ be there?
+++
$x=t^2-1$ and $y=tx=t^3-t$. The point $(0,0)$ belongs to $t=1$ and to $t=-1$. So there is no one value. There are two, one for each branch.
:::

Here too the ring of the curve lies inside $K[t]$, for in $a(x)+y\,b(x)$ the first part becomes a polynomial with even powers of $t$ only, and the second one with odd powers only.

So $\frac yx$ is a function on the curve *without* the double point. On the line of all numbers $t$ it is simply $t$, and there two places, $1$ and $-1$, lie above the double point. This is why $t$ is no polynomial in $x$ and $y$: such a polynomial has the same value at both places.

:::write gluing proof | Which polynomials in t belong to the curve?
Let $1+1\ne0$ in $K$, as before. Show that a polynomial $p(t)$ is a polynomial in $x=t^2-1$ and $y=t^3-t$ if and only if $p(1)=p(-1)$.
+++ hint
Subtract a constant such that $p(1)=p(-1)=0$. Then divide by $t^2-1$.
+++
$x$ and $y$ are both $0$ for $t=1$ and $t=-1$. So every polynomial in $x$ and $y$ has the same value at both places.

Let $p(1)=p(-1)=c$. Then $p-c$ is a multiple of $t^2-1$. It is a combination of the products $(t^2-1)t^n$. For $n=2m$ this is $x(x+1)^m$, and for $n=2m+1$ it is $y(x+1)^m$.
:::

*So the curve is a line with two of its points glued together.* The fraction $t$ undoes the gluing.

And the curve with the tip? There one has to compare with $s$. A polynomial $p(s)$ belongs to the curve if it has no term of degree $1$, that is if $p'(0)=0$. This is a gluing too, of two points that have come together. For compare the places $0$ and $u\ne0$, and write the condition $p(u)=p(0)$ as $\frac{p(u)-p(0)}u=0$. The left side is a polynomial in $u$, and for $u=0$ its value is $p'(0)$.

::live ring-over/fraction

::drills branches

## The closure

Let $A$ be a ring, commutative, with $1\ne0$ and without zero divisors. Take all fractions of its elements that are integral over $A$. Sums and products of such fractions are again integral. So they form a ring, the *integral closure* of $A$.

:::pause
What is the integral closure of the ring of the curve $y^2=x^3$?
+++
$K[s]$. It contains the slope $s$, and $s$ is integral. And $K[s]$ has unique factorisation, so it is integrally closed. A fraction that is integral over the ring of the curve is integral over $K[s]$, so it lies in $K[s]$.
:::

In the same way $K[t]$ belongs to the curve that crosses itself. In both cases the closure is the ring of a line, a curve without a tip and without a double point.

Does the closure always consist of the fractions that stay bounded? We know one half. If a fraction is integral, then over the complex numbers its values stay bounded near each point of the curve. The other half is also true for a complex curve that is a single piece: a fraction whose values stay bounded near each point of the curve is integral over its ring. This needs more theory, and we do not prove it. Only the last sentence of the next answer uses it.

:::pause no
"If a fraction on a complex curve is not a polynomial in $x$ and $y$, then it runs away somewhere." Is this right?
+++
No. The slope at the tip is such a fraction, and it goes to $0$ there. But the sentence is right for a curve that is a single piece and whose ring is integrally closed. If a fraction does not run away anywhere, it is integral by the other half, and so it belongs to the ring.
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

For $a=2$ and $b=3$ one power is missing, and for the double point one condition $p(1)=p(-1)$ is needed. Each of these curves has only one bad point. *How many independent linear conditions must a polynomial in the parameter satisfy?* For the tip it is the one condition $p'(0)=0$, and for the double point $p(1)-p(-1)=0$. This number measures how bad the point is. It is the dimension of $K[s]$ modulo the ring of the curve, as a vector space over $K$. Here $K[s]$ must be the integral closure of this ring. If a curve of this kind has several bad points, the dimension is a sum with one part for each of them. One must then also count the bad points whose coordinates lie only in an algebraically closed field around $K$. We do not prove this here.

::drills coins

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- A fraction can have a sensible value at every point of a curve and still not be a polynomial in the coordinates.
- A monic equation shows that a fraction is integral, and over the complex numbers its values then stay bounded near each point. Whether it belongs to the ring is a second question. A ring that contains all its integral fractions is called integrally closed.
- Unique factorisation makes a ring integrally closed. For the integers this says: a rational root of a monic polynomial with integer coefficients is an integer. It is a part of the test for rational roots.
- The curve $y^2=x^2(x+1)$ is a line with two points glued together, if $1+1\ne0$. Above its double point the slope has the values $1$ and $-1$.
- For $x=s^a$, $y=s^b$ without a common factor of $a$ and $b$ the missing powers are the amounts that two coins cannot pay.
:::

## Problems

::problem x.ring.over.node

:::write three proof | Is a tip in space better?
Look at the curve of all $(s^3,s^4,s^5)$ in three dimensions.

1. Which powers of $s$ are no polynomials in the coordinates?
2. Show that no two of the three coordinates are enough to get the same ring.
3. Now let any number of powers of $s$ be coordinates. For which sets of missing exponents is there such a ring? Show: if $s^m$ and $s^n$ are not missing, then $s^{m+n}$ is not missing. Can exactly $\{1,3\}$ be missing? And exactly $\{2\}$?
+++ hint
For the second part look for the smallest exponents that one cannot do without.
+++
1. $s$ and $s^2$. All exponents from $3$ on are sums of $3$, $4$ and $5$.

2. None of $3$, $4$, $5$ is a sum of the others, for the smallest sum is $6$. So each of the three is needed.

3. The product of two polynomials in the coordinates is one too. $\{1,3\}$ is possible: $2$ and $5$ generate $2,4,5,6,\dots$ But $\{2\}$ is not possible: if $s$ is not missing, then $s^2$ is not missing either. In general the exponents that are left have to contain $0$, and with $m$ and $n$ also $m+n$. This is also enough, for then the combinations of these powers form a ring. And finitely many coordinates will do. If only $0$ is left, no coordinate is needed. Otherwise let $d$ be the smallest positive exponent that is left. For each remainder modulo $d$ that occurs take the smallest exponent with this remainder. Every other one is such an exponent plus a multiple of $d$. (Three powers as coordinates are not always enough. If exactly $1,2,3$ are missing, then $4,5,6,7$ are left and all needed, for a sum of two positive exponents that are left is at least $8$.)
:::
