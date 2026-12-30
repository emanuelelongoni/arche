---
id: dev.ring.over.projection.missing-point
title: When does a shadow cover the whole line?
status: draft
commission: the reading "what-integral-element" of the inquiry "integral" in docs/proposals/levels/designs/integral.yaml
mathematics: dev.ring.over.projection.missing-point/mathematics.yaml
assumes: []
raised: 2026-12-30
mathematics-changed: yes
---

The curve $xy=1$ lies in the plane, and light falls on it straight from above. [Its shadow][^hyper] falls on the horizontal axis. The point $(x,\frac1x)$ has the shadow $x$. So the shadow covers the whole line, except for one point: over $x=0$ there is nothing.

[^hyper]: ![hyper]
  The light falls parallel to the vertical axis. Every point of the line gets a shadow, except $0$.

:::write guess line
Turn the lamp a little, so that the light falls at a slant. How many points of the line stay without a shadow now, if complex points count too? Guess.
:::

## Where does the point go?

Let us look at the place where the point is missing. For $x=\frac1{10}$ the point has the height $10$, for $x=\frac1{1000}$ the height $1000$. If $x$ goes to $0$, the point runs away, higher and higher. It does not stop anywhere, and so nothing is left for $x=0$.

Can one see this from the equation? Take the equation of any curve and sort it by the powers of $y$:
$$a_0(x)\,y^n+a_1(x)\,y^{n-1}+\dots+a_n(x)=0 .$$
For a fixed $x$ this is an equation for $y$ alone. For the hyperbola it is $x\cdot y-1=0$, and the first coefficient $a_0(x)=x$ becomes $0$ at the bad place.

:::pause
Take $xy^2-y+1=0$. How many complex points lie over $x=\frac29$, and how many over $x=0$? What happens to the others when $x$ goes to $0$?
+++
For $x=\frac29$ the equation $2y^2-9y+9=0$ has the two roots $3$ and $\frac32$. For $x=0$ only $-y+1=0$ is left, with the one root $1$.

The product of the two roots is $\frac1x$ and their sum is $\frac1x$ too. So near $x=0$ one root is near $1$, and the other one is near $\frac1x-1$. It runs away.
:::

::live ring-over/runaway

In this example no point of the line is without a shadow, but one of two points was lost. For the hyperbola the only point was lost. In both cases a root can run away because the first coefficient becomes $0$.

:::write bounded proof | A constant in front keeps the roots at home
Let $y^n+a_1(x)y^{n-1}+\dots+a_n(x)=0$ with polynomials $a_i$ and the coefficient $1$ in front. Let $x$ stay in a bounded part of the complex plane. Show that $y$ stays bounded too.
+++ hint
If $|y|>1$, divide by $y^{n-1}$.
+++
Let $|y|>1$. Dividing by $y^{n-1}$ one gets
$$y=-a_1(x)-\frac{a_2(x)}y-\dots-\frac{a_n(x)}{y^{n-1}} .$$
So $|y|\le|a_1(x)|+\dots+|a_n(x)|$. On a bounded set polynomials are bounded.
:::

The converse holds as well.

:::atom ring.over.bounded | Monic means that no solution runs away
Let $f=a_0(x)y^n+\dots+a_n(x)$ be a complex polynomial with $n\ge1$ and $a_0\ne0$, and let no number $x$ be a zero of all $a_i$. The following say the same.

- $a_0$ is a constant.
- Some multiple of $f$ has the form $y^m+b_1(x)y^{m-1}+\dots+b_m(x)$.
- If $x$ stays bounded on the curve $f=0$, then $y$ stays bounded.
:::

:::pause
Why does the third line imply the first one? Think of the coefficients as sums of products of roots.
+++
For $a_0(x)\ne0$ the quotient $\frac{a_i(x)}{a_0(x)}$ is, up to its sign, [the sum of the products of $i$ roots](/read/dev.fld.equation.symmetric.whole-sums). If the roots stay bounded, so do these quotients. But if $a_0(x_0)=0$, then some $a_i(x_0)$ is not $0$, and near $x_0$ this quotient becomes as large as one likes.
:::

::drills runaway

## A word for it

An equation with the first coefficient $1$ is called *monic*. We have met such equations [with whole numbers as coefficients](/read/dev.nt.whole.powers.which-numbers-are-whole). There they told which numbers deserve to be called whole. Here the coefficients are polynomials in $x$. The definition is the same for all rings.

:::atom ring.comm.integral | Integral elements
Let $A\subseteq B$ be commutative rings with the same $1$. For $b\in B$ the following say the same. In this case $b$ is called *integral* over $A$.

- $b^n+a_1b^{n-1}+\dots+a_n=0$ for some $n\ge1$ and $a_1,\dots,a_n\in A$.
- The sums of multiples of powers of $b$, with coefficients in $A$, are all combinations of finitely many of them.
- There is a ring $C$ with $b\in C$ and $A\subseteq C\subseteq B$ in which all elements are combinations, with coefficients in $A$, of finitely many of them.
:::

$B$ is called *integral over* $A$ if all its elements are. It is enough to know this for generators, because [sums and products of integral elements are integral](/read/dev.nt.whole.powers.which-numbers-are-whole).

For a curve let $A=K[x]$, and let $B$ be the ring of the polynomials in $x$ and $y$, where two of them count as equal if their difference is a multiple of $f$. We assume that $x$ alone satisfies no equation in $B$. Then $A\subseteq B$. For the hyperbola $B=K[x,\frac1x]$, and $\frac1x$ is not integral over $K[x]$.

:::pause
In which cases is $y$ integral over $K[x]$?

- $y^2=x^3$
- $x^2y=1+y$
- $x^2+y^2=1$
- $x+xy=y^2+1$
+++
In all except the second one. Up to the sign these three are monic in $y$. The second equation is $(x^2-1)y=1$, and $y$ runs away near $x=1$ and $x=-1$.
:::

::drills integral

## Many coordinates

With one monic equation for $y$ it is clear that over every $x$ there is a point, if every polynomial has a root in $K$. But a point can have many coordinates. Say that $y$ and $z$ satisfy a monic equation each, and that there are other equations between them. For a given $x$ each coordinate has finitely many possible values. Is there always a choice that satisfies *all* equations?

:::pause
Try $y^2=x$, $z^2=x$ and $yz=1$. Over which $x$ is there a point?
+++
From $y^2z^2=x^2$ and $yz=1$ follows $x^2=1$. So there are points only over $x=1$ and $x=-1$.
:::

Here $x$ is not free. An equation for $x$ alone follows from the others. This is the only thing that can go wrong.

:::atom ring.over.point-above | Every point has a point above it
Let $A\subseteq B$ be commutative rings with the same $1\ne0$, let $B$ consist of the combinations of $n$ elements with coefficients in $A$, and let $\mathfrak m$ be a maximal ideal of $A$. Then there is a maximal ideal $\mathfrak n$ of $B$ with $\mathfrak n\cap A=\mathfrak m$, and there are at most $n$ of them.
:::

[A maximal ideal is the algebraic form of a point](/read/dev.ring.points.functions.a-space-from-its-ring): it consists of all functions that are $0$ there. The condition $A\subseteq B$ says that no equation for $x$ alone follows.

:::write above proof | A missing point would give 1 = 0
Let $B$ consist of the combinations $a_1b_1+a_2b_2$ with $a_i\in A$. Suppose that no maximal ideal of $B$ contains $\mathfrak m$. Then the ideal that $\mathfrak m$ generates in $B$ is all of $B$. Find a contradiction.
+++ hint
Then $b_1$ and $b_2$ are combinations of $b_1$ and $b_2$ with coefficients in $\mathfrak m$. Write this as a matrix equation.
+++
Every element of $B$ is a sum of products $mb$ with $m\in\mathfrak m$ and $b\in B$. Writing each $b$ as a combination of $b_1$ and $b_2$, one gets $b_i=m_{i1}b_1+m_{i2}b_2$ with $m_{ij}\in\mathfrak m$. So the matrix $1-(m_{ij})$ sends the column $(b_1,b_2)$ to $0$. Multiply by the matrix of its minors with signs. So the determinant $d$ of this matrix satisfies $db_1=db_2=0$. So $dB=0$, and $d=d\cdot1=0$.

But multiplied out, $d=1-m$ with an $m\in\mathfrak m$. So $1=m\in\mathfrak m$, and this is wrong for a maximal ideal.
:::

With $n$ generators nothing changes except the size of the matrix. If there is a proper ideal above $\mathfrak m$, then also a maximal one, for modulo $\mathfrak m$ everything has finite dimension. That there are at most $n$ of them is a matter of counting. For different maximal ideals one can prescribe the values independently, and $n$ generators cannot give more than $n$ independent values.

::drills above

## Turn the lamp

Back to the hyperbola. Light that falls at a slant sends the point $(x,y)$ to $u=x-cy$ with a fixed $c\ne0$. Then $x=u+cy$, and the equation becomes
$$(u+cy)\,y-1=c\,y^2+uy-1=0 .$$
The first coefficient is the constant $c$. We may divide by it, and the equation is monic.

:::recall guess
After the smallest turn *no* point is missing any more. Over every complex $u$ there are one or two points of the hyperbola.
:::

::live ring-over/shadow

:::pause
The tool shows real points. For $c=-1$ some real $u$ have no real point above them. Which ones? Where are their points?
+++
$-y^2+uy-1=0$ has the discriminant $u^2-4$. For $|u|<2$ there is no real root. The two points are there, but their coordinates are not real.
:::

What have the bad directions in common? Take a curve $f=0$ of degree $n$ and insert $x=u+cy$. The power $y^n$ comes only from the terms of degree $n$. If $F$ is the sum of these terms, then the coefficient of $y^n$ is $F(c,1)$. So all is well if $F(c,1)\ne0$, and *at most $n$ numbers $c$ are bad*. For the hyperbola $F=xy$, and only $c=0$ is bad. [These directions are the directions in which the curve goes to infinity][^asymptotes].

[^asymptotes]: ![asymptotes]
  The arms of the hyperbola go to infinity along the two axes. If the light falls along one of them, the shadow of the far end of an arm comes to rest at one point, and this point is missing.

Turning the lamp is a method, not a trick for one curve. [It works in all dimensions](/read/dev.ring.zeros.turn.free-coordinates).

## Is it enough that no point is missing?

If $B$ is integral over $A$, no point is missing. Does the converse hold?

:::pause no
"If over every $x$ there is exactly one point, then $y$ is integral over $K[x]$." Is this right? You may take a curve and one more point.
+++
No. Take the hyperbola and [put the point $(0,0)$ in by hand][^patched]. The equations are $x(xy-1)=0$ and $y(xy-1)=0$. Over every $x$ lies exactly one point. But near $x=0$ the points still run away, so $y$ is not integral.
:::

[^patched]: ![patched]
  Over every $x$ lies exactly one point. Still the curve runs away on both sides of $0$.

So one has to know more than how many points lie above each point. One has to know that nothing runs away. *Integral means: finitely many points above each point, and none of them is lost on the way.*

There are two more places where integral elements appear by themselves. [Some fractions](/read/dev.ring.over.closed.slope-at-the-tip) are integral over the ring of a curve and do not belong to it. And if a finite group moves the points, [every polynomial is integral over the ones that do not change](/read/dev.ring.over.orbits.same-numbers).

::drills turn

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- A root of a polynomial runs to infinity where the first coefficient becomes $0$. If this coefficient is $1$, nothing runs away.
- $b$ is integral over $A$ if it satisfies a monic equation with coefficients in $A$. For generators this is enough.
- If $B$ is generated by $n$ elements as a module over $A\subseteq B$, then above every maximal ideal of $A$ there is at least one of $B$, and there are at most $n$.
- A curve of degree $n$ has at most $n$ bad directions of projection. All others miss nothing.
- One point over every point is not enough for integral.
:::

## Problems

::problem x.ring.over.directions

:::write parabola proof | A parabola and a parallel light
Let $C$ be the curve $y=x^2$ over the complex numbers.

1. In which directions $x-cy=u$ is the projection bad? What is lost there?
2. Why is the projection to the axis $u=y$ good, and how many points lie above each point?
3. Is there a curve $f=0$ of degree $n\ge1$ for which all projections $u=x-cy$ are good?
+++ hint
For the third part ask which polynomials $F(X,1)$ have no root.
+++
1. $F=-x^2$, so $F(c,1)=-c^2$. Only $c=0$ is bad, the light in the direction of the axis of the parabola. The equation is $y-u^2=0$. It is monic in $y$, but its degree is $1$ and not $2$. No point is missing. One of two points is lost over *every* $u$. So the condition $F(c,1)\ne0$ is sufficient, not necessary.

2. $x^2-u=0$ is monic in $x$. Above $u\ne0$ lie two points, above $0$ one.

3. Yes. $F(X,1)$ has no root over $\mathbb C$ exactly if it is a constant that is not $0$, so if $F=ay^n$. An example is $x=y^2$: from $u+cy=y^2$ one gets a monic equation for every $c$.
:::
