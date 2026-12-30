---
id: dev.ring.over.orbits.same-numbers
title: What do invariants know about a point?
status: draft
commission: the reading "which-primes-lie-over-given" of the inquiry "integral" in docs/proposals/levels/designs/integral.yaml
mathematics: dev.ring.over.orbits.same-numbers/mathematics.yaml
assumes: []
raised: 2026-12-30
mathematics-changed: yes
---

Somebody thinks of a pair of complex numbers $(x,y)$ and does not tell it to you. You get three numbers: $x^2$, $xy$ and $y^2$. These numbers do not change if both signs are changed. So you cannot know whether it was $(x,y)$ or $(-x,-y)$.

:::write guess line
Two questions. Can you find the pair, up to this change of signs? And if somebody just makes up three numbers, is there always a pair that belongs to them? Guess.
:::

## What the numbers tell

Say that you were told $x^2=4$, $xy=6$ and $y^2=9$. Then $x=\pm2$, and $y=\frac6x=\pm3$ with the same sign. So it was $(2,3)$ or $(-2,-3)$.

:::pause
Which pairs belong to $x^2=0$, $xy=0$, $y^2=-1$? Which ones to $x^2=1$, $xy=1$, $y^2=2$?
+++
To the first belong $(0,i)$ and $(0,-i)$. To the second none: from $x=y=\pm1$ follows $y^2=1$.
:::

The three numbers are not independent, since $x^2\cdot y^2=(xy)^2$. If this equation $uw=v^2$ holds, there is a pair. For $u\ne0$ one takes a root $x$ of $u$ and $y=\frac vx$. Then $y^2=\frac{v^2}u=w$. For $u=0$ also $v=0$, and one takes $x=0$ and a root $y$ of $w$.

:::recall guess
Yes, the pair can be found up to the change of both signs. And three made-up numbers belong to a pair *exactly if* the first times the third is the square of the second.
:::

[So the pairs up to signs are the points of a cone][^cone]. Two questions about pairs have become one equation. Is this luck?

[^cone]: ![cone]
  The real points of $uw=v^2$ form a double cone. One half comes from real pairs $(x,y)$, the other half from pairs $(ix,iy)$.

::live ring-over/orbit

::drills signs

## A group and its invariants

Behind the example stands a group with two elements, $1$ and the change of both signs. In general let a finite group $G$ act on $K^n$ by linear maps. The set of all $gv$ with $g\in G$ is the *orbit* of the point $v$. A polynomial $F$ with $F(gv)=F(v)$ for all $g$ and all $v$ is called *invariant*. More exactly, one asks that $F$ stay the same polynomial if one inserts the linear map $g$.

The invariants form a ring $A$ in the ring $B$ of all polynomials. How large is it? Some invariants one gets for nothing.

:::pause
Let $b$ be any polynomial, and write $gb$ for its images under the group. Find several invariant polynomials that are made from the $gb$.
+++
The sum of all $gb$, the product of all $gb$, the sum of all products of two of them, and so on. An element of the group only changes the order.
:::

:::write integral proof | Every polynomial is integral over the invariants
Show that every $b\in B$ satisfies a monic equation whose coefficients are invariant.
+++ hint
Which equation has all the $gb$ as roots?
+++
$$\prod_{g\in G}(X-gb)=0$$
holds for $X=b$, since $g=1$ occurs. The equation is monic. Multiplied out, its coefficients are, up to signs, the sums of products from the last question. They are invariant.
:::

So here are integral extensions in great number, and nobody had to turn a lamp. [Nothing is missing](/read/dev.ring.over.projection.missing-point) therefore: over every point of $A$ there is a point of $B$. The question of the made-up numbers is answered for every finite group, if $K$ is algebraically closed. If the numbers satisfy *all* equations that hold between the invariants, they come from a point.

::drills invariants

## Which points lie over the same point?

Points of one orbit have the same invariants. Can there be others with the same invariants?

:::write separate proof | Invariants tell orbits apart
Let $v$ and $w$ lie in different orbits. Find an invariant polynomial that has different values at $v$ and $w$. You may use that for finitely many different points there is a polynomial that takes prescribed values there.
+++ hint
Take a polynomial $f$ with $f(w)=0$ that is $1$ on the orbit of $v$. Then make it invariant by a product, not by a sum.
+++
Let $f$ be $1$ at all points $gv$ and $0$ at $w$. This is possible, since $w$ is none of the $gv$. Let $F=\prod_ggf$. It is invariant. Its value at $v$ is a product of values of $f$ at points of the orbit of $v$, so it is $1$. In the value at $w$ one factor is $f(w)=0$, so it is $0$.
:::

A sum would not do, for if there are $p$ elements in the group and $1+1+\dots+1=0$ with $p$ terms, the sum of the values at $v$ is $0$ too. The product works over every field.

:::atom ring.over.orbits | Points with the same invariants
Let a finite group $G$ act on a commutative ring $B$ by automorphisms, and let $A$ be the ring of the elements that stay fixed.

- $B$ is integral over $A$.
- Two prime ideals $Q,Q'$ of $B$ have the same intersection with $A$ exactly if $Q'=gQ$ for some $g\in G$.
- Let $K$ be algebraically closed, and let $G$ act on $K^n$ by linear maps. Every homomorphism $A\to K$ that is the identity on $K$ is $F\mapsto F(v)$ for a point $v$, and these points $v$ form exactly one orbit.
:::

The second line is the first question for any ring at all. [A prime ideal is a point in a wider sense](/read/dev.ring.points.first.what-is-a-value).

:::write primes proof | The same argument for prime ideals
Let $Q\cap A=Q'\cap A$, and let $x\in Q'$. Show that $x$ lies in one of the prime ideals $gQ$.
+++ hint
The product of all $gx$.
+++
The product $\prod_ggx$ is invariant, and it lies in $Q'$ because $x$ is a factor. So it lies in $Q'\cap A=Q\cap A\subseteq Q$. As $Q$ is prime, some factor $gx$ lies in $Q$. So $x\in g^{-1}Q$.
:::

Each element of $Q'$ lies in *some* $gQ$. It could be another one for each element. [But an ideal cannot be spread over finitely many prime ideals](/atom/ring.comm.avoidance) without lying in one of them. So $Q'\subseteq gQ$ for one $g$. And above the same prime ideal no prime ideal is properly contained in another one, [if the extension is integral](/atom/ring.comm.going-up). So $Q'=gQ$.

A prime ideal need not be a point. It can be a whole curve.

:::pause
Let the group consist of $1$ and the change of both signs on $\mathbb C^2$. Let $Q$ be the ideal of all polynomials that are $0$ on the line $y=x+1$. Which other prime ideal contains the same invariants?
+++
The ideal of the line $y=x-1$. The change of signs sends $(x,x+1)$ to $(-x,-x-1)$, and this is a point $(t,t-1)$ with $t=-x$. An invariant that is $0$ on one line is $0$ on the other one. The two lines are one orbit.
:::

::drills orbits

## Prime numbers as points

Let $B=\mathbb Z[i]$ be the ring of all $a+bi$ with integers $a,b$. The group consists of $1$ and the conjugation $a+bi\mapsto a-bi$. What stays fixed is $\mathbb Z$.

:::pause
Which prime ideals of $\mathbb Z[i]$ contain $5$? Which one contains $3$, and which one $2$? Compare with the theorem.
+++
$5=(2+i)(2-i)$. So there are two, generated by $2+i$ and by $2-i$. The conjugation exchanges them. $3$ is prime in $\mathbb Z[i]$, so there is one, and it is mapped to itself. $2=-i(1+i)^2$. There is one, generated by $1+i$, and $1-i=-i(1+i)$ generates the same one.
:::

Above each prime number lies exactly one orbit: *two ideals, or one*. In this way the question how a prime number splits becomes a question about orbits.

## Real numbers

That every list of values comes from a point used that $K$ is algebraically closed. Without this, one half of the theorem stays: points with the same invariants still form one orbit. The other half does not.

:::pause
Let $x^2=-1$, $xy=0$, $y^2=0$. The equation $uw=v^2$ holds. Where is the pair?
+++
It is $(i,0)$ or $(-i,0)$. No real pair belongs to these three real numbers.
:::

:::pause no
Let the group act by real matrices. "If all invariants with real coefficients have real values at a complex point, then its orbit contains a real point." Is this right?
+++
No. The point $(i,0)$ has the real invariants $-1,0,0$. Its orbit is $(i,0),(-i,0)$. What one can say is that the complex conjugate point lies in the same orbit. Since the matrices are real, it has the same invariants.
:::

## Where a finite group is needed

:::pause
Let all numbers $t\ne0$ act on $\mathbb C^2$ by $(x,y)\mapsto(tx,t^{-1}y)$. Which polynomials are invariant? Which points have the same invariants as $(0,0)$?
+++
The monomial $x^ay^b$ gets the factor $t^{a-b}$. So the invariants are the polynomials in $xy$. The same value as $(0,0)$ have all points with $xy=0$. [These are three orbits][^torus]: the point $(0,0)$ and the two axes without it.
:::

[^torus]: ![torus]
  Orbits of $(x,y)\mapsto(tx,t^{-1}y)$. Each hyperbola is one orbit. The two axes consist of three orbits, and the invariant $xy$ is $0$ on all of them.

The orbit of $(1,0)$ comes as near to $(0,0)$ as one likes. A polynomial with the value $0$ on all of it has the value $0$ at $(0,0)$ as well. The orbits of a finite group are finite, and so they cannot come near to each other in this way.

::drills beyond

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- $\prod_g(X-gb)$ has invariant coefficients. So every element is integral over the invariants of a finite group.
- Two points have the same invariants exactly if they lie in one orbit. The proof makes an invariant by a product over the group.
- Over an algebraically closed field all values occur that satisfy the equations between the invariants.
- For prime ideals the same holds. The prime ideals above a given one form one orbit.
- Over the real numbers, or for an infinite group, one half or the other can fail.
:::

## Problems

::problem x.ring.over.signs

:::write symmetric proof | All orders of three numbers
The group of all six permutations acts on $\mathbb C^3$. [Every invariant is a polynomial](/read/dev.fld.equation.symmetric.whole-sums) in $e_1=x+y+z$, $e_2=xy+xz+yz$ and $e_3=xyz$, and these satisfy no equation.

1. What does the theorem say about complex numbers $e_1,e_2,e_3$ that somebody makes up? Which well-known theorem is this?
2. How many points lie over $(e_1,e_2,e_3)=(3,3,1)$, over $(0,0,1)$ and over $(4,5,2)$?
3. For which points do fewer than six points lie above?
+++ hint
$T^3-e_1T^2+e_2T-e_3$.
+++
1. There are always $x,y,z$ with these values, and they are determined up to their order. They are the roots of $T^3-e_1T^2+e_2T-e_3$. So this is the theorem that a complex polynomial of degree $3$ is a product of three linear factors, for this example.

2. $(T-1)^3$ gives one point $(1,1,1)$. $T^3=1$ has three different roots, so there are six points. $T^3-4T^2+5T-2=(T-1)^2(T-2)$ gives three.

3. For those whose polynomial has a multiple root. If exactly two roots are equal, there are three points, and if all are equal, one.
:::
