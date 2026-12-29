---
id: dev.mod.grid.bases.four-and-six
title: Does a subspace still have a basis?
status: draft
commission: the reading "which-rings-keep-bases" of the inquiry "pid-modules" in docs/proposals/levels/designs/pid-modules.yaml
mathematics: dev.mod.grid.bases.four-and-six/mathematics.yaml
assumes: []
raised: 2026-12-29
mathematics-changed: yes
---

Take all sums of multiples of $4$ and of $6$: all numbers $4k + 6l$ with whole $k$ and $l$. Neither of the two generators can be left out, for $6$ is no multiple of $4$, and $4$ is none of $6$. But they are not independent, since

$$3 \cdot 4 - 2 \cdot 6 = 0 .$$

In a vector space this cannot happen. There a generator can be left out as soon as there is a relation, because one can divide by its coefficient. So one goes on until the rest [is a basis](/read/dev.lin.bases.existence.always-a-basis). Here this method is stuck. Nevertheless there is a basis: $4k + 6l$ is always even, and $2 = 6 - 4$. All the sums together are the multiples of $2$.

*We did not choose among the generators. A new one has replaced both.*

Now take the polynomials in two variables $x$ and $y$ with real coefficients, and among them all without a constant term. They are the sums $fx + gy$ with polynomials $f$ and $g$. Again no generator can be left out, and again there is a relation,

$$y \cdot x - x \cdot y = 0 .$$

:::write guess line
Can one polynomial replace both $x$ and $y$ here? Or is there another basis?
:::

## The last coordinate

Let $R$ be a commutative ring with $1 \ne 0$. The place of a subspace is taken by a [*submodule*][^submodule] $N$ of $R^n$. We ask when $N$ has a [basis](/read/dev.mod.free.basis.exactly-one-way), that is, elements such that every element of $N$ is a combination of them in exactly one way.

[^submodule]: A subset that contains $0$, and with two elements their sum, and with each element all its multiples by elements of $R$. A submodule of $R^1 = R$ is an ideal.

Begin with integers and two coordinates. Let $N$ be all sums of multiples of $(3, 2)$, $(1, 4)$ and $(5, 6)$. Which elements should a basis contain? Look only at the *second* coordinates of all elements of $N$. These are the sums of multiples of $2$, $4$ and $6$, so all even numbers. Take one element of $N$ whose second coordinate is $2$, say $y = (3, 2)$. Then for every $x$ in $N$ a multiple of $y$ has the same second coordinate as $x$. Subtract it, and a point on the horizontal axis is left.

:::pause
Which points $(k, 0)$ belong to $N$? Subtract multiples of $(3, 2)$ from $(1, 4)$ and from $(5, 6)$.
+++
$(1, 4) - 2 \cdot (3, 2) = (-5, 0)$ and $(5, 6) - 3 \cdot (3, 2) = (-4, 0)$. Their difference is $(-1, 0)$. So all points $(k, 0)$ belong to $N$.
:::

So $N$ has the basis $(1, 0), (3, 2)$. [One vector for each coordinate][^rows], and none of the three generators had to be a member, although one is.

[^rows]: ![rows]
  The points of $N$ lie in rows. The lowest row above the axis has the height $2$. One point in it, together with the first point on the axis, gives all the others.

In the picture you can choose the generators.

::live mod-grid/lowest

What did we need? The second coordinates formed an ideal, and this ideal had one generator. This is what a [principal ideal domain](/read/dev.ring.factors.pid-unique.two-halves) gives us for every ideal. So let $R$ be one, and let $N$ be a submodule of $R^n$. The last coordinates of the elements of $N$ form an ideal $(a)$.

:::pause
Let $a \ne 0$, and let $y$ in $N$ have the last coordinate $a$. Let $N_0$ be the set of all elements of $N$ whose last coordinate is $0$. Show that a basis of $N_0$ together with $y$ is a basis of $N$. What if $a = 0$?
+++
Let $x$ be in $N$. Its last coordinate is $ra$ with some $r$, and $x - ry$ lies in $N_0$. So $x$ is a combination. And if $x_0 + ry = 0$ with $x_0$ in $N_0$, then the last coordinate says $ra = 0$, so $r = 0$, since there are no zero divisors, and $x_0 = 0$. If $a = 0$, then $N = N_0$, and no new element is needed.
:::

$N_0$ has one coordinate less that counts, and we can go on with it. After $n$ steps nothing is left.

:::atom mod.pid.submodule-free | A basis for every submodule
Let $R$ be a principal ideal domain. Every submodule of $R^n$ has a basis with at most $n$ elements.
:::

For each coordinate we needed one generator of one ideal, and that no $r \ne 0$ kills it.

There is a difference to vector spaces that remains. In $\mathbb{Z}^1$ the submodule of the even numbers has a basis with one element, as many as $\mathbb{Z}$ has. It is not everything. *A proper submodule may have as many basis elements as the whole.* So one cannot find that $N$ is everything by counting, and in general a basis of $N$ cannot be completed to a basis of $R^n$.

::drills rows

## Which rings allow this?

Back to the polynomials in two variables. Two generators $x$ and $y$ satisfied $y \cdot x - x \cdot y = 0$. Is this bad luck with these two?

:::pause
Let $I$ be an ideal of a commutative ring with $1 \ne 0$, and let $e$ and $f$ be two different elements of $I$. Find a relation between them. Can they both belong to a basis of $I$?
+++
$f \cdot e - e \cdot f = 0$. The coefficients are $f$ and $-e$. If $e$ and $f$ belonged to a basis, both coefficients would be $0$. But $0$ belongs to no basis, because $1 \cdot 0 = 0$ is a relation.
:::

So a basis of an ideal never has two elements. *An ideal has a basis only if one element generates it.* For in an ideal every element is at the same time a vector and a scalar, and the two may change their places.

Would one polynomial $h$ generate all polynomials without a constant term? It would divide $x$ and $y$. A polynomial that divides $x$ does not contain $y$, and one that divides $y$ does not contain $x$. So $h$ would be a constant other than $0$, and it would have to be without a constant term. There is no such $h$, and the ideal has no basis.

[This decides the question][^two] for every ring.

[^two]: ![two]
  Above, one number replaces two. Below, nothing in the ideal divides both $x$ and $y$, and any two elements depend on each other.

:::atom mod.grid.bases | Exactly the principal ideal domains
Let $R$ be a commutative ring with $1 \ne 0$. The following are equivalent.

(a) $R$ is a principal ideal domain.

(b) For every $n \ge 0$ every submodule of $R^n$ has a basis.

(c) Every ideal of $R$ has a basis.
:::

We know that (a) leads to (b). The ideals are the submodules of $R^1$, so (c) is contained in (b). From (c) to (a) only one point is missing.

:::pause
Assume (c). Every ideal has one generator, as we have seen. Why has $R$ no zero divisors? Take $a \ne 0$ with $ra = 0$, and look at the ideal of all multiples of $a$.
+++
It is not $0$, so it has a basis, and this has exactly one element $c$. We can write $c = sa$. Then $rc = s(ra) = 0$. As $c$ belongs to a basis, $r = 0$.
:::

The question sounded like linear algebra, and the answer is about divisibility. The integers qualify, and so do the polynomials in *one* variable over a field. With a second variable the bases are lost.

::drills ideals

## Without coordinates

A module need not lie in some $R^n$. When does it have a basis?

In a vector space $ax = 0$ is possible only for $a = 0$ or $x = 0$. In a module this may fail: in $\mathbb{Z}/6$ we have $2 \cdot 3 = 0$. An element $x$ of a module over an integral domain is called a *torsion element* if $ax = 0$ for some $a \ne 0$. Over an integral domain a module with a basis has no torsion element except $0$, because $ax = 0$ holds in each coordinate. Is it enough if there is no torsion?

Let $R$ be a principal ideal domain, and let $M$ be generated by finitely many elements $x_1, \dots, x_n$, without torsion elements other than $0$. Choose among the generators as many independent ones as possible, say $x_1, \dots, x_r$. In a vector space they would generate everything. Here the numbers $4$ and $6$ show that they need not. But they generate *almost* everything.

:::pause
Let $i > r$. Why is there an $a_i \ne 0$ such that $a_ix_i$ is a combination of $x_1, \dots, x_r$?
+++
$x_1, \dots, x_r, x_i$ are no longer independent, so there is a relation with coefficients that are not all $0$. The coefficient of $x_i$ in it is not $0$, for otherwise $x_1, \dots, x_r$ would satisfy a relation. Take it as $a_i$, and bring the rest to the other side.
:::

Let $a$ be the product of these $a_i$, and let $F$ be the module that $x_1, \dots, x_r$ generate. It has a basis, and $aM$ lies in $F$. Now multiply all of $M$ by $a$. This is linear, and since there is no torsion, different elements stay different. So $M$ has [a copy inside $F$][^shrink], and there we know the answer.

[^shrink]: ![shrink]
  The fractions with denominator $1$, $2$ or $3$ and their sums. Six times each of them is an integer.

:::atom mod.pid.torsion-free | Without torsion there is a basis
Let $R$ be a principal ideal domain, and let $M$ be a finitely generated $R$-module in which $ax = 0$ holds only for $a = 0$ or $x = 0$. Then $M$ has a finite basis.
:::

:::pause
The rational numbers are a module over $\mathbb{Z}$ without torsion. Any two of them satisfy a relation, for if $\frac pq$ and $\frac rs$ are not $0$, then $(qr) \cdot \frac pq = (ps) \cdot \frac rs$. Has $\mathbb{Q}$ a basis?
+++
A basis could have only one element $c$. But $\frac c2$ is no whole multiple of $c$. So there is none. Of course $\mathbb{Q}$ is not finitely generated: each generator has a multiple that is whole, but no single number $a \ne 0$ makes all fractions whole.
:::

So again the principal ideal domains behave like fields. Is this theorem, too, only true for them?

:::atom mod.pid.false-domain | Does it hold over other domains?
Let $R$ be a commutative ring without zero divisors. Then every finitely generated $R$-module without torsion is free.
:::

This is false, and we know a counterexample. The polynomials in $x$ and $y$ without a constant term have two generators and no torsion, and they have no basis.

But we do not get back to the principal ideal domains in this way. A finitely generated module without torsion [lies in some $R^n$][^leaf], and if we go through its coordinates as before, we only meet ideals with finitely many generators. So it is enough if each of *these* has one generator. There are domains with this property in which some other ideals need infinitely many.

[^leaf]: This is what the common multiple $a$ showed, and it did not use the ideals of $R$. In detail: [What is true](/atom/mod.pid.false-domain.witness). A domain of this kind is made of sines: [Which domains have elements that never finish factoring?](/read/dev.ring.circle.halves.nothing-is-last)

:::recall guess
No basis of an ideal has two elements, and one polynomial that generates this ideal would divide both $x$ and $y$. So there is no basis at all.
:::

:::write whole-proof proof | One coordinate at a time
Prove without looking back:

(a) Over a principal ideal domain $R$ every submodule of $R^n$ has a basis with at most $n$ elements.

(b) If every ideal of a commutative ring $R$ with $1 \ne 0$ has a basis, then every ideal is generated by one element.
+++ hint
(a) Induction on $n$. What do the last coordinates form? (b) Two elements of an ideal can be multiplied by each other.
+++
(a) For $n = 0$ the empty set is a basis. Let $n \ge 1$, and let $N$ be a submodule of $R^n$. The last coordinates of its elements form an ideal, which has a generator $a$. The elements with last coordinate $0$ form a submodule $N_0$, which lies in a copy of $R^{n-1}$. So it has a basis with at most $n - 1$ elements. If $a = 0$, then $N = N_0$. If $a \ne 0$, choose $y$ in $N$ with the last coordinate $a$. For $x$ in $N$ the last coordinate is $ra$ with some $r$ in $R$, and $x - ry$ lies in $N_0$. If $x_0 + ry = 0$ with $x_0$ in $N_0$, then $ra = 0$, so $r = 0$ and $x_0 = 0$. So the basis of $N_0$ and $y$ together are a basis of $N$.

(b) Let $e$ and $f$ be different elements of a basis of an ideal. Then $f \cdot e + (-e) \cdot f = 0$, so $f = 0$ and $e = 0$, although they are different. So a basis has at most one element, and this generates the ideal. If the basis is empty, the ideal is $0$ and is generated by $0$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- If you cannot divide, do not choose a basis among generators. Make new elements, with one coordinate after the other.
- Over a principal ideal domain each submodule of $R^n$ has a basis with at most $n$ elements. It may have $n$ elements and still not be everything.
- Two elements of an ideal always depend on each other, $f \cdot e = e \cdot f$. So an ideal with a basis has a single generator, and nothing but $0$ may kill it. So among the commutative rings with $1 \ne 0$ the theorem holds only for principal ideal domains.
- A finitely generated module without torsion over a principal ideal domain has a basis. The rational numbers show that "finitely generated" is needed.
:::

## Problems

:::write solutions-of-one-equation proof | The solutions of one equation
(a) Find a basis of all $(x, y, z)$ in $\mathbb{Z}^3$ with $6x + 10y + 15z = 0$.

(b) Can your basis be completed by one vector to a basis of $\mathbb{Z}^3$?
+++ hint
(a) Which numbers occur as $z$? (b) Which value of $6x + 10y + 15z$ should the third vector have?
+++
(a) $15z = -(6x + 10y)$ is even, so $z$ is even. The solution $(0, 3, -2)$ has $z = -2$. So each solution is a multiple of it plus a solution with $z = 0$. For $z = 0$ we have $3x = -5y$, so $(x, y) = k(5, -3)$. So $(5, -3, 0)$ and $(0, 3, -2)$ generate all solutions, and they are independent, as one sees from the first and the last coordinate.

(b) Yes. The vector $v = (1, 1, -1)$ has the value $6 + 10 - 15 = 1$. If $w$ is any vector and $c$ its value, then $w - cv$ is a solution, so a combination of the two. And if a combination of the three is $0$, its value is the coefficient of $v$, so this is $0$, and then the others are $0$ too.
:::

:::write three-ideals proof | Ideals without a basis
Find an ideal without a basis in each of these rings.

(a) $\mathbb{Z}/6$

(b) $\mathbb{Z}[X]$, the polynomials with integer coefficients

(c) $\mathbb{Z}[\sqrt{-5}]$, the numbers $a + b\sqrt{-5}$ with whole $a$ and $b$
+++ hint
In (c) take the ideal of $2$ and $1 + \sqrt{-5}$, and use the norm $a^2 + 5b^2$, which is multiplicative.
+++
(a) The ideal $\{0, 3\}$. Its only element other than $0$ is $3$, and $2 \cdot 3 = 0$, although $2 \ne 0$. So $3$ is in no basis, and without it one gets only $0$.

(b) The ideal of all polynomials with an even constant term, generated by $2$ and $X$. A basis would have one element $c$. It divides $2$, so it is an integer, and it divides $X$, so it is $1$ or $-1$. But $1$ does not have an even constant term.

(c) The ideal generated by $2$ and $1 + \sqrt{-5}$. It consists of the $a + b\sqrt{-5}$ for which $a - b$ is even: this holds for the products of $1$ and of $\sqrt{-5}$ with the two generators, and conversely $a + b\sqrt{-5} = \frac{a-b}2 \cdot 2 + b(1 + \sqrt{-5})$. So $1$ is not in it. A single generator $c$ would divide $2$ and $1 + \sqrt{-5}$, so its norm would divide $4$ and $6$. It would be $1$ or $2$. But $a^2 + 5b^2 = 2$ has no whole solution, and with the norm $1$ we would have $c = 1$ or $c = -1$. So the ideal has no basis.
:::

:::write which-fractions proof | Which groups of fractions have a basis?
Let $M$ be a subgroup of $\mathbb{Q}$, considered as a module over $\mathbb{Z}$.

(a) Show that $M$ has a basis if and only if there is an integer $a \ge 1$ such that $ax$ is whole for all $x$ in $M$.

(b) Has the group of all sums of the numbers $\frac12, \frac13, \frac15, \frac17, \dots$, one for each prime number, and their multiples a basis?
+++
(a) Any two fractions other than $0$ satisfy a relation, so a basis has at most one element. If it is $\frac pq$ with $q \ge 1$, then $q$ makes all elements of $M$ whole. If the basis is empty, take $a = 1$. Conversely let $ax$ be whole for all $x$ in $M$. Then $x \mapsto ax$ is a linear bijection from $M$ to a submodule of $\mathbb{Z}$, and this has a basis.

(b) No. If $\frac ap$ is whole, then $p$ divides $a$. No integer $a \ge 1$ is divisible by all prime numbers, since there are infinitely many. By the way, no element of this group other than $0$ can be halved without end: only finitely many prime numbers, each at most once, appear in a denominator.
:::
