---
id: dev.nt.remainders.warning.never-fifty
title: How many solutions must an equation have modulo $p$?
status: draft
commission: the reading "how-many-solutions-must-there" of the inquiry "remainders" in docs/proposals/levels/designs/remainders.yaml
mathematics: dev.nt.remainders.warning.never-fifty/mathematics.yaml
assumes: []
raised: 2026-12-29
mathematics-changed: yes
---

Choose the ten coefficients of a polynomial of degree at most two in three unknowns as you like, and count its zeros modulo $7$. There are $7^3 = 343$ points $(x, y, z)$ to try. For

$$x^2 + y^2 + z^2 + xy + 3x + 5$$

there are $42$ zeros. With other coefficients there may be $49$, as for $x^2 + yz$, or $56$, as for $x^2 + yz - 1$, or none, as for $x^2 - 3$. You will never get $50$. The number is always a multiple of $7$.

::live nt-remainders/own-count

Something seems to put the solutions into bundles of seven. [Where are the bundles?][^layers] For the polynomial above the layers $x = 0, 1, \dots, 6$ contain $8, 1, 1, 8, 8, 8, 8$ zeros. None of these numbers is a multiple of $7$. Only their sum is.

[^layers]: ![layers]
  The zeros of $x^2 + y^2 + z^2 + xy + 3x + 5$ modulo $7$. Each square is one layer, from $x = 0$ to $x = 6$.

:::write guess line
Would you expect the same for two unknowns? For degree three?
:::

For $x^2 + y^2 + z^2 = 0$ there are honest bundles. If $(x, y, z)$ is a solution other than $(0, 0, 0)$, then $(cx, cy, cz)$ for $c = 1, \dots, 6$ are six different solutions. But such a bundle has $6$ members and not $7$, the solution $(0, 0, 0)$ stands alone, and with a constant term in the equation the bundles fall apart. We shall not find the bundles. We shall count without them.

## A polynomial that counts

From now on $p$ is always a prime. How can one count with polynomials? One needs a function that is $1$ at each solution and $0$ at all other points. Then the sum of its values is the number of solutions. If one calculates modulo $7$, one gets this number modulo $7$, and that is what we want to know.

:::pause
Let $f$ be a polynomial modulo $p$. Make from $f$ a polynomial that has the value $1$ where $f$ is $0$, and the value $0$ elsewhere. Use Fermat's theorem.
+++
$1 - f^{p-1}$. Where $f$ has a value $c \ne 0$, we have $c^{p-1} = 1$, so the difference is $0$. Where $f$ is $0$, it is $1$.
:::

So the number $N$ of zeros, taken modulo $p$, is the sum of all values of $1 - f^{p-1}$. We try it in a small case, $f = x^2 + yz$ modulo $3$. Multiplied out,

$$\begin{aligned}1 - f^2 &= 1 - x^4 - 2x^2yz - y^2z^2 \\ &= 1 - x^4 + x^2yz - y^2z^2 .\end{aligned}$$

Four terms, and each of them has to be added over all $27$ points. Take $x^2yz$. For each $x$ and $y$ the third coordinate runs through $0, 1, 2$, and

$$\sum_{x, y, z} x^2yz = \left( \sum_x x^2 \right) \left( \sum_y y \right) \left( \sum_z z \right) .$$

[The sum over all points is a product of three small sums.][^product] Now it is enough if one of the three is $0$. And we know [when the sum of all $k$-th powers is $0$](/read/dev.nt.remainders.no-permutation.seven-against-three): always, unless $k$ is a positive multiple of $p - 1$, here of $2$.

[^product]: *Why a product?* Multiply out the right side. Each point $(x, y, z)$ gives exactly one term.

:::pause
The sum of each of the four terms over all points is a product of three small sums. Find for each term a small sum that is $0$.
+++
In $x^2yz$ the sum over $y$ is $0 + 1 + 2 = 0$. In $x^4$ the unknown $y$ does not appear. So one adds $1$ for each of the three $y$, and this is $3 = 0$. The same holds for the constant $1$. In $y^2z^2$ the unknown $x$ does not appear. So all four sums are $0$, and $N$ is a multiple of $3$. (It is $9$.)
:::

## Too few exponents to go round

Was this luck? Let $f$ be any polynomial of degree $d$ in $n$ unknowns. The degree of a term is the sum of its exponents, the degree of $f$ is the highest that occurs, and the polynomial $0$ gets the degree $0$. The degree of $1 - f^{p-1}$ is at most $d(p-1)$. Take one of its terms $x_1^{k_1} \cdots x_n^{k_n}$. When is the sum over all points *not* $0$? Only if no factor vanishes, so every $k_i$ must be a positive multiple of $p - 1$, and therefore at least $p - 1$. For this the term needs a degree of at least $n(p-1)$.

But if $d < n$, the degree is smaller than that. *There are not enough exponents for all unknowns.* In each term [some unknown goes short][^short], and its sum is $0$. So everything is $0$.

[^short]: ![short]
  Three boxes for the exponents modulo $7$. Each box needs $6$ to be full. If $f$ has degree two, the exponents in a term of $1 - f^6$ add up to at most $12$. This is enough for two full boxes at most.

With several equations $f_1 = \cdots = f_r = 0$ one takes the product of all $1 - f_i^{p-1}$. It is $1$ exactly at the common solutions, and its degree is at most $(p-1)$ times the sum of the degrees.

:::atom nt.modular.warning-count | The number of common zeros is divisible by $p$
Let $f_1, \dots, f_r$ be polynomials in $n$ unknowns modulo a prime $p$, and let the sum of their degrees be smaller than $n$. Then the number of their common zeros is divisible by $p$.
:::

This is a theorem of Ewald Warning from 1935. [Over any finite field][^q] the proof is the same.

[^q]: *Over a field with $q$ elements* take $q - 1$ for $p - 1$. The sums are again $0$. If $q$ is a power of the prime $p$, this shows that the number is divisible by $p$.

:::pause no
There are $p^3$ points in space and only $p$ values. So must every polynomial of degree two in three unknowns have a zero?
+++
No. Take $x^2 - 3$ modulo $7$, read as a polynomial in $x, y, z$. The squares are $0, 1, 2, 4$, so there is no zero at all. And $0$ is a multiple of $7$. The theorem does not give a first solution.
:::

::drills counting

## Known one, there is another

But if *one* solution is known, the theorem becomes strong. The number cannot be $1$, for $1$ is no multiple of $p$. An equation without a constant term has the solution $(0, \dots, 0)$.

:::atom nt.modular.chevalley-warning | A zero other than the obvious one
Let $f_1, \dots, f_r$ be polynomials without constant terms in $n$ unknowns modulo a prime $p$, and let the sum of their degrees be smaller than $n$. Then they have a common zero other than $(0, \dots, 0)$.
:::

There are even [at least $p - 1$ others][^cloud]. So $x^2 + y^2 + z^2 \equiv 0 \pmod p$ has a solution other than zero for *every* prime $p$, and the count does not tell us where it lies. (For $p = 3$ the picture shows all eight.) Claude Chevalley proved the general theorem above, that there is another common zero, and [in another way][^reduced]. So his result and the count together are called the *Chevalley–Warning theorem*.

[^cloud]: ![cloud]
  Modulo $3$. In the plane $x^2 + y^2$ is $0$ only at the origin. In space, drawn in three layers, $x^2 + y^2 + z^2$ has nine zeros.

[^reduced]: *Chevalley's way,* first for one equation $f = 0$ of degree smaller than $n$. Suppose $0$ were the only zero. Then $1 - f^{p-1}$ would be $1$ at one point and $0$ elsewhere. Now replace $x_i^p$ by $x_i$ as long as one can. No value changes, and the degree does not grow. A function comes from only one polynomial with all exponents smaller than $p$, and for this function it is the product of all $1 - x_i^{p-1}$. It has the degree $n(p-1)$, and this is too much. For several equations take the product of all $1 - f_i^{p-1}$ in the place of $1 - f^{p-1}$. [A comparison](/atom/nt.modular.chevalley-warning.comparison)

:::recall guess
Three unknowns are enough for degree two, and four for degree three.
:::

::drills another

## As many unknowns as the degree

Is the condition only there because our proof needs it? Take as many unknowns as the degree says.

For degree two and $p = 3$ look at $x^2 + y^2$. The squares are $0$ and $1$, so the sum is $0$ only for $x = y = 0$. One zero. The theorem fails at once.

Where does this example come from? It is $(x + iy)(x - iy)$, the norm of a complex number. [Norms are multiplicative](/read/dev.nt.whole.norm.what-ordinary-integers-know), and one can understand them as determinants: to multiply by $a$ is a linear map, and if $a$ has an inverse, its determinant is not $0$. So we want a field that is larger than $\mathbb{Z}/p$, and we multiply in it.

Take $p = 7$ and degree three. The cubes modulo $7$ are $0, 1, -1$, so $X^3 - 2$ has no root. If a polynomial of degree three over a field is a product of two of smaller degree, one of them has degree one, and so there is a root. So $X^3 - 2$ is irreducible. Therefore [the residues modulo $X^3 - 2$ form a field][^adjoin]. Its elements are $a = x + y\theta + z\theta^2$ with $\theta^3 = 2$. Multiply $a$ by $1$, by $\theta$ and by $\theta^2$:

$$\begin{aligned}a &= x + y\theta + z\theta^2, \\ a\theta &= 2z + x\theta + y\theta^2, \\ a\theta^2 &= 2y + 2z\theta + x\theta^2 .\end{aligned}$$

[^adjoin]: [To force an equation to have a root](/read/dev.ring.quotient.kill.adjoin-root) one calculates with polynomials and treats $X^3 - 2$ as $0$.

The determinant of these coefficients is

$$x^3 + 2y^3 + 4z^3 - 6xyz .$$

:::pause
Why has this polynomial no zero modulo $7$ except $(0, 0, 0)$?
+++
If $(x, y, z) \ne (0, 0, 0)$, then $a \ne 0$, and in a field $a$ has an inverse. So multiplication by $a$ can be undone, and its determinant is not $0$.
:::

:::atom nt.remainders.norm-form | A form of degree $n$ in $n$ unknowns whose only zero is the origin
For every finite field $K$ and every $n \ge 1$ there is a polynomial over $K$ in $n$ unknowns, with all terms of degree $n$, whose only zero is $(0, \dots, 0)$.
:::

One takes a field that has dimension $n$ over $K$, and the determinant of multiplication. [Such a field exists for every $n$](/atom/nt.remainders.norm-form.proof). So in every degree the condition of the theorem is exact: if there is no constant term, then with one unknown more there is always a zero besides $(0, \dots, 0)$, and with only as many unknowns as the degree there may be none.

::drills norms

What about the bundles of seven? For some equations one can find them. [The map][^shear]

$$(x, y, z) \mapsto (x + y,\; y,\; z - 2x - y)$$

does not change $x^2 + yz$. But for an equation of small degree in general nobody hands us such a map, and the theorem holds all the same. The proof never saw a bundle. It saw only that the degree is small.

[^shear]: $(x + y)^2 + y(z - 2x - y) = x^2 + yz$. The map leaves $y$ fixed. If $y \ne 0$, the first coordinate runs through all classes when the map is repeated, and it is back after $p$ steps. Then the whole point is back too, for a zero with this $y$ has $z = -\frac{x^2}y$. So these zeros go in rounds of $p$. The zeros with $y = 0$ have $x = 0$, and there are $p$ of them.

:::write whole-proof proof | Counting without finding, with nothing in front of you
Let $f$ be a polynomial of degree $d$ in $n > d$ unknowns modulo a prime $p$. Prove that the number of its zeros is divisible by $p$. You may use that the sum of $x^k$ over all classes $x$ is $0$ for $0 \le k < p - 1$, with $0^0 = 1$.
+++ hint
Which polynomial has the value $1$ at the zeros and $0$ elsewhere?
+++ hint
Take a single term of it, and add its values over all points.
+++
Let $P = 1 - f^{p-1}$. If $f(x) = 0$, then $P(x) = 1$. If $f(x) \ne 0$, then $f(x)^{p-1} = 1$ and $P(x) = 0$. So the number $N$ of zeros, taken modulo $p$, is the sum of all values of $P$.

The degree of $P$ is at most $d(p-1) < n(p-1)$. Let $x_1^{k_1} \cdots x_n^{k_n}$ be one of its terms. The sum of its values over all points is the product of the sums $\sum_x x^{k_i}$ for $i = 1, \dots, n$. If all $k_i$ were at least $p - 1$, the degree would be at least $n(p-1)$. So some $k_i < p - 1$, and this factor is $0$. So each term contributes $0$, and $N \equiv 0 \pmod p$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- To count modulo $p$, make a polynomial that is $1$ at what you count and $0$ elsewhere, and add its values. For the common zeros of $f_1, \dots, f_r$ Fermat's theorem gives one, the product of all $1 - f_i^{p-1}$.
- Write a term as a product with one factor for each unknown, and take $1$ as the factor of an unknown that does not occur. Then its sum over all points is the product of the $n$ sums, one for each unknown. If one of these sums is $0$, all is $0$. For an unknown that does not occur the sum is $p$, so it is $0$ modulo $p$.
- Modulo a prime $p$: if the degrees add up to less than the number of unknowns, the number of solutions is a multiple of $p$. This does not say that there is one.
- One known solution then brings at least $p - 1$ others, and nobody has to find them.
- An example that shows a condition to be needed often comes from a structure. Here it is a larger field, in which every element except $0$ has an inverse.
:::

## Problems

::problem x.nt.modular.two-squares-mod-p

:::write three-from-each proof | A network inside a network
Some towns are joined by roads. Two towns may be joined by several roads, but no road leads from a town to itself. No town has more than $5$ roads, and there are more than twice as many roads as towns. Show that one can close some of the roads, but not all, so that every town has then either no road or exactly three.
+++ hint
Take an unknown for each road, modulo $3$. The square of an unknown is $0$ or $1$.
+++ hint
For each town where a road ends write one equation of degree two. The other towns have no road anyway.
+++
Let there be $v$ towns and $e > 2v$ roads. Give each road $r$ an unknown $x_r$ modulo $3$. For each town where at least one road ends take the equation

$$\sum x_r^2 = 0 ,$$

where the sum is over the roads that end there. These are at most $v$ equations of degree two without constant term, and the degrees add up to at most $2v < e$. So there is a common solution that is not $0$ everywhere. Keep the roads with $x_r \ne 0$ open, and close the others. At least one road stays open. As $x_r^2 = 1$ for the open roads, the equation of a town says that the number of its open roads is a multiple of $3$. It is at most $5$, so it is $0$ or $3$. And some road is closed. For if all were open, each town would have at most three roads. Each road ends at two towns, so $2e \le 3v$, against $e > 2v$.
:::

:::write cone-and-shifts proof | How far from $p^2$?
Let $p$ be an odd prime and $c$ a class modulo $p$. Count the solutions of $x^2 + yz = c$ exactly. How many are there for $c = 0$, for a square $c \ne 0$, and for a $c$ that is not a square?
+++ hint
Treat $y \ne 0$ and $y = 0$ separately.
+++
If $y \ne 0$, then $x$ is free and $z = \frac{c - x^2}y$ is determined. This gives $(p - 1)p$ solutions. If $y = 0$, then $x^2 = c$ and $z$ is free. This gives $p$ solutions for each root $x$ of $c$. So there are $p^2 - p$ solutions and $p$, $2p$ or $0$ more. In all, there are

- $p^2$ for $c = 0$,
- $p^2 + p$ if $c \ne 0$ is a square,
- $p^2 - p$ if $c$ is not a square.

All three are multiples of $p$, as they must be.
:::
