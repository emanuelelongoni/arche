---
id: dev.top.coverings.equivalence.two-lists
title: What do coverings, field extensions and actions have in common?
status: draft
commission: the reading "what-coverings-field-extensions-actions" of the inquiry "coverings" in docs/proposals/levels
mathematics: dev.top.coverings.equivalence.two-lists/mathematics.yaml
raised: 2026-12-29
mathematics-changed: yes
assumes: []
---

Let $w = u^3 + \frac1{u^3}$. We make two lists.

*Fields.* Take all fractions of polynomials in $u$ with complex coefficients. Among them are the functions of $w$ alone. In between lie the functions of $u^3$, and those of $u + \frac1u$.

*Spaces.* Over the plane of $w$ without $2$ and $-2$ lies the plane of $u$ without seven points, [with six sheets](/read/dev.top.sheets.closure.all-lists). In between lie the plane of $v = u^3$ and that of $z = u + \frac1u$, each without some points.

:::write guess line | Complete the lists
Are there more fields in between? Are there more spaces? (A space in between is here a covering of the plane of $w$ without $2$ and $-2$, together with a continuous map from the plane of $u$ onto it, so that both maps in turn lead from $u$ to $w$. Two of them count as the same if a homeomorphism between them respects the maps from the plane of $u$ and to the plane of $w$.) Which of the two lists would you trust yourself to complete?
:::

## The six fields

Let $\omega = e^{2\pi i/3}$. The six substitutions $u \mapsto \omega^k u$ and $u \mapsto \frac{\omega^k}u$ do not change $w$. They form a group $G$. For each subgroup $H$ of $G$ we can take the functions that $H$ does not change. *They form a field, and it lies between the two.*

:::pause
Which functions are left as they are by the subgroup that $u \mapsto \omega u$ generates? Which by the one that $u \mapsto \frac1u$ generates?
+++
In the first case $u^3$ and all fractions in $u^3$. In the second case $u + \frac1u$ and all fractions in it. That there are no others follows from the degrees: over the field that $H$ fixes, the whole field [has the degree $|H|$](/atom/fld.galois.artin).
:::

The group $G$ is a copy of the group of all shuffles of three things. It has six subgroups. And there are no other fields in between. This is a theorem.

:::atom fld.galois.correspondence | Subgroups and fields in between
Let $L/K$ be a finite Galois extension with the group $G$. The maps
$$\begin{aligned} H &\mapsto L^H, \\ M &\mapsto \{\sigma \in G : \sigma = 1 \text{ on } M\} \end{aligned}$$
are bijections, inverse to each other, between the subgroups $H$ of $G$ and the fields $M$ with $K \subseteq M \subseteq L$. They reverse inclusions, and $[L : L^H] = |H|$.
:::

## The six spaces

The same six maps move the plane of $u$ without $0$ and the six numbers with $u^6 = 1$. For each subgroup $H$ we can glue the points that $H$ exchanges. *This gives a space, and it lies between the two.*

:::pause
Why is there no other space in between? Let $q$ be a covering of the plane of $w$ without $\pm 2$ by $M$, and let $s$ be a continuous map from the space of the $u$ onto $M$ with $q(s(u)) = u^3 + \frac1{u^3}$. When do two points $u$ and $u'$ go to the same point of $M$?
+++
If $s(u) = s(u')$, then $q(s(u)) = q(s(u'))$, so $u$ and $u'$ lie over the same $w$. So $u' = \varphi(u)$ for one of the six maps $\varphi$. Now $s$ and $s \circ \varphi$ are lifts of the same map, and they agree at $u$. *So they are equal.* So the $\varphi$ with $s \circ \varphi = s$ form a subgroup $H$, and $s$ glues exactly the points that $H$ exchanges.
:::

:::atom top.sheets.six-fields | Six fields and six coverings
Let $G$ be the group of the six substitutions, $L = \mathbb C(u)$ and $K = \mathbb C(w)$.

(a) $L/K$ is a Galois extension with the group $G$. There are exactly six fields between $K$ and $L$, one for each subgroup $H$ of $G$.

(b) For each $H$ the space of orbits of $H$ covers the plane of $w$ without $\pm 2$, and its number of sheets is the degree of $L^H$ over $K$.

(c) Let $q$ be a covering of the plane of $w$ without $\pm 2$ by $M$, and $s$ a continuous map from the space of the $u$ onto $M$ with $q(s(u)) = w$. Then $M$ with these two maps belongs in this way to exactly one $H$.
:::

So [the two lists][^lists] have six rows each, and they fit together line by line.

[^lists]: ![lists]
  Six subgroups, six fields and six coverings. The layers show the degree and the number of sheets.

| subgroup | field | space | degree, sheets |
|---|---|---|---|
| only the identity | $\mathbb C(u)$ | plane of $u$ | $6$ |
| $u, \ \frac1u$ | $\mathbb C(u + \frac1u)$ | plane of $z$ | $3$ |
| $u, \ \frac\omega u$ | $\mathbb C(\omega u + \frac1{\omega u})$ | plane of $z$ | $3$ |
| $u, \ \frac{\omega^2}u$ | $\mathbb C(\omega^2 u + \frac1{\omega^2 u})$ | plane of $z$ | $3$ |
| $u, \ \omega u, \ \omega^2 u$ | $\mathbb C(u^3)$ | plane of $v$ | $2$ |
| all six | $\mathbb C(w)$ | plane of $w$ | $1$ |

::live top-coverings/two-lists

:::note
*Three rows look alike.* The three subgroups with two elements are conjugate. The three fields are different, but a substitution carries one to the other. The three spaces are isomorphic as coverings of the plane of $w$, but the plane of $u$ lies over them in three ways. *Both sides treat conjugate subgroups in the same way.*
:::

The row with $u^3$ is the first step of the old formula for the cubic, here for the equation $z^3 - 3z = w$ with $z = u + \frac1u$. To get $v = u^3$ from $w$ one solves $v^2 - wv + 1 = 0$, by a *square root*. To get $u$ from $v$ one takes a *cube root*.

::drills read-the-table

## What stands behind both

On both sides one looks at *a set on which a group acts*.

For coverings it is the set of points over $x$, and the loops act on it. A loop $g$ sends the point $e$ over $x$ to the end of the lift of $g$ that begins at $e$, and one writes $e \cdot g$ for this end. Loops that are homotopic with a fixed base point do the same, so the group of the loops at $x$ acts, the *fundamental group*. This action is called the *monodromy* of the covering. We know that, over a path connected and locally path connected space, [a covering in one piece is determined by a subgroup](/read/dev.top.coverings.classification.twelve-ways), up to conjugation. Now we allow several pieces, and we also look at the maps between coverings.

:::atom top.coverings.equivalence | Coverings are sets with an action of the loops
Let $X$ be path connected and locally path connected, and let every point have a neighbourhood whose loops can be pulled to a point in $X$. Let $x$ be a point of $X$, and let $G$ be the group of loops at $x$.

(a) To each covering belongs the set of the points over $x$ with the action of $G$. This is an equivalence between the category of the coverings of $X$ and that of the sets with an action of $G$ from the right.

(b) Path connected nonempty coverings belong to sets with exactly one orbit. Coverings with $n$ sheets belong to sets with $n$ elements.

(c) The symmetries of a covering correspond to the bijections of the set that can be exchanged with the action of $G$.
:::

[Equivalence](/read/dev.cat.adjunction.equivalence.what-a-computer-misses) means here: each set with an action comes from a covering, and the maps between two coverings over $X$ are exactly the maps between the sets that respect the loops.

:::pause
Let $\varphi$ be a map from the points of $E$ over $x$ to those of $E'$ over $x$. It respects the loops. How do you spread it over the whole space $E$?
+++
*Along paths.* For a point $e$ of $E$ choose a path from $x$ whose lift from some point $e_0$ over $x$ leads to $e$. Follow the same path in $E'$, beginning at $\varphi(e_0)$. Its end is the image of $e$.
:::

:::pause
Why does the result not depend on the path?
+++
Let two paths lead to $e$, from $e_0$ and from $e_1$. Out along the first and back along the second is a loop $g$, and it leads from $e_0$ to $e_1$. *As $\varphi$ respects loops, $g$ leads from $\varphi(e_0)$ to $\varphi(e_1)$.* So in $E'$ the two paths end at the same point as well.
:::

A set with an action [falls into orbits](/read/dev.grp.actions.decomposition-into-orbits.pieces), and [each orbit is a set of cosets](/read/dev.grp.actions.coset-action.every-transitive-action). When do two subgroups give isomorphic actions on their cosets?

:::atom grp.actions.coset-actions-isomorphic-iff-conjugate | The same orbit
Let $H$ and $K$ be subgroups of $G$. The actions of $G$ on the cosets of $H$ and on the cosets of $K$ are isomorphic exactly if $H$ and $K$ are conjugate in $G$.
:::

This is the theorem on coverings and subgroups again, without any space.

:::atom top.coverings.eg-circle-sets | A circle and two touching rings
The loops of a circle form the group $\mathbb Z$. So a covering of the circle is a set with one bijection $\sigma$, the effect of one round. For three sheets there are three coverings up to isomorphism: three circles, a circle that goes twice around together with a single one, and a circle that goes three times around.

For two touching rings a covering is a set with two bijections, and they are not bound by any condition.
:::

## Fields as sets

For fields there is a theorem of the same form. Let $L/K$ be a finite Galois extension with the group $G$. An *algebra* over $K$ is here a commutative ring with identity that is also a vector space over $K$ of finite dimension, such that numbers from $K$ can be moved freely in products. For instance every field between $K$ and $L$ is one, and so is each product of finitely many such fields. The product of no fields counts too. It is the algebra with the one element $0$. It is *split* by $L$ if it becomes $L \times \dots \times L$ when one allows coefficients in $L$. For example $\mathbb C$, as an algebra over $\mathbb R$, consists of all $a + bX$ with $X^2 = -1$. If one allows complex coefficients $a$ and $b$, one gets $\mathbb C \times \mathbb C$, by $a + bX \mapsto (a + bi, \, a - bi)$. So $\mathbb C$ is split by $\mathbb C$.

:::atom fld.descent.split-algebras | Split algebras and finite sets with an action
Let $L/K$ be a finite Galois extension with the group $G$. To an algebra $A$ over $K$ that is split by $L$ belongs the set $X(A)$ of its homomorphisms to $L$ over $K$. The group $G$ acts on it, and $\sigma$ sends $x$ to $\sigma \circ x$. Homomorphisms are to send $1$ to $1$.

(a) $X(A)$ has as many elements as the dimension of $A$, and every finite set with an action of $G$ occurs.

(b) Let $A$ and $B$ both be split by $L$. Then the homomorphisms from $A$ to $B$ over $K$ correspond to the maps from $X(B)$ to $X(A)$ that respect $G$.

(c) $A$ is a field exactly if $X(A)$ has exactly one orbit.
:::

:::pause
Let $K = \mathbb R$ and $L = \mathbb C$. Which algebra belongs to a set of three points of which conjugation exchanges two?
+++
$\mathbb R \times \mathbb C$. The point that stays is the homomorphism $(s, t) \mapsto s$. The other two are $(s, t) \mapsto t$ and $(s, t) \mapsto \overline t$. The dimension is $1 + 2 = 3$.
:::

Now compare. "In one piece" on the one side is "a field" on the other. "Number of sheets" is "dimension". If there is one orbit, "normal" is "normal" too. On both sides it means that the subgroup $H$ of those elements that leave one point in its place is normal. For the fields one sees it so: the subgroup of the field $\sigma(L^H)$ is $\sigma H \sigma^{-1}$. By the theorem on fields in between, all these fields are equal exactly if all these subgroups are. And [each embedding](/atom/fld.embeddings.extend) of $M = L^H$ over $K$ into an algebraic closure of $L$ can be continued to $L$. There it leads to $L$ itself, since $L/K$ is Galois. So the fields $\sigma(M)$ are all the images of $M$ under such embeddings, and that they are all equal means that [$M/K$ is normal](/atom/fld.embeddings.normal).

Mind the directions: *for spaces the arrows keep their direction, and for algebras they turn round.* A homomorphism from $A$ to $B$ makes out of each homomorphism from $B$ to $L$ one from $A$ to $L$.

::drills translate

## Where the likeness ends

It is tempting to go one step further. *Do the loops of a space give all automorphisms of the fields that belong to its coverings?*

Take the plane without $0$. Its loops form the group $\mathbb Z$. On the side of the functions adjoin all roots $z^{1/n}$ to the field $\mathbb C(z)$, chosen so that they fit together: $(z^{1/mn})^m = z^{1/n}$. We call the new field $F$. If one goes $k$ times around $0$, each $z^{1/n}$ is multiplied by $e^{2\pi ik/n}$.

:::pause
An automorphism of $F$ over $\mathbb C(z)$ multiplies each $z^{1/n}$ by an $n$-th root of $1$. Which choices are possible? Are they only the rounds, $e^{2\pi ik/n}$ with one integer $k$ for all $n$?
+++
The choices only have to fit together. For $z^{1/2}, z^{1/4}, z^{1/8}, \dots$ there are two possibilities at each step, once the step before is chosen. So for these roots alone there are uncountably many ways to choose.

Each of them belongs to an automorphism of $F$. Let $z^{1/2^r}$ be multiplied by $e^{2\pi i k_r/2^r}$. For $n = 2^r m$ with $m$ odd there is, modulo $n$, exactly one $k$ with $k \equiv k_r$ modulo $2^r$ and $k \equiv 0$ modulo $m$. Multiply $z^{1/n}$ by $e^{2\pi ik/n}$. This is an automorphism of $\mathbb C(z^{1/n})$. If $n$ divides $N$, the number $k$ for $N$ is equal to the one for $n$ modulo $n$, for it satisfies the same two conditions. As $z^{1/n}$ is a power of $z^{1/N}$, the automorphism for $N$ continues the one for $n$. Any two of the fields $\mathbb C(z^{1/n})$ lie in a third one, for a common multiple, and $F$ is the union of all. So together they give one map of $F$, and the opposite choices give its inverse.

*So there are uncountably many automorphisms*, and $\mathbb Z$ is countable. Each finite step alone looks like some number of rounds. But for all steps together there need not be one integer.
:::

So the two groups are different, and most automorphisms of $F$ come from no loop. Over the plane without $0$ lies also [the plane of logarithms](/read/dev.top.sheets.rotations.belt), by $z \mapsto e^z$, with infinitely many sheets. The new function on it is the logarithm $t$ of $z = e^t$.

:::pause
Why is the logarithm not a root of any polynomial, except the zero polynomial, with coefficients in $\mathbb C(z)$?
+++
Suppose that it is a root of one. Multiply by the denominators. Then there is a polynomial $P(z, T) \ne 0$ in two variables with $P(e^t, t) = 0$ for all $t$. Choose a number $z_0 \ne 0$ at which not all coefficients of $P$ are zero. *All infinitely many $t$ with $e^t = z_0$ are roots of the one polynomial $P(z_0, T)$*, and it is not zero. This is impossible.
:::

More is true: *no algebraic extension of $\mathbb C(z)$ can play the part of this covering.* Its points over one place are infinitely many, but they can be counted, like the integers. For an extension one would count the ways to embed it over $\mathbb C(z)$ into an algebraic closure. For a finite extension there are finitely many. An infinite one contains finite extensions $K_1 \subset K_2 \subset \dots$, each larger than the one before. Let $\Omega$ be an algebraic closure of the extension. All these fields have characteristic $0$, so [each step is separable](/atom/fld.embeddings.perfect). Hence each embedding of $K_i$ into $\Omega$ over $\mathbb C(z)$ [can be continued to $K_{i+1}$ in exactly $[K_{i+1} : K_i]$ ways](/atom/fld.embeddings.count), and these are at least two. Each infinite list of choices gives another embedding of the union of all $K_i$, so there are uncountably many. The field $\Omega$ is algebraic over $\mathbb C(z)$, algebraically closed and of characteristic $0$, so it is a Galois extension of $\mathbb C(z)$. Therefore [each embedding of the union can be continued](/atom/fld.infinite-galois.layers) to an automorphism of $\Omega$, and so it gives an embedding of the whole extension.

So the likeness is between finite coverings and finite extensions. Here too one has to be careful. $\mathbb C(z, \sqrt{z - 1})$ is a finite extension, but its two roots are exchanged on a small round about $1$. One says that it *branches* at $1$. So it belongs to no covering of the plane without $0$. And a finite covering in several pieces belongs not to one field but to a product of fields, one for each piece.

Which parts of all this are theorems?

- Coverings are sets with an action of the loops. This is proved for a path connected and locally path connected space with a chosen point $x$, if every point has a neighbourhood whose loops can be pulled to a point in the space.
- Split algebras are finite sets with an action of the Galois group. This is proved.
- *Directly* between the two sides there is a theorem for the sphere without finitely many points: nonempty finite coverings in one piece belong to the finite extensions of $\mathbb C(w)$ that branch at most at the missing points. For the plane without finitely many points one counts $\infty$ among the missing points. The equation $w = u^2$, for example, branches at $0$ and at $\infty$. It rests on [a hard theorem of Riemann](/atom/fld.parameter.riemann-existence), which we only quote. For our six rows we have checked it by hand.
- A net of wires, taken alone, comes without a field of functions. Sometimes one can borrow one: the net of two touching rings has the same coverings as the plane without two points, because the plane without two points can be pulled together to it.

:::recall guess
Each list has six entries, if one counts the largest and the smallest. Did you find the two that belong to $\omega u + \frac1{\omega u}$ and $\omega^2 u + \frac1{\omega^2 u}$? And which list did you trust?
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Choose a point $x$ of a space. To know a covering it is enough to know the points over $x$, as a set on which the loops at $x$ act. This holds for path connected and locally path connected spaces where every point has a neighbourhood whose loops can be pulled to a point in the space.
- To know a split algebra it is enough to know its homomorphisms to the large field, as a set on which the Galois group acts.
- In one piece, or a field, means one orbit. Such a set is a set of cosets, up to isomorphism, and conjugate subgroups give isomorphic actions.
- For $w = u^3 + \frac1{u^3}$ there are six fields and six spaces, one for each subgroup, with equal degrees.
- With infinitely many sheets the two sides part.
:::

## Problems

:::write cardano proof | One layer of roots is not enough for a cubic
Let $B$ be the plane without $2$ and $-2$, and let $\gamma = a \cdot b \cdot \overline a \cdot \overline b$, where $a$ goes from $0$ once around $2$ on the circle with the centre $2$, and $b$ once around $-2$ on the circle with the centre $-2$. A bar means backwards. The loop $a$ exchanges the roots $0$ and $-\sqrt3$ of $z^3 - 3z = 0$, and $b$ exchanges $0$ and $\sqrt3$.

(a) Let $w \in B$. Solve $z^3 - 3z = w$ with one square root and one cube root.

(b) Follow the three roots along $\gamma$. Where do they end?

(c) Let $n \ge 1$. Let $g$ from $B$ to the plane without $0$ and $h$ from $B \times \mathbb C$ to $\mathbb C$ be continuous. Show that it is impossible that for all $w \in B$ and all $\rho$ with $\rho^n = g(w)$ the number $h(w, \rho)$ is a root of $z^3 - 3z = w$.

(d) Which of the two roots in (a) does not come back along $\gamma$?
+++ hint
For (c), how many turns does $g(\gamma(s))$ make around $0$?
+++
(a) Let $v = \frac{w + \sqrt{w^2 - 4}}2$. Then $v^2 - wv + 1 = 0$, so $v \ne 0$ and $v + \frac1v = w$. Let $u$ be a cube root of $v$. Then $z = u + \frac1u$ is a root, since $z^3 - 3z = u^3 + \frac1{u^3} = w$. The three cube roots give the three roots.

(b) The loops $\overline a$ and $\overline b$ exchange the same roots as $a$ and $b$. We follow $a, b, \overline a, \overline b$:
$$\begin{aligned} \sqrt3 &\to \sqrt3 \to 0 \to -\sqrt3 \to -\sqrt3, \\ -\sqrt3 &\to 0 \to \sqrt3 \to \sqrt3 \to 0, \\ 0 &\to -\sqrt3 \to -\sqrt3 \to 0 \to \sqrt3. \end{aligned}$$
*No root comes back.*

(c) Suppose that there are such $g$ and $h$. The number of turns of $g \circ \gamma$ around $0$ is the sum of the turns along $a$, $b$, $\overline a$ and $\overline b$. The first and the third cancel, and so do the second and the fourth. So it is $0$. So $g \circ \gamma$ has a continuous $n$-th root $\rho(s)$ with $\rho(1) = \rho(0)$. Then $z(s) = h(\gamma(s), \rho(s))$ is continuous, it is a root for $w = \gamma(s)$ at each time, and $z(1) = z(0)$. So a root comes back along $\gamma$, against (b).

(d) *The cube root.* The function $w^2 - 4$ has no zero in $B$, and along $\gamma$ it makes $0$ turns, by the same argument. So its square root comes back, and with it $v$. If $u$ came back too, so would $z = u + \frac1u$, against (b).
:::

:::write one-root proof | The two lists for one root
Let $n \ge 1$ and $w = u^n$. Let $C$ be the group of the $n$ substitutions $u \mapsto \zeta u$ with $\zeta^n = 1$.

(a) Find all fields between $\mathbb C(w)$ and $\mathbb C(u)$, with their degrees over $\mathbb C(w)$.

(b) Find all path connected coverings $M$ between the plane of $u$ without $0$ and the plane of $w$ without $0$, with their numbers of sheets.

(c) How many rows have the two lists for $n = 12$? Why do no two rows look alike here, unlike in the table with six rows?
+++ hint
The group $C$ is cyclic.
+++
$C$ is cyclic with $n$ elements. So for each divisor $d$ of $n$ it has exactly one subgroup with $d$ elements, $C_d$, the $\zeta$ with $\zeta^d = 1$.

(a) The $n$ substitutions are different automorphisms, and they fix $w$. The element $u$ is a root of $T^n - w$, so $\mathbb C(u)$ has at most the degree $n$ over $\mathbb C(w)$. So the field fixed by $C$ is $\mathbb C(w)$, and we have a Galois extension with the group $C$. The fields in between belong to the $C_d$. The field of $C_d$ contains $u^d$, and $\mathbb C(u)$ has at most the degree $d$ over $\mathbb C(u^d)$. So it is $\mathbb C(u^d)$, *with the degree $\frac nd$ over $\mathbb C(w)$*.

(b) The map $u \mapsto u^n$ is a covering, and $C$ leads from each point over $w$ to each other one. As above, each $M$ belongs to one subgroup $C_d$. The map $u \mapsto u^d$ glues exactly the points that $C_d$ exchanges. So $M$ is the plane of $v = u^d$ without $0$, with the map $v \mapsto v^{n/d}$, *which has $\frac nd$ sheets*.

(c) The number $12$ has the divisors $1, 2, 3, 4, 6, 12$, so there are six rows. The group is commutative, so no two different subgroups are conjugate. And no two rows have the same degree.
:::

:::write memory proof | From memory
Let $p$ and $p'$ be coverings of $X$ by $E$ and $E'$, let $X$ be path connected, and let $f$ and $f'$ be continuous maps from $E$ to $E'$ with $p' \circ f = p = p' \circ f'$.

(a) Show that $f(e \cdot g) = f(e) \cdot g$ for each point $e$ over $x$ and each loop $g$ at $x$.

(b) Show that $f = f'$ if $f$ and $f'$ agree at all points over $x$.
+++ hint
What does $f$ make out of a lift?
+++
(a) Let $\alpha$ be the lift of $g$ from $e$. Then $p' \circ f \circ \alpha = p \circ \alpha = g$. So $f \circ \alpha$ is the lift of $g$ to $E'$ from $f(e)$. Its end is $f(\alpha(1)) = f(e \cdot g)$, and by definition it is $f(e) \cdot g$.

(b) Let $e \in E$. Choose a path in $X$ from $p(e)$ to $x$, and lift it to a path $\beta$ in $E$ from $e$. It ends at a point over $x$. The paths $f \circ \beta$ and $f' \circ \beta$ are lifts of the same path to $E'$, and they have the same end by assumption. Two lifts that agree at one time are equal. So they also have the same beginning, $f(e) = f'(e)$.
:::
