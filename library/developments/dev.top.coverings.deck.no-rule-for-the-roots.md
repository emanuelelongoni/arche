---
id: dev.top.coverings.deck.no-rule-for-the-roots
title: Are the sheets of a covering alike?
status: draft
commission: the reading "are-sheets-alike" of the inquiry "coverings" in docs/proposals/levels
mathematics: dev.top.coverings.deck.no-rule-for-the-roots/mathematics.yaml
raised: 2026-12-29
mathematics-changed: yes
assumes: []
---

If one root $z$ of the equation $z^2 = w$ is known, a rule gives the other: take $-z$. The rule is good for all $w \ne 0$ at once, and it makes no jumps.

The equation $z^3 - 3z = w$ has three roots, if $w$ is neither $2$ nor $-2$. [Loops of $w$ lead from any root to any other](/read/dev.top.turns.two-nails.picture-on-two-nails). *Is there also a rule that makes out of one root another one*, without a jump, for all these $w$ at once?

:::write guess line | Can one choose the sign?
Let $h$ be another root beside $z$. Divide $h^3 - 3h - (z^3 - 3z) = 0$ by $h - z$ and solve for $h$. Do you think that one can choose the sign of the square root for all $z$ at once, without a jump?
:::

## A plan

The division gives $h^2 + hz + z^2 = 3$, so
$$h = \frac{-z \pm \sqrt{12 - 3z^2}}2.$$

Before we look at the root sign, let us try a plan that needs no formula. The numbers $z$ with $z \ne \pm 1, \pm 2$ form [a covering with three sheets](/read/dev.top.coverings.homotopy-lifting.ant-and-shadow) over the numbers $w \ne \pm 2$. We look for a homeomorphism of the space above that moves each point to a point over the same place. This is a *symmetry* of the covering. It is also called a deck transformation.

The plan: *send the first point to the second, and let the loops do the rest.* Let $e$ and $e'$ lie over $x$. If a loop $g$ leads from $e$ to a point $f$, send $f$ to the point to which $g$ leads from $e'$.

:::pause
To one point $f$ many loops lead. When does the plan give the same answer for all of them?
+++
Let $g$ and $h$ both lead from $e$ to $f$. Then "$g$, and $h$ back" brings $e$ back. If this loop brings $e'$ back too, $g$ and $h$ lead from $e'$ to the same point, and the answer is the same. So the plan gives one answer for each $f$ that a loop from $e$ reaches, if *each loop that brings $e$ back also brings $e'$ back.* This is also needed, for such a loop and the loop that stands still both lead from $e$ to $e$. In our covering a loop leads from $e$ to every $f$. A symmetry must also have an inverse. So for a symmetry the reverse is needed too: each loop that brings $e'$ back must bring $e$ back.
:::

With two sheets nothing can go wrong. If one sheet comes back, so does the other. With three sheets this need not be so.

:::pause
Over $w = 0$ lie the roots $0$, $\sqrt3$ and $-\sqrt3$. Let $w$ go once around $2$, along the circle through $0$ with the centre $2$. This exchanges $0$ and $-\sqrt3$. Where may a symmetry send the root $\sqrt3$?
+++
The loop brings back $\sqrt3$ and [no other root][^row]. So $\sqrt3$ can go only to itself. And two lifts of one map on a connected space that agree at one point are equal. Here the space above is the plane without four points, and it is path connected. *So the only symmetry is the one that moves nothing.*
:::

[^row]: ![row]
  The three roots as knots. The wires $a$ show what a loop around $2$ does, and the wires $b$ what a loop around $-2$ does.

So there is no such rule. For a continuous rule $h$ would be a lift of the map $z \mapsto z^3 - 3z$ to the same covering. It would send $\sqrt3$ to one of the three roots, and by the loop around $2$ this would be $\sqrt3$ itself.

## Look at the root sign

The formula shows the obstacle too. For a rule $h$ the function $2h + z$ would be a continuous square root of
$$12 - 3z^2 = -3 \, (z - 2)(z + 2).$$

Let $z$ walk on a small circle around $2$.

:::pause
How often does $12 - 3z^2$ turn around $0$ meanwhile? What follows?
+++
The factor $z - 2$ makes one turn, and $z + 2$ makes none. So the product makes *one turn*. On this circle it has no zero. A function without zeros that has a continuous square root there [must make an even number of turns](/read/dev.top.coverings.criterion.two-impossible-roots). So there is no such root.
:::

So there are two proofs that no rule exists. *The first looks at the loops of $w$, and it needs no formula. The second looks at a walk of $z$, and it needs the formula, but it finds a short closed walk on which the rule breaks.* At each single place there is no obstacle: near it one can choose the root without a jump.

::proofs no-rule

:::note
*Did $z^2 - 4$ not have a root?* It has one outside the segment from $-2$ to $2$. There a closed walk of $z$ goes around both points equally often, say $k$ times, for the number of turns does not change if the point moves along the segment. So $z^2 - 4$ makes $2k$ turns, an even number. Here only single points are missing, so $z$ may go around $2$ alone.
:::

:::recall guess
One cannot. If $z$ walks once on a small circle around $2$ and one follows the square root without a jump, it comes back with the other sign. The formula alone does not show this. The formula names two roots at each place, but it does not say which is which on the way.
:::

:::atom top.sheets.false-alike | Is it true?
"Let $p$ be a covering with a path connected space $E$ above, and let $e$ and $e'$ be two points over the same place. Then there is a homeomorphism $\varphi$ of $E$ with $p \circ \varphi = p$ and $\varphi(e) = e'$."
:::

The roots of the cubic refute it. *That loops lead from each sheet to each other does not make the sheets alike.*

::live top-coverings/alike

## Where the plan works

From now on let the space $E$ above be path connected, and let $X$ be path connected and locally path connected. Then $E$ is locally path connected too, for near each point it looks like an open part of $X$. Let $H$ consist of the loops that bring $e$ back, and let $g$ lead from $e$ to $e'$. The loops that bring $e'$ back are those in $g^{-1} H g$: go back to $e$, run through a loop in $H$, and return to $e'$.

:::pause
Which condition on $g$ makes the plan work, and why does one then get a map of the whole space and not only of the points over $x$?
+++
The two points must be brought back by the same loops: $g^{-1} H g = H$. Then [the criterion for lifting maps](/read/dev.top.coverings.criterion.two-impossible-roots) gives a lift $\varphi$ of $p$ with $\varphi(e) = e'$. It also gives one with $e' \mapsto e$. The two undo each other, because lifts on a connected space that agree at one point are equal.
:::

The $g$ with $g^{-1} H g = H$ form a group $N$, [the normaliser of $H$](/read/dev.grp.cosets.normaliser-universal-property.best-answer). Two of them give the same symmetry exactly if they lead to the same point, so if they differ by an element of $H$.

:::atom top.coverings.deck | The symmetries of a covering
Let $p$ be a covering of a path connected and locally path connected space $X$ by a path connected space $E$. Let $e$ lie over $x$, and let $H$ be the group of the loops whose lift from $e$ is closed.

(a) For each $g \in N$ exactly one symmetry sends $e$ to the end $e \cdot g$ of the lift of $g$. This gives an isomorphism from $N/H$ to the group of all symmetries.

(b) The symmetries lead from each point over $x$ to each other one exactly if $H$ is a normal subgroup. Then the covering is called *normal*.
:::

Why does composition fit? Loops act from the one side and symmetries from the other. *Lifting a loop and applying a symmetry can be exchanged*: a symmetry $\varphi$ carries the lift from $f$ to the lift from $\varphi(f)$. So $\varphi_g(\varphi_h(e)) = \varphi_g(e \cdot h) = \varphi_g(e) \cdot h = e \cdot gh$.

## How to find all symmetries

The points over $x$ are finitely many, say. Each loop shuffles them. A symmetry shuffles them too, and it can be exchanged with all loops. *Conversely each shuffle $\varphi$ of the points over $x$ that can be exchanged with all loops comes from a symmetry.*

:::pause
Prove the converse, for the spaces that we agreed on.
+++
A loop brings $e$ back exactly if it brings $\varphi(e)$ back, because $\varphi$ can be exchanged with it. So $e$ and $\varphi(e)$ are brought back by the same loops, and there is a symmetry $\psi$ with $\psi(e) = \varphi(e)$. Every point over $x$ is $e \cdot g$ for some loop $g$, and $\psi(e \cdot g) = \psi(e) \cdot g = \varphi(e) \cdot g = \varphi(e \cdot g)$. So $\psi$ and $\varphi$ agree over $x$.
:::

So only a small calculation is left. For two touching rings with the loops $a$ and $b$, find all shuffles that can be exchanged with those of $a$ and $b$.

- Let $a$ exchange $1$ and $2$, and let $b$ exchange $2$ and $3$. What can be exchanged with $a$ leaves $3$ in its place, and what can be exchanged with $b$ leaves $1$. So only the identity remains.
- Let $a$ and $b$ both lead from $1$ to $2$, from $2$ to $3$ and from $3$ to $1$. Then [the net can be turned][^triangle]. There are three symmetries, and the covering is normal.

[^triangle]: ![triangle]
  Three sheets that are alike. A third of a turn carries each wire to a wire of the same kind.

::drills find-symmetries

## A quick way to normal coverings

:::pause
Let the space above be path connected and not empty, and let the space below be path connected and locally path connected. Why is every covering with two sheets normal? Why is every covering of a torus normal?
+++
A subgroup of index two [is always normal](/read/dev.grp.cosets.index-two.one-other-coset). The loops of a torus commute, so every subgroup is normal.
:::

If $X$ has an unfolded space, it belongs to the subgroup with one element. This is normal. *So the symmetries of the unfolded space form a group that is isomorphic to the group of loops of $X$.* For the line over the circle these are the shifts by whole numbers. And if a group moves a connected space and gives a covering of [the space of its orbits](/read/dev.top.sheets.rotations.belt), its motions are all the symmetries. For a symmetry sends $e$ to a point $ge$ of the same orbit, so it agrees everywhere with the motion $g$.

::drills normal-or-not

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- A symmetry carries each point to a point over the same place. If the space above is in one piece, one value determines it.
- A symmetry can carry one point over $x$ to another only if the same loops bring both back. For path connected and locally path connected spaces this is also enough.
- Let the space above be path connected and not empty, and the one below path connected and locally path connected. Then over $x$ the symmetries are exactly the shuffles that can be exchanged with all loops.
- For such spaces all sheets are alike exactly if the subgroup is normal. With two sheets, or if the group of loops of $X$ is commutative, this is always so.
- The three roots of $z^3 - 3z = w$ are not alike. No continuous rule makes another root out of a root.
:::

## Problems

:::write figure-eight proof | All coverings with three sheets
Let $X$ be two rings that touch at one point, with the loops $a$ and $b$.

(a) How many coverings with three sheets and a path connected space above has $X$, up to isomorphism?

(b) How many of them are normal?

(c) Find the group of symmetries of each.
+++ hint
$a$ and $b$ may shuffle the three sheets in any way. What does it mean that the space above is in one piece?
+++ hint
Count pairs of shuffles, and then count how many pairs differ only by the numbering of the sheets.
+++
(a) Any two shuffles $(\sigma, \tau)$ of $1, 2, 3$ belong to a covering. Take three knots $1, 2, 3$, and from each knot $i$ a wire to $\sigma(i)$ that runs once around the ring $a$ below, and one to $\tau(i)$ that runs once around $b$. At each knot one wire of each kind begins and one ends, so over a small star around the point where the rings touch lie three copies of it. Over the other points this is clear. Conversely one gets back these wires from any covering, if one lifts $a$ and $b$ from the three points. So an isomorphism is nothing but a new numbering of the knots that carries wires of each kind to wires of the same kind. The space above is path connected exactly if $\sigma$ and $\tau$ together lead from each number to each other one. Two pairs give isomorphic coverings exactly if one becomes the other by a new numbering.

There are $36$ pairs. A group of shuffles of three things that leads from each to each other consists of the three rotations or of all six shuffles.

*Only rotations.* There are $9$ pairs of rotations, and $8$ of them are not both the identity. A new numbering by a rotation changes nothing, and one that exchanges two numbers turns both rotations round. So the pairs form classes of two, and there are $4$ classes.

*All six.* If a pair does not lead everywhere, some number is left in its place by both. So both are the identity or the exchange $t$ of the two other numbers. This gives the pair of two identities, and for each of the three exchanges $t$ the three pairs $(1, t)$, $(t, 1)$ and $(t, t)$. There are $1 + 3 \cdot 3 = 10$ of them. So $36 - 8 - 10 = 18$ pairs are left. A new numbering that leaves such a pair as it is can be exchanged with all six shuffles, so it is the identity. So the classes have $6$ members, and there are $3$ classes.

*In all there are $7$ coverings.*

(b) and (c) The symmetries are the shuffles that can be exchanged with $\sigma$ and $\tau$. In the first four cases these are the three rotations. They lead from each sheet to each other, so the covering is normal, and its group of symmetries is cyclic with three elements. In the other three cases only the identity can be exchanged with all shuffles. So there is no other symmetry, and the covering is not normal. *Four coverings are normal.*
:::

:::write rules proof | Which roots have a rule?
Let $X$ be the plane without $0$, and let $n \ge 2$. Over $w \in X$ lie the roots of $z^n = w$.

(a) Find all continuous functions $h$ on the plane without $0$ such that $h(z)^n = z^n$ for all $z \ne 0$.

(b) Let now $f$ be a polynomial of degree $3$, and let $B$ be the plane without the finitely many values $w$ for which $f(z) = w$ has fewer than three roots. Suppose that some loop in $B$ exchanges two of the roots and brings the third back. Show that no continuous function $h$ on $f^{-1}(B)$ satisfies $f(h(z)) = f(z)$ and $h(z) \ne z$ for all $z$.
+++ hint
For (b), consider the third root.
+++
(a) The function $\frac{h(z)}z$ is continuous, and its $n$-th power is $1$. So it has values in the finite set of the $n$-th roots of $1$. The plane without $0$ is connected, so it is constant. *The rules are $h(z) = \zeta z$ with $\zeta^n = 1$*, and there are $n$ of them.

(b) Let $\gamma$ be the loop at $x$, and let $z_3$ be the root over $x$ that comes back. Let $\alpha$ be the lift of $\gamma$ from $z_3$, a closed path in $f^{-1}(B)$. Then $h \circ \alpha$ is a closed path, and it is a lift of $\gamma$, because $f(h(\alpha(s))) = f(\alpha(s)) = \gamma(s)$. It begins at $h(z_3)$, a root over $x$ different from $z_3$. But the lifts of $\gamma$ from the other two roots are not closed. This is a contradiction.
:::

:::write memory proof | From memory
Let $p$ be a covering of $X$ by $E$, both path connected and locally path connected, and let $e$ and $e'$ lie over $x$. Show that there is a symmetry with $e \mapsto e'$ exactly if the same loops at $x$ have closed lifts from $e$ and from $e'$.
+++ hint
In one direction carry a closed lift along. In the other lift the map $p$ itself.
+++
Let $\varphi$ be a symmetry with $\varphi(e) = e'$. If $\alpha$ is the lift of $\gamma$ from $e$, then $\varphi \circ \alpha$ is the lift of $\gamma$ from $e'$. As $\varphi$ is a bijection, $\alpha$ is closed exactly if $\varphi \circ \alpha$ is.

Conversely let the same loops have closed lifts. The loops $p \circ \beta$ with $\beta$ a loop at $e$ have closed lifts from $e$, so also from $e'$. By the criterion $p$ has a lift $\varphi$ from $E$ to $E$ with $p \circ \varphi = p$ and $\varphi(e) = e'$. In the same way there is $\psi$ with $p \circ \psi = p$ and $\psi(e') = e$. Then $\psi \circ \varphi$ is a lift of $p$ that agrees with the identity at $e$. As $E$ is connected, it is the identity, and so is $\varphi \circ \psi$. So $\varphi$ is a homeomorphism.
:::
