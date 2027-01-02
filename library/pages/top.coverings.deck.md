---
id: top.coverings.deck
status: draft
reading:
- id: dev.top.coverings.deck.no-rule-for-the-roots
  says: 'From a plan that fails to the theorem: why the roots of a cubic are not alike.'
- id: dev.top.sheets.closure.all-lists
  says: How one adds sheets until all are alike.
says: |-
  Let $p$ be a covering of $X$ by $E$, both path connected, and let $X$ be locally path connected. Let $e$ lie over $x$, and let $H$ consist of the classes of loops at $x$ whose lift from $e$ is closed. A **deck transformation**, or *symmetry* of the covering, is a homeomorphism $\varphi$ of $E$ with $p \circ \varphi = p$.

  (a) Let $N$ consist of the $g$ in $\pi_1(X, x)$ with $g^{-1} H g = H$. For each $g \in N$ there is exactly one symmetry $\varphi_g$ that sends $e$ to the end of the lift of $g$ from $e$. This gives an isomorphism from $N/H$ to the group of all symmetries.

  (b) The symmetries lead from each point over $x$ to each other one exactly if $H$ is a normal subgroup. Then the covering is called **normal**.
needs: '[Loops permute the points over $x$](/atom/top.coverings.fibre-action), the [criterion for lifting maps](/atom/top.coverings.criterion),
  and the [normaliser](/atom/grp.cosets.normaliser) of a subgroup.'
techniques:
- atom: top.coverings.unique-lift
  name: One value decides
  says: A symmetry is a lift of $p$ to $E$. So two symmetries that agree at one point are equal.
- name: Look for shuffles that can be exchanged with all loops
  says: Over $x$ these are exactly the symmetries. With few sheets one finds them by hand.
- name: Compare which loops come back
  says: If a loop brings back one point over $x$ and not another, no symmetry sends the one to the other.
- atom: top.sheets.closure
  name: Take lists
  says: The lists of all points over one place make a normal covering above a given one with finitely many sheets.
neighbours:
  same:
    items:
    - atom: top.coverings.equivalence
      name: Bijections of a set with an action
      says: The symmetries are the bijections of the fibre that can be exchanged with the action of the loops.
  elsewhere:
    items:
    - atom: fld.galois.correspondence
      name: Automorphisms of a field extension
      how: normal here and there
      says: The number of automorphisms is at most the degree, and for a Galois extension both are equal.
    - atom: top.coverings.free-quotient
      name: Spaces of orbits
      how: the way back
      says: If a group moves a space and moves each small piece off itself, it is the group of symmetries, provided that the
        space is connected.
  weaker:
    items:
    - atom: top.sheets.false-alike
      name: Loops lead from each sheet to each other
      says: This says only that the space above is path connected. It does not make the sheets alike.
  confused:
    items:
    - name: The action of the loops
      says: A loop moves the points over $x$ too. But in general it does not come from a homeomorphism of the space above,
        and loops act from the other side.
    - name: All homeomorphisms of the space above
      says: A symmetry has to leave each place below as it is.
  next:
    items:
    - atom: top.sheets.closure
      name: Every finite covering lies under a normal one
      says: One adds sheets.
    - atom: top.sheets.six-fields
      name: Six fields and six coverings
      says: The symmetries of one covering and all that lies below it.
---

## A first use

Is there a continuous way to get from a point on a spiral stair to the point one storey higher? Yes, go straight up. This rule works for every point at once, and it keeps the shadow. *It is a symmetry of the stair.* All storeys look alike.

Now take three rooms over one room, joined by doors in such a way that one door leads from the first to the second, another from the second to the third, and the remaining door of each outer room leads back into the same room. The room in the middle has two neighbours, the others have one. So the rooms are not alike, although one can walk from each to each.

:::pause
The covering $z \mapsto z^n$ of the circle has $n$ sheets. Find all symmetries.
+++
A symmetry $\varphi$ satisfies $\varphi(z)^n = z^n$. So $\frac{\varphi(z)}z$ is an $n$-th root of $1$, and by continuity it is constant. The symmetries are the $n$ rotations by multiples of $\frac1n$ of a turn. They lead from each point over a place to each other one, so the covering is normal.
:::

## Examples

| Covering | sheets | symmetries |
| --- | --- | --- |
| line over circle | infinitely many | shifts by whole numbers |
| plane over torus | infinitely many | shifts by pairs of whole numbers |
| any with two sheets, in one piece | $2$ | the identity and one exchange |
| $z^3 - 3z = w$, without the places where roots meet | $3$ | only the identity |
| $u^3 + \frac1{u^3} = w$, without the places where roots meet | $6$ | six, as many as shuffles of three things |
| the universal covering of $X$ | as many as $\pi_1(X, x)$ has elements | $\pi_1(X, x)$ |

::drills how-many-symmetries

## Why the normaliser appears

A symmetry carries the lift of a loop from $e$ to its lift from $\varphi(e)$. So the same loops are closed at $e$ and at $\varphi(e)$. If the loop $g$ leads from $e$ to $\varphi(e)$, the closed ones at $\varphi(e)$ form $g^{-1} H g$. *So this must be $H$ again.* Conversely, if both subgroups are equal, the map $p$ itself can be lifted with $e \mapsto \varphi(e)$.

And why modulo $H$? Two loops that lead from $e$ to the same point give the same symmetry.

:::pause
Why does $\varphi_g \varphi_h = \varphi_{gh}$ hold, and not $\varphi_{hg}$, although loops act from the right?
+++
$\varphi_g(\varphi_h(e)) = \varphi_g(e \cdot h) = \varphi_g(e) \cdot h = (e \cdot g) \cdot h = e \cdot gh$. The middle step says that a symmetry can be exchanged with lifting a loop.
:::

::drills normal-coverings

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

:::write divides proof | How many symmetries can there be?
Let the space above be path connected, and let $p$ have $n$ sheets, $n$ finite. Show that the number of symmetries divides $n$. Conclude: if $n$ is a prime number and there is a symmetry other than the identity, the covering is normal, and its group of symmetries is cyclic. (The space $X$ is path connected and locally path connected.)
+++ hint
Look at the orbits of the group of symmetries on the points over $x$.
+++
Let $D$ be the group of symmetries. It acts on the $n$ points over $x$. If a symmetry leaves one point in its place, it agrees with the identity there, so it is the identity. So for a point $f$ over $x$ the points $\varphi(f)$ with $\varphi \in D$ are all different. *Each orbit has exactly $|D|$ points.* In particular $D$ is finite. The $n$ points are divided into such orbits. So $|D|$ divides $n$.

If $n$ is prime and $|D| > 1$, then $|D| = n$. So there is one orbit, and the covering is normal. A group with a prime number of elements is cyclic.
:::

:::write every-group proof | Every finite group is a group of symmetries
Let $G$ be a finite group with generators $g_1, \dots, g_n$, $n \ge 1$. Let $X$ consist of $n$ rings that touch at one point. Show that $X$ has a normal covering in one piece whose group of symmetries is isomorphic to $G$. How many knots and wires has it?
+++ hint
The group of loops of $X$ is free. Map it onto $G$.
+++
The group of loops of $X$ at the common point is free on $a_1, \dots, a_n$, one round on each ring. So there is a homomorphism $\theta$ from it to $G$ with $\theta(a_i) = g_i$. It is surjective, because the $g_i$ generate $G$. Its kernel $H$ is a normal subgroup.

By the theorem on coverings and subgroups there is a covering by a path connected space with the subgroup $H$. As $H$ is normal, $N$ is the whole group of loops. So the group of symmetries is isomorphic to $\pi_1(X, x)/H$, *and this is isomorphic to $G$* by the first isomorphism theorem.

The covering has $|G|$ sheets. So it is a net with $|G|$ knots and $n |G|$ wires. One can draw it: a knot for each element $g$ of $G$, and a wire from $g$ to $g g_i$ for each $i$.
:::
