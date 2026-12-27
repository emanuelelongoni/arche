---
id: dev.grp.actions.fixed-point-congruence.modulo-p
title: What does a prime see of a group action?
status: draft
commission: the entry "congruence" in docs/vision/maps/orbit-sums.md (inquiry "orbit sums", the spine)
checks: dev.grp.actions.fixed-point-congruence.modulo-p/checks/
purpose: >-
  The size of a finite set is the sum of the sizes of its orbits. When the order of the group is a
  power of a prime p, every orbit of more than one point disappears modulo p, and only the fixed points
  remain. That can be read in three directions, and there is a fourth reading for groups of any
  finite order. What the congruence does not say is shown as well.
raised: 2026-12-27
mathematics-changed: no
assumes:
  - {atom: grp.actions.orbits-partition, capability: apply}
  - {atom: grp.actions.orbit-stabiliser-finite-count, capability: apply}
  - {atom: grp.actions.fixed-points, capability: read}
---

Colour each corner of a square black or white. There are sixteen ways to do it. Now turn the square by quarter turns, and put two colourings together when a turn takes one to the other. [Six families appear][^families]:

$$16 = 1 + 1 + 2 + 4 + 4 + 4 .$$

Do the same with a triangle and thirds of a turn, and the eight colourings fall into [$1 + 1 + 3 + 3$][^triangles]. For a third case, let the powers of the permutation $(1\,2)(3\,4\,5)$ [move the points][^seven] $1, \dots, 7$. There are six of these powers, and the points fall into $2 + 3 + 1 + 1$.

:::write guess line
Take the ones away from each sum. In two of the three cases the other terms have a common factor. Which cases are they, and what do you think is the reason?
:::

[^triangles]: ![triangles]
  The eight colourings of the triangle and the sizes of the families.

[^seven]: ![seven]
  The seven points. The permutation exchanges two of them, moves three in a cycle, and leaves two in their places.

The families are the orbits of a group acting on a set, and the ones in the three sums are its *fixed points*, which no element of the group moves. Each other term counts the points of a larger orbit, and it is the index of the stabiliser of one of them.

[^families]: ![families]
  One colouring from each family. The number is the size of the family.

:::atom grp.actions.orbit-equation | The orbit equation
Let a group $G$ act on a finite set $X$, and let $X^G$ be the set of its fixed points. Choose one point $x$ from each orbit that has more than one. Then

$$|X| = |X^G| + \sum_x \, [G : G_x] .$$
:::

:::aloud
$|X^G|$ | the number of points that G fixes
$[G : G_x]$ | the index of the stabiliser of x in G
:::

This rests on two facts: the orbits cut up the set, and the size of an orbit is the index of a stabiliser. The sum becomes interesting when we ask what its terms have in common. Take the ones away:

- for the square, $14 = 2 + 4 + 4 + 4$;
- for the triangle, $6 = 3 + 3$;
- for the seven points, $5 = 2 + 3$.

:::pause
In the first two lines all the terms share a factor, and in the last they do not. What is it about the three groups that makes the difference? They have $4$, $3$ and $6$ elements.
+++
The size of an orbit divides the order of the group. A divisor of $4$ is $1$, $2$ or $4$, so if it is not $1$ it is even. A divisor of $3$ is $1$ or $3$. But $6$ has the divisors $2$ and $3$, and they have no factor in common.
:::

:::recall guess
Did you look at the sums, or at the groups? The sums show that there is a common factor. Only the group explains it.
:::

The orders that behave well are the powers of a prime. If $|G| = p^n$, then an orbit has $1$ point, or $p$, or $p^2$, and so on, and apart from the first possibility these are all multiples of $p$. So modulo $p$ the long sum has only one term left.

:::atom grp.actions.fixed-point-congruence | The fixed-point congruence
Let $p$ be a prime, and let a group $G$ of order $p^n$ act on a finite set $X$. Then

$$|X^G| \equiv |X| \pmod p .$$
:::

:::aloud
$a \equiv b \pmod p$ | a is congruent to b modulo p
:::

Whatever the group does to the other points, the prime does not see it. It sees only how many points stay, and this only modulo $p$.

::drills what-stays

The modulus is $p$ and not the order of the group: the square turns under a group of order $4$, and $16 - 2$ is not a multiple of $4$, because one of the orbits had only two colourings in it. And the order has to be a power of $p$. That $p$ divides it is not enough: in the third example the order is $6$, and $7$ and $2$ do not leave the same remainder modulo $2$.

::drills which-modulus

::live grp-actions/own-cycles

## Three ways to read it

A congruence between two numbers tells us something when we know one of the two. Here it is worth asking each time which one that is.

**We know the size of the set.** The four corners of a square can be put into two pairs in [three ways][^pairings], and $S_4$ permutes the three. Take any subgroup of order $8$ in $S_4$. We need not know which one it is, or how it was found. Three is odd, so the number of pairings it leaves alone is odd, and therefore not zero.

[^pairings]: ![pairings]
  The three ways to pair off four points.

**We know one fixed point, and $p$ divides the size.** Then the number of fixed points is a multiple of $p$, and it is not zero. So it is at least $p$, and there are others besides the one we knew. For instance, let the eight symmetries of a square act on themselves by $g \cdot x = gxg^{-1}$. Here $p = 2$, and the set has eight elements. The identity is fixed. So something else is fixed too, a symmetry that commutes with all the others. (It is the half turn.)

:::atom grp.actions.fixed-point-exists | When there must be a fixed point
Let a group of order $p^n$ act on a finite set $X$.

If $p$ does not divide $|X|$, there is a fixed point. If $p$ divides $|X|$ and there is a fixed point, there are at least $p$ of them.
:::

::drills a-fixed-point

**We know all the fixed points.** Then we learn the size of the set modulo $p$. Colour the triangle with $a$ colours instead of two. A colouring that survives a third of a turn has one colour at all three corners, so there are $a$ fixed points among the $a^3$ colourings, and

$$a^3 \equiv a \pmod 3$$

for every positive whole number $a$. We counted colourings, and arithmetic came out.

::drills which-side

The first two readings prove that something exists, and they do it without showing it to us. The art is in choosing the action: find a group of order $p^n$ and a set, so that a fixed point *is* the thing you are looking for.

## What zero does not say

Let $G$ have order $p^n$ and act on a finite set $X$. Suppose now that every single element of $G$ fixes a point, perhaps a different one for each. Must there be a point that they all fix? It looks as if the congruence should help. For an element $g$, the powers of $g$ form a group whose order is again a power of $p$, and what they fix is what $g$ fixes, since a point that $g$ leaves in its place stays under every power of $g$. So

$$|\text{points fixed by } g| \equiv |X| \equiv |X^G| \pmod p .$$

If the number on the left is never zero, how could the one on the right be?

It can be zero if $p$ divides them all.

:::atom grp.actions.false-elementwise-fixed-points-give-common-one.witness | Fixed by each, but not by all
Let $V_4 = \lbrace e, a, b, c \rbrace$, where $a^2 = b^2 = c^2 = e$ and $ab = c$. It has three subgroups of order $2$, and each has two cosets. Let $V_4$ act on [these six cosets][^six] by left multiplication. Then $a$ fixes the two cosets of $\lbrace e, a \rbrace$ and exchanges the others in pairs, and likewise for $b$ and $c$. So every element fixes a point, and no point is fixed by all.
:::

[^six]: ![six]
  Each of $a$, $b$, $c$ leaves one pair alone and exchanges the points of the other two.

For the congruence, $0$ and $2$ are the same number when $p = 2$. In fact here is another action on six points: $V_4$ multiplies its own four elements, and leaves two further points $s$ and $t$ alone. Try to tell the two apart by counting what each element fixes.

::drills one-by-one

Every element fixes equally many points in both actions. But the whole group fixes none in the first and two in the second.

So the congruence proves that there is a fixed point when $p$ does not divide the size of the set, and that there is a further one when $p$ divides the size and a first fixed point is in our hands. If it reads $0 \equiv 0$ and we have nothing else, we know only that the number of fixed points is a multiple of $p$, and it may be zero.

## A group whose order is not a power of $p$

There is one more thing to be had from the sum of the orbits, and this time $G$ may be any finite group. If a prime $p$ does not divide $|X|$, it cannot divide every term of the sum. So [some orbit has a size that $p$ does not divide][^some].

Is that of any use? The size of the orbit times the order of the stabiliser is $|G|$. All the factors $p$ of $|G|$ have to be somewhere, and they are not in the orbit.

[^some]: This is weaker than a fixed point. When the order of $G$ is a power of $p$, an orbit whose size $p$ does not divide has one point, and we are back at the first reading.

:::atom grp.actions.orbit-of-size-prime-to-p | A large stabiliser
Let a finite group $G$ act on a finite set $X$, and let $p^n$ be the largest power of the prime $p$ that divides $|G|$. If $p$ does not divide $|X|$, then for some point $x$ of $X$ the order of the stabiliser $G_x$ is divisible by $p^n$.
:::

The cube has $24 = 2^3 \cdot 3$ rotations. They permute the three lines that join the centres of opposite faces, and $2$ does not divide three. So for some line the number of rotations that keep it is a multiple of eight. The rotations also permute the four long diagonals, and $3$ does not divide four. So for some diagonal the number of rotations that keep it is a multiple of three.

::drills large-stabiliser

::live grp-actions/own-cycles show=large

With this statement one can show that large subgroups exist, knowing little about the group except its order. What one needs is an action on a set whose size $p$ does not divide. If no point is fixed by the whole group, the subgroup is not the whole group.

## What to take with you

- Modulo $p$, a finite set on which a group of order $p^n$ acts is as large as its set of fixed points.
- Before using the congruence, say what you know: the size, a first fixed point, or all the fixed points.
- To prove that something exists, look for an action that has it as a fixed point.
- If $p$ divides the size of the set, the congruence alone will not separate none from some.
- For any finite group: where an orbit has no factor $p$, the stabiliser has them all.

:::write whole-proof proof | The congruence from memory
Let $p$ be a prime, and let a group $G$ of order $p^n$ act on a finite set $X$. Prove that the number of points that the whole group leaves in their places leaves the same remainder modulo $p$ as $|X|$. Then show by an example that this can fail for a group whose order is divisible by $p$ but is not a power of $p$.
+++ hint
Cut $X$ into orbits. Which sizes are possible?
+++
The orbits cut $X$ into parts without common points. The size of an orbit is the index of a stabiliser, so it divides $p^n$. So it is $1$ or a multiple of $p$. The orbits of size $1$ consist of the points that $G$ leaves in their places. All other points together are a sum of multiples of $p$. So $|X| - |X^G|$ is a multiple of $p$.

For the example let $S_3$ act on the numbers $1, 2, 3$, and take $p = 2$. No number is left in its place by the whole group. But $3$ is odd, so $0$ and $3$ do not leave the same remainder modulo $2$.
:::

## Problems

In the first and the last the order of the group has two prime factors. Read the sum itself, and not the congruence.

::problem x.grp.actions.orbit-stabiliser.04

::problem x.grp.actions.fixed-point-congruence.02

::problem x.grp.actions.fixed-point-congruence.10

::problem x.grp.actions.transitive-and-regular.05
