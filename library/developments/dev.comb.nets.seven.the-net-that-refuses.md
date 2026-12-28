---
id: dev.comb.nets.seven.the-net-that-refuses
title: Why do seven places refuse?
status: draft
commission: the reading "net-that-refuses" of the inquiry "sliding" in docs/proposals/levels
mathematics: dev.comb.nets.seven.the-net-that-refuses/mathematics.yaml
raised: 2026-12-28
mathematics-changed: yes
assumes: []
---

Seven places, eight lines, six tiles. Two places are joined by three ways. On the first way lies one place, on each of the two others lie two. A tile beside the empty place, the *hole*, may slide into it.

::live comb-nets/seven

This net is no ring, so the tiles can overtake one another. No single place separates it, so nothing blocks the passage. And the two rings on the left and on the right have [five places][^rings] each. This is an odd number, so the hole can come home after an odd number of steps, and the sign forbids nothing. For every other net with these three properties [each order of the tiles can be reached](/read/dev.comb.nets.wilson.undo-in-the-wrong-order).

[^rings]: ![rings]
  Three rings, with five, five and six places. The hole is on $x$.

With the hole on $x$ there are $6! = 720$ orders of the six tiles. A patient search finds that from each of them one reaches $120$, itself included. The positions fall into six classes. Five sixths of everything is out of reach, and no reason is in sight.

:::write guess line
What could these tiles be keeping, so that so little is possible? Guess in one line. A question will do as well.
:::

## Two rounds are enough

What can the hole do? From $x$ it goes to $y$ on one of the three ways, comes back on another one, and so on. If it turns round on the way, the steps are undone at once. So everything is made of [rounds on two of the three ways][^two].

[^two]: ![two]
  Out on one way and back on another. A walk out on the first and back on the third is a walk out on the first, back on the second, out on the second and back on the third.

And two of these rounds are enough. Let the hole go to $y$ on the third way and home on the second. This is the *long round*. It goes along the ring of six, and does not touch the tile on the first way. The other five move one place on. Let the *short round* go to $y$ on the first way and home on the second. It moves the tile on the first way, the ones on the second way and the one on $y$, and leaves the other two.

:::pause
In the long round five tiles move in a circle, and the sixth stays where it is. Give numbers to the six places so that the long round has a formula that is as simple as possible. What do you do with the place on the first way?
+++
Five places in a circle are a clock with five hours. Number them $0, 1, 2, 3, 4$, in the order in which the tiles move. Then the round is $z \mapsto z + 1$, if one counts $5$ as $0$ again.

The place on the first way gets none of these numbers. We need a sign for something to which one can add $1$ without a change. The usual sign for this is $\infty$.
:::

So this is [our numbering][^clock]. The places on the second way are $0$ and $1$, then comes $y$ with the number $2$, and the places on the third way are $3$ and $4$, seen from $y$. We calculate with remainders on division by $5$. There one can add, subtract and multiply, and also [divide by everything but $0$](/read/dev.nt.division.linear-congruence.what-remainders-keep). For example $\frac12 = 3$, because $2 \cdot 3 = 6 = 1$.

[^clock]: ![clock]
  Five hours on the ring, and $\infty$ beside it. The arrows are the long round, $z \mapsto z + 1$.

## A formula for the short round

The [short round][^short] sends the tile on $0$ to $1$, the one on $1$ to $2$, the one on $2$ to $\infty$, and the one on $\infty$ to $0$. The tiles on $3$ and $4$ stay. Can such a thing have a formula?

[^short]: ![short]
  The short round: four places in a circle, and two that stay.

It sends $2$ to infinity. A formula with a denominator does this, if the denominator is $0$ for $z = 2$. And $\infty$ goes to $0$. Fractions do this if the numerator does not grow with $z$. So let us try

$$z \longmapsto \frac{k}{z - 2}$$

with a number $k$ that we do not know yet. Since $0$ shall go to $1$, we need $\frac{k}{-2} = 1$, so $k = -2 = 3$.

Now nothing is left to choose. We have used three of the six places. If the other three do not fit, the idea was wrong.

:::pause
Calculate $\dfrac{3}{z - 2}$ for $z = 1$, $3$ and $4$, with remainders on division by $5$. Where should these three go?
+++
$$\frac{3}{1 - 2} = \frac{3}{-1} = -3 = 2, \qquad \frac{3}{3 - 2} = 3, \qquad \frac{3}{4 - 2} = \frac32 = 3 \cdot 3 = 9 = 4 .$$

So $1$ goes to $2$, and $3$ and $4$ stay. This is exactly what the short round does.
:::

Three times it could have failed, and three times it fitted. This is the reason for everything. *Both rounds are fractions of the form $\frac{\alpha z + \beta}{\gamma z + \delta}$.* If one puts such a fraction into another one, the result is again a fraction of this form. So whatever the hole does, when it comes home, the tiles have moved by a map of this kind.

:::note
*The line with one more point.* The remainders modulo $5$ together with $\infty$ are called the *projective line* over the field with five elements. For the real numbers the same fractions describe [how a straight road appears in a photograph](/read/dev.geo.infinity.cross-ratio.the-car). There, too, $\infty$ may come to a place that one can see.
:::

How are $\infty$ and the denominator $0$ to be treated? As the example suggests: $\frac{\alpha z + \beta}{\gamma z + \delta}$ is $\infty$ if the denominator is $0$, and at $\infty$ the value is $\frac{\alpha}{\gamma}$, or $\infty$ if $\gamma = 0$. The numbers must satisfy $\alpha\delta \ne \beta\gamma$. Otherwise the fraction has the same value everywhere, or it is $\frac00$ somewhere.

::drills fractions

## Three tiles decide

How many such maps are there? One can prescribe where three points go, and then the map is determined.

:::atom grp.linear.pgl2-sharply-three-transitive | Three points decide
Let $F$ be a field. For any three different points of $F \cup \lbrace \infty \rbrace$ and any three different targets, exactly one map $z \mapsto \frac{\alpha z + \beta}{\gamma z + \delta}$ with $\alpha\delta \ne \beta\gamma$ sends the first point to the first target, the second to the second and the third to the third. In particular, such a map that fixes three points is the identity.
:::

For the six places there are $6 \cdot 5 \cdot 4 = 120$ ways to choose three targets. So there are $120$ maps, and this is the number that the search has found.

:::pause
So the walks make at most $120$ permutations. Show without a search that they make all of these. Where can the tile from $\infty$ be brought? And what can still be moved while one tile stays, or two?
+++
With the short round and some long rounds one can carry the tile from $\infty$ to any of the six places. The long round leaves the tile on $\infty$ where it is, and carries the one on $3$ to any of the five hours. The short round leaves $3$ and $4$ alone, and carries the tile from $\infty$ to any of the four other places.

Let $W$ be the group of the walks. With it one can carry any two places to any two places: first both to $\infty$ and $3$, then these to the targets. So $W$ has $6 \cdot 5$ times as many elements as the part of $W$ that fixes $3$ and $4$, and this part has at least the four powers of the short round. So $|W| \ge 6 \cdot 5 \cdot 4 = 120$.
:::

:::atom comb.nets.seven | The net is a line with six points
Let the hole be on $x$, and let the six other places be numbered as above by the remainders modulo $5$ and $\infty$.

- The walks that bring the hole home make exactly the maps $z \mapsto \frac{\alpha z + \beta}{\gamma z + \delta}$ with $\alpha\delta \ne \beta\gamma$. These are $120$.
- The $7! = 5040$ positions fall into $6$ classes with $840$ positions each.
- Whoever exchanges two tiles, or moves three round and leaves the others, never gets back by sliding.
:::

The last point follows at once. An exchange of two tiles leaves *four* tiles where they are, and a round of three leaves three. But a map that fixes three points fixes all.

In your hands this is a strange feeling. You may bring any three tiles to any three places. As soon as these three lie there and the hole is at home, the other three have no choice.

::live comb-nets/seven show=three

::drills three

## What the tiles keep

A sign is a quantity that is computed from the position and that no walk can change. Is there something like this here too, a number that one can read off?

For three tiles there is nothing to read off, since they can go anywhere. But for four there is. On a line with a point $\infty$ four points have a [*cross-ratio*][^cross], and the maps with fractions do not change it.

[^cross]: For four different points it is $\frac{(z_4 - z_2)(z_3 - z_1)}{(z_4 - z_1)(z_3 - z_2)}$. If one of them is $\infty$, leave out the two factors that contain it. It says where the fourth point lies when the first three have been carried to $\infty$, $0$ and $1$. [Why a photograph keeps it](/read/dev.geo.infinity.cross-ratio.the-car)

:::atom comb.nets.seven | What sliding keeps
Take four tiles, and compute the cross-ratio of the numbers of their places. If the hole leaves $x$ and comes back, it is the same as before.
:::

Let the tiles $p, q, r, s$ lie on $\infty, 0, 1, 2$. Their cross-ratio is $2$. Exchange $q$ and $r$. Now they lie on $\infty, 1, 0, 2$, and the cross-ratio is

$$\frac{2 - 1}{0 - 1} = -1 = 4 .$$

So this position is out of reach, and a number shows it. For the sign one had to look at all tiles. Here four are enough.

:::pause no
If the cross-ratio of *one* choice of four tiles is the same as before, can one be sure that the position can be reached?
+++
No. Take four tiles on $\infty, 0, 1, 3$, with the cross-ratio $3$. Exchange those on $0$ and $1$. Now the cross-ratio is $\frac{3 - 1}{0 - 1} = -2 = 3$, the same number. But two tiles have been exchanged, and this position is out of reach.

One has to look at more than one choice. If the first three tiles are the same each time, and the fourth one is each of the others in turn, three numbers are enough. For the first three tiles fix a map, and the three cross-ratios say that the others lie where this map sends them.
:::

::drills keeps

:::recall guess
Your guess about what the tiles keep. How near did it come?
:::

## Six classes

Everything that can be reached from one position forms a class, and there are six of them. Now let us break the rule. Lift two tiles and exchange them. The position comes to another class, whichever two tiles they are and whatever the position was. If one exchanges them again, one is back. So an exchange of two tiles puts the [six classes into three pairs][^pairs].

[^pairs]: ![pairs]
  One exchange of two tiles, and what it does to the six classes. The pairs that are drawn were computed for the tiles on $0$ and $1$.

That is odd. Six tiles and six classes: whoever exchanges *two* tiles exchanges *all six* classes. And it goes further. Every rearrangement of the six tiles rearranges the six classes, and different ones do it differently.

:::atom grp.linear.s6-outer-automorphism-from-pgl2-f5 | Six things and six classes
The group of all permutations of the six tiles permutes the six classes, and in this way one gets every permutation of the six classes exactly once. An exchange of two tiles becomes a product of three exchanges of classes.
:::

So the group of all permutations of six things has a second way to act on six things, which cannot be got from the first by giving other names. No other number has this. This is [a theorem about permutations][^outer], and here it lies on the table, with seven places and eight lines.

[^outer]: For $n \ne 6$ every bijection of the group of permutations of $n$ things that respects products comes from a change of names. [For six there are others](/atom/grp.permutations.outer-automorphism-of-s6).

:::write whole-proof proof | No exchange, from memory
Number the places as above. The long round is $z \mapsto z + 1$ and the short one is $z \mapsto \frac{3}{z - 2}$, with remainders modulo $5$. Prove that no walk of the hole from $x$ to $x$ exchanges two tiles and leaves the four others in their places. You may use that the two rounds generate everything.
+++ hint
Which form has every product of the two maps and their inverses?
+++ hint
When is $\frac{\alpha z + \beta}{\gamma z + \delta} = z$? How many solutions can there be?
+++
Every product of the two maps and of their inverses has the form $z \mapsto \frac{\alpha z + \beta}{\gamma z + \delta}$ with $\alpha\delta \ne \beta\gamma$. For this holds for both maps, and it stays true for inverses and when one map is put into another.

Suppose that such a map fixes four of the six points. At least three of them are remainders $z$. They satisfy $\alpha z + \beta = z(\gamma z + \delta)$, that is, $\gamma z^2 + (\delta - \alpha) z - \beta = 0$. A polynomial of degree at most $2$ over a field that is not the zero polynomial has at most two zeros. So $\gamma = 0$, $\delta = \alpha$ and $\beta = 0$, and the map is the identity. An exchange of two tiles fixes four places and is not the identity. So no walk makes it.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- If something is impossible and none of the known reasons applies, count how much is possible. The number can betray the structure: $120 = 6 \cdot 5 \cdot 4$.
- Give the places names in which one of the moves is simple. Then ask what the other one looks like.
- A formula with few unknowns that fits more often than it had to is no accident.
- Look for what is kept in as many things as can no longer be moved freely. Three tiles are free here. So take four.
:::

## Problems

:::write other-way proof | The third round
The hole can also go to $y$ on the first way and home on the third. Find the permutation of the places and its formula, in the numbering above.
+++ hint
The hole meets $\infty$, then $2$, then $3$, then $4$. In which direction do the tiles move?
+++
The hole goes from $x$ to $\infty$, $2$, $3$, $4$ and back to $x$. The tile from $\infty$ passes over $x$ and comes to $4$, the one from $2$ to $\infty$, the one from $3$ to $2$, and the one from $4$ to $3$. The tiles on $0$ and $1$ stay. So the permutation is $(4\;3\;2\;\infty)$.

As $2$ goes to $\infty$ and $\infty$ to $4$, the formula is $\frac{4z + \beta}{z - 2}$. As $0$ stays, $\beta = 0$. So it is $z \mapsto \frac{4z}{z - 2}$. Check the others: $1 \mapsto \frac{4}{-1} = 1$, $3 \mapsto \frac{12}{1} = 2$, $4 \mapsto \frac{16}{2} = 8 = 3$.
:::

:::write moved-three proof | Six tiles, two rounds of three
On other nets one gets a round of only three tiles. Show that here a walk that brings the hole home and after which each tile is back when the walk is done three times, but not before, moves *all six* tiles.
+++ hint
Which shapes can such a permutation have?
+++
A permutation of six places that gives the identity when it is done three times, and not before, is a round of three, or two rounds of three. In the first case three places are fixed. But a map $\frac{\alpha z + \beta}{\gamma z + \delta}$ that fixes three points is the identity. So it is two rounds of three, and all six tiles move.
:::
