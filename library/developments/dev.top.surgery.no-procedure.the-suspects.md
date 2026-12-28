---
id: dev.top.surgery.no-procedure.the-suspects
title: Can a procedure tell whether two spaces are the same?
status: draft
commission: docs/commissions/trust-2026-12/18-four-dimensions.md
mathematics: dev.top.surgery.no-procedure.the-suspects/mathematics.yaml
raised: 2026-12-28
mathematics-changed: yes
assumes: []
---

A surface can be written down as a list. Number the corners of its triangles, and say for each triangle which three corners it has. A machine can read such a list, and it can compare two of them. Do they describe the same surface? For closed surfaces in one piece this is easy. Count corners minus edges plus triangles, and find out whether the surface has one side or two. These two answers decide it, for [there is a list of all such surfaces](/atom/top.surfaces.normal-form), and [no two of them agree in both](/atom/top.surfaces.classification).

Spaces of dimension four can be written down in the same way, with simplices that have five corners each. Again two lists lie before the machine. What should it compute?

In 1958 Andrei Markov proved that nothing will do. No procedure gives the right answer for all pairs of lists.

:::write guess line
How could one ever prove such a thing? What would you try to show about somebody who claims to have a procedure? Guess in one line.
:::

## A law as a curve

There is already a question that no procedure answers, and it is about groups. Take a few letters, say $a$ and $b$, and a few laws, for example $ab = ba$ or $a^3 = 1$. The letters and the laws [define a group](/atom/grp.free.presentation). Sometimes the laws are so strict that only the trivial group is left. No program can tell [for every list of laws](/atom/grp.undecidable.adian-rabin) whether this happens.

So we try to turn laws into spaces. Whoever can compare the spaces shall be forced to know something about the laws.

A letter is easy to turn into a curve. Take a sheet with two holes, and let $a$ be a walk once around the left hole and $b$ a walk once around the right one. Then a word is a longer walk. To read a walk, stretch a thread from each hole to the upper edge of the sheet. Write $a$ or $b$ whenever the walk crosses a thread from left to right, and $a^{-1}$ or $b^{-1}$ if it crosses from right to left. The word does not change if the walk is pushed about without touching a hole, except that a letter and its inverse beside each other may appear or vanish.

::live top-surgery/loops

A law says that some word is $1$. In the language of walks: this closed walk shall count as if one had not moved at all. The law $ab = ba$ becomes the walk $aba^{-1}b^{-1}$.

::drills spell

## Room for a bridge

Many words cannot be drawn on a sheet without crossings. The walk $aa$ is one of them. We want curves that do not meet themselves, and different laws shall have different curves that do not meet each other. So the sheet needs more room around it.

One more direction, call it height, is enough for the crossings. At each of them one strand goes over a [bridge][^bridge]. A second new direction, call it level, keeps different curves apart. Each curve gets a level of its own. The sheet with these two directions has dimension four.

[^bridge]: ![bridge]
  One strand goes up and over the other. Seen from above there is still a crossing.

But it has an edge, and the space is supposed to be closed, with no edge anywhere. This is repaired by [turning the sheet][^spun], as a half circle is turned into a sphere. Over each point of the sheet we put a whole sphere. Towards the outer edge, and towards the edges of the holes, the spheres shrink, and over the edge itself there is only a point. The height and the level are two directions on these spheres.

[^spun]: ![spun]
  A cut through the sheet with two holes. The spheres shrink to points at every edge.

:::atom top.surgery.spun-plane | A sheet with holes, turned
For each $n \ge 0$ the sheet with $n$ holes, turned in this way, is a closed space $X_n$ of dimension four. Its loops are those of the sheet. They form the free group on the walks around the $n$ holes.
:::

So $X_n$ is a space with $n$ letters and without laws.

## A sphere in the place of a curve

Now a law shall be imposed. A curve $c$ without double points lies in our space, with a thin tube around it, and we want it to become trivial. One could glue a disc to it. Then the curve could be pulled together across the disc. But the result would no longer be a space of dimension four near the curve.

There is a better way. Close to $c$ a point is described by two things: its *place* along the curve, which is a point of a circle, and its position across the curve, which is a point of a small ball of dimension three. A position that is not in the middle has a *direction*, a point of a sphere. So if the curve itself is taken out, a point near it has a place, a direction and a distance.

In the old space the distance can shrink to $0$. Then the direction loses its meaning, and the place remains: one arrives at a point of the curve. Now let it be the other way round. When the distance shrinks to $0$, the place loses its meaning and [the direction remains][^flat]. One arrives at a point of a new sphere.

[^flat]: ![flat]
  The same exchange on a surface. There a curve has only two directions, left and right, so the new sphere consists of two points. The surface of a ring turns into the surface of a ball.

:::pause
Why can the old curve be pulled together in the new space?
+++
Push it a little to the side, in one fixed direction. Then it is a circle of points with all places, one direction and one small distance. Let the distance go to $0$. All these points move to the same point of the new sphere, since only the direction counts there.
:::

This exchange is called *surgery* along $c$. Nothing else happens to the loops.

:::atom top.surgery.basic | What a surgery does
Surgery along a curve with a thin tube around it in a closed connected space of dimension four gives such a space again. Its loops obey the old laws and one new law, that $c$ is trivial. They obey no others, except those that follow.
:::

That nothing else happens comes from a count of dimensions. The curve is so thin in dimension four that taking it out changes no loops: a loop, and also a deformation of a loop, can get out of its way. And the sphere that is put in brings no loops of its own, since every loop on a sphere can be pulled together.

## Every list of laws is a space

Put the parts together. Draw each law as a curve with bridges, each one on its own level, and do all surgeries.

:::atom top.surgery.every-group | From laws to spaces
A program turns every finite list of letters and laws into a finite list of simplices. Their space is closed and has dimension four, and its loops form the group that the letters and laws define.
:::

Let us write $X(r_1, \dots, r_m)$ for the space with the laws $r_1 = 1, \dots, r_m = 1$, for a fixed number $n$ of letters. Now somebody comes with a procedure that compares spaces. Give them the space $X(r_1, \dots, r_m)$ and, beside it, a space whose group is trivial. If they say "the same", then the laws leave only the trivial group.

:::pause no
And if they say "different", do the laws then leave more than the trivial group?
+++
Not necessarily. Two spaces of dimension four can both have a trivial group and still be different. The sphere $S^4$ and the product $S^2 \times S^2$ are an example. In both of them every loop can be pulled together, but their Euler characteristics are $2$ and $4$.
:::

This is the gap in the idea. The space knows the group, but the group does not know the space. Different lists of laws for the trivial group could lead to different spaces, perhaps to infinitely many. Then no single space could serve for the comparison.

::drills gap

## The trade

Suppose that the laws leave only the trivial group. The curves of the laws may still be terribly tangled. Can one get rid of the tangle?

Look at the space just before the last surgery. Suppose that already there every loop can be pulled together. Then the last curve can be deformed into any other closed curve. In between it may cross itself, but in dimension four there is room, and it can be led past itself. So a [motion of the whole space](/atom/top.surgery.move-curves) carries the last curve to the other one. The surgery along the first curve then gives the same space as the surgery along the second, up to [one choice between two][^twist]. Let us call this a *trade*.

[^twist]: *One bit.* The directions around the curve may arrive twisted by a full turn when one has gone around it once. Two full turns can be undone, one cannot. So there are two cases, as [[top.surgery.one-bit]] shows.

A trade needs one curve too many. The other laws must leave only the trivial group without its help. Usually no law is superfluous. So we add some that are: the empty law $1 = 1$, drawn as a small circle that goes around nothing. It says nothing about the group. But a surgery along it is a surgery, and it changes the space. We add as many empty laws as there are letters.

Take two letters and the laws $aba^{-1} = b^2$ and $bab^{-1} = a^2$. [They leave only the trivial group.][^strict] Try to trade both laws away.

[^strict]: Divide both sides of the first law by $b$, from the right. It says $aba^{-1}b^{-1} = b$. The second law gives $ba^{-1}b^{-1} = a^{-2}$, so $aba^{-1}b^{-1} = a \cdot a^{-2} = a^{-1}$. Hence $b = a^{-1}$. So $a$ and $b$ commute, and the first law becomes $b = b^2$. One can also [transform the two laws](/atom/grp.free.eg-a-trivial-group-in-disguise) step by step until nothing is left.

::live top-surgery/trade

The way through is always the same, for all lists of laws. First trade the empty laws, one by one, for the walks around the holes, $a$ and $b$. This is allowed, since $r_1, \dots, r_m$ alone leave only the trivial group. After that the laws $a = 1$ and $b = 1$ do this work, and the laws $r_1, \dots, r_m$ are the superfluous ones. Trade them for empty laws.

At the end nothing in the list depends on $r_1, \dots, r_m$ any more. There are $n$ simple walks around the holes and $m$ empty laws, and with each of these $n + m$ curves goes a choice between two.

:::atom top.surgery.finite-list | Finitely many suspects
Let $r_1, \dots, r_m$ be laws in $n$ letters that leave only the trivial group. Then $X(r_1, \dots, r_m, 1, \dots, 1)$, with $n$ empty laws, is one of at most $2^{n+m}$ spaces.
:::

::drills trades

## Suspects whom nobody knows

There is one more thing to take care of. The number of suspects depends on $n$ and $m$. If the lists of laws become longer and longer, there may be more and more suspects. But [the question about groups](/atom/grp.undecidable.fixed-size) is unanswerable already for some fixed numbers $n$ and $m$ of letters and laws, where only the laws themselves become longer.

Fix such numbers. Let $L_1, \dots, L_N$ be all the suspects, the spaces $X(r_1, \dots, r_m, 1, \dots, 1)$ for which the laws leave only the trivial group. There are at most $2^{n+m}$ of them. Suppose there were a procedure that compares two spaces of dimension four. Then we could test laws:

1. Turn the laws $r_1, \dots, r_m$, with $n$ empty laws more, into a space.
2. Compare it with $L_1$, with $L_2$, and so on up to $L_N$.
3. If it is one of them, the laws leave only the trivial group. If not, they leave more.

But no program can test laws. So the procedure that compares spaces does not exist.

:::pause no
We have not said which spaces $L_1, \dots, L_N$ are, and we do not know it. Does this spoil the proof?
+++
No. The proof needs only that a program with the right answers exists. The lists of simplices for $L_1, \dots, L_N$ are finitely many finite lists, and there is a program in which they are written down. That we cannot point to it makes no difference. No program tests laws, whether we know it or not.
:::

Read the argument once more. It did not use the full power of a comparison. It would be enough to have $N$ procedures, one for each suspect, that recognise only this one. So for at least one of the suspects there is no such procedure.

:::atom top.surgery.no-procedure | Markov's theorem
No program decides for every two closed spaces of dimension four whether they are the same. There is even a single space $Z_0$ of this kind, with a trivial group, for which no program decides whether a given closed space of dimension four is the same as $Z_0$.
:::

"The same" means here that there is a homeomorphism. The theorem also holds for homotopy equivalence, and in every higher dimension.

:::recall guess
This was your guess. Where in the proof does it stand?
:::

:::write suspects proof | From many programs to none
Let $S_1, S_2, S_3, \dots$ be a list of questions of yes or no that a program can write down one after the other, and suppose that no program answers all of them correctly. Suppose that a program turns each $S_k$ into a space $Z_k$, such that the $Z_k$ with the answer yes belong to finitely many kinds, and none of the $Z_k$ with the answer no belongs to one of these kinds. Prove that for one of these kinds no program decides whether a space belongs to it.
+++ hint
Suppose there were a program for each of the kinds. How many programs are that?
+++ hint
What does the answer look like if there is no kind at all?
+++
Let $L_1, \dots, L_N$ be the kinds to which the $Z_k$ with the answer yes belong. If $N = 0$, all answers are no, and a program that always says no would be right. So $N \ge 1$.

Suppose that for each $i$ there is a program $A_i$ that decides whether a space is of the kind $L_i$. Then the following is a program: compute $Z_k$, ask $A_1, \dots, A_N$, and say yes if one of them does. These are finitely many programs, so they can be parts of one. If the answer to $S_k$ is yes, $Z_k$ belongs to some $L_i$, and the program says yes. If the answer is no, $Z_k$ belongs to none of them, and the program says no. So it answers all questions correctly, against the assumption. Hence at least one $A_i$ does not exist.
:::

::drills logic

## What is not known

The proof shows that some space cannot be recognised by any program, and it does not say which one. The simplest closed space of dimension four, the sphere $S^4$, is not among the suspects. They all have the Euler characteristic $2 + 2m$, with $m \ge 1$, and the sphere has $2$. Whether a program can recognise the sphere is [an open question][^open].

[^open]: S. Friedl, T. Hirsch and M. Kegel, *The unsolvability of the homeomorphism problem*, arXiv 2603.23630, version 2 of November 2026.

[^three]: G. Kuperberg, *Algorithmic homeomorphism of 3-manifolds as a corollary of geometrization*, Pacific Journal of Mathematics 301 (2019).

One dimension lower the matter is different. For closed spaces of dimension three that have an orientation there is a procedure that compares any two of them. [It rests][^three] on the geometrisation theorem, which Grigori Perelman proved in 2002 and 2003.

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- To show that a question has no procedure, hide in it a question that is known to have none.
- If the translation loses something, count how much. Finitely many cases do no harm, even if nobody knows them.
- Add something superfluous, and there is room for a trade.
- In a space where every loop can be pulled together, a tangled curve is as good as a small circle.
:::

## Problems

::problem x.top.surgery.same-group
