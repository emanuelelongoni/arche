---
level: treatise
unit: uniform-fibres
title: The same number over every point
question: How little need one know of a group that moves things about?
---
Everything, one would think. In fact one can give away almost all of it, a little at a time, and something can be proved with what is left at every stage. There are five stages, and each is an inquiry.

::ladder

Think of a cube that is turned, and of the colour on top. The turns that bring up one colour are the *fibre* over it. The colours are points that the group moves, and all that follows is about such points. Turn the cube, and let it give up what we know, one thing after another.

::fading

## Fibres: we know who does it

@ fibres
At first nothing is hidden. We know the group, the subgroup, and which element carries which point where. So we can say *why* the same number stands over every point: one group moves every fibre. It is the only stage at which one can name an element and a point, and say where the one carries the other.

## Coset actions: we forget the names

@ coset-actions
Rub out the names of the points and keep only how they are moved. Then a set on which the group can carry any point to any other is known completely by one subgroup, the elements that leave one point alone. Even that is too much. Had we started from another point, we might have found another subgroup, but always one conjugate to the first, that is, of the form $gHg^{-1}$. Up to this, nothing is lost: *to know the ways in which a group can move points, any point to any other, is to know its subgroups up to conjugacy.*

## Counting orbits: we forget who moves what

@ orbit-counting
Let group and set be finite, and keep only a number for each element: how many points it leaves alone. The points may fall into several orbits, of different sizes, and nothing is even any more. And still the numbers know one thing exactly. Their average is the number of orbits, that is, of the parts that never mix.

This is the first real loss. Let $S_6$ act on the cosets of two of its subgroups, both of order four:

$$\begin{gathered}
\lbrace e,\ (1\,2)(3\,4),\ (1\,3)(2\,4),\ (1\,4)(2\,3)\rbrace,\\
\lbrace e,\ (1\,2)(3\,4),\ (1\,2)(5\,6),\ (3\,4)(5\,6)\rbrace .
\end{gathered}$$

Each time there are $180$ cosets, and every element of $S_6$ leaves exactly as many of them alone in the first action as in the second. But the two actions are not the same. The first subgroup never moves $5$ and $6$, the second leaves no number alone, so they are not conjugate. The numbers cannot tell the difference. For how many cosets an element leaves alone depends only on how many of its conjugates lie in the subgroup, and in both subgroups there are the identity and three products of two swaps, which are all conjugate in $S_6$.

## The index: we forget the elements

@ index
Of all these numbers keep one, that of the identity, which leaves everything alone. So we know only *how many* points there are. What can that say? That there is little room. A group of order $36$ that moves four points about, and can carry each to each, has only $24$ ways to do it. So some of its elements other than the identity do nothing at all, and together with the identity all such elements form a normal subgroup that nobody had asked for. The smaller the index, the more is forced.

## Fixed points: we forget even the number

@ fixed-points
At last keep only what remains when the number is divided by a prime $p$. If the order of the group is a power of $p$, this remainder still says how many points nobody moves, up to multiples of $p$. A group of order nine moves twenty points about. Twenty leaves two on division by three, so at least two points stand still. We do not know which, and we do not know the group. But they are there.

## Going down is not getting weaker

Read from top to bottom, less is known at each step. Read for what can be done with it, each step reaches further. A reason that needs the names of the elements helps only someone who has the elements. A remainder can be known when nothing else is, and that is how one proves that a thing exists before anyone has seen it. So the last inquiry finds a fixed point in a set of which it knows only the size, where the first, which asks what each element does to each point, would have nothing to work with.

## Around it

- **Before it.** Groups, subgroups, and the powers of one element. `first-words`
- **After it, by the last step.** A fixed point can be a subgroup. One chooses what the group moves, and the remainder does the rest. `at-a-prime`
- **After it, by the third step.** The number of points that an element leaves alone is the trace of a matrix. Ask what other matrices can stand there, and representations begin. Over the complex numbers the two different actions above become one and the same representation. `representations`
- **The same idea elsewhere.** Sheets of a covering, solutions of a linear system, primes in a larger ring of numbers, if each is counted as often as it should be. `same-number`
