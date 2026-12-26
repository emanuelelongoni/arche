---
level: inquiry
unit: fixed-points
title: Fixed points
stage: Fifth of five. Even the number is forgotten, except for its remainder.
question: When, and why, does a number prove that a thing is there?
---
Five beads are threaded on a ring, and each has one of three colours. The ring lies before you, and you count the arrangements as you see them: $3^5 = 243$. Now turn the ring by one place, and again, until it is back. Which arrangements have you seen on the way?

Either five different ones, or always the same. It is always the same only if all beads have one colour, and there are three such rings. All others come in families of five. So $243 - 3$ is a multiple of five, and you know it without dividing.

::ring

## Five beads and four

@ congruence
Why can a family not have two members, or three? If a turn by some places brings the ring back, then so does every repetition of it, and with five beads the repetitions of any turn, except the one that does nothing, are all five turns. With four beads this is not so. Let black and gold alternate, and the ring is back after two places. But two is still even. The families have one member, two or four, and $3^4 - 3 = 78$ is a multiple of two, though not of four.

What counts is the group that turns. If the number of its elements is a power of a prime $p$, then a family has either one member, or a multiple of $p$. So in every finite set that such a group moves, *the number of all things and the number of things that never move leave the same remainder on division by $p$.*

## Beads from a group

@ cauchy
Take the elements of a finite group as colours, and use only rings $a, b, c, d, f$ of five beads with

$$abcdf = e .$$

May we still turn? Yes: then $a$ is the inverse of $bcdf$, and so $bcdfa = e$. The product may be read from any bead.

How many such rings are there? Four beads can be chosen freely, and the fifth is then determined. So the number is $|G|^4$. Suppose that five divides $|G|$. Then it divides the number of rings, and so it divides the number of rings that never move. One of these we know, with $e$ five times. So there are at least four more. Such a ring has five equal beads, say $a$, and $a^5 = e$.

So every finite group whose order is divisible by five has an element of order five, and the same holds for every prime. We have not found the element. We know that it is there because a number would be wrong without it.

## Reading from another bead

@ conjugating-itself
What if the product is not $e$? Let it be $x$, if one begins to read at the bead $a$. If one begins at the next bead, it is $a^{-1}xa$, a conjugate of $x$. Some products do not change, whatever the beads are: those $x$ for which $a^{-1}xa = x$ for every $a$. They commute with everything. Is there such an $x$ besides $e$? Now we may put the ring aside, for the question is about the group and its conjugates.

Let the order of the group be a power of a prime $p$, and not $1$. Let the group move its own elements, so that $g$ carries $x$ to $gxg^{-1}$. The number of all elements is a multiple of $p$. So is the number of those that never move. One of them we know: it is $e$, once more. So there are others. In every such group something besides $e$ commutes with everything.

## Numbers on the beads

@ beads
Write the numbers $0, 1, 2, 3, 4$ on five beads and thread them. This time let two rings be the same if one can be turned into the other. Then there are $4 \cdot 3 \cdot 2 \cdot 1 = 24$ rings, for one may begin to read at $0$. A group of five elements moves these rings, but not by turning: it adds $1$, $2$, $3$ or $4$ to every number, or nothing, and after $4$ comes $0$ again. A ring comes out the same only if the step from each bead to the next is always equally large. It can be $1$, $2$, $3$ or $4$. So four rings never move, and $24 - 4$ is a multiple of five. For every prime $p$ this says that $1 \cdot 2 \cdots (p-1)$ leaves the remainder $p - 1$ on division by $p$.

## What the number needs

For the element of order five something was brought from outside. Nobody had asked for a ring. We made a set in which the things that never move are the things we want, and one more that we know already, and we chose the group that moves it. The one we know is needed. A remainder that is not zero proves that something never moves. A remainder of zero allows that there is nothing. It became a proof because the ring with $e$ five times was there, and one alone is not a multiple of five.

## Around it

- **Before it.** The size of a family divides the order of the group. `fibres`
- **Beside it.** In analysis, too, one proves that a thing exists by finding a point that does not move, and there it is distances that shrink, not remainders. `contraction`
- **After it.** Let the things that are moved be subsets of a group. Then what never moves gives subgroups whose order is a power of $p$. `at-a-prime`
