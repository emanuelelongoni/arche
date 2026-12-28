---
level: inquiry
unit: fibres
way: argument
title: Uniform fibres
question: Why is something counted the same number of times over every point?
---
The points that a map sends to one place are its *fibre* over that place. Suppose a map has fibres that are all of one size. Why should that be?

Because a group moves the points of each fibre about, so that every point can be moved to every other, and in one way only.

That is one sentence, and it can be proved in two lines. Fix a point $x$ in the fibre and send each element $g$ of the group to $g \cdot x$. Every point of the fibre is reached, and none twice. So the fibre is as large as the group, and the size of the group does not depend on the fibre.

What remains is to find the group. That is where the thought lies, and it is found in three places.

@ equal-cosets orbit-map ambiguity
| The map | Its fibres | What moves them |
|---|---|---|
| from $G$ to the cosets of $H$ | the cosets themselves | $H$, by multiplying on the right |
| from $G$ to the places that $x$ can reach | all $g$ that carry $x$ to $y$ | $G_x$, the elements that leave $x$ alone |
| from $H \times K$ to the products $hk$ | all ways to write one product | $H \cap K$, by passing an element from $h$ to $k$ |

## Is it one sentence or three?

@ product-size
The first row is the second: let $G$ move the cosets of $H$, and $H$ is what leaves the coset $H$ alone. The third is the second as well: let the pairs $(h, k)$ do the moving, and let $(h, k)$ carry $x$ to $hxk^{-1}$. From $e$ one then reaches exactly the elements of $HK$, and the pairs that leave $e$ alone are the $(h, h)$ with $h$ in both groups. Whoever knows one of the three proofs knows all of them, once they see what is acting on what.

## Take each word away

**In one way only.** Without these words several elements of the group may lead to the same point, few in one fibre and many in another. Then the fibres may differ. Let the pairs $(h, k)$ move the elements $x$ of the whole group to $hxk^{-1}$. They cut it into the pieces $HgK$, and one piece may be larger than the next: in $S_3$, with $H = K = \lbrace e, (1\,2)\rbrace$, one piece has two elements and the other four. `index`

@ orbit-map
**A group.** Let the moves be such that one cannot undo them. Take three points $p$, $q$, $r$ and three moves: leave everything alone, send everything to $q$, send everything to $r$. Two of the moves leave $q$ at $q$, but only one carries it to $r$. To compare two fibres one has to come back, and from these moves one cannot.

@ without-finiteness
**Finite.** We never said it. Fibre and group are matched, point by point, in any case. Only the division has to go. One can still say that $HK$ is made of as many cosets of $K$ as $H$ has cosets of $H \cap K$, and that holds for infinite groups too.

## The other way round

Suppose somebody tells you that the fibres of a map are all of one size, $n$. Is there a group behind it?

There is always one. Number the points of each fibre from $1$ to $n$ and let a cyclic group of order $n$ turn all the fibres at once. But this group knows nothing. It was made from our numbering, and as soon as a fibre has three points or more, another numbering can give another group of moves. So a group is not the *cause* of equal fibres, and one can have the count without it. What a group that is there before any choice gives is a reason: one knows that the fibres are alike without having counted any of them. And it gives something that a number cannot hold, namely what it means to go from one point of a fibre to another.

@ origin
A fibre with such a group is almost the group. It lacks only the point that would be called $e$, and every point is equally fit for it.

@ transversals permute
From here two side paths leave. One chooses a point in every fibre and asks what the choice costs. The other asks when the products $hk$ are not only evenly counted but closed, so that they are a group again.

## Around it

- **Before it.** To know that every element can be undone, and what a subgroup is. `subgroups`
- **Beside it.** Solutions of a linear system, moved about by the solutions for zero. Here the sentence holds word for word. `elimination` The ways to place a normal extension of a field inside a larger field, moved about by its symmetries. `symmetric-extension` Loops that move the sheets over a point, though there several loops may make the same move. `coverings`
- **After it.** Take "in one way only" away on purpose, and count all the same. `orbit-counting`
