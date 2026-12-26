---
level: inquiry
unit: fibres
title: Uniform fibres
stage: First of five. Nothing is hidden yet.
question: Why is something counted the same number of times over every point?
---
A cube stands on a table, each face painted in a colour of its own. Lift it, turn it, and put it down so that it fills the same space as before. In how many ways can it stand?

Ask which colour is on top. There are six answers. With that colour on top, the cube can still be turned about the upright axis, and it fits in four ways. So there are $6 \cdot 4 = 24$. Or ask which of its corners has come to the place nearest to you. There are eight, and for each of them three ways to turn about the long diagonal through that place: $8 \cdot 3 = 24$. Or ask which of its edges lies between the top and the side on the left. There are twelve, and two ways for each: $12 \cdot 2 = 24$.

::cube

## What one knows without looking

@ equal-cosets orbit-map
Nobody checks that red on top leaves as many ways as blue on top. One knows it. But what does one know? If the cube stands in two ways, both with red on top, then a turn about the upright axis leads from the one to the other. That turn has nothing to do with red. The same four turns are there under every colour, and no two of them do the same. So the four is not a number that belongs to a colour. It is the size of one small group, seen six times. The positions that show one colour on top are called the *fibre* over that colour, and each of the six fibres is moved by the same four turns.

## Two axes

@ product-size
Now allow only two kinds of move: first a turn about one long diagonal, then a turn about the upright axis. That makes $3 \cdot 4 = 12$ journeys, and they end in twelve different places. Twelve is exactly half of all there are, and yet these twelve are no group. Make two such journeys one after the other, and you may land outside.

@ ambiguity
Take larger groups: the eight turns that send the upright axis to itself, perhaps upside down, and the eight that do the same with the axis from left to right. Now there are $64$ journeys and only $16$ places, and each place is reached exactly four times. The four are what the two groups have in common: do nothing, or make a half turn about one of the three axes through the faces. A journey is a product $kh$, first $h$ and then $k$. If $x$ lies in both groups, then $(kx^{-1})(xh)$ is a journey to the same place, and there are four such $x$.

@ permute
And if the eight turns of the upright axis are put together with the three about a long diagonal, the $24$ journeys reach every place once. This time the order of the two kinds does not matter: whichever is made first, everything can be reached.

## A place to count from

@ transversals
To tell a friend how the cube stands, you say which colour is on top, and then how far the cube is turned. But turned from where? For each colour somebody must choose one position to count from. Six choices, and any will do. Some are better than others: the six turns that send one long diagonal to itself put each colour on top exactly once, and they are a group. A choice that is itself a group is a gift. It is not always to be had. For the half turn about the upright axis, with the turn that does nothing, no choice of one position from every pair is a group. Such a group would have twelve elements, and the only one with twelve contains this half turn itself.

@ origin
There are $24$ positions and $24$ turns, and it is tempting to think that they are the same. They are not. Among the turns one is special, the one that does nothing. Among the positions none is. Choose one of them, call it the first, and every position gets the name of a turn. Choose another, and all the names change, while the turn that leads from one position to another stays what it was. It is the same with the four positions that have red on top and the four turns that move them. A fibre is a copy of a group that has lost its beginning.

## The cube worn down

@ without-finiteness
Now let the cube wear down to a ball. It can be turned in infinitely many ways, any of its points can be on top, and to divide the one infinity by the other means nothing. But look at the ways that have a given point on top. They form a circle, one position for every angle about the upright axis, and it is the same circle under every point, for the same reason as before. The counting is gone. What we knew before we counted is still there.

One thing is lost. For the six colours we could choose where to count from. For the ball, too, one can choose for each point, but never so that the choice changes smoothly from point to point. If a point is on top, the ball is still free to turn about the upright axis, and its position is known once one says which direction at that point shows towards you. So a smooth choice would be a direction at every point of the sphere, a way to comb it flat, and there is none.

## Around it

- **Before it.** What is a subgroup, and how does one recognise it? `subgroups`
- **Beside it.** One solution of a system of linear equations gives all the others by adding the solutions for zero. These too are copies of one thing that has lost its beginning. `elimination`
- **After it.** Paint the faces in two colours only. There are $2^6 = 64$ ways, and $64$ is not divisible by $24$. Some cubes now look the same from several sides, and evenness is lost. How many different cubes are there? `orbit-counting`
- **Further up.** Why can the ball not be combed? There every small piece has a place to count from, and the whole has none. `bundles`
