---
title: Half of every triangle
question: What stays the same, however a surface is bent?
subject: Topology
treatise: counting-holes
needs: >-
  You need angles, and that those of a triangle in the plane add up to $180^\circ$. A sphere of radius $1$ has the area $4\pi$. The rest is counting.
---

A small planet with mountains and hollows. *Turn it, and press on it to raise the land.*

[[raise|Raise]] [[dig|Dig]] [[anew|Another planet]]

It has peaks, and it has hollows, from which every way leads up. And it has passes: there the land rises on two sides and falls on the two others. The picture counts all three.

Make as many mountains as you like, in the sea and on the land. **Peaks less passes and hollows added: it is always $2$.** Now make the planet a ring.

[[ball|A ball]] [[ring|A ring]] [[double|A double ring]]

On the ring it is $0$, whatever you do. On the double ring it is $-2$. One can count quite different things on a surface, peaks, angles, countries or winds, and each time these numbers come out. There is one reason for all four, and it is about triangles: *each of them has one half to take away.*

## One half each
@ What can be counted on a surface made of triangles?

[[ball|A ball]] [[ring|A ring]] [[double|A double ring]]

[[#mesh]]We look only at surfaces that are made of finitely many flat or bent triangles. Each has three different corners. Two different triangles have nothing in common, or one corner, or one whole edge. Two triangles lie at each edge, and round every corner the triangles form a single closed round. Such a surface is *closed*: it has no border. We also ask that it is in one piece.

Let there be $V$ corners, $E$ edges and $F$ triangles. Each triangle has three edges, and each edge belongs to two triangles, so $3F=2E$. Hence
$$V-E+F=V-\tfrac32F+F=V-\tfrac12F .$$
This number is called the *Euler characteristic*, and we write $\chi$ for it.

[[#share]]Read the right side like this. Each corner has $1$. Each triangle takes $\frac12$ away, and *it may share this out among its three corners as it likes.* For a corner $v$ let $k(v)$ be $1$ less all that was taken from it. Then, however the triangles share,
$$\sum_v k(v)=V-\tfrac12F=\chi .$$

That is the whole idea. {share} A triangle can share by height, by angle, or equally, and each rule tells something else about the surface. But the sum knows nothing of the rule.

*And it does not depend on the triangles.* Put a new corner into a triangle and join it to the three others: there is one corner more, and there are two triangles more. Put a new corner on an edge and join it to the two corners opposite: the same. In a quadrilateral of two triangles take the other diagonal, if it is not an edge already: nothing changes. {steps} Nor does it change if the whole surface is cut into triangles in quite another way. For [$\chi$ can be counted from the loops of the surface](/atom/top.simplicial.euler), and [these do not depend on the triangles](/atom/top.singular.simplicial). So $\chi$ belongs to the surface. For the ball we shall not need this.

## By height
@ Why do the passes balance the peaks?

[[#middle]]Give every corner a height, no two the same. (If two are equally high, number the corners and let the one with the larger number count as the higher one. The picture does so.) Then each triangle has a highest corner, a lowest one and *one in the middle*. Let it take the whole half from the corner in the middle.

What is left at a corner $v$? Walk once round it, along the edges opposite to it. You meet corners that are higher than $v$ and corners that are lower. A triangle at $v$ takes from $v$ exactly if one of its two other corners is higher and one is lower. So $v$ loses $\frac12$ at each change between higher and lower. *Press a corner, and see.*

- No change: all around is lower, or all is higher. That is a *peak* or a *hollow*, and $k(v)=1$.
- Two changes: one side goes up and the other down. That is an ordinary slope, and $k(v)=0$.
- Four changes: up, down, up, down. That is a *pass*, and $k(v)=-1$.

[[#sum]]There can be more changes too. With $2j$ of them, where $j\ge2$, one has $k(v)=1-j$, and we count that as $j-1$ passes in one place. So
$$\text{peaks}-\text{passes}+\text{hollows}=\chi .$$

If the land changes and there is one peak more, and as many hollows as before, there is one pass more too. One cannot have the one without the other.

There is always a highest corner and a lowest one. *So on a ring there are always at least two passes*, for the sum is $0$. {height} {T0: For a smooth surface with a smooth height, on which the ground is level only at ordinary peaks, passes and hollows, the same is true. Marston Morse made a theory of it.}

## By angle
@ What does a corner know of the whole?

[[#angle]]Now the triangles are flat, and each takes from its corners by their angles: from a corner with the angle $\alpha$ it takes $\frac{\alpha}{360^\circ}$. The three angles make $180^\circ$, so it is one half in all.

Let $s$ be the sum of the angles that meet at $v$. Then $k(v)=1-\frac s{360^\circ}$. So $360^\circ-s$ is what is missing at the corner to a full turn. Cut the corner open and lay it flat, and it is the gap. (If the angles make more than a full turn, the pieces overlap, and the overlap is a gap with a minus.) At a corner of a cube three right angles meet, and $90^\circ$ are missing. There are eight corners, and $8\cdot90^\circ=720^\circ$. *Pull the corners of the solid in the picture.*

**All that is missing makes $360^\circ\cdot\chi$ together.** {angle} On everything that is a ball it is $720^\circ$. René Descartes knew this for convex solids, and it stands in a manuscript of which only a copy was left.

Whoever makes one corner sharper takes something from the others. On the ring the outside has corners at which something is missing, and inside there are corners with too much. The two cancel to the last degree.

[[ball|A ball]] [[ring|A ring]]

[[#girard]]*Why is it $2$ for the ball?* Here is a proof that needs no steps from one division to another. Draw the triangles on a sphere of radius $1$, with arcs of great circles for edges, and each so small that it lies within less than half of the sphere. Now angles may be more than one expects: **a triangle with the angles $\alpha,\beta,\gamma$, in radians, has the area $\alpha+\beta+\gamma-\pi$.**

*Proof.* Two great circles that cross at the angle $\alpha$ bound two opposite slices, and these cover the part $\frac{2\alpha}{2\pi}$ of the sphere, that is, $4\alpha$ of its area $4\pi$. The three circles of the triangle give three such pairs. Together they cover the whole sphere once, but the triangle and its opposite one three times. So $4\alpha+4\beta+4\gamma=4\pi+4A$, where $A$ is the area. $\square$

Now add the areas of all $F$ triangles. They make $4\pi$. The angles make a full turn at each corner, $2\pi V$ in all. So $4\pi=2\pi V-\pi F$, and that is
$$V-\tfrac12F=2 .$$
Adrien-Marie Legendre proved it like this in 1794. {girard} The surface of a convex solid can be drawn on a sphere in this way: put a lamp inside, and the edges cast arcs of great circles. And our planet is seen from its centre as a sphere too. So for all of these $\chi=2$. If a solid has sides with more than three edges, divide them by diagonals: each brings one edge and one side more, and $V-E+F$ stays as it is.

## In equal parts
@ Why are there always twelve pentagons?

[[#dual]]The third rule is the simplest. Each triangle takes $\frac16$ from each of its corners. If $n$ triangles meet at $v$, then $k(v)=1-\frac n6=\frac{6-n}6$. So
$$\sum_v(6-n_v)=6\chi .$$

Draw a country round every corner, with a border across every edge. Then a corner with $n$ triangles becomes a country with $n$ neighbours, and wherever countries meet, there are three of them. So this is a law about maps. A country with six neighbours counts nothing, one with five counts $1$, one with seven counts $-1$.

**On a ball the sum is $12$.** *If all countries have five or six neighbours, exactly twelve have five.* {six} It is so on a football, on the shell of many viruses, and on the molecule of sixty carbon atoms. The hexagons may be very many. The twelve do not go away.

[[ball|A ball]] [[ring|A ring]] [[double|A double ring]]

On the ring hexagons alone are enough. On the double ring there must be countries with more than six neighbours.

And if every country has the same number $n$ of neighbours, on a ball, and at least three, then $V(6-n)=12$. So $n$ is $3$, $4$ or $5$, and there are $4$, $6$ or $12$ countries. So lie the sides of the tetrahedron, of the cube and of the dodecahedron. [Exchange corners and sides](R:dev.geo.motions.solids.three-pentagons), and one has the octahedron and the icosahedron.

## The wind
@ Can one comb a ball?

[[#wind]]The fourth count needs no numbers to share. Take $V-E+F$ and let things cancel in pairs: a corner with an edge that ends in it, or an edge with a triangle that it bounds. Each pair counts $1-1=0$. Think of an arrow from the one to the other, as if a wind blew there. What is in no pair is *calm*.

**The calm corners, less the calm edges, and the calm triangles added make $\chi$.** {wind} So on a ball it can never blow everywhere: at least two things are calm. On the ring it can. Go round it always in the same direction: let each corner blow into the edge in front of it, and each of the other edges into the triangle in front of it. In the picture of the ring all is paired, and nothing is left.

[[ball|A ball]] [[ring|A ring]] [[double|A double ring]]

[[#crown]]{T0: A wind that blows along a smooth surface, without jumps, obeys the same law. Walk once round a place without wind, in a small circle, and count how often the wind has turned round, measured against a direction that stands still. That is $1$ for a whirl, a source or a drain, and $-1$ where two streams meet and part. If there are only finitely many calm places, these numbers add up to $\chi$. Henri Poincaré proved it for surfaces, and Heinz Hopf in all dimensions in 1926.}

So at every moment there is a place on the Earth where no wind blows along the ground, if the wind has no jumps. On a ball with hair there is always a place where it does not lie smoothly, however one combs it. A ring can be combed.

## Handles
@ Which numbers can come out?

[[#handle]]Cut a triangle out of a surface, and another one far from it. Glue the two borders together, corner to corner. Seen from outside, one goes round to the left and the other to the right as they are glued. The surface has a handle now, or if the triangles lay on two surfaces, these have become one. (If both holes are in one surface and both borders go round in the same sense, the number is the same, but the surface has only one side, and it has no place in space without cutting through itself. With two surfaces that cannot happen, for one may turn one of them inside out first.) Three pairs of corners have become three corners, and two triangles are gone. So $V-\frac12F$ changes by $-3+1=-2$.

[[ball|A ball]] [[ring|A ring]] [[double|A double ring]]

*So a ball with $g$ handles has*
$$\chi=2-2g .$$
The ring is a ball with one handle and has $0$. {handle} And what we saw becomes a law for all of them. On a ball with $g$ handles there are at least $2g$ passes. The angles that are missing make $720^\circ\cdot(1-g)$. If $g\ne1$, one cannot comb it.

And there is nothing else. Take a closed surface on which *clockwise* means the same everywhere, by whatever way one walks. [It arises from a polygon by gluing its sides in pairs](/atom/top.surfaces.words), and [so it is a ball with handles](/atom/top.surfaces.normal-form), if one asks only how it hangs together, and not how it lies in space or is knotted there. Among these surfaces [the one number says which it is](/atom/top.surfaces.classification). Whoever walks over a planet in the fog, and adds up what is missing at the corners, knows in the end how many handles it has.

## What stands behind the number
@ Is it only a number?

[[#behind]]$2-2g$ is $1-2g+1$, and each of the three has a meaning. The surface is in $1$ piece. There are $2g$ closed ways on it that bound nothing, and of which none comes from the others: on the ring, one along and one across. And it closes off $1$ space inside.

[[ball|A ball]] [[ring|A ring]] [[double|A double ring]]

The picture shows how the wind finds them. All corners but one blow towards that one, each into the first edge on its way. Then all triangles but one are reached across the edges that are left, each from its neighbour, and the edge between them blows into it. What stays calm is $1$ corner, $1$ triangle and $2g$ edges. Each of these edges, with the ways from its two ends to the calm corner, closes a round. These are the closed ways.

*Why does this work, and why are these all?* When we add sets of edges, we keep the edges that are used an odd number of times. So what two ways have in common cancels. We call a set of edges a *round* if an even number of them meets at each corner. A sum of rounds is a round. The border of a set of triangles consists of the edges with only one of the two triangles in the set. It is a round, for if one walks once about a corner, one goes into the set as often as out of it. The ways to the calm corner contain no round except the empty one, for take the corner of it that is farthest out, and only one edge meets there.

- All triangles are reached. If not, the border of those that are reached would consist of edges on the ways, for across every other edge one can go on. And it would not be empty. For without a border the triangles round each corner are all in the set or all outside, and then the surface would be in two pieces.
- So $V-1$ edges are on the ways, $F-1$ are crossed by the wind, and $E-(V-1)-(F-1)=2-\chi=2g$ are calm.
- No sum of one or more different ones of the $2g$ closed ways is a border. For the wind crosses none of their edges. So if a triangle belongs to the set, the one from which it was reached does too, and the other way round. Then all belong to it or none, and the border is empty. But each calm edge lies in only one of the closed ways.
- Every other round comes from these and from borders. As long as it has edges that the wind crosses, take one of those nearest to the calm triangle, and add the border of the triangle that the wind enters across it. This edge is gone then, and new crossed edges can only be such as lead on from that triangle, farther out. In the end no crossed edge is left. For each calm edge that is left add its closed way. What remains lies on the ways, and so it is empty. {loops}

[This holds in every dimension](/atom/top.simplicial.euler), for everything that is made of finitely many corners, edges, triangles, tetrahedra and so on, as long as any two of them that meet have exactly one whole corner, edge or side in common. Count the corners, less the edges, and the triangles added, less the tetrahedra, and so on. The result is the number of pieces, less the number of independent loops, and the number of independent cavities added, and so on, where they are counted modulo two as here, or with the numbers of another field. The left side can be counted by anyone who has cut the thing into such parts. [The right side does not depend on the parts](/atom/top.singular.simplicial). And if one replaces the numbers by groups, they say more than the sum: that is homology.

How loops can tell a space from another is told in [Loops and coverings](/treatise/loops). Here they were only counted.

::inquiries
