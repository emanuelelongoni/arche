---
title: Coming back
question: Must a thing return to where it began?
subject: Dynamics
treatise: recurrence
needs: >-
  You need matrices of two rows and [the lines that they keep](R:dev.lin.invariant.lines.ten-times), [calculating with remainders](R:dev.nt.division.linear-congruence.what-remainders-keep), and complex numbers. A region is any set that has an area.
---

A cat, and a rule. Stretch the square into a long slanting strip, cut the strip along the lines of a grid, and put the pieces back into the square.

**Draw something on the picture first.** It will come back with the cat.

[[film|Run the film]] [[clean|A clean picture]]

In numbers, the point $(x,y)$ goes to $(2x+y,\ x+y)$, and of each coordinate only the part after the decimal point is kept. The opposite sides of the square belong together, so nothing is torn. The determinant $2\cdot1-1\cdot1$ is $1$, so no area changes. And the rule can be undone, by $(x,y)\mapsto(x-y,\ 2y-x)$.

Nothing is lost, then. Can everything be found again?

## Driven apart
@ What must happen when a map stretches and folds?

After three steps the cat is gone. Take two points close together. As long as one does not cut, their difference is moved by the matrix $\begin{pmatrix}2&1\\1&1\end{pmatrix}$, which has two directions of its own. Along one it stretches by $\frac{3+\sqrt5}2=2.618\ldots$, along the other it shrinks by the same factor. [[#apart]]Almost every small difference has a part in the first direction, and after ten steps this part is about $15{,}000$ times as large. {stretch}

So let somebody know the start only to four digits. The first coordinate after ten steps is $10946x+6765y$, and over the little square in which the start may lie this runs through a length of about $1.77$, before anything is cut. The second one, $6765x+4181y$, runs through about $1.09$. Both are more than $1$, and so, after cutting, each takes every value from $0$ to $1$. So nothing can be said about the first coordinate, and nothing about the second, each taken by itself, although the rule contains no chance at all. The stripes you see are the first direction. Its slope is $\frac{\sqrt5-1}2$, with $y$ counted downwards as in the picture, an irrational number, so a line in this direction never closes. It winds round the square for ever, and comes near every point. {line} For it meets the left side at places that move on by the same irrational amount. Two of them are as near together as you like. Say that one comes $q$ windings after the other. Then go on by $q$ windings each time. All these steps are equally small and go the same way, so they leave no gap.

## Forgotten
@ When does the average over time equal the average over space?

Something has settled. Halfway through the film, hold up a window, and it holds about as much grey as the whole picture does on average. Is that a law? On a square without grain, with all its points, it is. [[#ink]]Pour ink on a region $U$, any set that has an area, let the rule run, and look at any region $V$ whose area is not $0$.

**After many steps the share of ink in $V$ is as near as you like to the share of $U$ in the whole square.** The ink has *mixed*. Through a window that stays where it is, one can no longer see where it was poured. {mixing}

*Proof.* Take pictures apart into waves,

$$e_{m,n}(x,y)=e^{2\pi i(mx+ny)} .$$

Put the rule into a wave, and it becomes another wave, since

$$\begin{aligned}&m(2x+y)+n(x+y)\\&\qquad=(2m+n)\,x+(m+n)\,y .\end{aligned}$$

So $(2m+n,\ m+n)$ takes the place of $(m,n)$. Apart from $(0,0)$ each pair runs away for ever, and never comes to the same place twice, because a pair of whole numbers never lies in one of the two special directions. {runaway} Undoing the rule drives the pairs away as well. (When the film runs, the picture shows at each point what was shown before at the point that has come there. So in a picture that runs it is $(m-n,\ 2n-m)$ that takes the place of $(m,n)$.)

Now take two pictures $f$ and $g$ that are sums of finitely many waves, each wave with whole numbers $m,n$ and multiplied by a complex number of its own. Let $f$ run $k$ steps, multiply by $g$, and take the average over the square. The product of two waves averages to $0$, unless their pairs add up to $(0,0)$. For large $k$ all waves of $f$, except the constant one, have run so far that none of them is the opposite of a wave of $g$. So nothing is left but the product of the two constants, and these are the averages of $f$ and of $g$.

A region need not be such a sum, but it can be approached by such sums as closely as one likes, if the error is measured as a length, by the root of its average square. (A region is a real picture, with $1$ inside and $0$ outside, and the real part of a sum that approaches it is again such a sum, and no farther off. So the sums can be taken real.) {near} For continuous pictures this is [Fejér's theorem](/atom/ana.fourier.fejer) in two dimensions. That a region can be approached by continuous pictures belongs to the theory of area. The rule does not change that error. And [a scalar product is in size at most the product of the lengths](R:dev.lin.nearest.length.at-most-three). So if $f$ and $g$ are regions, and the errors are at most $\delta$, the average of their product changes by at most $\delta+(1+\delta)\,\delta$, for every $k$. So the statement passes to all regions. $\square$

It says more than it seems. Suppose that the rule carries a region $U$ to itself. Then its ink stays in $U$, and yet the share of ink in $U$ must come close to the share of $U$. So the area $A$ of $U$ satisfies $A=A^2$, and is $0$ or $1$. **The square cannot be divided.** {ergodic} And from this follows a law for single points: take any region, and almost every point, all but a set of area $0$, spends in it a share of its time equal to its share of the area. (For another region the exceptions may be others.) This step is [Birkhoff's ergodic theorem](/atom/ana.ergodic.birkhoff). {birkhoff}

## After eleven steps
@ Must a system come back to where it started?

And there it is again, whole. This picture has $199\cdot199=39{,}601$ grains, and the rule only changes their places. There are finitely many ways to place them, so if the film ran on for ever, two of its pictures, the $i$-th and the $j$-th, must be equal. Undo $i$ steps in both, and the picture after $j-i$ steps is the first one.

That it takes as few as eleven has a reason. Apply the rule $n\ge1$ times, and the matrix is

$$\begin{pmatrix}F_{2n+1}&F_{2n}\\F_{2n}&F_{2n-1}\end{pmatrix}$$

with Fibonacci's numbers $1,1,2,3,5,8,13,\ldots$ For if one multiplies by the matrix once more, each new entry is a sum of old ones, as Fibonacci's rule asks. The cat is back when this is the identity modulo $199$. And $F_{22}=17711=89\cdot199$, while $F_{21}=10946=55\cdot199+1$ and $F_{23}=28657=144\cdot199+1$. *The cat returns so soon because $199$ divides $F_{22}$, and both neighbours of $F_{22}$ leave the remainder $1$.* {eleven} For no smaller $n\ge1$ does $199$ divide $F_{2n}$.

The number of grains decides, and it decides wildly. With $144$ grains to a side the picture is back after $12$ steps, with $200$ grains it takes $150$. {periods}

[[n144|144 grains]] [[n199|199 grains]] [[n200|200 grains]]

## Without grain
On a square without grain there is no such day. After $n\ge1$ steps the points that are exactly where they began are finitely many, $F_{2n+1}+F_{2n-1}-2$ of them. For $n=1$ there is only the corner. {fixed} A point is back if the matrix after $n$ steps, less the identity, sends it to a pair of whole numbers. The determinant of this difference is $-(F_{2n+1}+F_{2n-1}-2)$, so it carries the square to a slanting block with that many times its area. How many points with whole coordinates belong to such a block, if of its sides one counts only the two that meet at the image of the corner, without their other ends? As many as its area says. For wherever one shifts the block, its copies side by side fill the plane without overlap, and a step from copy to copy is a pair of whole numbers. So each whole point has exactly one partner in the block, and the block contains the same number of them wherever it lies. And on average over all shifts by less than $1$ in both directions this number is the area. Each of them comes from one point of the square.

And yet almost every point comes back, as near to its start as you like, again and again. This is Poincaré's theorem of 1890, and one need not know the rule. It is enough that no area changes, and that the whole area is finite. (If a rule cannot be undone, the first means that the points that land in a region have together the area of the region.)

*Proof.* Let $U$ be a region, and $E$ the part of it that never comes back to $U$. For each $i$ take the points that lie in $E$ after $i$ steps. No two of these sets overlap. For suppose that a point lies in $E$ after $i$ steps and also after $j$, with $i<j$. Then the point where it is after $i$ steps belongs to $E$, and it is in $U$ again $j-i$ steps later. But it was never to come back. So infinitely many sets, all of the same area, lie side by side in a square of area $1$. That area must be $0$. The same holds for the rule applied twice at a time, three times, and so on, so almost every point of $U$ comes back for ever. Now let $U$ run through all discs with rational centres and radii. They can be numbered, and even infinitely many areas $0$ in a list make $0$: cover the first with area $\frac\varepsilon2$, the second with $\frac\varepsilon4$, and so on. $\square$ {poincare}

How long must one wait? Kac answered in 1947. Suppose that for each region almost every point spends in it its share of the time, as here. Then the points of a region $U$ whose area is not $0$ need on average $\frac1{\text{area of }U}$ steps to return. {kac} For the disc in the picture that is about $88$.

## The two theorems pull
The first theorem says that every region gets its share, and the start is forgotten. The second says that almost everything returns. Both are true of the same square, and there is no quarrel. Almost every point of a drop of ink returns, each at its own time. But let the drop have the area $A$, with $0<A<1$. What the drop has in common with its old place tends to $A^2$, and that is less than $A$. So from some step on they are never all at home at once.

And now some physics. Boltzmann had explained why heat flows one way only. In 1896 Zermelo held Poincaré's theorem against him: a gas in a box, too, must come back near to where it was. Almost always it must. But for a gas that one can see, and a return that is at all exact, estimates of the time go far beyond the age of the universe.

## Where it goes
::inquiries
