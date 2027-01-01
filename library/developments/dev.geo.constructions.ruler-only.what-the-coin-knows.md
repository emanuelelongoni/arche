---
id: dev.geo.constructions.ruler-only.what-the-coin-knows
title: What can a ruler do alone?
status: draft
commission: the reading "what-can-one-tool-alone" of the inquiry "constructible" in docs/proposals/levels
mathematics: dev.geo.constructions.ruler-only.what-the-coin-knows/mathematics.yaml
raised: 2026-12-29
mathematics-changed: yes
assumes:
  - {atom: fld.draw.arithmetic, capability: recall}
  - {atom: fld.reach.one-root, capability: apply}
---

Mark two points $A$ and $B$ on a sheet of paper. You have a ruler without marks, and nothing else. Find the point half way between them. You may choose as many further points as you like, and draw as many lines as you like.

Try it for a while. The lines cross, new points appear, and the middle seems so near.

Now somebody lays a coin on the paper, draws its edge and marks its centre. And suddenly it can be done. The coin may lie anywhere, and it may be much smaller than the distance of $A$ and $B$.

:::write guess line
What does the coin know that the ruler does not? Guess.
:::

## Look at a photograph

How can one show that something *cannot* be done, if there are so many ways to try? Think of somebody who has a drawing and claims that it gives the midpoint. Take [a photograph of the sheet][^photo], from the side.

[^photo]: ![photo]
  On the left a segment with its midpoint and a drawing around it. On the right a photograph of the same sheet. Each line is still a line. Where two lines met on the sheet, their pictures meet in the picture of that point, and lines that were parallel may meet now. But the middle is no longer in the middle.

In the picture each line is a line again. Where two lines met, their pictures meet. So the photograph looks like a drawing with the ruler for the points $A'$ and $B'$, with the same steps. If only the steps counted, the result would have to be the midpoint of $A'B'$. But the photograph shows the picture of the midpoint of $AB$, and in general [this is another point][^crossratio].

[^crossratio]: What counts is the depth, measured in the direction in which the camera looks. If the depth grows from $A$ to $B$, the half at $B$ has a shorter picture than the half at $A$. If the depth is the same everywhere on the segment, the halves stay equal. [What does a photograph of a plane keep?](/read/dev.geo.infinity.cross-ratio.the-car)

This is the idea. A ruler cannot know whether it is drawing on the table or in a picture of the table. It is not yet a proof. A recipe may ask for a free point in a certain region, and in the photograph the region may look different. The proof below takes care of the free choices.

:::pause no
"But I may choose a clever point at the beginning, perhaps exactly the right one." If *one* allowed choice leads to the midpoint, is the recipe then a construction?
+++
No. If one chooses a point, one must say what the choice is allowed to be. A recipe says "choose any point outside the line". It must work for *every* such choice, since a ruler cannot say more about the point. If one happens to choose the midpoint, this is luck and no construction.
:::

## An opponent makes the choices

Let us make this exact. When a recipe says "choose a point in this region", then an *opponent* chooses it, and they wish that the recipe fails. A construction is good only if it succeeds against every opponent.

:::atom geo.constructions.ruler | A ruler and free choices
Some points are marked. One may mark the point in which two lines meet, if each of them passes through two marks. And one may ask for a point of a given non-empty open region. Then the opponent chooses it. If a circle is drawn, one may also mark its common points with such a line, and one may ask for a point on a given arc.

A point $p$ *can be constructed* if one arrives at $p$ after finitely many moves, whatever the opponent does.
:::

Now we need a clever opponent. They would like to choose all their points from a set $M$ that has two properties: the ruler cannot leave $M$, and the midpoint does not lie in $M$. And there must be points of $M$ in every region, so that the opponent can always choose one.

:::atom geo.constructions.invariant | Sets that a ruler cannot leave
Suppose that no circle is drawn. Let $M$ be a set of points that has points in every non-empty open region. Suppose: if two different lines each pass through two points of $M$ and meet, their common point lies in $M$.

If all marks at the beginning lie in $M$, then every point that can be constructed from them with a ruler lies in $M$.
:::

The proof is one sentence. The opponent always chooses in $M$, and the ruler does not lead out of $M$. If a circle is drawn, $M$ must also contain its common points with such lines and have points on every arc. Then the same sentence proves the same statement.

If no circle is drawn, the set of points with rational coordinates is such a set. Lines through two rational points have equations with rational coefficients, and if two such lines meet, they meet in a rational point. But it contains the midpoint of any two of its points. So it does not help us.

:::pause
We need a set like the rational points, but distorted, so that the midpoint falls into a gap. Let $A\ne B$, and take a third point $C$ outside the line $AB$. Then each point of the plane is $\xi A+\eta B+\zeta C$ with $\xi+\eta+\zeta=1$, in exactly one way. How could one hide a $\sqrt2$ in it?
+++
Take the points $\dfrac{xA+\sqrt2\,yB+zC}{x+\sqrt2\,y+z}$ with rational $x,y,z$ and a denominator other than $0$. For the midpoint of $AB$ one would need $z=0$ and $x=\sqrt2\,y\ne0$, and this is impossible with rational numbers.
:::

This set $M$ is a photograph of the rational points, and of the points at infinity in rational directions, as far as they are visible in it. The weights $1,\sqrt2,1$ play the role of the camera. We check the three properties.

- *$A$ and $B$ lie in $M$.* They belong to $(x,y,z)=(1,0,0)$ and $(0,1,0)$.
- *Points everywhere.* Rational numbers come arbitrarily close to every real number, so also to $\xi$, $\frac\eta{\sqrt2}$, $\zeta$.
- *The ruler does not leave $M$.* A line through two points of $M$ is given by an equation $ux+vy+wz=0$ with rational $u,v,w$. Two different ones have [a common rational solution][^solution]. It belongs to the point where the lines meet, if they meet.

[^solution]: Two linear equations with three unknowns, with rational coefficients and with $0$ on the right side, have a rational solution other than $(0,0,0)$. If the two lines are different, all solutions are multiples of this one. If its denominator is $0$, the lines are parallel.

So the midpoint is out of reach. And nobody had to look at a single drawing.

:::atom geo.constructions.ruler-only | What a ruler alone cannot do
(a) Let only two different points $A$ and $B$ be marked, and let no circle be drawn. Then the midpoint of $AB$ cannot be constructed with a ruler.

(b) Let one circle be drawn, and let no point be marked. Then its centre cannot be constructed with a ruler.
:::

Part (b) was found by Hilbert. The proof has the same plan, with a camera that shows [the circle as a circle again][^hilbert], but its centre at another place.

[^hilbert]: The map $(X,Y)\mapsto\left(\frac{X+c}{1+cX},\frac{\sqrt{1-c^2}\,Y}{1+cX}\right)$ with $0<c<1$ sends the unit circle to itself and the centre to $(c,0)$. One chooses for $c$ a transcendental number, that is, one that is a root of no polynomial with rational coefficients other than the polynomial $0$. Then $M$ consists of the points $\left(\frac{x+cz}{z+cx},\frac{\sqrt{1-c^2}\,y}{z+cx}\right)$ with real algebraic numbers $x,y,z$ and $z+cx\ne0$. For $z\ne0$ these are pictures of points with algebraic coordinates, and for $z=0$ pictures of points at infinity. For the centre $(0,0)$ one would need $x=-cz$ with $z\ne0$, and then $c$ would be algebraic. So the centre falls into a gap. [The proof in full](/atom/geo.constructions.ruler-only.proof)

::drills opponent

## What a parallel gives

Suppose now that a second line is drawn, and that it is parallel to $AB$. No point of it is marked. But one may mark its common point with a line through two marks, and one may ask for a point on an open piece of it, which the opponent chooses. Then the midpoint of $AB$ can be found with a few strokes. Choose $S$ on the other side of the parallel, away from $AB$. The lines $SA$ and $SB$ meet it in $E$ and $F$. The lines $AF$ and $BE$ meet in $X$. Then $SX$ goes through the midpoint.

::live fld-draw/ruler

:::pause
Prove it. Put the origin into $S$ and write $E=\lambda A$, $F=\lambda B$. Where is $X$?
+++
As $EF$ is parallel to $AB$, both have the same factor $\lambda$. The figure is symmetric in $A$ and $B$, so one tries a multiple of $A+B$. The point $\frac{\lambda}{1+\lambda}(A+B)$ is equal to $\frac{\lambda}{1+\lambda}A+\frac1{1+\lambda}F$, so it lies on $AF$, and in the same way on $BE$. So it is $X$. The line from $S=0$ through $X$ contains $\frac12(A+B)$.
:::

One can also read the same figure backwards. If $A$, $B$ *and the midpoint* $M$ are marked, one gets a parallel to $AB$ through any point $P$.

:::atom geo.constructions.parallel | A parallel with the ruler
Let $A$, $B$, the midpoint $M$ of $AB$ and a point $P$ outside the line $AB$ be marked. Then the parallel to $AB$ through $P$ can be constructed with a ruler.
:::

So a midpoint gives the direction of $AB$, and a parallel gives the midpoint. (A parallel that is drawn already may tell more than its direction, for it has a place of its own.) In the photograph both are lost: parallels run together, and midpoints move. What the ruler lacks is the knowledge [where infinity is][^infinity].

[^infinity]: For the ruler, the line at infinity is a line like all others, and it is not marked. Each midpoint gives one of its points.

## What the coin knows

The centre $O$ of a drawn circle is the midpoint of *every* diameter. So the coin does not know one midpoint only. It knows one in each direction.

Take a point $A$ of the circle. The line $OA$ meets the circle again in $A'$, and $O$ is in the middle. So we can draw parallels to this line. From a parallel chord one gets, by lines through $O$, a second chord that is [perpendicular to it][^cross]. So we have two axes with a unit on each, the points $(\pm1,0)$ and $(0,\pm1)$.

[^cross]: ![cross]
  A chord $CB$ parallel to $OA$. The line from $C$ through $O$ meets the circle in $B'$, and $BB'$ is perpendicular to $OA$. It is cut in half by the line $OA$. So one can also draw the parallel to it through $O$.

Now the ruler can *calculate*. Parallels carry numbers from one axis to the other. A sum, a product and a quotient are lines that meet.

:::atom geo.constructions.coordinates | Calculating with a ruler
Let $(0,0)$, $(\pm1,0)$ and $(0,\pm1)$ be marked. The numbers $x$ for which $(x,0)$ can be constructed with a ruler form a field. If in addition the unit circle is drawn, this field contains with $t\ge0$ also $\sqrt t$.
:::

How does one find a square root with a single fixed circle? With a compass one would draw a new circle for each $t$. Here one has to bring $t$ to *this* circle.

:::pause
Let $t\ge0$. Take the point on the unit circle with the height $y=\frac{1-t}{1+t}$ and with $x\ge0$, so $x^2=1-y^2$. Calculate $x$, and find $\sqrt t$ from it.
+++
$x^2=\frac{(1+t)^2-(1-t)^2}{(1+t)^2}=\frac{4t}{(1+t)^2}$, so $x=\frac{2\sqrt t}{1+t}$. The number $t$ is known, so $\sqrt t=\frac{1+t}2x$. The horizontal line at the height $y$ can be drawn, and it meets the circle there.
:::

With the four operations and square roots one has everything. For a drawing with ruler and compass needs no more, as we know: each stroke [costs at most one square root][^stroke].

[^stroke]: [What does each stroke of the pencil solve?](/read/dev.fld.draw.criterion.what-a-stroke-solves)

:::atom geo.constructions.poncelet-steiner | One circle is enough
Let a circle be drawn, with its centre marked. Then every point that one can find from the marks with ruler and compass can be constructed with a ruler alone.
:::

So after one stroke one can throw the compass away. One cannot *draw* the other circles any more, but one finds every point in which they would meet.

:::pause no
Two statements stand side by side. With a circle *and* its centre the ruler finds every point that ruler and compass find from the marks. With *only* a circle, without any mark, it cannot even find the centre. Now let two circles be drawn, without a common point and with different centres, and let nothing be marked. Can the ruler *always* find the centres?
+++
No. There are such pairs for which it fails. To show this one needs more than a camera that moves the centres: again one needs a set for the opponent. It is different for two circles that cross in two points, or that have the same centre: there the centres can be found, if one may also mark the points in which the circles cross. This we only report here. A. Akopyan and R. Fedorov treat it in "Two circles and only a straightedge".
:::

And the other tool alone? The compass without a ruler finds [every point that both together find][^compass]. This is a theorem of Mohr and Mascheroni, and its proof belongs to another story.

[^compass]: The proof uses the inversion at a circle whose centre does not lie on the lines in question. It turns these lines into circles through the centre, without the centre itself. [The compass alone](/atom/geo.inversion.mohr-mascheroni)

::drills coin

:::recall guess
This was your guess about the coin. Compare it with the word "midpoint".
:::

:::write whole-proof proof | No midpoint, with nothing in front of you
Let $A\ne B$. Only these two points are given, and no line or circle is drawn. Prove that the midpoint of $AB$ cannot be constructed with a ruler. You may use: if a set $M$ contains $A$ and $B$, has points in every non-empty open region and contains the common point of any two different lines that meet and that each pass through two of its points, then every point that can be constructed from $A$ and $B$ lies in $M$.
+++ hint
Distort the rational points, with the weights $1,\sqrt2,1$ at $A$, $B$ and a third point $C$.
+++
Choose $C$ outside the line $AB$. Each point of the plane has exactly one representation $\xi A+\eta B+\zeta C$ with $\xi+\eta+\zeta=1$. For real $(x,y,z)$ with $n=x+\sqrt2y+z\ne0$ let $[x,y,z]=\frac1n(xA+\sqrt2yB+zC)$. Each point is of this form, and proportional triples, and only these, give the same point. Let $M$ be the set of all $[x,y,z]$ with rational $x,y,z$.

*$A,B\in M$*: they are $[1,0,0]$ and $[0,1,0]$.

*Points everywhere*: the point $\xi A+\eta B+\zeta C$ is $\left[\xi,\frac\eta{\sqrt2},\zeta\right]$. If rational $x,y,z$ are close to these three numbers, then $[x,y,z]$ is close to the point.

*Common points*: the points $[x,y,z]$ of a line are those with $ux+vy+wz=0$ for certain $(u,v,w)\ne0$. For a line through two different points of $M$ one can choose $u,v,w$ rational, as they are found from two linear equations with rational coefficients. Two different lines of this kind have equations that are not proportional. So their common real solutions are the multiples of one solution, which can be chosen rational. If the lines meet, the common point belongs to this solution, and it lies in $M$.

So $M$ has the three properties. The midpoint of $AB$ is $\left[\frac12,\frac1{2\sqrt2},0\right]$. If it were in $M$, a multiple of this triple would be rational, and then $\sqrt2$, the quotient of the first two entries, would be rational. So the midpoint is not in $M$, and it cannot be constructed.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- A ruler sees only which points lie on which lines. A photograph keeps this, but in general it does not keep midpoints. This is the idea. The proof must also deal with the free choices.
- To show that a tool cannot do something, find a set that it cannot leave, and let an opponent make all the free choices in it.
- A segment with its midpoint, or a parallel to it, shows the ruler one point at infinity. A circle with its centre shows one in every direction.
- With the five marks $(0,0)$, $(\pm1,0)$ and $(0,\pm1)$ the ruler can calculate. With one circle and its centre it can also take square roots, and then it finds every point that ruler and compass find from the marks.
- "Choose any point" is a promise that the recipe works for every choice.
:::

## Problems

::problem x.geo.constructions.halve

:::write thirds proof | Divide a segment with ruler and parallel
Let two points $A\ne B$ be marked and no others, and let a parallel $p$ to $AB$ be drawn, different from $AB$, and nothing else. No points of $p$ are given. As in the text, one may mark its common points with lines through two marks and ask for a point on an open piece of $p$.

(a) Choose a point $G$ outside both lines such that $GA$ and $GB$ meet $p$, in $E$ and $F$. Let $BE$ meet the parallel to $AB$ through $G$ in $K$. Show that the line $KF$ meets $AB$ in the point $B_2$ with $B_2-A=2(B-A)$.

(b) Show that for each whole number $n\ge1$ one can construct the point $B_n$ with $B_n-A=n(B-A)$, and the point that divides $AB$ in the ratio $1:(n-1)$, if $n\ge2$.

(c) Which points of the line $AB$ can be constructed? Give a set that contains them all, and show that the ruler cannot do more.
+++ hint
In (a), put the origin into $A$ and write all points with $b=B$ and $g=G$. Then $E=hg$ for some number $h$.
+++ hint
For (b), project the points $A,B,B_n$ to the parallel, and then back from another point.
+++
(a) As $E=hg$ lies on $p$ and $p$ is parallel to $AB$, we have $h\ne0,1$ and $F=hg+(1-h)b$. The points of $BE$ are $b+s(hg-b)$, and for $s=\frac1h$ one gets $K=g+\left(1-\frac1h\right)b$. So $K-F=(1-h)g+\left(h-\frac1h\right)b$. On the line $KF$ there is the point
$$F-\frac h{1-h}(K-F)=(1-h)b-\frac{h^2-1}{1-h}b=(1-h)b+(1+h)b=2b .$$
The parallel through $G$ can be drawn, since the figure of the text gives the midpoint of $AB$.

(b) By (a), applied to the segment from $B_{n-1}$ to $B_n$ (with $B_0=A$ and $B_1=B$), one gets $B_{n+1}$ from the two points before. For the division choose $S$ strictly between $AB$ and $p$, and project the points $A,B,B_n$ from $S$ to $p$. One gets points $E,G',F'$ with $G'-E=\frac1n(F'-E)$. As $S$ lies between the lines, the order is reversed: $F'$ lies on the other side of $E$ than $B$ of $A$. So the lines $AE$ and $BF'$ are not parallel. They meet in a point $S'$ strictly between $AB$ and $p$. The projection from $S'$ carries $p$ back to $AB$. It sends $E$ to $A$, $F'$ to $B$, and so $G'$ to the point $A+\frac1n(B-A)$.

(c) Exactly the points $A+r(B-A)$ with rational $r$. By (b) all of them can be constructed: first divide, then repeat the part, to one side or to the other. Conversely, choose coordinates with $A=(0,0)$ and $B=(1,0)$ in which $p$ is the line $y=1$. The set of points with rational coordinates contains $A$ and $B$. It has points in every region and on every piece of $p$. And it contains the common points of its lines and of these with $p$. So the opponent can make all choices in it, and the ruler does not leave it.
:::

:::write two-marks proof | Two marks are nothing
(a) Only two different points $A$ and $B$ are given, and no line or circle is drawn. Let $q$ be a point other than $A$ and $B$. Show that $q$ cannot be constructed with a ruler.

(b) The four corners of a parallelogram are marked. Show that the midpoints of its sides can be constructed.

(c) Why does (b) not contradict (a)?
+++ hint
In (a), choose the third point $C$ and the weights so that $q$ falls into a gap.
+++
(a) Choose $C$ outside the line $AB$ such that $q=\xi A+\eta B+\zeta C$ with $\xi+\eta+\zeta=1$ and $\xi,\eta\ne0$. If $q$ lies on $AB$, each $C$ will do, as $q\ne A,B$. If not, take a $C$ that lies neither on $AB$ nor on $qA$ nor on $qB$. Now choose a real number $\beta>0$ such that $\frac{\eta}{\beta\xi}$ is irrational. Let $M$ be the set of the points $\frac{xA+\beta yB+zC}{x+\beta y+z}$ with rational $x,y,z$ and a denominator other than $0$. As in the text, with $\beta$ in the place of $\sqrt2$, it contains $A$ and $B$, has points in every region, and the ruler does not leave it. If $q$ were in $M$, the triple $\left(\xi,\frac\eta\beta,\zeta\right)$ would be proportional to a rational one, and $\frac\eta{\beta\xi}$ would be rational. So $q\notin M$, and $q$ cannot be constructed.

(b) Let $ABCD$ be the parallelogram. The line $DC$ is a parallel to $AB$. So the figure of the text gives the midpoint of $AB$, and in the same way those of the other sides.

(c) The points $C$ and $D$ carry information: they say that two pairs of lines are parallel. If only $A$ and $B$ are given, one may choose further points, but the opponent does not offer a parallelogram.
:::
