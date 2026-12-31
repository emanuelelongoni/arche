---
id: dev.geo.circles.beads.four-in-a-ring
title: When does a ring of beads close?
status: draft
commission: the reading "does-the-ring-close" of the inquiry "circles" in docs/proposals/levels (issue 3234)
mathematics: dev.geo.circles.beads.four-in-a-ring/mathematics.yaml
raised: 2026-12-30
mathematics-changed: yes
assumes: [dev.geo.circles.keeps.chain-of-coins, dev.geo.circles.four.three-marks]
---

A coin of radius $1$ lies in a ring of radius $6$, a little out of the middle: the centres are $1$ apart. [Between the coin and the ring four beads fit exactly.][^four] Each touches the ring, the coin and its two neighbours. Their radii are $3$, $\frac{12}5$, $2$ and $\frac{12}5$.

[^four]: ![four]
  Four beads of three sizes, and the same four after an inversion. That they really touch each other is calculated in the first problem at the end.

Now begin with a bead of another size, somewhere else in the ring. Again exactly four fit. *But if one pushes the coin into the middle, four beads never fit.*

In a *chain* each bead touches the one before from outside, and it is not the one before the last. So one begins with a bead, chooses one of its two neighbours, and then the rest is fixed. Beads that are not neighbours in the chain may overlap.

:::write guess line | Write your guess
For which rings and coins does the chain ever come back to its first bead? Does it matter where one begins? What could one look at to decide it?
:::

::live geo-circles/own-beads

## An easy case first

If the coin lies in the middle, nothing is hidden. Let the ring have the radius $R$ and the coin the radius $r$, with one centre.

:::pause
How large are the beads? Under which angle does one see, from the middle, the centres of two neighbours?
+++
A bead with the radius $s$ has its centre at the distance $R - s$ and also $r + s$ from the middle. So $s = \frac{R - r}2$, and the distance is $\frac{R + r}2$. *All beads are equally large.*

The centres of two neighbours are $2s = R - r$ apart. If one sees them under the angle $2\alpha$, then $\sin\alpha = \frac{R - r}{R + r}$.
:::

So a bead has two neighbours, and one gets them by a turn by $2\alpha$ in the one or in the other direction. Here $0 < \alpha < 90^\circ$. A chain keeps its direction, for the other one would lead back to the bead before the last. *So each bead is the one before, turned by the same angle $2\alpha$ in the same direction.* The bead with the number $n$, if the first one has the number $0$, is again the first one exactly if $2n\alpha$ is a whole number of full turns, say $q$. This condition says nothing about the first bead:

$$\sin\frac{\pi q}n = \frac{R - r}{R + r} \qquad\text{for a whole number } q \text{ with } 0 < q < \tfrac n2 .$$

Here $q$ is the number of times that the chain goes round in these $n$ steps. It was home for the first time after $\frac n{\gcd(n, q)}$ steps. So it was home earlier exactly if $q$ and $n$ have a common divisor greater than $1$. For a coin out of the middle we count the rounds in the same way, after both circles have been given one centre.

:::pause
Four beads that go round once: what is $R : r$? And why does nothing close with four beads for $R = 6$ and $r = 1$?
+++
$\frac{R - r}{R + r} = \sin45^\circ = \frac1{\sqrt2}$ gives $\frac Rr = \frac{\sqrt2 + 1}{\sqrt2 - 1} = 3 + 2\sqrt2 \approx 5.83$. For $R = 6$ and $r = 1$ the quotient is $\frac57 \approx 0.714$, a little more than $\frac1{\sqrt2} \approx 0.707$. The only possible $q$ is $1$. So four beads are a little too large, and three leave much room.
:::

::drills concentric

## Which point must go to infinity?

A ring with the coin out of the middle looks harder. Beads are small on one side and large on the other. One would like to say that at the narrow side more beads are needed.

But an inversion keeps touching, and it carries circles to circles or lines. If its centre lies outside the ring, it carries the disc of the ring to a disc, and every disc in it, too. So beads go to beads. *If an inversion gives the ring and the coin one centre, we are in the easy case.* Then all beads have the same size, and there is no narrow side any more.

So we look for the centre of such an inversion. It is not the centre of the coin. For that inversion the coin keeps its centre, and the ring gets another one.

:::pause
How can one say "$a$ is the centre of the circle $K$" in words that an inversion understands? Think of mirror images.
+++
The inversion in $K$ exchanges its centre and $\infty$. So: *$a$ is the centre of $K$ exactly if $a$ and $\infty$ are mirror images in $K$.*
:::

Mirror images are something that inversions respect. Call $z$ and $z'$ *mirror images in* $K$ if the inversion in $K$ exchanges them. For a line $K$ this is the usual meaning.

:::atom geo.circles.mirror-pairs | Mirror images stay mirror images
Let $f$ be an inversion, and let $z$ and $z'$ be mirror images in the circle or line $K$. Then $f(z)$ and $f(z')$ are mirror images in $f(K)$.
:::

:::pause
Do in turn: go back with $f$, invert in $K$, go forward with $f$, and then invert in $f(K)$. Which points stay in their places? What does this tell about the whole map?
+++
Take a point of $f(K)$. Going back it comes to $K$, stays there in the second step, goes forward to its old place, and stays in the last step. So all points of $f(K)$ stay.

Each inversion is the mirror $z \mapsto \bar z$ followed by a fractional linear map. Call this mirror $C$. If $g$ is fractional linear, then $CgC$ is, too: it has the conjugates of the numbers in $g$. So two inversions together, $g_1C \, g_2C = g_1(Cg_2C)$, are fractional linear, and so are four. [A fractional linear map that leaves three points in their places](/read/dev.geo.circles.four.three-marks) leaves all in their places. So the four steps together do nothing. *Inverting in $f(K)$ is the same as going back, inverting in $K$, and going forward.*
:::

So we look for *two points that are mirror images in the ring and also in the coin*. If we send one of them to $\infty$, the other one becomes the centre of both.

## A sum and a product

Put the centre of the ring at $0$ and that of the coin at $\delta > 0$. Let two points be mirror images in both circles. None of them is $\infty$, because the partner of $\infty$ is $0$ in the ring and $\delta \ne 0$ in the coin. And they are different, because only the points of a circle are their own mirror images, and the two circles have no common point. Mirror images in the plane lie on one ray from the centre of the circle. So the line through our two points contains both centres, and they are real numbers $x$ and $x'$. They must satisfy

$$xx' = R^2 \qquad\text{and}\qquad (x - \delta)(x' - \delta) = r^2 .$$

:::pause
Two equations with two unknowns. What do they say about $x + x'$? How does one find the points?
+++
Multiply out the second one: $xx' - \delta(x + x') + \delta^2 = r^2$. So $x + x' = \frac{R^2 + \delta^2 - r^2}\delta$. Now we know the sum and the product, and $x$ and $x'$ are the solutions of a quadratic equation.
:::

:::atom geo.circles.one-centre | Two circles get one centre
Let a coin with the radius $r$ and the centre $\delta > 0$ lie inside the ring with the radius $R$ and the centre $0$, so that $\delta + r < R$. The points that are mirror images in both circles are the solutions $z < z'$ of

$$x^2 - \frac{R^2 + \delta^2 - r^2}\delta\,x + R^2 = 0 .$$

The point $z$ lies in the coin and $z'$ outside the ring. An inversion with the centre $z'$ gives both circles the centre $I(z)$.
:::

The equation has two real solutions, because its discriminant is

$$\frac{\bigl((R - \delta)^2 - r^2\bigr)\bigl((R + \delta)^2 - r^2\bigr)}{\delta^2} > 0 .$$

Here one needs $R - \delta > r$. This is exactly the condition that the coin lies in the ring without touching it. And $z$ lies in the coin: from $zz' = R^2$ we get $z' > R$, so $z' - \delta > r$, and $z - \delta = \frac{r^2}{z' - \delta}$ lies between $0$ and $r$.

:::pause
Find the two points for $R = 6$, $r = 1$, $\delta = 1$.
+++
The sum is $\frac{36 + 1 - 1}1 = 36$ and the product is $36$. The equation $x^2 - 36x + 36 = 0$ has the solutions $18 \pm 12\sqrt2$, which are about $1.03$ and $34.97$.
:::

::drills pair

## The ring closes for all or for none

[Now everything is moved to the easy case][^moved] by an inversion whose centre $z'$ lies outside the ring. The inside of the ring goes to the inside, so beads go to beads, neighbours to neighbours, and a closed chain to a closed chain. There the question does not depend on the first bead. So it does not depend on it here either.

[^moved]: ![moved]
  Two points that are mirror images in both circles. If the right one goes to infinity, the left one becomes the common centre.

:::atom geo.inversion.steiner | It closes for all or for none
Let a coin lie inside a ring without touching it. If a chain of beads between them is back at its first bead after $n$ steps, then *every* chain is back at its first bead after $n$ steps.
:::

This is Jakob Steiner's theorem of 1826, called *Steiner's porism*. (A porism, in this sense, is a figure that closes for every beginning or for none.) The proof never has to calculate the single beads of a chain around a coin that is out of the middle. It moves the figure to a place where the beads can be exchanged with each other by a turn. This symmetry was there before, only it did not look like a turn.

:::pause
And if the coin touches the ring? Which point do we send to infinity now, and does a chain of beads ever close?
+++
Now there is no pair of two different common mirror images: the discriminant is $0$, and the only solution is the point of contact, which is its own mirror image in both circles. Send the point where they touch to infinity. Then the ring and the coin are two parallel walls, and the beads are equal coins in one long row. A chain runs along it in one direction, because it never goes back to the bead before the last. *No chain ever closes.* The beads become smaller and smaller towards the point of contact. [The chain with the radii $\frac1{n^2 + 2}$](/read/dev.geo.circles.keeps.chain-of-coins) was of this kind.
:::

::drills closes

:::write whole-proof proof | Why the first bead does not matter
Prove Steiner's theorem without looking back. You may use that inversions carry circles and lines to such, keep touching, and carry mirror images to mirror images.
+++ hint
What must the images of the two circles look like, so that the claim becomes a claim about angles? Which two points give you this?
+++
*One centre.* If the ring $R$ and the coin $r$ have one centre, a bead has the radius $\frac{R - r}2$ and its centre at the distance $\frac{R + r}2$. From a bead to a neighbour one turns by the angle $2\alpha$ with $\sin\alpha = \frac{R - r}{R + r}$ and $0 < \alpha < 90^\circ$, in one of the two directions. A chain does not go back to the bead before the last, so it keeps its direction. So the chain is back after $n$ steps exactly if $2n\alpha$ is a multiple of the full turn. This does not contain the first bead, nor the direction.

*Two centres.* Let the centres be $0$ and $\delta > 0$. Real numbers $x, x'$ are mirror images in both circles if $xx' = R^2$ and $x + x' = \frac{R^2 + \delta^2 - r^2}\delta$. As $r < R - \delta$, the quadratic equation with this sum and this product has two different positive solutions $z < z'$, and $zz' = R^2$ gives $z < R < z'$. Invert in a circle with the centre $z'$. It lies on neither circle, so both images are circles. In both of them $I(z)$ and $I(z') = \infty$ are mirror images, so $I(z)$ is the centre of both.

Since $z'$ lies outside the ring, the inside of the ring goes to the inside of its image, and everything in it stays inside. So chains of beads go to chains of beads, and back. One of them closes after $n$ steps exactly if its image does, and for the images this does not depend on the first bead.
:::

:::recall guess
It depends only on the two circles and not on the first bead. If the coin touches the ring, an inversion makes them two parallel walls, and no chain comes back. Otherwise there is an inversion that gives them one centre, or they have one already. In this picture a chain comes back to its first bead exactly if the angle from bead to bead is a rational part of a full turn. This was your guess:
:::

There is one thing that we cannot do yet. To see how many beads fit, must one always carry out the inversion? The numbers $6$, $1$, $1$ should be enough. [They are](/read/dev.geo.circles.number.six-beads-twice).

For polygons between two conics [something very similar is true](/read/dev.geo.conics.chains.another-measure). Take two ellipses, one strictly inside the other. Walk along chords of the outer one that touch the inner one, and always keep the inner one on the left. If one walk is back at its start after $n$ chords, every walk is. But the proof here does not help there, because an inversion bends the straight sides.

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- A figure closes for every beginning or for none if all beginnings can be carried into each other by a symmetry that keeps the rest. If one does not see the symmetry, move the figure until it is a turn.
- To move something to a good place, say what you want in words that the move respects. "Centre" is not such a word, but "mirror images of each other" is, if both points move along. If one of the two goes to infinity, the other becomes the centre.
- Two equations of mirror images give a sum and a product, and so a quadratic equation.
- If the two circles touch, the good place is a pair of walls, and nothing closes.
:::

## Problems

:::write foci proof | Where are the centres of the beads?
(a) Show that the centres of all beads between a ring and a coin inside it lie on one ellipse. Where are its foci?

(b) Check this for the four beads of the beginning, and show that they form a closed chain.
+++ hint
Add the distances of the centre of a bead from the two centres.
+++
(a) A bead with the radius $s$ and the centre $x$ has $|x| = R - s$ and $|x - \delta| = r + s$. So $|x| + |x - \delta| = R + r$, and $s$ is gone. The foci are the centres of the ring and of the coin. (For $\delta = 0$ this is a circle.)

(b) The first and the third bead have the centres $-3$ and $4$, and $3 + 4 = 7$ as well as $4 + 3 = 7$. The two others have the radius $\frac{12}5$, so the distances are $\frac{18}5$ and $\frac{17}5$ with the sum $7$. It is $R + r = 7$.

Their centres are $\frac{6 \pm 12\sqrt2\,i}5$. For the distance from $0$ is $\frac{\sqrt{36 + 288}}5 = \frac{18}5$, and the distance from $1$ is $\frac{\sqrt{1 + 288}}5 = \frac{17}5$. So all four circles touch the ring from inside and the coin from outside. The distance of these two centres from $-3$ is $\frac{\sqrt{441 + 288}}5 = \frac{27}5 = 3 + \frac{12}5$, and from $4$ it is $\frac{\sqrt{196 + 288}}5 = \frac{22}5 = 2 + \frac{12}5$. These are the sums of the radii. So in the order $3, \frac{12}5, 2, \frac{12}5$ each bead touches the next one, and the last one touches the first.
:::

:::write apollonius proof | Two points and a quotient
Let $z \ne z'$ be two points of the plane and $t > 0$. Show that the points $x$ with $|x - z| = t\,|x - z'|$ form a circle or a line, and that $z$ and $z'$ are mirror images in it.
+++ hint
Send $z'$ to infinity. Use $|I(x) - I(z)| = \frac{|x - z|}{|x - z'||z - z'|}$ for the inversion with the centre $z'$ and the radius $1$.
+++
For $x \ne z'$ the condition says $|I(x) - I(z)| = \frac t{|z - z'|}$. So $I(x)$ lies on a circle with the centre $I(z)$. Going back, the points $x$ are exactly the points of the plane in the image of this circle, which is a circle or a line. ($x = z'$ is no solution, since $z' \ne z$, and it is not in the image, since $\infty$ is not on the circle.) In the circle around $I(z)$ the points $I(z)$ and $\infty$ are mirror images. So in the figure of the points $x$ the points $z$ and $z'$ are. It is a line exactly if the circle goes through the centre $z'$, that is, for $|z' - I(z)| = \frac1{|z - z'|} = \frac t{|z - z'|}$, so for $t = 1$. Then the image also contains $\infty$, which completes the line. *These circles are named after Apollonius.* For all $t$ together they are the circles that get one centre when $z'$ goes to infinity.
:::

:::write star proof | Five beads and two rounds
A ring and a coin have one centre. The chain of beads goes round twice and closes after five steps, so $n = 5$ and $q = 2$.

(a) Compute the quotient $R : r$, using $\sin72^\circ \approx 0.9511$.

(b) Do beads of this chain overlap? In which order does one meet the five centres if one walks around?

(c) Show that for every $R : r > 1$ and every $n$ the beads with the numbers $0$ to $n - 1$ do not overlap if the ring closes with $n$ beads and $q = 1$.
+++ hint
(c) The distance of two centres is $(R + r)\sin\theta$ with half the angle between them.
+++
(a) From $\frac{\rho - 1}{\rho + 1} = \sigma$ one gets $\rho = \frac{1 + \sigma}{1 - \sigma}$. For $\sigma = 0.9511$ this is about $39.9$. The coin is very small.

(b) Yes. From one bead to the next one turns by $144^\circ$. After the beads $0, 1, 2, 3, 4$ one is at $0^\circ, 144^\circ, 288^\circ, 72^\circ, 216^\circ$. So walking around one meets $0, 3, 1, 4, 2$, and the beads $0$ and $3$ are only $72^\circ$ apart. Their centres have the distance $(R + r)\sin36^\circ$, and this is less than $(R + r)\sin72^\circ = R - r = 2s$. So they overlap.

(c) The centres are at the angles $j \cdot \frac{360^\circ}n$. Two of them differ by an angle $2\theta$ with $\frac{180^\circ}n \le \theta \le 90^\circ$. Their distance is $(R + r)\sin\theta \ge (R + r)\sin\frac{180^\circ}n = R - r$. This is the sum of the radii of two beads, so they do not overlap.
:::
