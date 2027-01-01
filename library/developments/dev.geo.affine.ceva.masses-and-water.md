---
id: dev.geo.affine.ceva.masses-and-water
title: When do three lines meet, and what if they are parallel?
status: draft
commission: the reading "lines-that-meet" of the inquiry "affine" in docs/proposals/levels, lane geometry of docs/commissions/first-readings/README.md
checks: dev.geo.affine.ceva.masses-and-water/checks/
mathematics: dev.geo.affine.ceva.masses-and-water/mathematics.yaml
raised: 2026-12-27
mathematics-changed: no
assumes: []
---

Go round a triangle and mark a point on each side, one third of the way to the next corner. Join each of these points to the opposite corner. The three lines [just miss each other][^miss], and leave a small triangle in the middle.

[^miss]: ![miss]
  $D$, $E$ and $F$ are one third of the way from $B$ to $C$, from $C$ to $A$, and from $A$ to $B$.

:::write guess line
How large is the small triangle, as a fraction of the large one? And could one move only $F$ along its side until the three lines meet in one point? Where would it be? Guess in one line.
:::

## Masses in the corners

Points have [balance points][^balance]. Put the masses $b$ and $c$ into the corners $B$ and $C$. Positive masses balance on the side $BC$, nearer to the larger one. For the balance point to be $D$, the mass in $B$ must be twice the mass in $C$.

[^balance]: The balance point of masses $a$ in $A$ and $b$ in $B$ is the average $\frac a{a+b}A + \frac b{a+b}B$, if $a + b \neq 0$. One may put masses together step by step, as long as no sum on the way is $0$. [Points without an origin](/read/dev.grp.actions.torsor.points-without-origin) shows why. Masses may be negative here.

Now add a mass $a$ in $A$. Put $B$ and $C$ together first. This gives the mass $b + c$ in $D$, and [the whole balances on the line $AD$][^together]. So the masses with $b = 2c$ have their balance point on $AD$, whatever $a$ is, if only the sum is not $0$. And every point of $AD$ is reached in this way, $A$ itself with $b = c = 0$. The other two lines are described in the same manner:

[^together]: ![together]
  $B$ and $C$ are put together in $D$. Then $D$ and $A$ balance somewhere on the line $AD$, for example in the open point.

$$AD:\ b = 2c , \qquad BE:\ c = 2a , \qquad CF:\ a = 2b .$$

Can one point be on all three lines? A point has only [one list of masses][^one], up to a common factor. So its masses would satisfy $a = 2b = 4c = 8a$. So $a = 0$, and then all masses are $0$. There is no such point, and we did not have to calculate any point to see it.

[^one]: The corners are not on one line. So each point is an average of them with exactly one triple of weights.

It also tells us how to repair the picture. If $D$ and $E$ stay, then $b = 2c$ and $c = 2a$, so $b = 4a$. The point $F$ has to be the balance point of $1$ in $A$ and $4$ in $B$. It must lie four fifths of the way from $A$ to $B$.

::drills masses

## Once round the triangle

Let $D$, $E$, $F$ now be any points on the lines $BC$, $CA$, $AB$, but not corners. Each of them says something about two masses. $D$ gives the quotient of $c$ and $b$, $E$ that of $a$ and $c$, and $F$ that of $b$ and $a$. For [the ratio in which $D$ divides $BC$][^ratio] is

$$\frac{D - B}{C - D} = \frac cb .$$

[^ratio]: From $(b + c)D = bB + cC$ one gets $b(D - B) = c(C - D)$. The ratio is negative if $D$ is not between $B$ and $C$. [Ratios](/read/dev.geo.affine.thales.without-a-ruler) of shifts on one line need no ruler.

So we are given three quotients, and ask whether they come from *one* choice of masses. Go round once:

$$\frac cb \cdot \frac ac \cdot \frac ba = 1 .$$

If the product of the three given ratios is not $1$, there are no masses. If it is $1$, there are: choose $b = 1$, let the first ratio give $c$, let the second give $a$, and the third is then right by itself.

You may have met this question on a market. If one goose costs three hens, and one hen costs four loaves, how many loaves should a goose cost? If it is not twelve, somebody can walk in a circle, trade, and come home richer. Three rates come from prices exactly when their product, [once round the circle][^elsewhere], is $1$. Masses are prices for points.

[^elsewhere]: With more goods, and only some pairs traded, there are many circles. Must one test them all? The same question arises for signs on stairs that tell differences of height. [When do differences come from heights?](/read/dev.comb.heights.loops.which-sign-is-wrong)

And if there are masses, do the lines meet? Put $B$ and $C$ together, then add $A$: the balance point of all three is on $AD$. Put $C$ and $A$ together first, and it is on $BE$. Put $A$ and $B$ together first, and it is on $CF$. So the three lines meet, because a sum does not depend on the order in which one adds.

:::pause no
Is that a complete proof? Masses may be negative here.
+++
No. Take the masses $a = -2$, $b = 1$, $c = 1$. Their sum is $0$, and then there is no balance point. The three points still exist: $D$ is the midpoint of $B$ and $C$, and $E = 2A - C$, $F = 2A - B$.
:::

## When the masses add up to zero

The masses $-2$, $1$, $1$ in $A$, $B$, $C$ have no balance point. What do the three lines do in this case? Draw it, or calculate. The shift from $A$ to $D$ is $\tfrac12(B + C - 2A)$. From $B$ to $E$ it is $2A - C - B$, and from $C$ to $F$ it is $2A - B - C$. Up to a factor, these are the same shift. [The lines are parallel][^parallel].

[^parallel]: ![parallel]
  The masses $-2$, $1$, $1$. There is no balance point, but there is a direction.

It is no accident. If $a + b + c = 0$, the sum $aA + bB + cC$ does not depend on an origin either. But it is not a point. [It is a shift][^shift]. Put $B$ and $C$ together, and it is the shift $(b + c)D + aA = (b + c)(D - A)$ along $AD$. Put the others together first, and it is a shift along $BE$, and along $CF$. The same argument as before now says that the three lines have a common *direction*.

[^shift]: Seen from an origin $O$, the sum is $a(A - O) + b(B - O) + c(C - O)$. If one changes $O$, the changes add up to $0$. The simplest case is $Q - P$. Our sum is not the shift $0$, as $A$, $B$, $C$ are not on one line.

:::atom geo.plane.ceva | Ceva
Let $A$, $B$, $C$ be the corners of a triangle, and let $D$, $E$, $F$ be points on the lines $BC$, $CA$, $AB$, but not corners. The lines $AD$, $BE$, $CF$ have a common point or are all parallel exactly when

$$\frac{D - B}{C - D} \cdot \frac{E - C}{A - E} \cdot \frac{F - A}{B - F} = 1 .$$
:::

One half is proved: if the product is $1$, there are masses, and they give a point or a direction. For the other half, let the lines have a common point, or let them be parallel. In the first case take this point, in the second *one* shift that is not $0$ and goes along all three lines. As $A$, $B$, $C$ are not on one line, the point is $aA + bB + cC$ for exactly one choice of numbers with the sum $1$, and the shift is so for exactly one choice with the sum $0$. The point lies on $AD$, or the shift is a multiple of $D - A$. In both cases the quotient of $c$ and $b$ is [the one that $D$ gives][^zero]. The same holds for $E$ and $F$, and so the product is $1$.

[^zero]: None of the three numbers is $0$. On $AD$ the numbers $b$ and $c$ are both $0$ or both not. If one of the three were $0$, then all would be.

::drills round

::live geo-affine/cevians show=round

## How large is the triangle in the middle?

Back to the first picture. The three corners of the small triangle can now be written down. The point $P$, where $AD$ and $BE$ meet, has $b = 2c$ and $c = 2a$. So its masses in $A$, $B$, $C$ are $1$, $4$, $2$, and they add up to $7$. Let $Q$ be the common point of $BE$ and $CF$, and $T$ that of $CF$ and $AD$. By symmetry [all three have the masses $1$, $2$, $4$][^sevenths], in different orders:

$$P:\ (1, 4, 2) , \qquad Q:\ (2, 1, 4) , \qquad T:\ (4, 2, 1) .$$

[^sevenths]: ![sevenths]
  Areas in sevenths of the whole: three triangles with $2$ each, and the one that they leave.

Seven is the sum of the masses. It has to do with areas, for *inside the triangle a weight is a share of the area*. Let $X = \alpha A + \beta B + \gamma C$ be any point inside the triangle, with $\alpha + \beta + \gamma = 1$. Then $\gamma$ is the area of $ABX$ divided by the area of $ABC$. For with the base $AB$ fixed, the area grows in the same ratio as the height above $AB$. This height respects averages: the height of an average of points is the same average of their heights. It is $0$ for $A$ and for $B$. So for $X$ it is $\gamma$ times the height of $C$.

Now look at the picture once more. The pieces $AP$, $BQ$ and $CT$ of the three lines cut the large triangle into the small one and three others: $ABP$, $BCQ$ and $CAT$. The mass of $P$ in $C$ is $2$ of $7$, so $ABP$ is $\tfrac27$ of the whole. So is $BCQ$, by the mass of $Q$ in $A$, and so is $CAT$, by the mass of $T$ in $B$. What is left is

$$1 - 3 \cdot \tfrac27 = \tfrac17 .$$

The triangle in the middle is one seventh. We did not ask which triangle $ABC$ was. An affine map multiplies all areas by one and the same number, so the answer had to be the same for all.

For other points $D$, $E$, $F$ inside the sides one can find the masses in the same way, and from the weights the area. If $D$ divides $BC$ in the ratio $\lambda$, then $c = \lambda b$, and so on round the triangle. This gives $P$ the masses $\lambda\mu$, $1$, $\lambda$, and their sum is one of the factors below the line.

:::atom geo.triangles.routh | Routh
Let $D$, $E$, $F$ divide the sides $BC$, $CA$, $AB$, between the corners, in the ratios $\lambda$, $\mu$, $\nu$. The area of the triangle between the lines $AD$, $BE$, $CF$ is

$$\frac{(\lambda\mu\nu - 1)^2}{(\lambda\mu + \lambda + 1)(\mu\nu + \mu + 1)(\nu\lambda + \nu + 1)}$$

times the area of $ABC$. It is $0$ if the three lines meet in one point.
:::

For $\lambda = \mu = \nu = \tfrac12$ this is $\tfrac17$. It is $0$ exactly when $\lambda\mu\nu = 1$. This is Ceva's condition: the triangle in the middle measures by how much the three lines miss each other.

::drills areas

::live geo-affine/cevians show=gap

## Dip the triangle into water

Now for the counterpart. When do the three points $D$, $E$, $F$ themselves lie on one line?

Imagine the triangle [half under water][^water]. The surface is a line, and it cuts the lines through the sides in $D$, $E$ and $F$. Let $h$ be the height above the water. It is negative below. No corner is at the height $0$: if $A$ were on the line, then the line would contain $A$ and $E$, so also $C$, and with $C$ and $D$ also $B$. Heights respect averages, and $D$ has the height $0$. If $D$ is the balance point of $b$ in $B$ and $c$ in $C$, then $b\,h(B) + c\,h(C) = 0$. So

[^water]: ![water]
  The corner $A$ is above the water, $B$ and $C$ are below. The dashed lines show the three heights, and how the line $BC$ goes on until it comes out of the water in $D$.

$$\frac{D - B}{C - D} = \frac cb = -\frac{h(B)}{h(C)} .$$

Go round once. The heights cancel as the masses did, and three minus signs are left.

:::atom geo.plane.menelaus | Menelaus
Let $A$, $B$, $C$ be the corners of a triangle, and let $D$, $E$, $F$ be points on the lines $BC$, $CA$, $AB$, but not corners. They lie on one line exactly when

$$\frac{D - B}{C - D} \cdot \frac{E - C}{A - E} \cdot \frac{F - A}{B - F} = -1 .$$
:::

For the converse we need the water. If the product is $-1$, there are three numbers $\neq 0$ whose quotients, with a minus sign, are the given ratios: go round as before. Take them as heights of $A$, $B$, $C$. There is [exactly one function][^function] on the plane that respects averages and has these three values. It is $0$ at $D$, $E$ and $F$. And the points where it is $0$ form a line.

[^function]: A function that respects averages is an affine map from the plane to the numbers. [Three values](/read/dev.geo.affine.determined.three-points) at points that are not on one line can be prescribed. Its zeros are a line, unless it is constant, and a constant that is $0$ at $D$ would be $0$ at the corners.

:::pause
Can a line pass through all three sides of a triangle between the corners? Look at the heights.
+++
No. Suppose first that no corner is in the surface. Then a side is cut between its corners exactly when one of them is above the water and the other below. Two of the three corners are on the same side of the water, and the side between them is not cut. If a corner is in the surface, a line that also cut both sides at this corner, between their ends, would contain both of these sides.
:::

::drills water

::live geo-affine/waterline

## Points and lines change places

Compare what we have used. Here no mass and no height is $0$, neither two of the masses nor all three add up to $0$, and no two heights are equal.

| three masses | three heights |
|---|---|
| give a point | give a line |
| three lines through this point: product $1$ | three points on this line: product $-1$ |
| all masses times one number $\neq 0$: the same point | all heights times one number $\neq 0$: the same line |

And when does the point lie on the line? The height of the balance point is the average of the heights. So it is $0$ exactly when

$$a\,h(A) + b\,h(B) + c\,h(C) = 0 .$$

Exchange the masses with the heights, and the equation stays the same. So it does not know which of the two belong to a point and which to a line.

But the exchange is not perfect. Three masses with the sum $0$, not all $0$, give no point, but a direction. And three equal heights $\neq 0$ give no line, for then the whole plane has one and the same height. (Three zeros are left out on both sides.) Look at the equation with the heights $1, 1, 1$. It says $a + b + c = 0$. So the missing points are exactly those that would lie on the missing line. One is tempted to add them: a point for every direction, and one line that contains them all. Then parallel lines meet, too, and Ceva's theorem needs no second case. This is [the projective plane](/atom/geo.projective.plane-over-field).

:::recall guess
This was your guess about the small triangle and about $F$. Which of the two answers would have been harder to find without masses?
:::

:::write whole-proof proof | Ceva, from memory
Let $A$, $B$, $C$ be the corners of a triangle, let $a, b, c$ be numbers $\neq 0$, and suppose that $b + c$, $c + a$ and $a + b$ are not $0$. Let $D$ be the balance point of $b$ in $B$ and $c$ in $C$, let $E$ be that of $c$ in $C$ and $a$ in $A$, and $F$ that of $a$ in $A$ and $b$ in $B$. Prove that the lines $AD$, $BE$ and $CF$ have a common point or are parallel. Say when each of the two happens.
+++ hint
Put the masses together in three different orders.
+++ hint
If $a + b + c = 0$, what is $aA + bB + cC$?
+++
We have $(b + c)D = bB + cC$, seen from any origin. So
$$aA + bB + cC = aA + (b + c)D .$$

*Let $s = a + b + c \neq 0$.* Divide by $s$. The left side is the balance point $S$ of the three masses. The right side is an average of $A$ and $D$, so $S$ is on $AD$. The same calculation with $E$ and with $F$ shows that $S$ is on $BE$ and on $CF$.

*Let $s = 0$.* Then $b + c = -a$, and the right side is $a(A - D)$. This is a shift along $AD$. It is not $0$, for $A$ is not on the line $BC$. The same sum is $b(B - E)$ and $c(C - F)$. So the three lines have the same direction. In this case they have no common point, for a line through $A$ and $D$ that is parallel to $BE$ and meets it would be the line $BE$. Then it would contain $A$, $B$ and $D$, and so also $C$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- If something can be put together in several orders, each order tells you where the result lies.
- Three quotients come from one choice of numbers exactly when their product, once round, is $1$.
- When a calculation breaks down because a sum is $0$, ask what the sum is *then*.
- To see where a line goes, give every point its height above it.
- Write a point in or on a triangle with weights that add up to $1$. The weight of a corner is a share of the area: that of the triangle between the point and the opposite side.
:::

## Problems

The first problem is about two triangles whose corners lie on three lines through a point $O$. For example, a lamp in $O$ may throw the shadow of one onto the other.

:::atom geo.plane.desargues | Desargues
Let three different lines of a plane through a point $O$ contain $A$ and $A'$, $B$ and $B'$, $C$ and $C'$, where these six points are all different from $O$, and $A \neq A'$, $B \neq B'$, $C \neq C'$. Suppose that $A$, $B$, $C$ are not on one line, and neither are $A'$, $B'$, $C'$. If $AB$ and $A'B'$ meet in a point $P$, $BC$ and $B'C'$ in $Q$, and $CA$ and $C'A'$ in $R$, then $P$, $Q$ and $R$ lie on one line.
:::

:::write desargues proof | Out of the plane
Prove this without calculating. [Lift the figure][^lift] out of the plane: leave $O$, $A$, $A'$, $B$, $B'$ where they are, and move $C$ and $C'$ straight up or down to points $C_1$ and $C_1'$ of space, so that $O$, $C_1$, $C_1'$ are still on one line. Call the point of the old plane that is straight above or below a point its *shadow*. Then the old figure is the shadow of the new one.

[^lift]: ![lift]
  The lifted figure. Two planes cut the three lines through $O$.

1. Why can one move $C$ and $C'$ in this way?
2. The planes $ABC_1$ and $A'B'C_1'$ are different. In what do they meet?
3. Show that $P$ lies on both, and that there are points with the shadows $Q$ and $R$ that lie on both.
+++ hint
$BC_1$ and $B'C_1'$ lie in one plane. Which?
+++ hint
Look at this plane from straight above. Can two of its points have the same shadow?
+++
1. Move $C$ by an upright shift $n \neq 0$. If $C' = O + t(C - O)$, move $C'$ by $tn$. Then $C_1' = O + t(C_1 - O)$. If $t$ is negative, one of the two goes up and the other down.

2. The lines $OA$, $OB$, $OC_1$ are not in one plane, for the only plane that contains the first two is the old one, and $C_1$ is not in it. If the two planes were equal, this plane would contain $A$ and $A'$, so also $O$. Then it would contain the three lines, and this is impossible. The point $P$ is in both, as the next step shows, and two different planes in space with a common point meet in a line.

3. $P$ is on $AB$ and on $A'B'$, so it is in both planes. The lines $BC_1$ and $B'C_1'$ lie in the plane through $O$, $B$ and $C_1$. This plane does not contain the direction $n$. Otherwise it would contain $C$, and $O$, $B$, $C$ would be on one line, because the plane meets the old one only in the line $OB$. So its points have different shadows, and every point of the old plane is the shadow of one of them, since the plane and the direction $n$ together fill the space. Let $Q_1$ be the point with the shadow $Q$. Then $Q_1$ is on $BC_1$, since $Q$ is on the shadow $BC$, and in the same way it is on $B'C_1'$. So $Q_1$ is in both planes. For $R$ the argument is the same.

So $P$, $Q_1$ and the point $R_1$ with the shadow $R$ lie on one line, the one in which the planes meet. The shadow of a line is a line or a point. So $P$, $Q$, $R$ lie on one line.
:::

:::write rates proof | Rates and prices
On a market $n \ge 1$ goods are traded. For each pair of different goods $i, j$ there is a rate $r_{ij} > 0$: for one unit of $i$ one gets $r_{ij}$ units of $j$. Let $r_{ji} = \frac1{r_{ij}}$.

1. Show that there are prices $p_1, \dots, p_n > 0$ with $r_{ij} = \frac{p_i}{p_j}$ for all pairs, exactly when $r_{ij}\,r_{jk}\,r_{ki} = 1$ for any three different goods.
2. How much freedom does one have in choosing the prices?
3. Now only some pairs are traded directly. Draw the goods as dots and join two of them if they are traded. Suppose that one can get from every dot to every other in exactly one way, without using a line twice. Which rates come from prices now?
+++ hint
Choose the price of one good, and let the rates give the others.
+++
1. If there are prices, then $\frac{p_i}{p_j} \cdot \frac{p_j}{p_k} \cdot \frac{p_k}{p_i} = 1$. Conversely, put $p_1 = 1$ and $p_i = r_{i1}$ for $i \neq 1$. Then $r_{i1} = \frac{p_i}{p_1}$, and also $r_{1i} = \frac{p_1}{p_i}$. If $i, j$ are different, and neither is $1$, the condition for $i, j, 1$ says $r_{ij}\,r_{j1}\,r_{1i} = 1$. So $r_{ij} = \frac1{p_j} \cdot p_i$.

2. If $p$ and $p'$ both belong to the rates, then $\frac{p_i}{p_1} = \frac{p'_i}{p'_1}$ for all $i$. So $p'$ is $p$ times one number, and every positive number is allowed. Only the unit is free.

3. All of them. Choose the price of one good. Along the only way to another good the rates give its price, step by step. If two goods are joined, one of them is the last step before the other on this way. So each rate is used, and each is right. Without a circle nobody can walk in a circle.
:::
