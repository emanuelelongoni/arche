---
id: dev.comb.lozenges.triangle.no-one-arranged
title: What does a tiling look like that nobody has arranged?
status: draft
commission: the reading "no-one-arranged" of the inquiry "tilings" in docs/proposals/levels, for docs/commissions/trust-2026-12/21-circle-in-the-hexagon.md
checks: dev.comb.lozenges.triangle.no-one-arranged/checks/
mathematics: dev.comb.lozenges.triangle.no-one-arranged/mathematics.yaml
assumes: []
raised: 2026-12-28
mathematics-changed: yes
---

Cut a regular hexagon with the side $20$ into small triangles with the side $1$. Two triangles with a common side form a *lozenge*. The hexagon can be covered with lozenges in very many ways. The number of these tilings has $137$ digits. Put all of them into an urn, shake it, and draw one.

:::figure lot
A tiling drawn by lot. The three shades are the three directions in which a lozenge can lie.
:::

Nobody has arranged anything here. And yet the corners are in order. Near each corner all lozenges lie the same way, as if somebody had laid them there one by one. In the middle the three directions are mixed.

:::write guess line | The border
Suppose the side of the hexagon is not $20$ but a million. Between the quiet corners and the busy middle there is a border. What shape does it have?
:::

## Three ways to lie

A lozenge has a short diagonal, the common side of its two triangles. It is a unit segment of the grid, and the grid has three directions. So there are [three kinds of lozenges][^kinds], and we name them after the diagonal: *upright*, *falling* and *rising*.

[^kinds]: ![kinds]
  The three kinds, each with its short diagonal.

This turns a question about lozenges into one about segments. Take one unit segment somewhere in the hexagon and ask: is it the short diagonal of a lozenge of the tiling? In a random tiling the answer is yes with a certain chance. If we know this chance for segments of all three directions near a place, we know how the kinds are mixed there.

A turn of the hexagon by $120^\circ$ sends tilings to tilings and carries each of the three directions to another one. So it is enough to understand *upright* segments. They stand in vertical lines, one above the other, and such a line is what we shall look at from now on.

## Walkers who avoid each other

The left side of the hexagon consists of $n$ upright segments, where $n$ is the length of the side. Each of them belongs to a triangle in the hexagon, and the lozenge on this triangle is falling or rising. It has two upright sides. So it leads from our segment to one on the next vertical line, half a unit higher or half a unit lower. There the next lozenge begins. In this way [$n$ walkers][^walkers] cross the hexagon from left to right, in $2n$ steps. No two of them are ever on the same segment, because lozenges do not overlap.

[^walkers]: ![walkers]
  Five walkers in a hexagon with the side $5$. On the upright lozenges, the palest ones, nobody walks.

The walkers know the whole tiling. Where they walk, the lozenges are falling or rising. Every other upright segment inside the hexagon is the diagonal of an upright lozenge. Conversely, any $n$ walkers who [start on the left side, end on the right side][^conversely] and never meet give a tiling.

[^conversely]: The full proof is on the page [Tilings of the hexagon as walks that do not meet](/atom/comb.lozenges.walks).

:::pause
Let $0 < t < n$. On the vertical line that is $t$ steps away from the left side, how many upright lozenges have their diagonal? Does it depend on the tiling?
+++
The line has $n + t$ upright segments in the hexagon. On $n$ of them there is a walker, in every tiling. So there are always $t$ upright lozenges on this line. The tiling decides only where they are.
:::

So we ask for the places of the walkers. Number the segments of the line from below by $x = 0, 1, 2, \ldots$ We look at the left half of the hexagon and its middle line, $0 \le t \le n$, since the right half is a mirror image. Here [one step][^number] leaves the number $x$ as it is or raises it by $1$.

[^number]: From one line to the next, up to the middle, the lower end of the hexagon drops by half a unit. So half a unit down means the same number, and half a unit up means the next one.

How many tilings have their walkers on the line $t$ exactly at the places $x_1 < \cdots < x_n$? The walkers begin side by side at $0, 1, \ldots, n - 1$. For a single walker who begins at $i$, the number of ways to $x$ in $t$ steps is $\binom t{x - i}$. For several walkers we must leave out the ways on which two of them meet. [A classical trick][^swap] does this. Call one choice of ways for all walkers a *family*. Allow the walkers to arrive in any order, and count each family with the sign of this permutation, as in a determinant. If two of them meet, let them exchange the rest of their ways. This changes the sign. So the families with a meeting cancel, and a determinant of binomial coefficients remains. This determinant can be calculated.

[^swap]: It is due to Lindström, Gessel and Viennot. [Ways that do not meet](/atom/comb.tableaux.paths).

:::atom comb.lozenges.packed-start | Walkers who begin side by side
Let $n$ walkers begin at the places $0, 1, \ldots, n - 1$. In each of $t$ steps each of them stays or goes up by $1$, and no two are ever at the same place at the same time. The number of ways to arrive at $x_1 < \cdots < x_n$, all between $0$ and $t + n - 1$, is
$$\begin{aligned}&\prod_{i < j}(x_j - x_i)\\&\;\cdot\prod_{i = 1}^n\frac{(t + i - 1)!}{x_i!\,(t + n - 1 - x_i)!} .\end{aligned}$$
:::

::drills walkers

Seen from the right side, upside down, the walkers also begin side by side. They take $2n - t$ steps to our line, and [the same formula][^right] counts their ways. Each tiling is one way from the left and one from the right, so we multiply. The product of the differences occurs twice.

[^right]: Put $2n - 1 - x$ for $x$ and $2n - t$ for $t$. The factorials become $(2n - 1 - x)!$ and $(n - t + x)!$.

:::atom comb.lozenges.one-line | What one vertical line sees
Let all tilings of the hexagon with the side $n$ have the same chance, and let $0 \le t \le n$. The walkers are on the line $t$ at the places $x_1 < \cdots < x_n$ with a chance proportional to
$$\prod_{i < j}(x_i - x_j)^2 \cdot \prod_i w(x_i) ,$$
where, for $0 \le x \le n + t - 1$,
$$\begin{aligned}\frac1{w(x)} = {}&x!\,(n + t - 1 - x)!\\&\cdot(2n - 1 - x)!\,(n - t + x)! .\end{aligned}$$
:::

The factor $w$ says how much each walker likes a place. The squares of the differences say that the walkers avoid each other: if two of them are close, the product is small.

For $n = 2$ there are $20$ tilings. The middle line has the places $0, 1, 2, 3$, and $w$ has there values in the ratio $1 : 9 : 9 : 1$. With the squares of the differences one finds how many tilings belong to each pair of places:

| places | $0, 1$ | $0, 2$ | $0, 3$ | $1, 2$ | $1, 3$ | $2, 3$ |
|---|---|---|---|---|---|---|
| tilings | $1$ | $4$ | $1$ | $9$ | $4$ | $1$ |

So a walker is at the place $0$ in $6$ of $20$ tilings, and at the place $1$ in $14$ of $20$.

::drills together

## Polynomials of low degree

The formula is exact. But for a side of a million it has a product of $5 \cdot 10^{11}$ squares, and we want to know a single number: the chance that somebody is at the place $x$.

The product of the differences is a determinant, that of the powers $x_i^k$ with $0 \le k < n$. One may [replace the powers][^combine] by any other $n$ polynomials that span the same space, those of a degree less than $n$. The determinant is then only multiplied by a constant. So let us choose polynomials that fit the weight. Put $\varphi(x) = \sqrt{w(x)}\,p(x)$, let $p$ run through the polynomials of a degree less than $n$, and call $V$ the space of these functions $\varphi$ on the places of the line. Choose an orthonormal basis $\varphi_0, \ldots, \varphi_{n - 1}$ of $V$.

[^combine]: Adding a multiple of one row to another does not change a determinant.

:::atom prob.finite.subspace-set | Points chosen by a space
Let $\varphi_0, \ldots, \varphi_{n - 1}$ be an orthonormal basis of a space $V$ of functions on a finite set. The numbers $\bigl(\det(\varphi_k(x_i))\bigr)^2$, one for each set of $n$ places $x_1, \ldots, x_n$, have the sum $1$. If a set of $n$ places is drawn with these chances, then
$$P(\text{somebody is at } x) = \sum_{k = 0}^{n - 1}\varphi_k(x)^2 .$$
:::

Our walkers are of this kind. For multiply the column of the place $x_i$ by $\sqrt{w(x_i)}$. Then the square of the determinant is, up to a constant, exactly the product in the law on one line.

The sum of the squares has a meaning. Take the function that is $1$ at the place $x$ and $0$ elsewhere, an arrow of length $1$. The sum is the square of the length of its [shadow in $V$][^shadow]. So a product of far too many factors has become a question about one space: how much of the place $x$ lies in $V$?

[^shadow]: The arrow has the coordinate $\varphi_k(x)$ in the direction $\varphi_k$. The shadow keeps the coordinates with $k < n$.

But which functions $\varphi_k$ should we take? We look for a matrix that has them as eigenvectors. It should be simple, and it should respect the degree of a polynomial. For a function $p$ on the places $x$ let

$$\begin{aligned}Dp(x) = {}&B(x)\bigl(p(x) - p(x + 1)\bigr)\\&+ E(x)\bigl(p(x) - p(x - 1)\bigr) ,\end{aligned}$$

$$\begin{aligned}B(x) &= (n + t - 1 - x)(2n - 1 - x) ,\\E(x) &= x\,(n - t + x) .\end{aligned}$$

These two factors are not a guess. They satisfy $w(x + 1)\,E(x + 1) = w(x)\,B(x)$. Because of this, $D$ becomes a *symmetric* matrix $J$ if one passes from $p$ to $\sqrt w\,p$. It has $B(x) + E(x)$ on the diagonal, $-\sqrt{B(x)\,E(x + 1)}$ beside it, and $0$ everywhere else. (At the lower end of the line $E = 0$, and at the upper end $B = 0$. So one never needs a value of $p$ outside of the line.)

:::pause
Apply $D$ to the polynomial $x$. What do you get? What does $D$ do to the degree?
+++
$Dx = -B(x) + E(x)$. The two squares $x^2$ cancel, and what remains is $(4n - 2)\,x$ plus a constant. So the degree does not grow. The same happens for $x^k$: the differences lower the degree by $1$, the terms with $x^{k + 1}$ cancel, and one finds
$$D(x^k) = k\,(4n - 1 - k)\,x^k + \cdots ,$$
where the dots stand for lower powers.
:::

So $J$ has the eigenvalues $\lambda_k = k\,(4n - 1 - k)$ for $k = 0, 1, \ldots, n + t - 1$, one for each place of the line. In this range they increase with $k$. And since $D$ never raises the degree, the eigenvectors for the lowest $n$ eigenvalues span exactly the space $V$.

:::atom comb.lozenges.low-modes | The walkers fill the lowest eigenvectors
Let $\varphi_0, \varphi_1, \ldots$ be eigenvectors of $J$ of length $1$ for the eigenvalues $\lambda_0 < \lambda_1 < \cdots$ Then the chance that a walker is at the place $x$ on the line $t$ is
$$\varphi_0(x)^2 + \varphi_1(x)^2 + \cdots + \varphi_{n - 1}(x)^2 .$$
:::

For $n = 2$ and the middle line the eigenvalues are $0, 6, 10, 12$. The lowest two eigenvectors are $\frac1{\sqrt{20}}(1, 3, 3, 1)$ and $\frac12(1, 1, -1, -1)$. At the place $0$ this gives $\frac1{20} + \frac14 = \frac6{20}$, as we have counted.

## Close to one place

Now let $n$ be very large. Fix a point inside the hexagon and look at the matrix near this place. Its entries and its eigenvalues are of the size $n^2$. So from now on let $J$ and $\lambda_k$ stand for the matrix and its eigenvalues *divided by* $n^2$. If one goes a few hundred places up or down, the entries hardly change. So near our place $J$ looks like a matrix with one number $d$ all along the diagonal and one number $-h$ beside it.

For the numbers $d$ and $h$ put $t = \tau n$ and $x = \xi n$. Then $B/n^2$ and $E/n^2$ tend to

$$\begin{aligned}\beta &= (1 + \tau - \xi)(2 - \xi) ,\\\eta &= \xi\,(1 - \tau + \xi) ,\end{aligned}$$

and $d = \beta + \eta$, $h = \sqrt{\beta\eta}$. The highest eigenvalue that is filled was $3n\,(n - 1)$ before the division, so $\lambda_{n - 1}$ now tends to $3$.

Each place $x$ has one unit to give away: the squares $\varphi_k(x)^2$ over *all* $k$ have the sum $1$, since they belong to an arrow of length $1$. Which part of it belongs to eigenvalues up to $3$? We find out how the unit is spread by its moments. The sum of all $\lambda_k^m\,\varphi_k(x)^2$ is the entry of $J^m$ at $(x, x)$. And this entry is a sum over closed walks: over all ways to go from $x$ back to $x$ in $m$ steps, each to a neighbour or staying, where one multiplies the entries of $J$ along the way.

A walk of $m$ steps does not come farther than $m$ places. *It cannot see that the matrix changes, and it cannot see where the line ends.* So in the limit one may calculate with the constant numbers $d$ and $-h$. The sum over the closed walks is then the average of

$$(d - 2h\cos\theta)^m$$

[over all angles $\theta$][^closed]. All moments agree, so the two spreads agree: in the limit the unit is distributed over the eigenvalues as the numbers $d - 2h\cos\theta$ are if $\theta$ is chosen at random. The [share up to $\ell$][^share] can be read off from the cosine.

[^closed]: Write $2\cos\theta = e^{i\theta} + e^{-i\theta}$ and multiply out. Take $-h\,e^{i\theta}$ for a step up, $-h\,e^{-i\theta}$ for a step down and $d$ for a rest. In the average only the walks remain that come back.

[^share]: ![waves]
  The numbers $d - 2h\cos\omega$ for the angles $\omega$ from $0$ to $\pi$. They reach $\ell$ at the angle $\theta$. So the share $\frac\theta\pi$ of all angles lies below.

:::atom lin.spectral.slow-band | A matrix that changes slowly
Let $J_n$ be symmetric matrices, bounded in all their entries, with $0$ outside of the diagonal and the two lines beside it. Let $x_n$ be places whose distance from both ends tends to infinity. Near $x_n$ let the entries tend to $d$ on the diagonal and to $-h$ beside it, with $h > 0$. Then the part of the unit at $x_n$ that belongs to eigenvalues up to $\ell$ tends to
$$\frac\theta\pi \quad\text{with}\quad \cos\theta = \frac{d - \ell}{2h} .$$
If this fraction is greater than $1$, the part tends to $0$. If it is less than $-1$, the part tends to $1$.
:::

::drills share

## Six distances

This gives the chance $\frac\theta\pi$ for a walker, with $\ell = 3$. The chance that nobody is there, and the segment is the diagonal of an upright lozenge, is $p = 1 - \frac\theta\pi$. So, wherever this fraction lies between $-1$ and $1$,

$$\cos(\pi p) = \frac{3 - \beta - \eta}{2\sqrt{\beta\eta}} .$$

It does not look like something to remember. But the four factors in $\beta\eta$ can be seen in the picture. They are the distances of our point from four sides of the hexagon: $\xi$ and $2 - \xi$ from two opposite ones, $1 - \tau + \xi$ and $1 + \tau - \xi$ from two others. [Six distances][^products] belong to a point, two for each direction. Multiply the two distances for each direction, and call the products $u_1$ for the upright sides, $u_2$ for the falling and $u_3$ for the rising ones:

[^products]: ![products]
  A point and its distances from the three pairs of opposite sides. We count them in rows of the grid, divided by $n$. So the two distances of a pair have the sum $2$.

$$\begin{aligned}u_1 &= \tau\,(2 - \tau) ,\\u_2 &= \xi\,(2 - \xi) ,\\u_3 &= (1 - \tau + \xi)(1 + \tau - \xi) .\end{aligned}$$

Then $\beta\eta = u_2u_3$. If one multiplies out, one also finds $3 - \beta - \eta = u_2 + u_3 - u_1$. So

$$\cos(\pi p) = \frac{u_2 + u_3 - u_1}{2\sqrt{u_2u_3}} .$$

If the fraction is greater than $1$, then $p = 0$, and if it is less than $-1$, then $p = 1$.

:::pause
Have you seen a formula like this before?
+++
It is the law of cosines. In a triangle with the sides $\sqrt{u_1}, \sqrt{u_2}, \sqrt{u_3}$ the right side is the cosine of the angle opposite to $\sqrt{u_1}$. So $\pi p$ is this angle.
:::

If we turn the hexagon, the falling and the rising segments get the same formula with the numbers $u_i$ exchanged. So one triangle knows all three chances. That the three chances have the sum $1$ is the theorem on the sum of the angles in a triangle.

:::atom comb.lozenges.triangle | The triangle behind a random tiling
Take a point inside the regular hexagon, and let $u_1, u_2, u_3$ be the products of its distances from the three pairs of opposite sides. Let all tilings of the hexagon with the side $n$ have the same chance, and let $n \to \infty$.

- If there is a triangle with the sides $\sqrt{u_1}, \sqrt{u_2}, \sqrt{u_3}$, then a segment of the direction $i$ near this point is a short diagonal with a chance that tends to $\frac1\pi$ times the angle opposite to $\sqrt{u_i}$.
- If there is none, one of the three numbers is too large. Then the chance for its direction tends to $1$, and the other two tend to $0$.

The same holds for a hexagon with the sides $a, b, c, a, b, c$, if these grow in fixed proportions.
:::

::live comb-lozenges/triangle

In the centre the three products are equal. The triangle has equal sides, and each kind has a third. On the way to a corner one side of the triangle grows in comparison with the others, until the triangle is flat. [From there on, in the limit, only one kind is left.][^profile]

[^profile]: ![profile]
  From the centre up to the highest corner: the chance of an upright lozenge. The dots are the exact chances for the side $20$, the line is the limit. At the broken line the triangle is flat, and beyond it there is none.

::drills triangle

## Where the triangle breaks

So the border is the set of the points where the triangle is flat. Measure lengths such that the centre has the distance $1$ from each side. Draw the line through the centre that is parallel to a pair of sides. If a point has the distance $z$ from it, its distances from the two sides are $1 - z$ and $1 + z$. So the product is $1 - z^2$. Let $z_1, z_2, z_3$ belong to the three directions, with signs such that

$$z_1 + z_2 + z_3 = 0 .$$

[This is possible][^sum], and if $r$ is the distance of the point from the centre, then $z_1^2 + z_2^2 + z_3^2 = \frac32r^2$.

[^sum]: The $z_i$ are the components of one arrow along three directions that form angles of $120^\circ$, so $r\cos\varphi$, $r\cos(\varphi + 120^\circ)$ and $r\cos(\varphi + 240^\circ)$.

There is a triangle with the sides $\sqrt{u_1}, \sqrt{u_2}, \sqrt{u_3}$ exactly if

$$\begin{aligned}F = {}&2\,(u_1u_2 + u_2u_3 + u_3u_1)\\&- u_1^2 - u_2^2 - u_3^2\end{aligned}$$

is positive. This is [Heron's formula][^heron]: for a triangle $F$ is $16$ times the square of the area.

[^heron]: With $a = \sqrt{u_1}$ and so on, $F$ is the product $(a + b + c)(-a + b + c)(a - b + c)(a + b - c)$. The sum of any two of the last three factors is positive, so at most one of them is not. All three are positive exactly if there is a triangle.

:::pause
Put $u_i = 1 - z_i^2$ into $F$. You may use that $(z_1^2 + z_2^2 + z_3^2)^2 = 2\,(z_1^4 + z_2^4 + z_3^4)$ if $z_1 + z_2 + z_3 = 0$. What becomes of the fourth powers?
+++
Let $S = z_1^2 + z_2^2 + z_3^2$. We have $F = (u_1 + u_2 + u_3)^2 - 2\,(u_1^2 + u_2^2 + u_3^2)$. The first sum is $3 - S$. The second is $3 - 2S$ plus the fourth powers, which are $\frac12S^2$. So
$$\begin{aligned}F &= 9 - 6S + S^2 - 6 + 4S - S^2\\&= 3 - 2S = 3\,(1 - r^2) .\end{aligned}$$
The fourth powers cancel.
:::

$F$ is positive exactly for $r < 1$. So the border is a circle. It is the circle inscribed in the hexagon, which touches each side in its middle.

:::recall guess
And now the border is a circle, and nothing in it depends on the size of the hexagon.
:::

This circle is not in the grid, which knows only three directions. Nor is it in the rules of tiling. The circle appears only when one asks what *most* tilings do.

:::atom comb.lozenges.ellipse | The curve that touches six sides
For a hexagon with the sides $a, b, c, a, b, c$ and all angles $120^\circ$, the points where the triangle is flat form an ellipse. It lies in the hexagon and touches each of the six sides in one point. In the interior of the ellipse there is a triangle. Outside, in each of the six corners, one kind wins: the one whose diagonal has the direction of neither of the two sides at this corner. For $a = b = c$ the ellipse is the inscribed circle.
:::

::live comb-lozenges/lot

::drills circle

## Nearly all, but not all

So far we know the chance for a single segment. What does one tiling look like, the one that we have drawn?

An average can deceive. If each segment in some region is a diagonal with the chance $\frac12$, it could be that in half of the tilings all of them are, and in the other half none. We need to know that such things do not happen here, and the space $V$ tells us more than the average. Count the walkers in any set of places on one vertical line. [This number][^coins] is distributed like the number of heads if one tosses several coins, independently of each other, though each coin may have its own chance for heads. So its variance is at most its average, and this is at most $n$. Its deviation from the average is therefore typically at most about $\sqrt n$. In a fixed part of the line there are in general of the order of $n$ walkers, so this is little.

[^coins]: The chances of the coins are the eigenvalues of a symmetric matrix with $n$ rows, so there is one coin for each walker. [Points chosen by a space](/atom/prob.finite.subspace-set).

There are fewer than $2n$ lines. If the deviations on all of them add up, the total is typically at most of the size $n\sqrt n$. A region of the hexagon has of the order of $n^2$ lozenges. In comparison with this, $n\sqrt n$ is nothing if $n$ is large. So nearly every tiling has nearly the average number of each kind in any region that is fixed before the draw.

:::atom comb.lozenges.typical | Nearly all tilings look alike
Take a regular hexagon with its inscribed circle, and let the grid become finer and finer, with $n$ units on each side. Let $\varepsilon > 0$, and let $U$ be a disc with a positive radius inside the circle. The share of the tilings with the following two properties tends to $1$.

- *Order outside.* In each of the six pieces between the circle and the corners, all but at most $\varepsilon n^2$ lozenges are of the kind that wins at this corner.
- *Mixture inside.* In $U$ all three kinds occur, each in the proportion that the triangles prescribe, up to an error of $\varepsilon n^2$ lozenges.
:::

Henry Cohn, Michael Larsen and James Propp proved this in 1998. Their theorem speaks about whole regions. They left it as a conjecture that the chance at each single place, too, tends to the share that belongs to this point. Vadim Gorin proved that in 2008, and much more about what one sees close to a point. He also starts from a difference operator that does not raise the degree of polynomials, and then takes another way to the cosine than the closed walks.

:::pause no
Let the side of the hexagon be a million. Does *every* tiling of it respect the circle?
+++
No. Let all walkers first go up $n$ times, and then down $n$ times. This is a tiling, and it consists of three large areas with one kind each. If one sees the lozenges as faces of cubes, it is [an empty room][^room]. At three of the six corners it has the wrong kind.
:::

[^room]: ![room]
  The empty room: a floor and two walls. The circle leaves no trace in it.

[One such tiling is enough to refute the claim](/atom/comb.lozenges.false-every-tiling). But whoever draws from the urn will practically never meet it. Already for the side $20$ its chance is $1$ divided by a number with $137$ digits.

::drills nearly

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Follow the pieces of a tiling along one direction, and they become walkers. Many objects are easier to count as ways that do not meet.
- A product of differences is a determinant, and its square belongs to a space of functions. The chance to find somebody at a place is the part of this place that lies in the space.
- If a matrix changes slowly, one place of it sees only constant numbers. Closed walks show this, since a short walk does not get far.
- If a cosine comes out of a calculation, look for the triangle.
- An average says something about a single draw only if one knows that the deviations are small.
- What nearly all do can have a shape that no rule prescribes, and a very small share can ignore it.
:::

## Problems

:::write touch proof | Why the curve touches each side only once
Take a hexagon with the sides $a, b, c, a, b, c$, in the order of the clock, and all angles $120^\circ$. Let $u_1, u_2, u_3$ be the products of the distances of a point from the three pairs of opposite sides, counted in rows of the grid, and $F = 2\,(u_1u_2 + u_2u_3 + u_3u_1) - u_1^2 - u_2^2 - u_3^2$.

1. Show that $F \le 0$ on each of the six sides.
2. Show that each side has exactly one point with $F = 0$. How far is it from the lower end of the left side, whose length is $c$?
+++ hint
On a side one of the three products is $0$. For the second part let $x$ be the distance from the lower end of the left side. The distances from the falling sides are $x$ and $a + c - x$, and those from the rising sides are $b + x$ and $c - x$.
+++
1. Let the side belong to the first pair. Then one of the two distances is $0$, so $u_1 = 0$ and $F = 2u_2u_3 - u_2^2 - u_3^2 = -(u_2 - u_3)^2 \le 0$. For the other pairs it is the same with other numbers.
2. $F = 0$ means $u_2 = u_3$. On the left side this is $x\,(a + c - x) = (b + x)(c - x)$. The squares cancel, and $x\,(a + b) = bc$ remains. So there is exactly one solution,
$$x = \frac{bc}{a + b} .$$
Each of the numbers $a, b, c$ is positive. So $x > 0$, and $c - x = \frac{ac}{a + b} > 0$. The point lies on the side and is not an end of it. Any other side comes to the left if one turns the hexagon, and only the names of $a, b, c$ change.
:::

::problem x.comb.lozenges.two-ways-out
