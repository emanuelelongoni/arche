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

Cut a regular hexagon with the side $20$ into small triangles with the side $1$. Two triangles with a common side form a *lozenge*. The hexagon can be covered with lozenges in very many ways. [The number of these tilings][^count] has $137$ digits. Put all of them into an urn, shake it, and draw one.

:::figure lot
A tiling drawn by lot. The three shades are the three directions in which a lozenge can lie.
:::

Nobody has arranged anything here. And yet the corners are in order. Near each corner all lozenges lie the same way, as if somebody had laid them there one by one. In the middle the three directions are mixed.

:::write guess line | The border
Suppose the side of the hexagon is not $20$ but a million. Between the quiet corners and the busy middle there is a border. What shape does it have?
:::

[^count]: Percy MacMahon found a formula for it, in the language of [boxes full of cubes](/atom/comb.paths.macmahon).

## Three ways to lie

A lozenge has a short diagonal, the common side of its two triangles. It is a unit segment of the grid, and the grid has three directions. So there are [three kinds of lozenges][^kinds], and we name them after the diagonal: *upright*, *falling* and *rising*.

[^kinds]: ![kinds]
  The three kinds, each with its short diagonal.

This turns a question about lozenges into one about segments. Take one unit segment somewhere in the hexagon and ask: is it the short diagonal of a lozenge of the tiling? In a random tiling the answer is yes with a certain chance. If we know this chance for segments of all three directions near a place, we know how the kinds are mixed there.

A turn of the hexagon by $120^\circ$ sends tilings to tilings and carries each of the three directions to another one. So it is enough to understand *upright* segments. They stand in vertical lines, one above the other, and such a line is what we shall look at from now on.

## Walkers who avoid each other

The left side of the hexagon consists of $n$ upright segments, where $n$ is the length of the side. Each of them belongs to a triangle in the hexagon, and the lozenge on this triangle is falling or rising. It has two upright sides. So it leads from our segment to one on the next vertical line, half a unit higher or half a unit lower. There the next lozenge begins. In this way [$n$ walkers][^walkers] cross the hexagon from left to right, in $2n$ steps. No two of them are ever on the same segment, because lozenges do not overlap.

[^walkers]: ![walkers]
  Five walkers in a hexagon with the side $5$. On the upright lozenges nobody walks.

The walkers know the whole tiling. Where they walk, the lozenges are falling or rising. Every other upright segment inside the hexagon is the diagonal of an upright lozenge. Conversely, any $n$ walkers who [start on the left side, end on the right side][^conversely] and never meet give a tiling.

[^conversely]: The full proof is on the page [Tilings of the hexagon as walks that do not meet](/atom/comb.lozenges.walks).

:::pause
Let $0 < t < n$. On the vertical line that is $t$ steps away from the left side, how many upright lozenges have their diagonal? Does it depend on the tiling?
+++
The line has $n + t$ upright segments in the hexagon. On $n$ of them there is a walker, in every tiling. So there are always $t$ upright lozenges on this line. The tiling decides only where they are.
:::

So we ask for the places of the walkers. Number the segments of the line from below by $x = 0, 1, 2, \ldots$ We look at the left half of the hexagon and its middle line, $0 \le t \le n$, since the right half is a mirror image. Here [one step][^number] leaves the number $x$ as it is or raises it by $1$.

[^number]: From one line to the next, up to the middle, the lower end of the hexagon drops by half a unit. So half a unit down means the same number, and half a unit up means the next one.

How many tilings have their walkers on the line $t$ exactly at the places $x_1 < \cdots < x_n$? The walkers begin side by side at $0, 1, \ldots, n - 1$. For a single walker who begins at $i$, the number of ways to $x$ in $t$ steps is $\binom t{x - i}$. For several walkers we must leave out the ways on which two of them meet. [A classical trick][^swap] does this. Call one choice of ways for all walkers a *family*. Allow the walkers to arrive in any order, and count each family with the sign of this permutation, as in a determinant. If two of them meet, let them exchange the rest of their ways. This changes the sign. So the families with a meeting cancel, and a determinant of the numbers $\binom t{x_j - i}$ remains.

Look at one of its entries. As long as $0 \le x \le t + n - 1$, it is

$$\binom t{x - i} = \frac{t!}{x!\,(t + n - 1 - x)!} \cdot q_i(x) ,$$

where [$q_i$ is a polynomial][^entry] of the degree $n - 1$. The fraction contains no $i$. It belongs to the place alone and comes out of the determinant as a factor. What remains is a determinant of $n$ polynomials of a degree less than $n$. Each of them is a combination of $1, x, x^2, \ldots, x^{n - 1}$. So [up to a constant][^combine] we have the determinant of these powers, and that is [the product of all differences](/atom/lin.exterior.vandermonde) $x_j - x_i$. The constant follows from a single case: if all walkers stay all the time, there is exactly one way.

[^entry]: It is $x(x - 1)\cdots(x - i + 1)$ times $(t + n - 1 - x)\cdots(t - x + i + 1)$. Together these are $n - 1$ factors.

[^combine]: Adding a multiple of one row to another does not change a determinant. Multiplying a row by a number multiplies the determinant by it.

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

The factor $w$ says how much each walker likes a place. The squares of the differences say that the walkers avoid each other: two walkers who are close to each other give a small factor.

For $n = 2$ there are $20$ tilings. The middle line has the places $0, 1, 2, 3$, and $w$ has there values in the ratio $1 : 9 : 9 : 1$. With the squares of the differences one finds how many tilings belong to each pair of places:

| places | $0, 1$ | $0, 2$ | $0, 3$ | $1, 2$ | $1, 3$ | $2, 3$ |
|---|---|---|---|---|---|---|
| tilings | $1$ | $4$ | $1$ | $9$ | $4$ | $1$ |

So a walker is at the place $0$ in $6$ of $20$ tilings, and at the place $1$ in $14$ of $20$.

::drills together

## Polynomials of low degree

The formula is exact. But for a side of a million it has a product of $5 \cdot 10^{11}$ squares, and we want to know a single number: the chance that somebody is at the place $x$.

The product of the differences came from a determinant of polynomials, and there only one thing mattered: that they span the space of all polynomials of a degree less than $n$. Any other $n$ polynomials that span it change the determinant only by a constant. So let us choose polynomials that fit the weight. Put $\varphi(x) = \sqrt{w(x)}\,p(x)$, let $p$ run through the polynomials of a degree less than $n$, and call $V$ the space of these functions $\varphi$ on the places of the line. Choose an orthonormal basis $\varphi_0, \ldots, \varphi_{n - 1}$ of $V$.

:::atom prob.finite.subspace-set | Points chosen by a space
Let $\varphi_0, \ldots, \varphi_{n - 1}$ be an orthonormal basis of a space $V$ of functions on a finite set. The numbers $\bigl(\det(\varphi_k(x_i))\bigr)^2$, one for each set of $n$ places $x_1, \ldots, x_n$, have the sum $1$. If a set of $n$ places is drawn with these chances, then
$$P(\text{somebody is at } x) = \sum_{k = 0}^{n - 1}\varphi_k(x)^2 .$$
:::

Our walkers are of this kind. For multiply the column of the place $x_i$ by $\sqrt{w(x_i)}$. Then the square of the determinant is, up to a constant, exactly the product in the law on one line.

The sum of the squares has a meaning. Take the function that is $1$ at the place $x$ and $0$ elsewhere, an arrow of length $1$. The sum is the square of the length of its [shadow in $V$][^shadow]. So a product of far too many factors has become a question about one space: how much of the place $x$ lies in $V$? (Random points of this kind are called a *determinantal process*.)

[^shadow]: The arrow has the coordinate $\varphi_k(x)$ in the direction $\varphi_k$. The shadow keeps the coordinates with $k < n$. See [How is the shadow of a vector computed?](/read/dev.lin.nearest.shadow.stick-and-table)

But which functions $\varphi_k$ should we take? If they were eigenvectors of a *symmetric* matrix for different eigenvalues, they would be perpendicular by themselves. So we look for a symmetric matrix that respects the degree of a polynomial. Differences of neighbouring values lower the degree, so let us compare each place with its two neighbours. For a function $p$ on the places let

$$\begin{aligned}Dp(x) = {}&B(x)\bigl(p(x) - p(x + 1)\bigr)\\&+ E(x)\bigl(p(x) - p(x - 1)\bigr) .\end{aligned}$$

Which factors $B$ and $E$ are the right ones? If we pass from $p$ to $\sqrt w\,p$, then $D$ becomes a symmetric matrix exactly if $w(x)\,B(x) = w(x + 1)\,E(x + 1)$. So $B(x)$ and $E(x + 1)$ must have the same quotient as $w(x + 1)$ and $w(x)$. The factorials tell us this quotient:

$$\frac{w(x + 1)}{w(x)} = \frac{(n + t - 1 - x)(2n - 1 - x)}{(x + 1)(n - t + x + 1)} .$$

A common factor is still free. We take the simplest choice, the numerator for $B(x)$ and the denominator for $E(x + 1)$:

$$\begin{aligned}B(x) &= (n + t - 1 - x)(2n - 1 - x) ,\\E(x) &= x\,(n - t + x) .\end{aligned}$$

The symmetric matrix $J$ has $B(x) + E(x)$ on the diagonal, $-\sqrt{B(x)\,E(x + 1)}$ beside it, and $0$ everywhere else. (At the lower end of the line $E = 0$, and at the upper end $B = 0$. So one never needs a value of $p$ outside of the line.)

:::pause
Apply $D$ to the polynomial $x$. What do you get? What does $D$ do to the degree?
+++
$Dx = -B(x) + E(x)$. The two squares $x^2$ cancel, and what remains is $(4n - 2)\,x$ plus a constant. So the degree does not grow. The same happens for $x^k$: the differences lower the degree by $1$, the terms with $x^{k + 1}$ cancel, and [one finds][^powers]
$$D(x^k) = k\,(4n - 1 - k)\,x^k + \cdots ,$$
where the dots stand for lower powers.
:::

So $J$ has the eigenvalues $\lambda_k = k\,(4n - 1 - k)$ for $k = 0, 1, \ldots, n + t - 1$, one for each place of the line. In this range they increase with $k$. And since $D$ never raises the degree, the eigenvectors for the lowest $n$ eigenvalues span exactly the space $V$. The polynomials that belong to them are the [*polynomials of Hahn*][^hahn].

[^powers]: The differences are $x^k - (x \pm 1)^k = \mp k\,x^{k - 1} - \binom k2x^{k - 2} + \cdots$ In $D(x^k)$ the first terms give $-k\,(B - E)\,x^{k - 1}$ and the second ones $-\binom k2(B + E)\,x^{k - 2}$. Here $B - E = -(4n - 2)\,x + \cdots$ and $B + E = 2x^2 + \cdots$ So the factor of $x^k$ is $k\,(4n - 2) - k\,(k - 1)$.

[^hahn]: Named after Wolfgang Hahn. We need no formula for them.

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

[over all angles $\theta$][^closed]. All moments agree, [so the two spreads agree][^moments]: in the limit the unit is distributed over the eigenvalues as the numbers $d - 2h\cos\theta$ are if $\theta$ is chosen at random. The [share up to $\ell$][^share] can be read off from the cosine.

[^closed]: Write $2\cos\theta = e^{i\theta} + e^{-i\theta}$ and multiply out. Take $-h\,e^{i\theta}$ for a step up, $-h\,e^{-i\theta}$ for a step down and $d$ for a rest. In the average only the walks remain that come back.

[^moments]: All eigenvalues lie in one bounded interval, the same for all $n$. If the moments agree in the limit, so do the averages of all polynomials, and by Weierstrass those of all continuous functions. The step that is $1$ up to $\ell$ and $0$ beyond lies between two continuous functions that differ only close to $\ell$, and only a small share of the angles leads there.

[^share]: ![waves]
  The numbers $d - 2h\cos\omega$ for the angles $\omega$ from $0$ to $\pi$. They reach $\ell$ at the angle $\theta$. So the share $\frac\theta\pi$ of all angles lies below.

:::pause
Up to $3$ the eigenvalues are filled. What does it mean for our place if all the numbers $d - 2h\cos\theta$ are greater than $3$? And if all of them are less than $3$?
+++
In the first case nothing of its unit belongs to filled eigenvalues, in the limit. So the chance that a walker is there tends to $0$. In the second case the whole unit does, and the chance tends to $1$.
:::

:::atom lin.spectral.slow-band | A matrix that changes slowly
Let $J_n$ be symmetric matrices, bounded in all their entries, with $0$ outside of the diagonal and the two lines beside it. Let $x_n$ be places whose distance from both ends tends to infinity. Near $x_n$ let the entries tend to $d$ on the diagonal and to $-h$ beside it, with $h > 0$. Then the part of the unit at $x_n$ that belongs to eigenvalues up to $\ell$ tends to
$$\frac\theta\pi \quad\text{with}\quad \cos\theta = \frac{d - \ell}{2h} .$$
If this fraction is greater than $1$, the part tends to $0$. If it is less than $-1$, the part tends to $1$.
:::

::drills share

Now look at the vertical line through the centre, from the lowest corner of the hexagon to the highest. There $t = n$, so $\beta = (2 - \xi)^2$ and $\eta = \xi^2$. At the height $\xi$ the numbers $d - 2h\cos\theta$ run from $(2 - 2\xi)^2$ to $4$.

:::figure valley
Left: the tiling from the beginning. Right: for each height on its middle line the numbers $d - 2h\cos\theta$ that belong to it. The part up to $3$ is filled. At the two broken lines the numbers begin at $3$, and above the upper one and below the lower one nothing is filled.
:::

In the middle these numbers begin at $0$. Towards a corner they begin higher and higher, and where $(2 - 2\xi)^2 > 3$ all of them are greater than $3$. In the limit nobody walks there, and each segment is the diagonal of an upright lozenge. No rule forbids a walker to go there: if the highest one goes up at every step, this walker comes to the highest place of this line. But the chance that somebody is at such a place tends to $0$.

*Here is the reason for the order in the corners: near a corner even the lowest of these numbers lies above all that is filled, or even the highest lies below.* And because a cosine is never greater than $1$, the order does not come nearer and nearer without ever being reached. It begins at a definite point.

On our line this point has the distance $\frac{\sqrt3}2$ from the centre, if the side of the hexagon is $1$. By turning the hexagon we get six points of the border, one on the way to each corner. What lies between them?

## Six distances

For a walker we have the chance $\frac\theta\pi$ with $\ell = 3$. The chance that nobody is there, and the segment is the diagonal of an upright lozenge, is $p = 1 - \frac\theta\pi$. So, wherever this fraction lies between $-1$ and $1$,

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

So the law of cosines turns the formula into a triangle with the sides $\sqrt{u_1}, \sqrt{u_2}, \sqrt{u_3}$, and the chance $p$ is one of its angles, divided by $\pi$.

If we turn the hexagon, the falling and the rising segments get the same formula with the numbers $u_i$ exchanged. So one triangle knows all three chances. That the three chances have the sum $1$ is the theorem on the sum of the angles in a triangle.

:::atom comb.lozenges.triangle | The triangle behind a random tiling
Take a point inside the regular hexagon, and let $u_1, u_2, u_3$ be the products of its distances from the three pairs of opposite sides. Let all tilings of the hexagon with the side $n$ have the same chance, and let $n \to \infty$.

- If there is a triangle with the sides $\sqrt{u_1}, \sqrt{u_2}, \sqrt{u_3}$, then a segment of the direction $i$ near this point is a short diagonal with a chance that tends to $\frac1\pi$ times the angle opposite to $\sqrt{u_i}$.
- If there is none, one of the three numbers is too large. Then the chance for its direction tends to $1$, and the other two tend to $0$.

The same holds for a hexagon with the sides $a, b, c, a, b, c$, if these grow in fixed proportions.
:::

So the border is where the triangle stops. Look for places without a triangle, and mark enough of them to see how the border runs between the six points.

::live comb-lozenges/triangle

In the centre the three products are equal. The triangle has equal sides, and each kind has a third. On the way to a corner one side of the triangle grows in comparison with the others, until the triangle is flat. [From there on, in the limit, only one kind is left.][^profile]

[^profile]: ![profile]
  From the centre up to the highest corner: the chance of an upright lozenge. The dots are the exact chances for the side $20$, the line is the limit. At the broken line the triangle is flat, and beyond it there is none.

::drills triangle

## Where the triangle breaks

The marks look as if they kept to a circle. But a curve with six slight bulges would look nearly the same, and the grid has only three directions. Why should the border treat all directions alike?

Measure lengths such that the centre has the distance $1$ from each side. Draw the line through the centre that is parallel to a pair of sides. If a point has the distance $z$ from it, its distances from the two sides are $1 - z$ and $1 + z$. So the product is $1 - z^2$. Let $z_1, z_2, z_3$ belong to the three directions, with signs such that

$$z_1 + z_2 + z_3 = 0 .$$

This is possible, for [the three numbers are the components][^sum] of one arrow, the one of the length $r$ from the centre to the point, along three directions that form angles of $120^\circ$.

[^sum]: They are $r\cos\varphi$, $r\cos(\varphi + 120^\circ)$ and $r\cos(\varphi + 240^\circ)$. The sum of their squares is $\frac32r^2$.

Our triangle has the sides $\sqrt{1 - z_1^2}$, $\sqrt{1 - z_2^2}$ and $\sqrt{1 - z_3^2}$. Such a root says how far one comes along the ground if one climbs by $z_i$ on a straight way of the length $1$.

:::pause
Lay the triangle on a table and walk around it once. On the first side climb by $z_1$, on the second by $z_2$, on the third by $z_3$, where a negative number means going down. At which height do you arrive? And how long are the three sloping ways?
+++
At the height where you began, since $z_1 + z_2 + z_3 = 0$. So the three sloping ways close up to a triangle in the air. By Pythagoras each of them has the length $\sqrt{(1 - z_i^2) + z_i^2} = 1$.
:::

So the sloping ways close up. Above our triangle hangs another one, and its three sides all have the length $1$. Wherever a point has a triangle, this triangle is the shadow of one and the same equilateral triangle, cut out of cardboard and tilted, with the light falling straight down.

:::figure tilt
Above: the cardboard triangle and its shadow on the table, for a point in the centre, for one at $r = 0.8$ and for one on the border. Below: the same shadows, seen from above. Their angles, divided by $180^\circ$, are the proportions of the three kinds. On the border the longest side lies on the two others, and it is drawn a little beside them.
:::

How steep is the cardboard? If it is tilted by the angle $\alpha$, a way of length $1$ straight up the slope climbs by $\sin\alpha$. A way in another direction on the cardboard climbs by the component of this steepest climb along it. So the climbs $z_1, z_2, z_3$ along the three sides are the components of an arrow of the length $\sin\alpha$ along three directions with angles of $120^\circ$. They are also the components of the arrow from the centre to our point, of the length $r$. And the three components determine the length. So

$$r = \sin\alpha .$$

The distance from the centre says how steeply the cardboard is tilted, and the direction says to which side. In the centre it lies flat, and the shadow has three equal angles. For each point with $r < 1$ there is such a position of the cardboard, and its shadow is the triangle we look for. At $r = 1$ the cardboard stands upright, and its shadow is only a line segment: the triangle is flat. For $r > 1$ there is no triangle, since no sine is greater than $1$.

So the border is a circle. It is the circle inscribed in the hexagon, which touches each side in its middle. *Hold an equilateral triangle over the table and tilt it: the angles of its shadow, as parts of $180^\circ$, are the proportions of the three kinds, and where it stands upright, the order begins.*

:::pause
The shadow stays the same if every climb becomes a descent. So above each point inside the circle lay a tiny piece of this cardboard that slopes down towards the outside, with $\sin\alpha = r$. In the centre it lies flat, and near the border it almost stands upright. Hang the pieces at such heights that together they form one smooth surface. Which surface is it?
+++
Half a ball with the radius $1$. At the distance $r$ from its axis it slopes down by just this angle.
:::

Such a surface is level in the middle. Further out it falls more and more steeply, and where it reaches the circle it is vertical. Half a ball, standing on the hexagon, does all this, and [its slope is right everywhere][^slope]. So lay small equilateral triangles of equal size on the ball. Put each of them flat on the top first, with one side at right angles to the upright sides of the hexagon. Then slide it straight down to its place, without turning it aside. Seen from far above, they have the angles of our shadows.

[^slope]: ![slope]
  The radius to a point of the ball forms the angle $\alpha$ with the vertical, and $\sin\alpha = r$. The cardboard is at right angles to this radius. So it slopes by $\alpha$.

:::figure ball
Half a ball with equal small equilateral triangles laid on it, seen from far above. Each corner of a triangle has the colour of one kind, and its angle in the picture, divided by $180^\circ$, is the chance of this kind at this place, in the limit. In each of the six pieces outside, one kind is left.
:::

*The border is the outline of a ball.* The full moon looks like a flat disc too, and its round craters look narrow near the edge for the same reason. Beyond the outline there is no ball on which a triangle could lie.

The cardboard and the ball explain the shape of the border, once the formula is known. Why lozenges drawn by lot should know of a ball, our calculation does not say.

:::recall guess
Compare your guess with the circle.
:::

If the hexagon is turned by $60^\circ$, nothing changes. So any shape with this symmetry was a sensible guess, a smaller hexagon or a star with six points. But the circle is more symmetric than the hexagon. This comes from the ball, whose outline has no corners and prefers no direction.

This circle is not in the grid, which knows only three directions. Nor is it in the rules of tiling. The circle appears only when one looks at all tilings together and asks what happens in *most* of them.

If the hexagon has other sides, one only needs other cardboard.

:::atom comb.lozenges.ellipse | The curve that touches six sides
For a hexagon with the sides $a, b, c, a, b, c$ and all angles $120^\circ$, the points where the triangle is flat form an ellipse. It lies in the hexagon and touches each of the six sides in one point. In the interior of the ellipse there is a triangle. Outside, in each of the six corners, one kind wins: the one whose diagonal has the direction of neither of the two sides at this corner. For $a = b = c$ the ellipse is the inscribed circle.
:::

Here one cuts out the triangle with the sides $\frac{a + b}2$, $\frac{b + c}2$ and $\frac{c + a}2$. Any two of them are together longer than the third, so there always is one. They are [the distances of the centre][^other] from the three pairs of sides. Again the cardboard is tilted in all directions, until it stands upright. But now its sides do not form equal angles, and this stretches the circle into an ellipse.

[^other]: Counted in rows of the grid. If a point lies $z$ rows away from the line through the centre, the product of its two distances is $\bigl(\frac{a + b}2\bigr)^2 - z^2$ for the first pair, and so on. With suitable signs the three numbers $z$ have the sum $0$ again. They depend linearly on the arrow up the slope, and so does the point. Conversely, the point determines the three numbers, and they determine the arrow. An invertible linear map takes a circle to an ellipse.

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

Henry Cohn, Michael Larsen and James Propp proved this in 1998. Such a border is called an [*arctic circle*][^arctic]: outside of it nearly everything is frozen. Their theorem speaks about whole regions. They left it as a conjecture that the chance at each single place, too, tends to the share that belongs to this point. Vadim Gorin proved that in 2008, and much more about what one sees close to a point. He also starts from a difference operator that does not raise the degree of polynomials, and then takes another way to the cosine than the closed walks.

[^arctic]: The name comes from William Jockusch, James Propp and Peter Shor. In 1995 they found such a circle for tilings with dominoes, in a shape that is called the Aztec diamond.

:::pause no
Let the side of the hexagon be a million. Does *every* tiling of it respect the circle?
+++
No. Let all walkers first go up $n$ times, and then down $n$ times. This is a tiling, and it consists of three large areas with one kind each. If one sees the lozenges as faces of cubes, it is [an empty room][^room]. At three of the six corners it has the wrong kind.
:::

[^room]: ![room]
  The empty room: a floor and two walls. The circle leaves no trace in it.

There is such a tiling for every size, so [the claim stays false for hexagons as large as one likes](/atom/comb.lozenges.false-every-tiling). But whoever draws from the urn will practically never meet it. Already for the side $20$ its chance is $1$ divided by a number with $137$ digits.

::drills nearly

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Follow the pieces of a tiling along one direction, and they become walkers. Many objects are easier to count as ways that do not meet.
- A product of differences is a determinant, and its square belongs to a space of functions. The chance to find somebody at a place is the part of this place that lies in the space.
- If a matrix has entries only on the diagonal and directly beside it, and they change slowly, then a place far from the ends sees only constant numbers, in the limit. Closed walks show this, since a short walk does not get far.
- Sharp order can come from a simple comparison: at some places everything lies above what is filled.
- If a cosine comes out of a calculation, look for the triangle. If roots $\sqrt{1 - z^2}$ come out, look for a shadow.
- An average alone can deceive. It says what nearly every single draw looks like if one also knows that the deviations are small.
- What nearly all do can have a shape that no rule prescribes, and a very small share can ignore it.
:::

## Problems

:::write no-shadow proof | The circle by calculation
Let $a, b, c > 0$ and $F = 2\,(a^2b^2 + b^2c^2 + c^2a^2) - a^4 - b^4 - c^4$.

1. Show that there is a triangle with the sides $a, b, c$ exactly if $F > 0$.
2. Let $a^2 = 1 - z_1^2$, $b^2 = 1 - z_2^2$, $c^2 = 1 - z_3^2$ with $z_1 + z_2 + z_3 = 0$ and $z_1^2 + z_2^2 + z_3^2 = \frac32r^2$. Show that $F = 3\,(1 - r^2)$. So the border is a circle, and no shadow was needed.
3. By Heron's formula $F$ is $16$ times the square of the area of the triangle. Explain with the shadow why the area must be $\frac{\sqrt3}4\sqrt{1 - r^2}$.
+++ hint
For the first part, $F = (a + b + c)(-a + b + c)(a - b + c)(a + b - c)$. For the second, $(z_1^2 + z_2^2 + z_3^2)^2 = 2\,(z_1^4 + z_2^4 + z_3^4)$ if $z_1 + z_2 + z_3 = 0$.
+++
1. Multiplying out gives the product in the hint. Its first factor is positive. The sum of any two of the other three is positive, for example $(-a + b + c) + (a - b + c) = 2c$. So at most one of them is not positive, and $F > 0$ holds exactly if all three are positive. That is the condition for a triangle.
2. Let $S = z_1^2 + z_2^2 + z_3^2$. Then $F = (a^2 + b^2 + c^2)^2 - 2\,(a^4 + b^4 + c^4)$. The first sum is $3 - S$. The second is $3 - 2S$ plus the fourth powers, which are $\frac12S^2$. So
$$\begin{aligned}F &= 9 - 6S + S^2 - 6 + 4S - S^2\\&= 3 - 2S = 3\,(1 - r^2) .\end{aligned}$$
The fourth powers cancel.
3. The cardboard has three sides of length $1$ and so the area $\frac{\sqrt3}4$. In the shadow all lengths in the direction of the slope are multiplied by $\cos\alpha$, and those at right angles to it stay. So the area is multiplied by $\cos\alpha = \sqrt{1 - \sin^2\alpha} = \sqrt{1 - r^2}$. The calculation agrees: $16 \cdot \frac3{16}\,(1 - r^2) = 3\,(1 - r^2)$.
:::

:::write touch proof | Why the curve touches each side only once
Take a hexagon with the sides $a, b, c, a, b, c$, in the order of the clock, and all angles $120^\circ$. Let $u_1, u_2, u_3$ be the products of the distances of a point from the three pairs of opposite sides, counted in rows of the grid, and $F = 2\,(u_1u_2 + u_2u_3 + u_3u_1) - u_1^2 - u_2^2 - u_3^2$. Inside the hexagon the triangle with the sides $\sqrt{u_1}, \sqrt{u_2}, \sqrt{u_3}$ is flat exactly where $F = 0$.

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
