---
id: dev.prob.line.nested.five-points
title: Which terms of the model are needed?
status: draft
commission: the reading "which-terms-needed" of the inquiry "straight-line" in docs/proposals/levels (issue 1645)
checks: dev.prob.line.nested.five-points/checks/
mathematics: dev.prob.line.nested.five-points/mathematics.yaml
assumes: []
raised: 2026-12-27
mathematics-changed: yes
---

At the places $-2, -1, 0, 1, 2$ somebody has measured the heights $1, 3, 2, 5, 4$. (The numbers are invented.) The best horizontal line misses the points by a sum of squares of $10$. The best sloping line, $y = 3 + 0.8x$, misses them by $3.6$. And there is a curve

$$y = c_0 + c_1x + c_2x^2 + c_3x^3 + c_4x^4$$

that [meets all five points][^curve]. It makes no error at all. So it should be the best.

[^curve]: ![curve]
  The curve of degree four goes through all points. Between them it goes its own way, and to the right it falls steeply.

Ask it for the height above $3$. The sloping line says $5.4$. The curve says $-24$.

:::write guess line | Which one?
Which of the three would you use to predict the height above $3$, and why? What does the horizontal line have in its favour?
:::

## Every term helps

Take the models one after the other: constants, lines, polynomials of degree at most $2$, $3$ and $4$. The possible true heights form subspaces of $\mathbb{R}^5$ that lie inside each other, with the dimensions $1, 2, 3, 4, 5$. The fitted heights are the shadow of the point $Y = (1, 3, 2, 5, 4)$ in the subspace. A larger subspace has points that are nearer, or at least not farther away. So [the sum of the squared errors never grows][^sizes]:

| degree at most | $0$ | $1$ | $2$ | $3$ | $4$ |
|---|---|---|---|---|---|
| sum of squares | $10$ | $3.60$ | $3.31$ | $3.21$ | $0$ |

[^sizes]: Two of these numbers are rounded. The gains are $6.4$, $\frac27$, $\frac{1}{10}$ and $\frac{45}{14}$.

This happens with *any* new term, sensible or not. Add a column of numbers from a telephone book, and the sum of squares becomes smaller, unless the new column is perpendicular to the old residual, the vector of the measured heights minus the fitted ones, with their signs. (A column that lies in the old subspace is always perpendicular to it.) So a gain alone does not show that the truth needs the new term. The question is how large a gain is *without any reason*.

::live prob-line/own-points show=fit

:::pause
Let $W_0 \subset W$ be subspaces of the dimensions $r_0 < r$ that were chosen before the measurement, and suppose that the true heights $\mu$ already lie in $W_0$. (Then we call the new terms *useless*.) The errors have the mean $0$ and the same variance $\sigma^2$, and any two are uncorrelated. How much does the larger space gain on average?
+++
Let $P_0$ and $P$ be the projections. The gain is $\|Y - P_0Y\|^2 - \|Y - PY\|^2$. By [Pythagoras][^triangle] this is $\|PY - P_0Y\|^2$. The vector $PY - P_0Y$ is the shadow of $Y$ in the part of $W$ that is perpendicular to $W_0$, and this part has the dimension $r - r_0$. As $\mu$ lies in $W_0$, only the noise has a shadow there. So [the mean is][^count] $(r - r_0)\sigma^2$.
:::

[^triangle]: ![triangle]
  $PY - P_0Y$ lies in $W$, and $Y - PY$ is perpendicular to $W$. So there is a right angle at $PY$.

[^count]: In an orthonormal basis the shadow of the noise in a space of the dimension $d$ has $d$ coordinates, each with the variance $\sigma^2$. See [How does one measure the noise with the same data?](/read/dev.prob.line.residual.three-angles)

*A term that was fixed beforehand, adds one dimension and is not needed for the truth gains one $\sigma^2$ on average.*

## Compare two sides of a triangle

We do not know $\sigma^2$. But the other short side of the triangle tells us. The residual $Y - PY$ lies in a space of the dimension $n - r$, and its squared length is $(n - r)\sigma^2$ on average. So we compare the gain for each new dimension with the rest for each remaining dimension:

$$F = \frac{\|PY - P_0Y\|^2/(r - r_0)}{\|Y - PY\|^2/(n - r)} .$$

Here $r < n$, and the denominator must not be $0$. If the new terms are useless, the numerator and the denominator both estimate $\sigma^2$. How far their quotient still strays from $1$ by accident, only its law can tell. For the slope of our points it is

$$F = \frac{6.4/1}{3.6/3} = \frac{16}{3} \approx 5.33 .$$

Is this large? If the errors are independent and normal with the same variance $\sigma^2 > 0$, the two sides are independent, and $\sigma$ cancels. So the law of $F$ contains no unknown if the new terms are useless. For one and three dimensions, values above $10.13$ have the chance $0.05$, rounded. Values of $\frac{16}{3}$ or more have the chance $0.10$, rounded. So by the usual habit this is not rare enough to reject the horizontal line.

:::pause
For the $t$ law with $3$ degrees of freedom the table says that $|T| \le 3.182$ has the chance $0.95$, rounded. What has this number to do with $10.13$?
+++
$3.182^2 \approx 10.13$. For one new dimension $F$ is the square of the quotient $T$ of the estimate and its measured standard deviation: here $T = \frac{0.8}{\sqrt{0.12}} \approx 2.31$, and $T^2 = \frac{0.64}{0.12} = \frac{16}{3}$. *So for one new term this is no new test. It asks whether the interval for the slope contains $0$.*
:::

:::atom prob.line.nested | Pythagoras decides between two models
Let $W_0 \subset W \subset \mathbb{R}^n$ be subspaces of the dimensions $r_0 < r < n$ with the orthogonal projections $P_0$ and $P$, and let $Y = \mu + \varepsilon$ with $\mu \in W$.

(a) $\|Y - P_0Y\|^2 = \|Y - PY\|^2 + \|PY - P_0Y\|^2$.

(b) If the errors have the mean $0$ and the same variance $\sigma^2$ and are uncorrelated, the numerator of $F$ has the mean $\sigma^2 + \frac{\|\mu - P_0\mu\|^2}{r - r_0}$, and the denominator has the mean $\sigma^2$.

(c) If the errors are independent and normal with the mean $0$ and the same variance $\sigma^2 > 0$, and $\mu \in W_0$, the law of $F$ depends only on $r - r_0$ and $n - r$. It is called the *$F$ law* with $r - r_0$ and $n - r$ degrees of freedom.
:::

By (b) the mean of the numerator is larger if the truth lies outside the smaller space. The surplus is the squared distance of the truth from this space, divided by the number of new dimensions. Whether one notices it depends on how large it is compared with $\sigma^2$.

And the curve through all five points? It leaves no residual. So there is nothing left by which one could measure the noise, and nothing by which one could judge it. *A model that can explain everything has not been tested by anything.*

::live prob-line/own-points show=quotient

::drills sides

## Old data and new data

A test asks whether the data speak against the smaller model. Often one has another question: with which model do I predict best?

Suppose that you measure once more at the same places. The true heights are still $\mu$. All errors, old and new, have the mean $0$ and the same variance $\sigma^2$, and any two are uncorrelated. How far will the new heights $Y'$ be from the fitted ones?

For the old data the fit has taken over the part $P\varepsilon$ of the noise. Without this part the noise is *shorter*, unless $P\varepsilon = 0$:

$$Y - PY = (\mu - P\mu) + \varepsilon - P\varepsilon .$$

For the new data the same $P\varepsilon$ is simply an error, and it comes [on top of the new noise][^twosigns]:

$$Y' - PY = (\mu - P\mu) + \varepsilon' - P\varepsilon .$$

[^twosigns]: ![twosigns]
  On the left the old noise minus its own shadow. On the right the new noise, which is uncorrelated with the old one. There the shadow of the old noise makes the squared length larger on average, by $r\sigma^2$.

:::pause
Find the mean of the squared length in both cases, if $W$ has the dimension $r$.
+++
In the first case it is $\|\mu - P\mu\|^2 + (n - r)\sigma^2$. In the second case the products of new and old errors have the mean $0$. So one adds $n\sigma^2$ for the new noise and $r\sigma^2$ for the shadow of the old one: $\|\mu - P\mu\|^2 + (n + r)\sigma^2$.
:::

The same noise is subtracted once and added once. So the old data make a model look better than it is, by $2r\sigma^2$ on average. Each dimension adds $2\sigma^2$ to this deception.

Suppose that the truth is a sloping line with the slope $d$. Then $\|\mu - P_0\mu\|^2 = 10d^2$ for the horizontal lines, and all larger models contain the truth. For the five places the means are:

| degree at most | $0$ | $1$ | $2$ | $3$ | $4$ |
|---|---|---|---|---|---|
| old data | $4\sigma^2 + 10d^2$ | $3\sigma^2$ | $2\sigma^2$ | $\sigma^2$ | $0$ |
| new data | $6\sigma^2 + 10d^2$ | $7\sigma^2$ | $8\sigma^2$ | $9\sigma^2$ | $10\sigma^2$ |

In the first row the largest model wins. In the second row, for $\sigma > 0$, it is the worst of all that contain the truth. The three terms too many cost $3\sigma^2$, although their true coefficients are $0$ and the estimates are right on average.

:::atom prob.line.new-data | Fitting is not predicting
Let $Y = \mu + \varepsilon$ and $Y' = \mu + \varepsilon'$ in $\mathbb{R}^n$, where all $2n$ errors have the mean $0$ and the same variance $\sigma^2$, and any two are uncorrelated. Let $P$ be the orthogonal projection onto a subspace of the dimension $r$. The vector $\mu$ need not lie in it.

(a) $\|Y - PY\|^2$ has the mean $\|\mu - P\mu\|^2 + (n - r)\sigma^2$.

(b) $\|Y' - PY\|^2$ has the mean $\|\mu - P\mu\|^2 + (n + r)\sigma^2$.
:::

If one knows $\sigma^2$, one can repair the first row: for each model that was fixed beforehand $\|Y - PY\|^2 + 2r\sigma^2$ has the mean of the second row. The same holds with an unbiased estimate in place of $\sigma^2$. Among several models one can then look for the one where this number is small. But the smallest of several such numbers is again too friendly as a rule.

## A true term that one should leave out

:::pause no
The truth is a line with a slope $d \ne 0$. Is it always better, for predictions at these five places, to fit a line with any slope than a horizontal one?
+++
Look at the first two columns for new data. The horizontal line has the mean $6\sigma^2 + 10d^2$, and the line with a fitted slope has $7\sigma^2$. So if $10d^2 < \sigma^2$, the horizontal line predicts better on average, although it is certainly wrong.
:::

This is not a trick. If the true slope is small compared with the noise, its estimate is mostly noise. The horizontal line replaces the unknown slope by $0$. This misses the slope by $d$, and $d^2$ is then smaller than $\frac{\sigma^2}{10}$, the mean of the squared error of the estimate. A model that is a little wrong can be better than a true one that must be fitted to noise.

In general the smaller space $W_0$ predicts better on average exactly if

$$\|P\mu - P_0\mu\|^2 < (r - r_0)\sigma^2 .$$

*Each dimension costs one $\sigma^2$, and it is worth this price if it brings the truth nearer by more than that.* If one measures ten times at each place, with uncorrelated errors of the same variance, the left side is ten times as large, and the right side is the same. So with more data one can afford more terms.

::drills predict

## Without a normal law

The number $10.13$ rests on normal errors. For our question there is another way, which needs less. Suppose that the places have nothing to do with the heights. More exactly, suppose that the five errors are independent and have the same law, whatever it is, and that the true line is horizontal. Then [all orders of the five heights are equally likely][^orders]. So write all $120$ orders of $1, 2, 3, 4, 5$ on the places, and calculate the slope for each.

[^orders]: If one is told the five different heights, but not where they were measured, each of the $5!$ ways to distribute them has the same chance. For heights without repetitions this is $\frac{1}{120}$.

The slope is $\frac{1}{10}(-2y_1 - y_2 + y_4 + 2y_5)$. It is at least $0.8$ for [eight of the $120$ orders][^eight], and at most $-0.8$ for eight others. So *given these five heights*, and if the line is horizontal, a slope of at least $0.8$ in one direction or the other has the chance $\frac{16}{120} \approx 0.13$. Again this is not rare.

[^eight]: They have the slopes $1$ (once), $0.9$ (four times) and $0.8$ (three times).

Here the triangle has disappeared, and only a count of permutations is left. *In both tests the assumption gave a law without unknowns. For normal errors rotations give it, and here permutations give it, once the heights are known.*

::live prob-line/own-points show=orders

:::write whole-proof proof | A better instrument for the new results
Old results $Y = \mu + \varepsilon$ are fitted by $PY$, where $P$ is the orthogonal projection onto a subspace of $\mathbb{R}^n$ with the dimension $r$. New results $Z = \mu + \delta$ at the same places come from another instrument. All $2n$ errors have the mean $0$, and any two are uncorrelated. The old ones have the variance $\sigma^2$, and the new ones have the variance $\tau^2$. Prove without looking back:

(a) $\|P\varepsilon\|^2$ has the mean $r\sigma^2$.

(b) Find the mean of $\|Z - PY\|^2$.

(c) What remains if the new instrument has no error at all? What does this number measure?
+++ hint
(a) Use an orthonormal basis of the subspace. (b) Write $Z - PY$ as a sum of three vectors. Which products have the mean $0$?
+++
(a) Let $u_1, \dots, u_r$ be an orthonormal basis of the subspace. Then $\|P\varepsilon\|^2 = \sum (u_i^{\mathsf T}\varepsilon)^2$. Each $u_i^{\mathsf T}\varepsilon$ has the mean $0$ and the variance $\sigma^2\|u_i\|^2 = \sigma^2$.

(b) $Z - PY = (\mu - P\mu) + \delta - P\varepsilon$. The first vector is fixed, and the others have the mean $0$, so its products with them have the mean $0$. The product of $\delta$ and $P\varepsilon$ is a sum of multiples of $\delta_i\varepsilon_j$, and these have the mean $0$. So the means of the squared lengths add up to $\|\mu - P\mu\|^2 + n\tau^2 + r\sigma^2$.

(c) $\|\mu - P\mu\|^2 + r\sigma^2$. It measures how far the fitted heights are from the true ones: the first part is what the model cannot reach, and the second is what the old noise has spoiled.
:::

:::recall guess
This was your choice among the three curves:
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- No new term takes the fit farther from the data. One that was fixed beforehand and is not needed for the truth still gains $\sigma^2$ on average, if it adds a dimension.
- Two models inside each other, both fixed beforehand, make a right-angled triangle. If the larger one leaves a residual, take the squares of its short sides, divide each by its number of dimensions, and compare the two quotients.
- For a model of the dimension $r$ that was fixed beforehand, the error on the old data is too friendly by $2r\sigma^2$ on average.
- "Do the data speak against the smaller model?" and "Which model predicts better?" are two questions. A small true term can do harm.
:::

## Problems

:::write three-groups proof | Three groups
Three groups have the results $2, 4, 6$ and $4, 6, 8$ and $5, 8, 11$. The numbers are invented. Suppose that all nine results are independent and normal with the same variance.

(a) Test whether the three means are equal. For the $F$ law with $2$ and $6$ degrees of freedom values above $5.14$ have the chance $0.05$, rounded.

(b) Say in words what the numerator and the denominator measure.

(c) Somebody looks at the averages first, takes only the two groups that differ most, and tests whether *their* means are equal, with the table for two groups. What is wrong with that?
+++ hint
Which vectors in $\mathbb{R}^9$ belong to equal means, and which to any three means?
+++
(a) The averages are $4, 6, 8$, and the average of all is $6$. $PY - P_0Y$ has the entries $-2, 0, 2$, each three times, with the squared length $24$. The residual has the squared length $8 + 8 + 18 = 34$. The dimensions are $3 - 1 = 2$ and $9 - 3 = 6$. So $F = \frac{24/2}{34/6} = \frac{36}{17} \approx 2.1$. This is less than $5.14$, so the test does not reject that the means are equal.

(b) The numerator measures how much the averages of the groups differ, and the denominator how much the results within a group differ. If the means are equal, both have the mean $\sigma^2$. The method is called analysis of variance, but the question is about means.

(c) The table for two groups holds for two groups that were chosen before the results were known. The largest and the smallest of three averages differ at least as much as two given ones, and with a positive chance more. The noise within the two chosen groups does not make up for this: if all means are equal, the sums of squares within the three groups have the same law and are independent of all averages, so for the chosen pair the denominator has the same law as for a given pair and is independent of the difference. So the chance to find a difference by accident is larger than the table says.
:::

:::write shuffled-heights proof | Shuffle the heights
At the places $-1, 0, 1$ one has measured $1, 2, 3$, in this order. Suppose that the true line is horizontal, and that the errors are independent and have the same law.

(a) Given these three heights, how likely is an order with a slope at least as large as this one? Only slopes in this direction count.

For (b) and (c) let the places be $1, 2, \dots, n$ with $n \ge 2$.

(b) Can a test of this kind with three different heights ever have a result that is rarer than $0.05$? How many different heights does one need at least, if only one direction counts, and how many if both do?

(c) An order of $n$ different heights is turned round, so that the last height becomes the first. What happens to the slope? What is the mean of the slope over all orders?
+++ hint
Count orders. For (c) compare each order with its reversed one.
+++
(a) Only the order $1, 2, 3$ itself gives the slope $1$, since the slope is half the difference between the last and the first height. So the chance is $\frac16$.

(b) No. With three heights there are six orders, and each has the chance $\frac16$. With $n$ different heights the rarest result has at least the chance $\frac{1}{n!}$, and $\frac{1}{4!} = \frac{1}{24}$ is the first number below $0.05$. So one needs at least four. Only the increasing order gives the largest slope, since the exchange of two heights in the wrong order makes the slope larger. So for four heights the chance is $\frac1{24}$. If both directions count, the order turned round counts too, and the rarest result has at least the chance $\frac{2}{n!}$. This is $\frac{1}{12}$ for $n = 4$ and $\frac{1}{60}$ for $n = 5$. So then one needs at least five.

(c) The slope changes its sign, because turning the order round is the same as reflecting the places at their centre. The orders come in pairs with opposite slopes. So the mean over all orders is $0$.
:::

:::write perpendicular-steps proof | One step after the other
Take the places $-2, -1, 0, 1, 2$ and the vectors $q_0 = (1, 1, 1, 1, 1)$, $q_1 = (-2, -1, 0, 1, 2)$ and $q_2 = (2, -1, -2, -1, 2)$.

(a) Show that they are perpendicular to each other, and that together they span the space of all polynomials of degree at most $2$ at these places.

(b) Let $Y = (1, 3, 2, 5, 4)$. Find the gain of the term of degree $2$ from the product of $Y$ and $q_2$ alone.

(c) Why does the estimate of the slope not change when the term $q_2$ is added? Would it change if one added the column of the squares $x_i^2$ in its place, and called the coefficient of $x$ the slope?

(d) Now take the places $0, 1, 2, 3, 4$. Is the same true for the columns $1$, $x$, $x^2$?
+++ hint
The shadow in a space with a basis of perpendicular vectors is the sum of the shadows on the single lines.
+++
(a) The products are $q_0 \cdot q_1 = 0$, $q_0 \cdot q_2 = 0$ and $q_1 \cdot q_2 = -4 + 1 + 0 - 1 + 4 = 0$. The entries of $q_2$ are $x^2 - 2$. So $q_0, q_1, q_2$ span the same space as the columns of $1$, $x$, $x^2$.

(b) The shadow on the line of $q_2$ is $\frac{Y \cdot q_2}{q_2 \cdot q_2}q_2$, with the squared length $\frac{(Y \cdot q_2)^2}{q_2 \cdot q_2}$. Here $Y \cdot q_2 = 2 - 3 - 4 - 5 + 8 = -2$ and $q_2 \cdot q_2 = 14$. So the gain is $\frac{4}{14} = \frac27$.

(c) The shadow is a sum of separate shadows, and the coefficient of $q_1$ is $\frac{Y \cdot q_1}{q_1 \cdot q_1}$, whatever other perpendicular vectors are used. With $x^2 = q_2 + 2q_0$ in place of $q_2$ only the constant term changes. So the coefficient of $x$ is still $0.8$.

(d) No. The product of the columns $x$ and $x^2$ is now $0 + 1 + 8 + 27 + 64 = 100$, and also after subtracting the average from both columns it is not $0$. If the term $x^2$ is added, the coefficient of $x$ means something else, namely the slope at the place $0$, and in general it changes. *Ask what a coefficient means only together with the other terms.*
:::
