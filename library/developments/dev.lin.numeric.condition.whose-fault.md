---
id: dev.lin.numeric.condition.whose-fault
title: Whose fault is a wrong answer?
status: draft
commission: the reading "how-errors-enlarged" of the inquiry "numerics" in docs/proposals/levels (issue 1645, lane c4)
checks: dev.lin.numeric.condition.whose-fault/checks/
mathematics: dev.lin.numeric.condition.whose-fault/mathematics.yaml
assumes: []
raised: 2026-12-27
mathematics-changed: yes
---

Here are two equations.

$$\begin{aligned} x + 0.99\,y &= 1.99 \\ 0.99\,x + y &= 1.99 \end{aligned}$$

The answer is $x = 1$, $y = 1$. Now suppose that the right sides come from a measurement, and that a second measurement gives $1.98$ and $2.00$ instead. That is a change of about half a percent. The new answer is

$$x = 0, \qquad y = 2 .$$

And with $2.00$ and $1.98$ it is $x = 2$, $y = 0$. You can check all three without rounding anything. The data moved by half a percent, and [the answer moved by its whole length][^strips].

[^strips]: ![strips]
  Each equation is a line. If a right side is only known up to a small error, the line becomes a strip. Here two such strips meet, for lines that are less close to parallel than ours. The point may lie anywhere in the dark part.

Nobody has made a mistake. No method of solving the equations could have prevented this, since all three answers are exact. So the trouble lies in the equations. We want to measure it: how much can this system enlarge an error?

:::write guess line
A machine hands you some answer $(x, y)$ to the first system. How would you test whether it is nearly right?
:::

## Two directions

Write the system as $Av = b$, with $v = (x, y)$ and

$$A = \begin{pmatrix} 1 & 0.99 \\ 0.99 & 1 \end{pmatrix}.$$

Try $A$ on the two diagonals of the plane:

$$\begin{aligned} A\begin{pmatrix}1\\1\end{pmatrix} &= 1.99\begin{pmatrix}1\\1\end{pmatrix}, \\ A\begin{pmatrix}1\\-1\end{pmatrix} &= 0.01\begin{pmatrix}1\\-1\end{pmatrix}. \end{aligned}$$

Along one diagonal $A$ stretches by $1.99$. Along the other it squeezes to a hundredth. A vector in any other direction has a part along each, and since the two diagonals are perpendicular, [its length changes by a factor between these two][^ellipse].

[^ellipse]: ![ellipse]
  The circle of all vectors of length $1$ becomes an ellipse. For our matrix it would be $199$ times as long as it is wide. The picture shows one that is five times as long as wide.

Solving the system means going back. What was squeezed to a hundredth is now stretched by a hundred. Our first right side $(1.99, 1.99)$ lies on the long axis, and its answer is modest. The change $(-0.01, 0.01)$ lies on the short axis, and going back it becomes $(-1, 1)$.

So two numbers matter: the greatest factor by which a matrix stretches, and the smallest.

:::atom ana.approx.condition | The condition number
Let $A$ be an invertible real matrix with at least one row. Let $\sigma_{\max}$ be the greatest and $\sigma_{\min}$ the smallest value of $\|Av\|$ for vectors $v$ of length $1$. The *condition number* of $A$ is

$$\kappa(A) = \frac{\sigma_{\max}}{\sigma_{\min}} .$$

Let $Ax = b \ne 0$ and $Ay = b + e$. Then

$$\frac{\|y - x\|}{\|x\|} \le \kappa(A)\,\frac{\|e\|}{\|b\|} ,$$

and for each $A$ there are $b \ne 0$ and $e \ne 0$ for which the two sides are equal.
:::

The quotients are *relative* errors: how large is the error, compared with the thing itself? For the proof, [look at the two ends][^norms] of the ellipse. As $b = Ax$, it is at most $\sigma_{\max}$ times as long as $x$. And $e = A(y - x)$ is at least $\sigma_{\min}$ times as long as $y - x$. So

$$\|b\| \le \sigma_{\max}\|x\|, \qquad \|y - x\| \le \frac{\|e\|}{\sigma_{\min}} .$$

Multiply the two, and divide by $\|x\|\,\|b\|$. Both are equalities if one chooses the directions for it: let $x$ be a vector of length $1$ that $A$ stretches most, $u$ one that it stretches least, and $b = Ax$, $e = Au$. Then $y = x + u$.

[^norms]: The number $\sigma_{\max}$ is the norm $\|A\|$ of the linear map, from [When is a linear map continuous?](/read/dev.ana.operators.bounded.hairs-breadth) And $\sigma_{\min}$ is $1$ divided by $\|A^{-1}\|$. So $\kappa(A) = \|A\|\,\|A^{-1}\|$.

For our matrix $\kappa = \frac{1.99}{0.01} = 199$. Half a percent, more exactly $\frac{1}{199}$, has become $1$. The bound was reached.

::live lin-numeric/own-pair

:::note
*A promise for the worst case.* For our matrix, most right sides and most changes do less harm. If $b$ lies on the short axis and $e$ on the long one, the relative error even becomes $199$ times smaller.
:::

::drills stretch

## Put it in and look

If you were asked for a test, you probably said: put the answer into the equations, and see whether they hold. That is what everybody does. Let us try it on two equations of William Kahan's:

$$\begin{aligned} 0.780\,x + 0.563\,y &= 0.217 \\ 0.913\,x + 0.659\,y &= 0.254 \end{aligned}$$

Two answers are handed in.

- Anna says $x = 0.999$, $y = -1.001$. Put in, the left sides miss the right sides by $0.001343$ and $0.001572$.
- Ben says $x = 0.341$, $y = -0.087$. His left sides miss by $0.000001$ and by $0$.

:::pause
Who is nearer to the true answer?
+++
Anna. The exact answer is $x = 1$, $y = -1$. Ben misses the right sides by over two thousand times less, and he is wrong in the first digit.
:::

:::atom lin.numeric.false-residual | Does a small residual mean a small error?
Let $A$ be an invertible real matrix and $Ax = b$. Of two vectors $y$ and $z$, let $y$ satisfy the equations better: $\|b - Ay\| < \|b - Az\|$. Then $y$ is nearer to $x$ than $z$.
:::

What is left over, $b - Ay$, is called the *residual* of $y$. Ben's residual is tiny because [he went wrong in the direction that the matrix hardly sees][^ben].

[^ben]: ![ben]
  A piece of the two lines, not to scale. The lines are so close that a point far from where they meet still lies almost on both. The determinant is $0.000001$.

So is the residual worthless? It does not measure how far the answer is from the truth. Let us ask what it does measure.

## A different question, answered exactly

Ben's numbers satisfy the first equation with $0.216999$ in place of $0.217$, and the second one exactly. So Ben has *exactly* solved a system that differs from ours in one number, and there by one millionth. If the coefficients themselves are only known to three digits, his answer is as well founded as ours.

This turns the matter round. Instead of asking how wrong the answer is, ask *for which question it is right*. We allow changes in $b$ and in $A$, and measure both relative to their sizes. How small can they be?

:::atom lin.numeric.residual | The nearest problem that was really solved
Let $A$ be a real matrix, $b \ne 0$, and $y$ any vector, with the residual $r = b - Ay$. The smallest $\varepsilon \ge 0$ for which there are $E$ and $e$ with

$$\begin{gathered} (A + E)\,y = b + e, \\ \|E\| \le \varepsilon\|A\|, \quad \|e\| \le \varepsilon\|b\| \end{gathered}$$

is

$$\varepsilon = \frac{\|r\|}{\|A\|\,\|y\| + \|b\|} .$$
:::

That it cannot be smaller is quickly seen. From $(A + E)y = b + e$ we get $r = Ey - e$, so $\|r\| \le \varepsilon\,(\|A\|\,\|y\| + \|b\|)$. The other half says that no waste is needed. One splits $r$ between the two sides in proportion to their sizes, and [a matrix with only one direction][^rankone] produces its part.

[^rankone]: If $y \ne 0$, take $E$ to be the matrix that sends $y$ to the part of $r$ that it has to produce, and every vector perpendicular to $y$ to $0$. Its norm is the length of this part, divided by $\|y\|$. If $y = 0$, then $r = b$, and $E = 0$, $e = -b$ will do.

This $\varepsilon$ can be calculated from $A$, $b$ and $y$, however $y$ was found. It is called the *backward error* of $y$, since it lies on the side of the data and not on the side of the answer.

::drills residual

## Two numbers that must not be mixed up

Now both halves are there. The backward error says how good the *work* was. The condition number says how hard the *problem* is. Together they bound the error of the answer.

:::atom lin.numeric.nearby | From the nearby problem to the answer
Let $A$ be invertible with the condition number $\kappa$, and $Ax = b \ne 0$. Let $(A + E)y = b + e$ with $\|E\| \le \varepsilon\|A\|$ and $\|e\| \le \varepsilon\|b\|$, and suppose $\varepsilon\kappa < 1$. Then $A + E$ is invertible, and

$$\frac{\|y - x\|}{\|x\|} \le \frac{2\varepsilon\kappa}{1 - \varepsilon\kappa} .$$
:::

:::pause
Subtract $Ax = b$ from $(A + E)y = b + e$, and solve for $y - x$. What do you get?
+++
$A(y - x) + Ey = e$, so $y - x = A^{-1}(e - Ey)$.
:::

From here it is a matter of sizes. We have $\|e\| \le \varepsilon\|b\| \le \varepsilon\|A\|\,\|x\|$ and $\|Ey\| \le \varepsilon\|A\|\,\|y\|$. As $\|A^{-1}\|\,\|A\| = \kappa$,

$$\|y - x\| \le \varepsilon\kappa\,(\|x\| + \|y\|) .$$

Let $\rho = \frac{\|y - x\|}{\|x\|}$ be the relative error. Then $\|y\| \le (1 + \rho)\|x\|$, and so $\rho \le \varepsilon\kappa(2 + \rho)$. Solve this for $\rho$. The same line of thought shows that [$A + E$ is invertible][^inv].

[^inv]: If $(A + E)z = 0$, then $z = -A^{-1}Ez$ and $\|z\| \le \varepsilon\kappa\|z\|$. As $\varepsilon\kappa < 1$, $z = 0$.

If the work is as exact as the usual arithmetic of a machine allows, $\varepsilon$ is about $10^{-16}$. With $\kappa = 199$ the answer has some thirteen correct digits. With $\kappa = 10^{16}$ the theorem promises nothing.

::live lin-numeric/own-pair show=answer

:::note
*A rule of thumb.* A condition number of $10^k$ can cost $k$ digits. The digits are not lost by anybody. They were never in the data.
:::

## How near is disaster?

If a square matrix has no inverse, a system with it has infinitely many answers or none. Our matrix has an inverse, but one feels that it nearly has not. How would you measure that?

:::pause no
Of two invertible matrices with two rows, one has the determinant $1$ and the other one millionth. Must the second be the more difficult system?
+++
Take $\frac{1}{1000}$ times the identity. Its determinant is $\frac{1}{1\,000\,000}$, and its condition number is $1$, the best there is. Now take the diagonal matrix with the entries $1000$ and $\frac{1}{1000}$. Its determinant is $1$, and its condition number is a million.
:::

The determinant changes when the equations are written in other units. The condition number does not change if all of $A$ is multiplied by one number other than $0$, and here is what it means.

:::atom lin.numeric.distance | The distance to the matrices without inverse
Let $A$ be an invertible real matrix with at least one row. The smallest $\|E\|$ for which $A + E$ is not invertible is $\sigma_{\min}$. So among all changes that destroy the inverse, the smallest relative size is

$$\frac{\|E\|}{\|A\|} = \frac{1}{\kappa(A)} .$$
:::

If $A + E$ sends a vector $z$ of length $1$ to $0$, then $E$ must undo what $A$ makes of $z$. So $\|E\| \ge \|Ez\| = \|Az\| \ge \sigma_{\min}$. And the cheapest way is to choose the $z$ that $A$ squeezes most, undo $Az$, and leave everything perpendicular to $z$ alone.

For our matrix $z$ lies on the line of $(1, -1)$. One of the nearest matrices without an inverse is

$$\begin{pmatrix} 0.995 & 0.995 \\ 0.995 & 0.995 \end{pmatrix}:$$

two equal rows, and with our right side $(1.99, 1.99)$ two equal lines.

:::note
*Asking for less.* A matrix with $n$ rows and columns and without an inverse has a rank less than $n$. One may ask in the same way for the nearest matrix of rank at most $k$. That is [how pictures and tables are compressed](/atom/lin.svd.low-rank), and our question is the case $k = n - 1$.
:::

::drills nearest

:::recall guess
This was your test. Which of the two questions does it answer: how good was the work, or how near is the truth?
:::

:::write whole-proof proof | The bound, with nothing in front of you
Let $A$ be an invertible matrix, $Ax = b \ne 0$ and $Ay = b + e$. Prove that the relative error of $y$ is at most $\kappa(A)$ times the relative error of the right side. Then find, for the matrix with the rows $(1, 0.99)$ and $(0.99, 1)$, a right side and a change for which the relative error becomes $199$ times *smaller*.
+++ hint
Bound $\|b\|$ from above by $\sigma_{\max}\|x\|$, and $\|e\|$ from below by $\sigma_{\min}\|y - x\|$, with the greatest and the smallest stretching.
+++ hint
Which direction is hardly enlarged when one goes back?
+++
Let $\sigma_{\max}$ and $\sigma_{\min}$ be the greatest and the smallest stretching. From $b = Ax$ we get $\|b\| \le \sigma_{\max}\|x\|$. From $e = A(y - x)$ we get $\|e\| \ge \sigma_{\min}\|y - x\|$. As $b \ne 0$, also $x \ne 0$. So
$$\frac{\|y - x\|}{\|x\|} \le \frac{\|e\|}{\sigma_{\min}} \cdot \frac{\sigma_{\max}}{\|b\|} = \kappa(A)\,\frac{\|e\|}{\|b\|} .$$

For the second part take $b = (0.01, -0.01)$ and $e = (0.0199, 0.0199)$. Then $x = (1, -1)$ and $y - x = (0.01, 0.01)$. The relative error of the right side is $1.99$, and that of the answer is $0.01$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Before you blame a method, change the data a little and solve again. If the exact answer jumps, the problem is hard.
- An answer that nearly fits is the exact answer to a nearby question. Whether it is near the truth is another matter.
- Error of the answer: at most about twice the backward error times the condition number, as long as this product is small.
- A number that changes with the units, such as a determinant, cannot tell you that something is *nearly* impossible. Ask how large a relative change would make it impossible.
:::

## Problems

:::write nearer proof | Closer to parallel
Replace $0.99$ in the matrix by $1 - h$ with a small $h > 0$.

(a) What is the condition number?

(b) The right side is known up to a relative error of one millionth. For which $h$ does the bound still promise an error of the answer of at most one percent?
+++ hint
The two diagonals are still the axes.
+++
(a) The matrix sends $(1, 1)$ to $(2 - h)(1, 1)$ and $(1, -1)$ to $h\,(1, -1)$. The two directions are perpendicular, so for $h < 1$ the greatest stretching is $2 - h$ and the smallest is $h$, and $\kappa = \frac{2 - h}{h}$.

(b) The bound is $\frac{2 - h}{h} \cdot 10^{-6}$. It is at most $10^{-2}$ if $2 - h \le 10^4 h$, that is, for $h \ge \frac{2}{10001}$, which is about $0.0002$.
:::

:::write scaling proof | A cure for a difficult system?
Somebody multiplies the first equation by $1000$. The solutions stay the same.

(a) Let $A$ be the identity matrix with two rows. What happens to the condition number?

(b) So the condition number depends on how the equations are written. Does that contradict its meaning?
+++ hint
Which errors does the condition number compare?
+++
(a) The matrix becomes diagonal with the entries $1000$ and $1$. Its condition number is $1000$ instead of $1$.

(b) No. The condition number answers a question about errors that are small *relative to the length of the whole right side*. After the multiplication the right side is $(1000\,b_1, b_2)$. An error that is small compared with its length may be large compared with $b_2$, and then the second unknown is spoiled. Some of the errors that are allowed now were not allowed before: for $b = (1, 1)$ and errors of a thousandth of the length, $(0, 1)$ is one. So one should write the equations so that the errors one expects have about the same size in each of them.
:::
