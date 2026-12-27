---
id: dev.nt.approx.convergents.name-for-every-number
title: How can every number be given a name in whole numbers?
status: draft
commission: the reading "name-for-every-number" of the inquiry "approximations" in docs/proposals/levels (lane numbers of docs/commissions/first-readings)
checks: dev.nt.approx.convergents.name-for-every-number/checks/
mathematics: dev.nt.approx.convergents.name-for-every-number/mathematics.yaml
raised: 2026-12-27
assumes: []
---

Choose a denominator, say $10$, and look for a fraction near $\pi$. The fractions with this denominator are $\frac1{10}$ apart. So one of them is at most $\frac1{20}$ away from $\pi$, and for an arbitrary number one cannot promise more.

In the same way the denominator $113$ promises an error of at most $\frac1{226} = 0.0044\dots$ But the fraction $\frac{355}{113}$ has the error

$$\left|\pi - \frac{355}{113}\right| = 0.00000026\dots$$

This is more than $16\,000$ times better than the promise. Is this luck? Or can one see it coming?

:::write guess line
If somebody gives you a number such as $\pi$ or $\sqrt2$, how would you look for fractions that are unusually close to it? One line is enough.
:::

## A rectangle that never ends

On the page [about the quotients in Euclid's algorithm](/read/dev.nt.digits.euclid.what-euclid-writes-down) we cut squares from a rectangle, as large as possible, and wrote down how many there were. For sides that are whole numbers this ends, and the numbers of squares are a *name* of the ratio. What if the ratio is not a fraction?

Take a rectangle of $\sqrt2$ by $1$. Cut off one square. The strip that is left is $1$ long and $\sqrt2 - 1$ wide, so its sides have the ratio

$$\frac{1}{\sqrt2 - 1} = \sqrt2 + 1 = 2.41\dots$$

From this strip we can cut two squares, and the ratio of the sides of the rest is

$$\frac1{(\sqrt2 + 1) - 2} = \frac1{\sqrt2 - 1} = \sqrt2 + 1 .$$

It is [the same strip again][^forever], only smaller.

[^forever]: ![forever]
  A rectangle of $\sqrt2$ by $1$. After the first square there are two squares of each size, without end.

:::pause
What does this say about the number $\sqrt2$? Remember what happens for a fraction.
+++
From each strip two squares are cut, and then the same shape is there again. So the cutting never ends. For a ratio of two whole numbers it ends, because it is Euclid's algorithm. So $\sqrt2$ is not a fraction. This proof uses no prime numbers, and one can see it.
:::

If a number is not a fraction, the list of digits goes on without end. For if it ended, the number would be a finite continued fraction, and so a fraction. The rule is: split off the integer part, turn what is left upside down, and repeat.

:::atom nt.approx.continued-fraction | The continued fraction of an irrational number
Let $\alpha$ be an irrational real number. Put $\alpha_0 = \alpha$. For $k \ge 0$ let $a_k$ be the largest integer below $\alpha_k$, and let $\alpha_{k+1} = \dfrac1{\alpha_k - a_k}$.

The integers $a_0, a_1, a_2, \dots$ are the *digits* of $\alpha$, also called its partial quotients. All $\alpha_k$ are irrational, so $\alpha_k - a_k$ is never $0$. For $k \ge 1$ we have $\alpha_k > 1$, so $a_k \ge 1$.

Let $\dfrac{p_k}{q_k} = [a_0; a_1, \dots, a_k]$ in lowest terms, with $q_k \ge 1$. These fractions are the *convergents* of $\alpha$.
:::

The numbers $p_k$ and $q_k$ come from the digits by [the rule that we know][^rule]. The number $\alpha_k$ is what remains to be treated after $k$ steps. We call it the *rest*. If $\alpha$ has the digits $a_0, a_1, a_2, \dots$, we write $\alpha = [a_0; a_1, a_2, \dots]$.

:::aloud
$\alpha_{k+1}$ | alpha k plus one, or: the rest after k plus one steps
$\frac{p_k}{q_k}$ | p k over q k, or: the convergent number k
:::

[^newton]: Whoever [looks for the side of a square of area $2$](/read/dev.ana.deriv.newton.what-was-dropped) by correcting a guess goes from $1$ to $\frac32$, $\frac{17}{12}$ and $\frac{577}{408}$. The last one is a convergent as well, namely $\frac{p_7}{q_7}$.

[^rule]: *From the page before.* $p_k = a_k p_{k-1} + p_{k-2}$ and $q_k = a_k q_{k-1} + q_{k-2}$ for $k \ge 1$, where $p_{-1} = 1$, $q_{-1} = 0$, $p_0 = a_0$, $q_0 = 1$. And $p_k q_{k-1} - p_{k-1} q_k = (-1)^{k+1}$.

For $\sqrt2$ the digits are $1, 2, 2, 2, \dots$, and the convergents are $\frac11, \frac32, \frac75, \frac{17}{12}, \frac{41}{29}, \frac{99}{70}, \dots$ Here $\frac{99}{70}$ is the sheet of A4 paper. Some of them [appear elsewhere too][^newton]. For $\pi$ one has to calculate with many decimal places. The first digits are $3, 7, 15, 1, 292, \dots$, and the convergents are

$$\frac31,\ \frac{22}7,\ \frac{333}{106},\ \frac{355}{113},\ \dots$$

The next digit, after $\frac{355}{113}$, is $292$.

::drills digits

## How close?

The number $\alpha$ is not equal to $[a_0; a_1, \dots, a_k]$. But if we put the exact rest $\alpha_{k+1}$ behind the last digit, then nothing is lost: $\alpha = [a_0; a_1, \dots, a_k, \alpha_{k+1}]$. The last entry is not an integer now. For the calculation with matrices this makes no difference, so

$$\alpha = \frac{\alpha_{k+1}\, p_k + p_{k-1}}{\alpha_{k+1}\, q_k + q_{k-1}} .$$

Subtract $\frac{p_k}{q_k}$ from this. In the numerator there remains only $p_{k-1} q_k - p_k q_{k-1}$, which is $1$ or $-1$:

$$\alpha - \frac{p_k}{q_k} = \frac{(-1)^k}{q_k\,(\alpha_{k+1}\, q_k + q_{k-1})} .$$

This is not an estimate. It is the exact error, and the next two theorems can be read off from it.

*The sign.* For even $k$ the convergent is smaller than $\alpha$, for odd $k$ it is larger. So [the convergents jump][^sides] from one side of $\alpha$ to the other, and $\alpha$ lies between any two neighbours.

[^sides]: ![sides]
  The dashed line is $\sqrt2$. Each interval has two neighbouring convergents as its ends, and lies inside the one above it. The dark ends are new, and the light ones are kept.

*The size.* As $\alpha_{k+1} > a_{k+1}$, the bracket is larger than $a_{k+1} q_k + q_{k-1} = q_{k+1}$. This gives the first theorem.

:::atom nt.approx.convergents | How close the convergents are
Let $\alpha$ be irrational. For every $k \ge 0$

$$\left|\alpha - \frac{p_k}{q_k}\right| < \frac{1}{q_k\, q_{k+1}} .$$

The convergents are smaller than $\alpha$ for even $k$ and larger for odd $k$.
:::

An arbitrary denominator $q$ promises an error of at most $\frac1{2q}$. The error of a convergent with the denominator $q$ is less than $\frac{1}{q^2}$, because the next denominator is at least $q$. For large $q$ this is much better. The digits say how much.

:::atom nt.continued-fractions.error | The next digit decides
Let $\alpha$ be irrational. For every $k \ge 0$

$$\frac{1}{(a_{k+1} + 2)\, q_k^2} < \left|\alpha - \frac{p_k}{q_k}\right| < \frac1{a_{k+1}\, q_k^2} .$$
:::

For the proof divide the bracket by $q_k$. This gives $\alpha_{k+1} + \frac{q_{k-1}}{q_k}$. The first number lies strictly between $a_{k+1}$ and $a_{k+1} + 1$, and the second is at least $0$ and at most $1$.

:::pause
Now explain why $\frac{355}{113}$ is so close to $\pi$.
+++
The digit after it is $292$. So the error is less than $\frac{1}{292 \cdot 113^2} < 0.00000027$. *Stop just before a large digit.* Whoever stops after $a_k$ throws away $\frac{1}{\alpha_{k+1}}$. If the next digit is large, this is almost nothing.

The digit $15$ stands after $\frac{22}7$. So $\frac{22}7$ is a good place to stop, too.
:::

Does the digit $292$ itself have a reason? None is known. Nobody has found a pattern in the digits of $\pi$, and nobody knows whether there is a largest one.

::live nt-approx/own-number

::drills error

## Is every list a name?

We went from a number to its digits. Now begin with the digits. Somebody writes down an integer and then positive integers, one after the other, as they like. Is there a number with these digits?

:::pause
Try the simplest list, $[1; 1, 1, 1, \dots]$. If there is such a number $x$, which equation does it satisfy?
+++
Behind the first digit the same list begins again. If the same list means the same number, then $x = 1 + \frac1x$, that is, $x^2 = x + 1$. As $x$ is positive, $x = \frac{1 + \sqrt5}2 = 1.618\dots$ This is the golden number.

But this only says what $x$ is *if there is one*. That there is one, we see when we [repeat the step](/read/dev.ana.contract.banach.repeating-a-step) $x \mapsto 1 + \frac1x$, or by the next theorem.
:::

:::atom nt.continued-fractions.every-sequence | Every list of digits occurs
Let $a_0$ be an integer and let $a_1, a_2, \dots$ be integers that are at least $1$, without end. Then there is exactly one irrational number with these digits. It is the limit of the fractions $[a_0; a_1, \dots, a_k]$.
:::

*There is a number.* Calculate $p_k$ and $q_k$ from the list by the rule. Neighbouring fractions $\frac{p_{k-1}}{q_{k-1}}$ and $\frac{p_k}{q_k}$ differ by $\frac{1}{q_{k-1} q_k}$. The sign of the difference alternates, and the differences become smaller. So the intervals between neighbours lie one inside the other, as in the picture for $\sqrt2$. The denominators are integers that grow from $q_1$ on, so the lengths tend to $0$. Such intervals have [exactly one common point][^nested], and we call it $\alpha$.

[^nested]: *A property of the real numbers.* Closed intervals, each inside the one before, with lengths that tend to $0$, have exactly one point in common. Among the fractions this is false: if the intervals of the picture are continued without end, they close in on the hole at $\sqrt2$, and no fraction lies in all of them.

*It is irrational.* No end of an interval belongs to the interval two steps later. So $\alpha$ is not an end. It lies strictly between neighbours, and $0 < |q_k \alpha - p_k| < \frac{1}{q_{k+1}}$. If $\alpha$ were a fraction with the denominator $y$, the number in the middle would be at least $\frac1y$. For large $k$ this is impossible. *If $|q\alpha - p|$ can be made as small as we like without being $0$, then $\alpha$ is not a fraction.*

*It has the right digits.* Let $\alpha'$ be the number that belongs to the list $a_1, a_2, \dots$ without the first digit. From $[a_0; a_1, \dots, a_k] = a_0 + \frac{1}{[a_1; a_2, \dots, a_k]}$ we get $\alpha = a_0 + \frac1{\alpha'}$ in the limit. As $\alpha' > a_1 \ge 1$, the integer part of $\alpha$ is $a_0$, and the rest is $\alpha'$. Repeat this with $\alpha'$.

*There is only one.* If two irrational numbers have the same digits, they have the same convergents. These come as close as we like to both of them. So the numbers are equal.

Now each irrational number has exactly one name, without end. Each fraction has [two names][^two], which end.

[^two]: *From the page before.* For example $\frac{51}{22} = [2; 3, 7] = [2; 3, 6, 1]$.

:::recall guess
Would your way have found $\frac{355}{113}$?
:::

## Nobody does better

We have seen that convergents are close. Could another fraction with a small denominator be closer still?

Here a second picture helps. Write a fraction $\frac pq$ as the point $(q, p)$ of [the grid][^grid]. The number $\alpha$ is the line $y = \alpha x$. The vertical distance from the point to the line is $|q\alpha - p|$. This is the error, multiplied by the denominator.

[^grid]: ![grid]
  The line $y = \sqrt2\,x$, and the points of the convergents $\frac11, \frac32, \frac75$. They lie on both sides in turn, and closer and closer to the line.

:::atom nt.continued-fractions.closest | The convergent wins below the next denominator
Let $\alpha$ be irrational, let $k \ge 0$, and let $p$ and $q$ be integers with $1 \le q < q_{k+1}$. Then

$$|q\alpha - p| \ge |q_k \alpha - p_k| .$$
:::

In words: walk to the right along the line. The next point that comes closer to the line than $(q_k, p_k)$ does not appear before $(q_{k+1}, p_{k+1})$.

*Why.* The arrows from $(0, 0)$ to $(q_k, p_k)$ and $(q_{k+1}, p_{k+1})$ have the determinant $p_k q_{k+1} - p_{k+1} q_k = \pm1$. So every point of the grid is [a combination of these two][^combine] with integers $u$ and $v$:

$$(q, p) = u\,(q_k, p_k) + v\,(q_{k+1}, p_{k+1}) .$$

[^combine]: Two equations for two unknowns $u$ and $v$. In the solution one divides by the determinant, and here this is $1$ or $-1$. An example for $\frac32$ and $\frac75$: $(3, 4) = -(2, 3) + (5, 7)$.

Now let $1 \le q < q_{k+1}$. Then $u \ne 0$, for otherwise $q$ would be a multiple of $q_{k+1}$. And $u$ and $v$ are not both positive, or $q$ would be too large, and not both negative, or $q$ would be negative. So they have opposite signs, or $v = 0$.

But the two arrows end on *different sides* of the line. If $u$ and $v$ have opposite signs, then $u$ times the first arrow and $v$ times the second end on the *same* side. So their distances add up. If $v = 0$, there is only the first one. In both cases the result is at least $|u|$ times the first distance, and this is at least $|q_k \alpha - p_k|$.

:::pause
The theorem measures $|q\alpha - p|$. Many people would rather ask for the smallest $\left|\alpha - \frac pq\right|$. Compare $\frac{22}7$ and $\frac{311}{99}$ for $\pi = 3.14159\dots$ in both ways.
+++
We have $|7\pi - 22| = 0.0088\dots$ and $|99\pi - 311| = 0.0176\dots$ So here $\frac{22}7$ wins, as the theorem says for all denominators below $106$. But $\left|\pi - \frac{22}7\right| = 0.0012\dots$ and $\left|\pi - \frac{311}{99}\right| = 0.0001\dots$ So $\frac{311}{99}$ is closer to $\pi$.

There are *two meanings of "best"*. In the first one a large denominator has to pay for itself. If only the distance counts, other fractions can win too.
:::

::live nt-approx/own-number show=best

::drills closest

## Which number is larger?

Names in a dictionary are easy to compare: look for the first letter that differs. With decimal digits this works for positive numbers too, if they have equally many places before the point and none ends in nines for ever. How about our digits?

:::pause [yes|no]
Let $\alpha$ and $\beta$ be irrational, and let every digit of $\alpha$ be at least as large as the digit of $\beta$ at the same place. Is $\alpha \ge \beta$?
+++
**No.** Take $\sqrt2 = [1; 2, 2, 2, \dots]$ and the golden number $[1; 1, 1, 1, \dots] = 1.618\dots$ The second one is larger. A larger digit *under one fraction bar* makes the number smaller.
:::

:::atom nt.digits.order | Comparing two numbers by their digits
Let $\alpha$ and $\beta$ be different irrational numbers with the digits $a_0, a_1, \dots$ and $b_0, b_1, \dots$, and let $k$ be the first place with $a_k \ne b_k$.

If $k$ is even, then $\alpha < \beta$ if and only if $a_k < b_k$. If $k$ is odd, then $\alpha < \beta$ if and only if $a_k > b_k$.
:::

Such a place exists, because different numbers have different names. As long as the digits agree, $\alpha_j = a_j + \frac{1}{\alpha_{j+1}}$ and $\beta_j = a_j + \frac1{\beta_{j+1}}$, so the order of the rests [turns round][^order] with each step. At the place $k$ the rest with the larger integer part is larger.

::live nt-approx/own-digits

[^order]: ![order]
  The numbers from $1$ to $3$ by their first digit. Below, those that begin with $1$ by their second digit, and those that begin with $1, 2$ by their third. Each line has its own scale. The directions alternate.

::drills order

## One equation behind it all

:::pause
Go back over the theorems on the error, on every list, on the best fraction and on the order. Where was the equation $p_k q_{k-1} - p_{k-1} q_k = \pm1$ used?
+++
In the error, where it is the numerator. In the lengths of the intervals. And in the grid, where it says that two arrows reach every point. The theorem on the order needs it only indirectly, because it uses that different numbers have different names.
:::

::proofs one-equation

The map shows what is used for what. It also shows two sides of the subject: at the right are lengths and limits, at the left is a grid of whole points. The equation has a meaning on both sides. Divided by $q_k q_{k-1}$ it is the distance of two fractions. As a determinant it is, up to the sign, the area of the parallelogram on two arrows.

:::write whole-proof proof | The convergent wins, with nothing in front of you
Let $\alpha$ be a real number. Let $(q, p)$ and $(q', p')$ be pairs of integers with $1 \le q \le q'$ and $p q' - p' q = \pm 1$, and let $q\alpha - p$ and $q'\alpha - p'$ have opposite signs, neither being $0$. Show that $|x\alpha - y| \ge |q\alpha - p|$ for all integers $x$ and $y$ with $1 \le x < q'$.
+++ hint
Write $(x, y) = u\,(q, p) + v\,(q', p')$ with integers $u$ and $v$. What are the possible signs?
+++
Put $d = pq' - p'q = \pm1$. The integers $u = d\,(y q' - p' x)$ and $v = d\,(p x - q y)$ satisfy $uq + vq' = d\,x\,(pq' - p'q) = x$ and $up + vp' = d\,y\,(pq' - p'q) = y$.

If $u = 0$, then $x = vq'$ is a multiple of $q'$, which is impossible for $1 \le x < q'$. If $u$ and $v$ were both positive, $x$ would be at least $q + q' > q'$. If both were negative, $x$ would be negative. So $u \ne 0$, and $v = 0$ or $u$ and $v$ have opposite signs.

Put $\delta = q\alpha - p$ and $\delta' = q'\alpha - p'$. Then $x\alpha - y = u\delta + v\delta'$. As $\delta$ and $\delta'$ have opposite signs, $u\delta$ and $v\delta'$ have the same sign, or $v = 0$. So $|x\alpha - y| = |u|\,|\delta| + |v|\,|\delta'| \ge |\delta|$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- If you stop a calculation, look at what was thrown away. Here the rest is known exactly, and so the error is known exactly.
- Stop just before a large digit.
- To show that a number is not a fraction, make $|q\alpha - p|$ as small as you like, but not $0$.
- "Best" has a meaning only when it is said what is measured.
- Draw a fraction as a point of a grid, and a statement on approximation becomes a statement on arrows.
:::

## Problems

:::write keys proof | Why twelve keys?
Two tones sound well together if the frequency of one is $\frac32$ of the other. This is called a fifth. An octave is the ratio $2$. Suppose that an instrument divides the octave into $q$ equal steps, so that each step multiplies the frequency by $2^{1/q}$. Then $p$ steps are the ratio $2^{p/q}$, and one would like this to be $\frac32$. So one looks for a fraction $\frac pq$ near $\alpha = \log_2 \frac32 = 0.5849625\dots$

(a) Show that no instrument of this kind has an exact fifth.

(b) The digits of $\alpha$ begin with $0, 1, 1, 2, 2, 3, 1$. Which numbers of steps do the convergents propose?

(c) An error of half a step is the worst that can happen. For which $q < 41$ is the error of the fifth, measured in steps, smallest?
+++ hint
For (a): what would $2^{p/q} = \frac32$ say about powers of $2$ and $3$?
+++ hint
For (c): the number of steps from the best tone to the true fifth is the smallest $|q\alpha - p|$.
+++
(a) If $2^{p/q} = \frac32$ with positive integers $p$ and $q$, then $2^{p + q} = 3^q$. The left side is even and the right side is odd. As $\alpha$ is positive, it is irrational.

(b) The convergents are $\frac01, \frac11, \frac12, \frac35, \frac7{12}, \frac{24}{41}, \frac{31}{53}$. So they propose $1$, $2$, $5$, $12$, $41$ and $53$ steps. Scales of five tones are used in many places, though mostly with unequal steps, and twelve steps are the keys of a piano. With $53$ steps the fifth is almost exact. Such instruments have been built, for example [a harmonium in London](https://collection.sciencemuseumgroup.org.uk/objects/co5865/bosanquets-enharmonic-harmonium-musical-instrument-harmonium) in 1872 and 1873, with $84$ keys in each octave.

(c) For $q = 12$. The error is $|12\alpha - 7| = 0.0195\dots$ of a step. The next denominator is $41$, so by the theorem no $q < 41$ has a smaller error. And the proof shows that none has the same error, because equality needs $u = 1$ and $v = 0$.

If one measures the distance of the tones instead, $|\alpha - \frac pq|$, then $29$ steps are a little better than $12$. And of course a scale has more to do than to contain a good fifth. The calculation is not the history of the piano.
:::

::problem x.nt.digits.calendar
