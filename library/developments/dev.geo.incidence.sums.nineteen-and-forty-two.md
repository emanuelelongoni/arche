---
id: dev.geo.incidence.sums.nineteen-and-forty-two
title: Can a set of numbers have few sums and few products?
status: draft
commission: the reading "sums-or-products" of the inquiry "incidence" in docs/proposals/levels (issue 3234)
mathematics: dev.geo.incidence.sums.nineteen-and-forty-two/mathematics.yaml
raised: 2026-12-29
mathematics-changed: yes
assumes: [dev.geo.incidence.meet.thousand-and-nine]
---

Take the numbers from $1$ to $10$ and add any two of them, a number with itself allowed. You get everything from $2$ to $20$, and so only $19$ different sums. Now multiply any two of them. There are $42$ different products.

Take the powers $1, 2, 4, \dots, 512$ instead. Now there are only $19$ products, but $55$ sums.

*Is there a set of ten numbers that has fewer than $42$ of each?*

::live geo-incidence/own-numbers

:::write guess line | Write your guess
Try a few sets. Which kind of numbers has few sums? Which kind has few products? Do you think that a large set can have few of both?
:::

## What makes few sums

With $n$ numbers there are $\frac{n(n+1)}2$ pairs to be added. For ten numbers these are $55$. If many sums are to be equal, there must be many equations $a + b = c + d$. They come from [equal steps][^tables]: in $1, 2, 3, \dots$ one takes a step up with one number and a step down with the other.

For products one uses equal *factors*: one multiplies one number by a factor and divides the other by it, if both are not $0$. So steps give few sums and factors give few products. Can one have both?

[^tables]: ![tables]
  The sums of the numbers from $1$ to $5$, and the products of $1, 2, 4, 8, 16$. Within each table, equal results have the same shade. Both tables have only nine different entries.

:::pause
Three different positive numbers $a < b < c$ have equal steps, $b - a = c - b$, and also equal factors, $\frac ba = \frac cb$. What do you get?
+++
$2b = a + c$ and $b^2 = ac$. So $(a + c)^2 = 4ac$, which means $(a - c)^2 = 0$. So $a = c$. There are no such numbers.
:::

This is a good reason to believe that a set cannot have both. But it is no proof. A set may have some of each, like

$$1, \ 2, \ 3, \ 4, \ 6, \ 8, \ 12, \ 16, \ 24, \ 48,$$

with $40$ sums and $27$ products. So the puzzle at the beginning has a solution. *What we can hope for is a statement about large sets.* If a set has $n$ numbers, must there be much more than $n$ sums or much more than $n$ products?

## Draw it

Nobody has drawn anything yet. But a sum and a product together are two numbers, and two numbers are a point. Let $A$ be the set, $A + A$ the set of the sums and $A \cdot A$ the set of the products. All pairs $(s, t)$ with $s \in A + A$ and $t \in A \cdot A$ form [a grid][^grid], with a column for each sum and a row for each product.

[^grid]: ![grid]
  The numbers from $1$ to $10$: $19$ columns and $42$ rows. Three of the hundred lines are drawn.

If there are few sums and few products, this grid is small.

:::pause
Now we need many lines, each with many points of the grid. Fix two numbers $a$ and $b$ from $A$, and let a third one, $c$, run through $A$. Then $b + c$ is a sum, and $ac$ is a product. Where do the points $(b + c, \, ac)$ lie?
+++
Put $x = b + c$ and $y = ac$. Then $c = x - b$, and $y = a(x - b)$. This is a line. If $a \ne 0$, it has the slope $a$ and crosses the first axis at $b$ and nowhere else. If $a = 0$, it is the first axis itself for every $b$, so we leave out this $a$.
:::

*So each pair $a, b$ with $a \ne 0$ has its own line, with at least $n$ points of the grid on it.* One reads $a$ off as the slope and $b$ as the zero. So different pairs have different lines. There are at least $n(n - 1)$ of them, since at most one of the numbers is $0$.

There is no estimate in this step, and nothing clever about numbers. A question on numbers has only been drawn. Many lines with many points each do not fit into a small grid, by the [theorem of Szemerédi and Trotter](/read/dev.geo.incidence.meet.thousand-and-nine).

:::pause
Let the grid have $N$ points. Forget all constants for a moment: about $n^2$ lines, with at least $n$ points on each. The theorem allows about $(n^2 N)^{2/3}$ meetings. How large is $N$ at least?
+++
There are at least about $n^3$ meetings. From $n^3 \le (n^2N)^{2/3}$ one gets $n^{9/2} \le n^2N$, so $N \ge n^{5/2}$, up to a constant factor.
:::

And $N$ is the number of the sums times the number of the products. If the product of two positive numbers is at least $n^{5/2}$, the larger one is at least $n^{5/4}$. With care for the constants this becomes:

:::atom geo.incidence.sums-products | Not both few
Let $A$ be a set of $n \ge 2$ real numbers. Let $A + A$ be the set of all sums and $A \cdot A$ the set of all products of two elements of $A$, equal ones allowed. Then
$$\max\bigl(|A + A|, |A \cdot A|\bigr) \ge \frac{n^{5/4}}{10} .$$
:::

:::pause
Do the constants. The theorem says that $L$ lines and $N$ points meet at most $4(LN)^{2/3} + L + 4N$ times. Let $L \ge n(n - 1)$ be the number of our lines.
+++
We have $nL \le 4(LN)^{2/3} + L + 4N$, so $(n - 1)L \le 4(LN)^{2/3} + 4N$. One of the two terms on the right is at least half of the left side. We use $n - 1 \ge \frac n2$.

*If it is $4N$:* then $N \ge \frac{(n-1)L}8 \ge \frac{n(n-1)^2}8 \ge \frac{n^3}{32}$.

*If it is the other one:* then $(LN)^{2/3} \ge \frac{(n-1)L}8$. Raise this to the power $\frac32$ and divide by $L$. This gives

$$N \ge \frac{(n-1)^{3/2}\,L^{1/2}}{8^{3/2}} \ge \frac{(n-1)^2\,n^{1/2}}{8^{3/2}} \ge \frac{n^{5/2}}{4 \cdot 8^{3/2}} .$$

And $4 \cdot 8^{3/2} < 91$. In both cases $N \ge \frac{n^{5/2}}{100}$, and the larger factor of $N$ is at least $\sqrt N \ge \frac{n^{5/4}}{10}$.
:::

For ten numbers the bound says nothing that you did not know: $\frac{10^{5/4}}{10}$ is less than $2$. *It is a statement about growth.* A million numbers have at least three million sums or at least three million products. And with $n$ the quotient grows beyond every bound. György Elekes found this proof in 1997.

::drills lines

## Where are the real numbers?

The points and the lines make sense over every field. But [modulo a prime $q$ take all remainders][^all]. They have $q$ sums and $q$ products, as few as there are numbers. So for $q > 10\,000$ the result is false there, because then $q < \frac{q^{5/4}}{10}$.

[^all]: Here the grid is the whole plane, with $q^2$ points, and it does contain $q(q - 1)$ lines with $q$ points each. Nothing is wrong with the lines.

:::pause
Which step of the proof fails for the remainders modulo $q$?
+++
Not the choice of the lines, and not the arithmetic at the end. It is the theorem on points and lines. For large $q$ it is false here: the $q(q - 1)$ lines and the $q^2$ points meet at least $q^2(q - 1)$ times, and the theorem would allow fewer than $4q^{8/3} + 5q^2$ meetings. Its proof *draws* the lines and counts crossings, and nobody can draw the plane modulo $q$ for $q \ge 3$.
:::

So a statement about whole numbers, that adding and multiplying do not go together, was proved by looking at crossings in a drawing. It is not clear at all that this had to be so.

## How much more?

Must one of the two numbers be nearly $n^2$, as large as possible? Everything that one can try by hand looks like it. Paul Erdős and Endre Szemerédi asked this question for whole numbers, and it was expected for the real numbers, too: for each $\varepsilon > 0$ and large $n$ at least $n^{2 - \varepsilon}$ sums or products.

In May 2026 Thomas Bloom, Will Sawin, Carl Schildkraut and Dmitrii Zhelezov proved that [for real numbers this is false][^false]. There is a number $c > 0$, and there are arbitrarily large sets of $n$ real numbers for which both the sums and the products are fewer than $n^{2-c}$. These are not sets of whole numbers. They come from number fields whose degree grows with $n$. For *whole* numbers the question is open. We only quote this.

[^false]: T. Bloom, W. Sawin, C. Schildkraut, D. Zhelezov, [*The sum-product conjecture is false for real numbers*](https://arxiv.org/abs/2605.28781) (2026).

*Notice how the good reason failed.* No three different positive numbers have equal steps and equal factors. This is true, and from it one had the feeling that a set must decide for one of the two. But a set can have a rich mixture of both, in so many directions that one cannot see it with ten numbers.

:::write whole-proof proof | Sums and products, from memory
Let $A$ be a set of $n \ge 2$ real numbers, with $S$ different sums and $T$ different products. You may use that $L$ lines and $N$ points of the real plane meet at most $4(LN)^{2/3} + L + 4N$ times. Show without looking back that $S \cdot T \ge \frac{n^{5/2}}{100}$.
+++ hint
Which line contains the points $(b + c, \, ac)$ for all $c \in A$?
+++ hint
In a sum of two terms one is at least half.
+++
Let $G$ be the set of the pairs of a sum and a product. It has $N = ST$ points. For $a, b \in A$ with $a \ne 0$ take the line $y = a(x - b)$. Its slope is $a$ and its zero is $b$, so different pairs give different lines. Their number $L$ is at least $(n - 1)n$. The line of $a, b$ contains the $n$ different points $(b + c, ac)$ with $c \in A$, and all of them are in $G$.

So $nL \le 4(LN)^{2/3} + L + 4N$, and one of the numbers $4N$ and $4(LN)^{2/3}$ is at least $\frac{(n-1)L}2$. In the first case $N \ge \frac{n(n-1)^2}8 \ge \frac{n^3}{32} \ge \frac{n^{5/2}}{100}$, because $n - 1 \ge \frac n2$. In the second case $LN \ge \left(\frac{(n-1)L}8\right)^{3/2}$, so $N \ge \frac{(n-1)^{3/2}L^{1/2}}{8^{3/2}} \ge \frac{(n-1)^2n^{1/2}}{8^{3/2}} \ge \frac{n^{5/2}}{4 \cdot 8^{3/2}} \ge \frac{n^{5/2}}{100}$.
:::

:::recall guess
Equal steps give few sums, and equal factors give few products. A large set of real numbers cannot have nearly as few of both as it has numbers. But since 2026 one knows that neither of the two counts has to be nearly $n^2$. The right exponent is not known. This was your guess about few sums and few products:
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Two numbers are a point. A question on two operations can be drawn, with one of them on each axis.
- Look for a curve for each pair of data, such that it passes through many points of a small grid. Then ask whether so many curves fit.
- If a set of remainders is a counterexample, the proof must use something that these remainders have not got. Here it is a drawing in the real plane, with its crossings.
- A good reason is not a proof. "No three different positive numbers have both" was true. But that one of the two counts must always be nearly $n^2$ was false for real numbers.
:::

## Problems

:::write few-of-one proof | Few of one means many of the other
Let $A$ be a set of $n \ge 2$ real numbers, and let $K > 0$ be a number with $|A + A| \le Kn$. You may use $|A + A| \cdot |A \cdot A| \ge \frac{n^{5/2}}{100}$.

(a) How many products has $A$ at least?

(b) What does this say about the different numbers in the multiplication table of the numbers from $1$ to $n$?

(c) What does one get for a set with at most $Kn$ products?
+++ hint
Only one division is needed.
+++
(a) $|A \cdot A| \ge \dfrac{n^{5/2}}{100\,Kn} = \dfrac{n^{3/2}}{100K}$.

(b) The numbers from $1$ to $n$ have $2n - 1$ sums. So one can take $K = 2$, and the table has at least $\frac{n^{3/2}}{200}$ different entries. *The number of the entries grows faster than the number of rows, and we did not factor a single number.* With factors one sees that there are [many more][^table].

(c) The two numbers have equal rights in the inequality. So there are at least $\frac{n^{3/2}}{100K}$ sums.
:::

[^table]: Count the lists $(a, b, c, d)$ with $ab = cd$. Write $\frac ac = \frac db = \frac uv$ in lowest terms, so $a = ku$, $c = kv$, $d = lu$, $b = lv$. If the larger one of $u, v$ is $j$, there are at most $2j$ pairs $u, v$ and at most $\frac nj$ choices for each of $k$ and $l$. So there are at most $2n^2h$ lists, with $h = 1 + \frac12 + \dots + \frac1n$. If the table has $T$ different entries, there are at least $\frac{n^4}T$ lists, because the square of a mean is at most the mean of the squares. So $T \ge \frac{n^2}{2h}$.

:::write squares proof | Sums, and sums of squares
Let $A$ be a set of $n \ge 2$ *positive* numbers. Let $S$ be the number of different sums $a + b$ and $T$ the number of different sums $a^2 + b^2$, with $a, b \in A$. Show that the larger one of the two is at least $\frac{n^{5/4}}{10}$.
+++ hint
For $a, b \in A$ look at the curve $y = (x - a)^2 + b^2$. Which points of a grid lie on it?
+++ hint
Go through the proof for points and lines. Which properties of lines does the drawing use? How often do two of your curves meet, and how many of them pass through two given points?
+++
Let $G$ be the grid of all pairs of a sum and a sum of two squares. It has $N = ST$ points. For $a, b \in A$ let $C_{a,b}$ be the parabola $y = (x - a)^2 + b^2$. For each $c \in A$ it contains the point $(a + c, \, c^2 + b^2)$ of $G$. These are $n$ different points. The lowest point of $C_{a,b}$ is $(a, b^2)$, and $b > 0$. So different pairs give different curves, and there are $L = n^2$ of them.

*Two of these curves meet at most once.* The difference of their equations is $0 = -2(a - a')x + (\text{a number})$. If $a \ne a'$, this has one solution $x$. If $a = a'$ and $b \ne b'$, it has none.

Now draw the points of $G$, and join neighbouring points on each curve. The proof for lines uses only the following. Each curve with $k$ points gives $k - 1$ edges. No two points are joined twice, for two points lie together on at most one curve. Two curves cross at most once. Edges with a common end do not cross: they lie on one curve, or on two curves that already meet in this end. All of this is true here. So there are at most $4(LN)^{2/3} + L + 4N$ meetings.

There are at least $nL$ meetings, and $L = n^2 \ge n(n - 1)$. So the computation for sums and products can be repeated word for word, and it gives $N \ge \frac{n^{5/2}}{100}$. The larger one of $S$ and $T$ is at least $\sqrt N \ge \frac{n^{5/4}}{10}$.
:::
