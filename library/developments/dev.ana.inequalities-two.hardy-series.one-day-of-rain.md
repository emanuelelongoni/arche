---
id: dev.ana.inequalities-two.hardy-series.one-day-of-rain
title: What does a derivative control?
status: draft
commission: the reading "what-derivative-control" of the inquiry "inequalities-ana" in docs/proposals/levels
checks: dev.ana.inequalities-two.hardy-series.one-day-of-rain/checks/
mathematics: dev.ana.inequalities-two.hardy-series.one-day-of-rain/mathematics.yaml
assumes: []
raised: 2026-12-28
mathematics-changed: yes
---

On the first day of the month one litre of rain falls on every square metre of a garden. After that it stays dry. The gardener is a careful person, and writes down every evening how much rain has fallen on an average day so far: $1$, then $\frac12$, then $\frac13$, then $\frac14$.

The rain was over after one day. [The averages are never over][^rain]. If they are added up, they pass every bound, for $1 + \frac12 + \frac13 + \cdots$ [is infinite](/read/dev.ana.series.blocks.over-the-edge). So a little rain can cause any amount of averages.

[^rain]: ![rain]
  One day of rain, and the averages of the evenings.

Then the gardener squares the averages before adding them up. Now the sum stays below $1.65$, however long one waits. And the sum of the squares of the rain is $1$. Is this a coincidence, because it rained on one day only? One may distribute the rain over as many days as one likes. Can a careful choice make the squares of the averages add up to a hundred times as much as the squares of the rain?

:::write guess line
Guess: can one reach a hundred times? If not, how far can one get? And how should it rain?
:::

## One evening at a time

Let $a_1, a_2, \dots \ge 0$ be the amounts of rain, and let

$$\alpha_n = \frac{a_1 + a_2 + \cdots + a_n}n$$

be the average in the evening of day $n$. How large can one of these numbers be? The sum $a_1 + \cdots + a_n$ is a sum of products with the list $1, 1, \dots, 1$. So by [the inequality of Cauchy and Schwarz](/read/dev.ana.ineq.rearrangement.wet-receipt) it is at most $\sqrt n\,\sqrt{a_1^2 + \cdots + a_n^2}$, and

$$\alpha_n^2 \le \frac{a_1^2 + \cdots + a_n^2}n .$$

This is a good bound. It cannot be improved, because for rain that is the same on all $n$ days it is an equation. So let us add up these bounds over all evenings. If $A$ is the sum of all the $a_k^2$, then the first $N$ evenings give

$$\alpha_1^2 + \cdots + \alpha_N^2 \le \Bigl(1 + \frac12 + \cdots + \frac1N\Bigr)A .$$

The factor grows beyond every bound, and nothing has been proved about all evenings together.

:::pause
Each single bound cannot be improved. Why can their sum still be much too large?
+++
Because they cannot all be equations at the same time. The bound for the evening $n$ is reached only if it rained the same amount on the first $n$ days. If this were so for every $n$, it would rain the same amount for ever, and then $A$ would be infinite, unless there is no rain at all. For a finite $A$ the rain has to fade, and so most of the bounds lose something.
:::

The factor does not grow fast. After a thousand evenings it is about $7.5$. But it grows, because each evening is bounded as if it were the only one. One has to look at two evenings together.

## Two evenings together

The averages know the rain. Until the evening of day $n$ there have been $n\alpha_n$ litres, and until the evening before $(n - 1)\alpha_{n - 1}$. So

$$a_n = n\alpha_n - (n - 1)\alpha_{n - 1} .$$

For $n = 1$ this is right with $\alpha_0 = 0$. Now compare $\alpha_n^2$ with the product $2\alpha_na_n$. In place of $a_n$ put what we have just found, and then use $2\alpha_n\alpha_{n - 1} \le \alpha_n^2 + \alpha_{n - 1}^2$:

$$\begin{aligned}
\alpha_n^2 - 2\alpha_na_n &= \alpha_n^2 - 2n\alpha_n^2 + 2(n - 1)\alpha_n\alpha_{n - 1} \\
&\le (n - 1)\,\alpha_{n - 1}^2 - n\,\alpha_n^2 .
\end{aligned}$$

What is on the right belongs to a sum in which neighbours cancel. The number $n\alpha_n^2$ is taken away on day $n$ and given back on day $n + 1$. Add up the days from $1$ to $N$, and only $-N\alpha_N^2$ is left. This is at most $0$. So

$$\sum_{n \le N}\alpha_n^2 \;\le\; 2\sum_{n \le N}\alpha_na_n .$$

Now Cauchy and Schwarz may come again, but this time only once, for the whole sum. Let $S$ be the sum of the $\alpha_n^2$ for $n \le N$. Then $S \le 2\sqrt S\sqrt A$. If $S$ is not $0$, divide by $\sqrt S$ and square: $S \le 4A$. This holds for every $N$, with the same $4$. $\blacksquare$

:::atom ana.inequalities-two.hardy-series | Hardy's inequality for a list
Let $p > 1$, let $a_1, a_2, \dots \ge 0$ with a finite sum $\sum a_n^p$, and let $\alpha_n = \frac{a_1 + \cdots + a_n}n$. Then
$$\sum_{n = 1}^\infty\alpha_n^p \;\le\; \Bigl(\frac p{p - 1}\Bigr)^p\sum_{n = 1}^\infty a_n^p ,$$
and no smaller constant is right for all such lists.
:::

For $p = 2$ the constant is $4$, and this is what we have proved. For other exponents [the same steps](/atom/ana.inequalities-two.hardy-series.proof) lead to the goal, with the inequalities of Young and Hölder. For $p = 1$ there is no constant at all, as the first garden shows.

So a hundred times is out of reach, and more than four times too. Let it rain yourself, on eight days. After that it stays dry for ever, and the averages of all the dry evenings are counted.

::live ana-inequalities/own-rain

::drills rain

## How near to four?

On eight days one does not come very far. A computer that improves the rain a little at a time ends at about $2.45$. What does its rain look like? Heavy at first, then less and less, but it fades slowly.

There is a guess for the right way of fading. Apart from the last term $-N\alpha_N^2$, something was lost in the proof in two places. The step $2\alpha_n\alpha_{n - 1} \le \alpha_n^2 + \alpha_{n - 1}^2$ is nearly an equation if the averages change slowly. And Cauchy and Schwarz lose nothing if the averages are proportional to the rain. Take $a_n = \frac1{\sqrt n}$ for the days up to $N$, and no rain afterwards. The sum of the first $n$ amounts is about $2\sqrt n$, so the average is about $\frac2{\sqrt n}$. That is nearly twice the rain, and squares become four times as large.

Let us be exact. Since $\frac1{\sqrt k} \ge 2\bigl(\sqrt{k + 1} - \sqrt k\bigr)$, the first $n$ amounts have at least the sum $2\sqrt{n + 1} - 2$. So for $n \le N$

$$\alpha_n \ge \frac{2\sqrt n - 2}n , \qquad \alpha_n^2 \ge \frac4n\Bigl(1 - \frac1{\sqrt n}\Bigr)^2 \ge \frac4n - \frac8{n\sqrt n} .$$

Let $H_N = 1 + \frac12 + \cdots + \frac1N$. This is the sum of the squares of the rain. The numbers $\frac1{n\sqrt n}$ have a sum of at most $3$, since for $n \ge 2$ each is at most $\int_{n - 1}^nx^{-3/2}\,dx$, and these integrals add up to $2$. Hence the averages up to day $N$ have squares with a sum of at least $4H_N - 24$, and the quotient is at least

$$4 - \frac{24}{H_N} .$$

As $H_N$ grows beyond every bound, the quotient comes as close to $4$ as one likes. So $4$ is the best constant. But $H_N$ grows very slowly, and so does the quotient. For $8$ days of such rain it is about $2.37$, for $100$ days about $2.91$, and for $1000$ days about $3.19$.

:::pause yes
Is there any rain at all, apart from none, for which the squares of the averages add up to exactly four times the finite sum of the squares of the rain?
+++
No. In the comparison of two evenings exactly $(n - 1)(\alpha_n - \alpha_{n - 1})^2$ is lost. If the sums over all days are to be equal, nothing may be lost anywhere. So $\alpha_n = \alpha_{n - 1}$ for all $n \ge 2$, and all averages are the same number. Its squares can have a finite sum only if it is $0$, and then there was no rain.
:::

## Slopes instead of days

A path starts at the height $0$ and has the height $F(x)$ after the way $x$. Its slope $f = F'$ may change from place to place, but continuously. Then $\frac{F(x)}x$ is the average slope up to $x$, and it can be read off [as the slope of a line][^climb]. The slope takes the place of the rain, and the average slope that of the averages.

[^climb]: ![climb]
  The slope of the path at a point, and the average slope up to this point. The second one is the slope of the line from the start.

If one knows that $\int_0^\infty f^2\,dx$ is a finite number $A$, what is known about $F$? Cauchy and Schwarz hold for integrals too, with the same proof: scale both functions so that their squares have the integral $1$, and integrate $uv \le \frac12u^2 + \frac12v^2$. With the constant function $1$ as the partner of $f$, on the way from $0$ to $x$,

$$F(x)^2 = \Bigl(\int_0^x1\cdot f\,dt\Bigr)^2 \le x\int_0^xf^2\,dt .$$

So $F$ grows at most like $\sqrt x$. This is the bound for one evening. The bound for all evenings together has a counterpart, too:

$$\int_0^\infty\Bigl(\frac{F(x)}x\Bigr)^2dx \;\le\; 4\int_0^\infty f(x)^2\,dx .$$

Where neighbours cancelled in the sum, one now uses that [the change of a function is the integral of its slope](/read/dev.ana.integral.fundamental-one.broken-milometer). The function $-\frac{F^2}x$ has the slope $\frac{F^2}{x^2} - \frac{2Ff}x$, by the rule for products. So for $0 < \varepsilon < R$

$$\begin{aligned}
\int_\varepsilon^R\frac{F^2}{x^2}\,dx &= \frac{F(\varepsilon)^2}\varepsilon - \frac{F(R)^2}R + 2\int_\varepsilon^R\frac Fx\,f\,dx \\
&\le \int_0^\varepsilon f^2\,dx + 2\sqrt{\int_\varepsilon^R\frac{F^2}{x^2}\,dx}\;\sqrt A .
\end{aligned}$$

For the first term we have used the bound for $F(\varepsilon)^2$, and the second has been left out, because it only helps. Now let $\varepsilon$ go to $0$. The first integral on the right disappears. If $J$ is what the integral on the left becomes, then $J \le 2\sqrt J\sqrt A$, so $J \le 4A$. This is so for every $R$. $\blacksquare$

This too is a case of [a more general statement](/atom/ana.inequalities-two.hardy), with other exponents and with much rougher slopes. It is about slopes that are nowhere negative, but one may use it for $|f|$, since $|F(x)| \le \int_0^x|f|$.

:::pause
Which path would give equality? Nothing may be lost, so $\frac Fx$ and $f$ would have to be proportional.
+++
From $J = 2\sqrt J\sqrt A$ the factor must be $2$, so $\frac{F(x)}x = 2F'(x)$. Then $\frac F{\sqrt x}$ has the slope $\frac{F'}{\sqrt x} - \frac F{2x\sqrt x} = 0$. So $F(x) = c\sqrt x$ for $x > 0$. But the square of its slope is $\frac{c^2}{4x}$, and this has an infinite integral if $c \ne 0$. Only the level path is left. As with the rain, the best shape is one that is not allowed.
:::

::drills slopes

## Held at both ends

If $F$ is $0$ at the start, one end of the path is fixed. What if the path also comes back to the height $0$ after the way $h$? Then each point may be reached from two sides, and one can choose [the nearer end][^ends].

[^ends]: ![ends]
  From each end the bound grows with the way. Whoever starts from the nearer end never has to go further than half of the way.

:::atom ana.inequalities-two.opial | Opial's inequality
Let $F$ have a continuous slope $f$ on $[0, h]$, where $h > 0$, and let $F(0) = 0$. Then
$$\int_0^h|F f|\,dx \le \frac h2\int_0^hf^2\,dx .$$
If also $F(h) = 0$, then $\frac h4$ may be written in place of $\frac h2$.
:::

Let $y(x) = \int_0^x|f|$. Then $|F| \le y$, and the slope of $y$ is $|f|$. So $|Ff|$ is at most $yy'$, and this is the slope of $\frac12y^2$. Up to a point $a$ we get

$$\int_0^a|Ff|\,dx \le \tfrac12y(a)^2 \le \tfrac a2\int_0^af^2\,dx .$$

The second step is Cauchy and Schwarz with the function $1$, as before. For $a = h$ this is the first claim. For the second take $a = \frac h2$. The other half of the way is treated in the same manner, walking backwards from $h$. In both halves the factor is $\frac h4$, and one may add. $\blacksquare$

A second condition at the other end has halved the constant. There are many inequalities of this kind. In each of them one knows something about a function, its value at some place or its average, and then its slope bounds how large it can be. A famous one is about functions that repeat themselves and have the average $0$. It shows [why the circle holds the largest area](/read/dev.ana.fourier.isoperimetric.always-improve).

## Multiplying instead of adding

At the end back to the garden, with another kind of average. For $a_1, a_2, \dots \ge 0$ with a finite sum let $g_n = \sqrt[n]{a_1a_2\cdots a_n}$ be the geometric mean of the first $n$ numbers. The usual averages of a list with a finite sum can have an infinite sum. Is this so for the geometric means as well?

They are the last step of [the ladder of means](/read/dev.ana.ineq.jensen.same-money-every-month) as the exponent goes down to $0$. Take a large $p$, and use Hardy's inequality for the numbers $a_k^{1/p}$. Their $p$-th powers are the $a_k$ again, so

$$\sum_{n = 1}^\infty\Bigl(\frac{a_1^{1/p} + \cdots + a_n^{1/p}}n\Bigr)^p \le \Bigl(\frac p{p - 1}\Bigr)^p\sum_{n = 1}^\infty a_n .$$

In the brackets on the left, with the power, stands the mean of $a_1, \dots, a_n$ with the exponent $\frac1p$. It is at least the geometric mean $g_n$. (If one of the numbers is $0$, then $g_n = 0$, and this is clear.) So $\sum g_n$ is at most $\bigl(\frac p{p - 1}\bigr)^p\sum a_n$, and this is so for every $p > 1$. For $p = 2, 3, 10, 100$ the constant is $4$, $3.375$, about $2.87$ and about $2.73$. One may take $p$ as large as one likes.

:::pause
Where does $\bigl(\frac p{p - 1}\bigr)^p$ go if $p$ grows?
+++
It is $\frac1{(1 - \frac1p)^p}$. The number $\bigl(1 - \frac1p\bigr)^p$ goes to $\frac1e$, as with [the chance of never winning in a lottery](/read/dev.ana.series.e.the-generous-bank). So the constant goes to $e$, about $2.718$.
:::

:::atom ana.inequalities-two.carleman | Carleman's inequality
Let $a_1, a_2, \dots \ge 0$ have a finite sum and not all be $0$. Then
$$\sum_{n = 1}^\infty\sqrt[n]{a_1a_2\cdots a_n} \;<\; e\sum_{n = 1}^\infty a_n ,$$
and no constant smaller than $e$ is right for all such lists.
:::

We have found this with $\le$ in place of $<$. For the strict sign and for the best constant there is [a proof of its own](/atom/ana.inequalities-two.carleman.proof), which begins by balancing the numbers before it compares the means.

:::recall guess
This was your guess about the rain.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- A good bound for each day can be a bad bound for all days together, if the days cannot all be extreme at the same time.
- Averages of a list have squares whose sum is at most four times the sum of the squares of the list. The proof compares two neighbouring evenings, and then the sum collapses.
- Four is the best constant, but only the list of zeros reaches it. Lists that fade like $\frac1{\sqrt n}$ and stop at a late day come close, very slowly.
- A slope controls a function from a place where the function is known. The integral of the squares of the average slopes is at most four times that of the squares of the slope.
- If the function is known at both ends, start from the nearer one.
:::

## Problems

:::write highest short | The highest point
A path starts at the height $0$, has a continuous slope $f$, and $\int_0^1f^2\,dx = 1$. How high can it be at $x = 1$? For which slopes does it get there?
+++ hint
When is there equality in the inequality of Cauchy and Schwarz?
+++
We have $F(1)^2 \le 1\cdot\int_0^1f^2 = 1$, so the height is at most $1$. The path $F(x) = x$ reaches it. For equality $f$ must be proportional to the function $1$, so constant, and with the height $1$ the constant is $1$. One sees this also directly: if $F(1) = 1$, then $\int_0^1(f - 1)^2 = 1 - 2 + 1 = 0$, and a continuous function whose square has the integral $0$ is $0$ everywhere. So the steady climb is the only one.
:::

:::write rope proof | Between two fixed ends
Let $F(0) = F(h) = 0$, where $h > 0$ and $F$ has a continuous slope $f$. Show that for all $x$ in $[0, h]$
$$F(x)^2 \le \frac{x(h - x)}h\int_0^hf^2\,dt ,$$
and so $F(x)^2 \le \frac h4\int_0^hf^2$. With only one fixed end the factor would be $h$.
+++ hint
Bound $F(x)^2$ from the left and from the right, and divide each time by the length of the way.
+++
For $x = 0$ and $x = h$ both sides are $0$. Let $0 < x < h$. From the left end $F(x)^2 \le x\int_0^xf^2$. From the right end $-F(x) = \int_x^hf$, so $F(x)^2 \le (h - x)\int_x^hf^2$. Divide by $x$ and by $h - x$, and add:

$$F(x)^2\Bigl(\frac1x + \frac1{h - x}\Bigr) \le \int_0^hf^2 .$$

The bracket is $\frac h{x(h - x)}$. This is the first claim. And $x(h - x) \le \frac{h^2}4$, because it is $\frac{h^2}4 - \bigl(x - \frac h2\bigr)^2$.
:::

:::write twice short | Averages of averages
The gardener also takes the averages of the averages, $\beta_n = \frac{\alpha_1 + \cdots + \alpha_n}n$, for amounts of rain whose squares have a finite sum. Give a bound for the factor by which the sum of the squares has grown now. For one day of rain, which of the $\beta_n$ are larger than $\frac2n$?
+++ hint
The list $\alpha_1, \alpha_2, \dots$ is a list like any other.
+++
The squares of the $\alpha_n$ have a finite sum, at most four times that of the $a_n^2$. So the inequality may be used for them, and the squares of the $\beta_n$ have a sum of at most $4\cdot4 = 16$ times that of the $a_n^2$.

For one day of rain with the amount $1$ we have $\alpha_n = \frac1n$ and $\beta_n = \frac1n\bigl(1 + \frac12 + \cdots + \frac1n\bigr)$. The bracket is $1$, $1.5$, $\frac{11}6$ for the first three days, and $\frac{25}{12} > 2$ on the fourth. After that it only grows. So these are the $\beta_n$ with $n \ge 4$.
:::

:::write table proof | A table without end
Let $a_1, a_2, \dots \ge 0$, and let $A = \sum a_n^2$ be finite. In row $m$ and column $n$ of a table stands the number $\frac{a_ma_n}{\max(m, n)}$. Show that all the numbers of the table together have a finite sum, and that it is at most $4A$.
+++ hint
First add up only the places with $m \le n$.
+++
All numbers are at least $0$, so the order of adding does not matter. In column $n$ the places with $m \le n$ have the sum

$$\sum_{m \le n}\frac{a_ma_n}n = a_n\alpha_n .$$

The table is symmetric. So the places with $m \ge n$ give the same in total, and only the diagonal has been counted twice. The sum of the first $N$ rows and columns is therefore at most

$$2\sum_{n \le N}a_n\alpha_n \le 2\sqrt A\,\sqrt{\sum_{n \le N}\alpha_n^2} \le 2\sqrt A\cdot2\sqrt A = 4A ,$$

by Cauchy and Schwarz and Hardy's inequality. The bound does not depend on $N$, so it holds for the whole table.
:::
