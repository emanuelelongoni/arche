---
id: dev.ana.series.e.the-generous-bank
title: What is $e$?
status: draft
commission: the reading "what-e" of the inquiry "series" in docs/proposals/levels, written in the lane "analysis" of docs/commissions/first-readings/README.md
checks: dev.ana.series.e.the-generous-bank/checks/
mathematics: dev.ana.series.e.the-generous-bank/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

A very generous bank pays a hundred per cent interest a year. You bring one coin, and after a year you have two.

Another bank pays the same hundred per cent, but in two halves: fifty per cent after six months, and fifty per cent at the end of the year. The second time you also get interest on the interest. So the coin becomes $1.5 \cdot 1.5 = 2.25$.

A third bank pays a twelfth every month. That makes $\left(1 + \frac1{12}\right)^{12} = 2.61\dots$ A fourth pays every day, $365$ times, and there you have $2.71\dots$ in the end.

:::write guess line
And if a bank pays every second, or a thousand times in every second? Can one become as rich as one likes in this way? Guess in one line.
:::

## Paid one more time

Let the hundred per cent be paid in $n$ equal parts, after equal times. Then the coin is multiplied $n$ times by $1 + \frac1n$. So we want to know what happens to

$$x_n = \left(1 + \frac1n\right)^n .$$

Two things pull against each other here. The factor comes closer and closer to $1$, and there are more and more factors.

First: is it always better if the bank pays in more parts? Suppose that it pays $n$ times. Put in one more date, on which nothing is paid. Your coin is then multiplied by $n$ factors $1 + \frac1n$ and by one factor $1$. This changes nothing.

$$\underbrace{\left(1 + \tfrac1n\right)\left(1 + \tfrac1n\right) \cdots \left(1 + \tfrac1n\right)}_{n} \cdot 1$$

:::pause
Now there are $n + 1$ factors. What is their mean? What happens to the product if you replace every factor by the mean?
+++
The sum of the factors is $n + 1 + 1$, so the mean is $\frac{n + 2}{n + 1} = 1 + \frac1{n + 1}$. This is exactly the factor of a bank that pays $n + 1$ times. And if one makes positive numbers equal that are not equal yet, without changing their sum, [their product grows][^means]. So $x_n < x_{n + 1}$.
:::

[^means]: [The inequality of the means.](/atom/ana.ineq.amgm) The product of $n$ numbers that are not negative is at most the $n$th power of their mean, and equal to it only if all the numbers are equal.

So it is always better if the same hundred per cent is paid in more equal parts. Is there a ceiling? Take one factor more,

$$y_n = \left(1 + \frac1n\right)^{n + 1} .$$

This is more than $x_n$. And here the same thought goes the other way. Look at $\frac1{y_n} = \left(\frac n{n + 1}\right)^{n + 1}$, a product of $n + 1$ equal factors. Put a factor $1$ to them. The sum of the $n + 2$ factors is $n + 1$, so the mean is $\frac{n + 1}{n + 2}$, and

$$\frac1{y_n} < \left(\frac{n + 1}{n + 2}\right)^{n + 2} = \frac1{y_{n + 1}} .$$

So the $y_n$ fall. And every $x_n$ is smaller than every $y_m$: if $N$ is the larger one of $n$ and $m$, then $x_n \le x_N < y_N \le y_m$. So the $x_n$ rise and stay below $y_1 = 4$, and [they have a limit][^rise]. And because $y_n - x_n = \frac{x_n}n < \frac4n$, the $y_n$ have the same one.

[^rise]: [A rising sequence under a ceiling settles.](/read/dev.ana.line.supremum.the-missing-border)

:::atom ana.series.compound-interest | The bank that pays at every moment
The numbers $\left(1 + \frac1n\right)^n$ rise, the numbers $\left(1 + \frac1n\right)^{n + 1}$ fall, and both have the same limit. This limit is called $e$.
:::

So nobody becomes as rich as they like in this way. With $n$ equal payments one always stays below $e$, and for a large $n$ one comes as close to it as one likes. This is what we mean if we say: whoever is paid at every moment has $e$ coins after a year. But how much is that? From the monthly bank we only know that $e$ lies between $\left(\frac{13}{12}\right)^{12} = 2.61\dots$ and $\left(\frac{13}{12}\right)^{13} = 2.83\dots$

::drills bank

::live ana-series/pay-dates

## The interest and its interest

Let us sort your money at the end of the year by where it comes from. There is the coin itself. There is the interest that *the coin* has brought. There is the interest that *this interest* has brought, and so on. How much is in each heap?

Every part of the third heap has a story. At one payment the coin brought interest, and at a later one this interest brought the part. So it belongs to two of the $n$ payments. There are $\binom n2$ ways to choose two, and each of them gives $\frac1n \cdot \frac1n$. In the same way we find all heaps. To every choice of $k$ payments belongs exactly one story, because the payments come one after the other. We count the heaps from $k = 0$, the coin itself:

$$x_n = \sum_{k = 0}^n \binom nk \frac1{n^k} .$$

(This is the [binomial theorem][^binom], read by a bank.)

[^binom]: In the product of $n$ brackets $\left(1 + \frac1n\right)$ one takes the $\frac1n$ out of $k$ brackets and the $1$ out of the others.

:::pause
How large is the heap $\binom nk \frac1{n^k}$ if $n$ is very large and $k$ stays the same? Begin with $k = 2$ and $k = 3$.
+++
For $k = 2$ it is $\frac{n(n - 1)}{2n^2} = \frac12\left(1 - \frac1n\right)$, and this goes to $\frac12$. For $k = 3$ it is $\frac16\left(1 - \frac1n\right)\left(1 - \frac2n\right)$, and this goes to $\frac16$. In general, for $k \le n$,
$$\binom nk\frac1{n^k} = \frac1{k!}\left(1 - \frac1n\right)\left(1 - \frac2n\right) \cdots \left(1 - \frac{k - 1}n\right) .$$
(For $k = 0$ and $k = 1$ no bracket stands there, and the heap is $1$. Here $0! = 1$.) This is never more than $\frac1{k!}$, and it goes to $\frac1{k!}$.
:::

So it looks as if $e$ were [the sum of all $\frac1{k!}$][^heap]. But be careful. We have taken the limit in every heap, and the number of heaps grows with $n$. [This can go wrong][^wrong]. So let us be exact. Write $s_m = 1 + \frac1{1!} + \frac1{2!} + \cdots + \frac1{m!}$.

[^heap]: ![heap]
  What the first six heaps go to. At the bottom the coin, on it its interest, on this the interest on the interest, and so on. All the higher heaps together would be thinner than the lines.

[^wrong]: Divide one coin into $n$ equal parts. If $n$ grows, the first part goes to $0$, and so does the second, and every part with a fixed number. But together they are always one coin.

*Not more.* No heap is larger than $\frac1{k!}$. So $x_n \le s_n$. And because $k! \ge 2^{k - 1}$ for $k \ge 1$, all $s_m$ stay below $1 + 1 + \frac12 + \frac14 + \frac18 + \cdots = 3$. So the sum of all $\frac1{k!}$ [has a value][^value] $s$, and $x_n \le s \le 3$.

[^value]: [Below a bound there is a value](/read/dev.ana.series.blocks.over-the-edge), if no term is negative.

*Not less.* Hold a number $m$ fixed and look only at the heaps up to $k = m$. They are finitely many, so together they go to $s_m$. The other heaps are not negative. So for every number below $s_m$, all late $x_n$ are larger than it. Hence $e \ge s_m$. This holds for every $m$, and so $e \ge s$. Together with $x_n \le s$ we have $e = s$.

:::atom ana.series.e-limit | The same number
$$e = 1 + \frac1{1!} + \frac1{2!} + \frac1{3!} + \frac1{4!} + \cdots$$
:::

And if we had not known that the $x_n$ have a limit, we would know it now, and without the means: no $x_n$ is more than $s$, and for every number below $s$ all late $x_n$ are larger than it. One can also compare neighbours by division, and use the [inequality of Bernoulli][^bernoulli].

[^bernoulli]: $(1 + x)^n \ge 1 + nx$ for $x \ge -1$ and $n = 1, 2, 3, \dots$ [This proof](/atom/ana.series.compound-interest.proof-by-bernoulli) needs no picture and no idea, only a calculation.

::drills heaps

## How little is missing

The two descriptions of $e$ are not equally good if one wants to calculate. The bank that pays a thousand times comes to $2.7169\dots$ Only the first two digits after the point are right. And the sum? After the term $\frac1{m!}$ we divide first by $m + 1$, and then at every step by more. So for $m \ge 1$, what is missing after the term $\frac1{m!}$ is

$$\begin{aligned}\frac1{(m + 1)!} &+ \frac1{(m + 2)!} + \cdots \\ &< \frac1{m!}\left(\frac1{m + 1} + \frac1{(m + 1)^2} + \cdots\right) \\ &= \frac1{m!} \cdot \frac1m .\end{aligned}$$

So after the term $\frac1{10!}$ less than $\frac1{36\,000\,000}$ is missing. Eleven terms give $2.7182818\dots$, and what is missing changes none of these digits.

And here lies more than a comfort for people who calculate. Suppose that $e$ were a fraction, $e = \frac pq$, with positive whole numbers $p$ and $q$. Multiply everything by $q!$. Then $q!\,e = (q - 1)!\,p$ is a whole number. The first terms, up to $\frac{q!}{q!}$, are whole numbers as well.

:::pause
Finish the thought. What is left over?
+++
What is left over is $q!$ times what is missing after the term $\frac1{q!}$. As a difference of two whole numbers it is a whole number. But it is larger than $0$ and smaller than $\frac1q \le 1$. There is no such whole number.
:::

:::atom nt.approx.e | Not a fraction
The number $e$ is irrational.
:::

It is not the speed alone with which the sums come to $e$ that decides. The denominators grow too, and what is missing must be small *even after it has been multiplied by the denominator*, and by one that the supposed fraction has too. The sums can be written with the denominator $m!$. Take any fixed fraction. In the end the sums come closer to $e$ than fractions with such denominators can come to that fraction, if they are not equal to it.

::proofs three-ways

::drills missing

::live ana-series/your-fraction

:::write other proof | Other numbers, the same proof
1. Take $1 - \frac1{1!} + \frac1{2!} - \frac1{3!} + \cdots$ Show that it is not a fraction.
2. In the sum of all $\frac1{k!}$ strike out as many terms as you like, but let infinitely many stay. Is what is left ever a fraction?
3. Try the proof on $\frac12 + \frac14 + \frac18 + \cdots$, and multiply by $2^m$ in the place of $q!$. The value is $1$, so something must fail. What?
4. Let a clever person write the digits $0$ and $1$ after the point, with a $1$ at the places $1, 2, 6, 24, 120, \dots$, the factorials, and a $0$ everywhere else. Why is [this number][^liouville] not a fraction?
+++ hint
In the first part the rest lies between $0$ and its first term, in one direction or the other. In the last part multiply by a power of $10$, and by the denominator of the supposed fraction.
+++
1. The sum has a value, because the sizes of its terms have a finite sum. Suppose that it is $\frac pq$ with $q \ge 1$, and multiply by $q!$. The terms up to the place $q$ become whole numbers, some of them negative. The rest is, except for the sign, $\frac1{q + 1} - \frac1{(q + 1)(q + 2)} + \cdots$ Here the signs change and the sizes fall, so it is more than $0$ and at most $\frac1{q + 1} < 1$. No whole number lies there.
2. Never. Suppose that it is $\frac pq$, and cut at the place $q$, whether the term $\frac1{q!}$ has been struck out or not. What comes after this place is at most what it was before, so it is still less than $\frac1{q!} \cdot \frac1q$. And it is more than $0$, because infinitely many terms stay. So the old proof goes through.
3. After $m$ terms the common denominator is $2^m$, and $\frac1{2^m}$ is missing. The product is exactly $1$, a whole number. The rest is not small enough: multiplied by the denominator, it does not fall below $1$.
4. Suppose that the number is $\frac pq$. Take a $k \ge 2$ with $10^{k!} > q$, and multiply by $q \cdot 10^{k!}$. The number itself and the digits up to the place $k!$ give whole numbers. The rest begins at the place $(k + 1)!$. It is at most $\frac{1.111\dots}{10^{(k + 1)!}}$, and so smaller than $\frac2{10^{(k + 1)!}}$. After the multiplication it is more than $0$ and less than $\frac{2q}{10^{(k + 1)! - k!}} = \frac{2q}{10^{k \cdot k!}}$. This is less than $1$, because $10^{k \cdot k!} \ge 10^{2 \cdot k!} > q \cdot 10^{k!} > 2q$. No whole number lies there.
:::

[^liouville]: Joseph Liouville [wrote down numbers of this kind](https://www.numdam.org/item/JMPA_1851_1_16__133_0/) in the nineteenth century. The number here is not even a root of a polynomial with whole coefficients (positive or negative, not all $0$). Numbers of this kind were among the first of which this was known.

## Other rates of interest

Let the bank pay not $1$ but $x$ in a year, say $x = \frac12$ for fifty per cent. If it is paid in $n$ equal parts, the coin becomes $\left(1 + \frac xn\right)^n$. For a positive fraction $x = \frac pq$ we can choose the number of payments as $n = p\,m$. Then $\frac xn = \frac1{qm}$, and

$$\left(1 + \frac xn\right)^n = \left(1 + \frac1{qm}\right)^{pm} = \left(\left(1 + \frac1{qm}\right)^{qm}\right)^{\frac pq} \longrightarrow\ e^{\frac pq} .$$

Here $n$ runs only through the multiples of $p$. But for $x > 0$ it is again always better to be paid in more equal parts, by the same thought with the means. So the numbers $\left(1 + \frac xn\right)^n$ rise, and all of them together go where the multiples of $p$ go. So $e$ knows all other rates of interest. (The limit is $e^x$ [for every real number $x$][^all].) And one payment, $1 + x$, gives less than payments at every moment. That $1 + x < e^x$ [is true for negative $x$ as well][^tangent]. It is a small inequality, and one of the most useful of all.

[^all]: Also for negative ones, where the bank takes. (If $n > |x|$, the factor $1 + \frac xn$ is positive.) The heap number $k$ gets a factor $x^k$ and goes to $\frac{x^k}{k!}$. Its size is never more than $\frac{|x|^k}{k!}$, and these numbers have a finite sum. So nothing gets lost, and the limit is $1 + x + \frac{x^2}{2!} + \frac{x^3}{3!} + \cdots$ [The proof](/atom/ana.exchange.eg-exponential) works for complex numbers, too. That this is the power $e^x$ for every real $x$ is taken for granted here.

[^tangent]: [A proof for all $x$ at once](/atom/ana.ineq.exponential-tangent) uses the slope of $e^x$. For $x > -1$ the first problem at the end does it with the heaps. For $x \le -1$ the left side is not positive, but $e^x$ is.

:::atom ana.ineq.exponential-tangent | One payment and all the payments
For every real number $x$ we have $1 + x \le e^x$, with equality only for $x = 0$.
:::

::drills rates

:::recall guess
No. In however many equal parts the bank pays its hundred per cent, the coin always becomes less than $e = 2.71828\dots$ coins. The heaps from interest on interest on interest become small too quickly.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- $e$ is what becomes of $1$ in a year if it brings interest of a hundred per cent, paid at every moment. This means: it is the limit for more and more equal payments.
- Among positive factors with the same number and the same sum, equal ones give the largest product. So it is better to pay the same rate in more equal parts.
- Sorted into the coin, its interest, the interest on the interest and so on, $e$ is the sum of all $\frac1{k!}$.
- Whoever takes a limit in every term must see to it that nothing gets lost in the many terms.
- After the term $\frac1{q!}$ of this sum something is missing, but so little that it stays below $1$ even if one multiplies it by $q!$. So $e$ is not a fraction.
- $1 + x \le e^x$ for every real number $x$.
:::

## Problems

:::write back proof | The way back
At the beginning we compared products, and at the end we arrived at $1 + x \le e^x$. Now go back. Let $a_1, \dots, a_n$ be positive numbers with the mean $A$.

1. Put $x = \frac{a_1}A - 1$ into $1 + x \le e^x$. Then do it for $a_2, \dots, a_n$ as well, and multiply all the inequalities. What do you get?
2. When does equality hold?
3. Have we proved anything, or have we only run in a circle? Can you show $1 + x \le e^x$ for $x > -1$ with the heaps alone?
+++ hint
What is the sum of all exponents? In the third part put $x = -t$ and compare the heaps of $e^t$ with a geometric sum.
+++
1. We get $\frac{a_1}A \le e^{a_1/A - 1}$, and the same for the others. The left sides are positive, so we may multiply. On the left stands $\frac{a_1a_2 \cdots a_n}{A^n}$. On the right the exponents add up to $\frac{nA}A - n = 0$, so there stands $e^0 = 1$. Hence $a_1a_2 \cdots a_n \le A^n$. This is the inequality of the means for positive numbers. (If one of the numbers is $0$ and none is negative, the product is $0$, and there is nothing to prove.)
2. Only if equality holds in each of the $n$ inequalities, so if all $\frac{a_i}A - 1$ are $0$. Then all the numbers are equal to $A$. And if they are, both sides are $A^n$.
3. If the only reason for $1 + x \le e^x$ were the inequality of the means, it would be a circle. But the heaps give it without the means. For we could find the limit from the heaps alone, and the rule $e^{-t} = \frac1{e^t}$ does not come from the means either. For $x = 0$ both sides are $1$. The first two heaps of $e^x$ are $1 + x$, and for $x > 0$ the others are positive. For $x = -t$ with $0 < t < 1$ we have $e^t = 1 + t + \frac{t^2}{2!} + \cdots < 1 + t + t^2 + \cdots = \frac1{1 - t}$, and turned over $1 - t < \frac1{e^t} = e^{-t}$. We need no other $x$, because $\frac{a_i}A - 1$ is always larger than $-1$. So the way back is a real proof.
:::

:::write lottery proof | One win in a million
A lottery has $n$ tickets, with $n \ge 2$. Every week you buy one of them, and then one of the $n$ is drawn. Each has the same chance, whatever has happened in all the other weeks. You play for $n$ weeks.

1. How likely is it that you never win? To which number does this go if $n$ grows? Does it come from below or from above?
2. How likely is it that you win exactly once? Compare it with the first answer.
3. Let $k$ stay the same. To which number does the chance to win exactly $k$ times go? What do all these limits add up to?
+++ hint
$1 - \frac1n = \frac{n - 1}n$. Turn the fraction over, and look for the $x_n$ and the $y_n$ of the first section.
+++
1. The chance is $\left(1 - \frac1n\right)^n$. Turned over, this is $\left(\frac n{n - 1}\right)^n = \left(1 + \frac1{n - 1}\right)^n = y_{n - 1}$. The $y_n$ fall to $e$, so the chance rises to [$\frac1e = 0.3678\dots$][^hats] It is always less than $\frac1e$.
2. The win can come in any of the $n$ weeks. So the chance is $n \cdot \frac1n\left(1 - \frac1n\right)^{n - 1} = \left(\frac{n - 1}n\right)^{n - 1} = \frac1{x_{n - 1}}$. This falls to $\frac1e$. So to win exactly once is $\frac n{n - 1}$ times as likely as never to win. For a large $n$ this is only a little more, and both chances have the same limit.
3. Let $n \ge k$. There are $\binom nk$ ways to choose the weeks in which you win. So the chance is $\binom nk\frac1{n^k}\left(1 - \frac1n\right)^{n - k}$. On the left we recognise a heap of the bank, which goes to $\frac1{k!}$. On the right stands $\left(1 - \frac1n\right)^n$, which goes to $\frac1e$, divided by $\left(1 - \frac1n\right)^k$, which goes to $1$. So the limit is $\frac1{k!} \cdot \frac1e$. Together, for $k = 0, 1, 2, \dots$, this gives $e \cdot \frac1e = 1$. Nothing has been lost.
:::

[^hats]: The same $\frac1e$ is the limit of the chance that at a party [nobody gets their own hat back](/read/dev.comb.tally.exactly.what-overlaps), if more and more guests come and every way to give back the hats is equally likely.
