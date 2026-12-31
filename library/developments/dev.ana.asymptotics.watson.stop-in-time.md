---
id: dev.ana.asymptotics.watson.stop-in-time
title: Can a series that converges nowhere calculate a number?
status: draft
commission: the reading "when-to-stop" of the inquiry "large-parameter" in docs/proposals/levels
checks: dev.ana.asymptotics.watson.stop-in-time/checks/
mathematics: dev.ana.asymptotics.watson.stop-in-time/mathematics.yaml
assumes: []
raised: 2026-12-30
mathematics-changed: yes
---

What is
$$1 - 1 + 2 - 6 + 24 - 120 + 720 - \cdots ,$$
the sum of all factorials with changing signs? The partial sums are $1, 0, 2, -4, 20, -100, 620$. This does not look like a number. Leonhard Euler asked the question in earnest, in a paper of 1760, and answered: about $0.5963$.

Leave that aside for a moment, and give each term a power of ten:
$$\frac1{10} - \frac1{10^2} + \frac{2}{10^3} - \frac6{10^4} + \frac{24}{10^5} - \cdots$$
The partial sums are $0.1,\ 0.09,$ $0.092,\ 0.0914,\ 0.09164,\ 0.09152,\ \dots$ This looks much better.

:::write guess line
How many terms would you add to get the best value? What will happen after a hundred terms?
:::

## Where the series comes from

Both sums belong to one function,
$$F(\lambda) = \int_0^\infty\frac{e^{-\lambda t}}{1 + t}\,dt \qquad (\lambda > 0) .$$
For large $\lambda$ only small $t$ count, and there $\frac1{1 + t} = 1 - t + t^2 - \cdots$. As $\int_0^\infty t^ke^{-\lambda t}\,dt = \frac{k!}{\lambda^{k + 1}}$, [integrating term by term][^watson] gives the series
$$\frac1\lambda - \frac1{\lambda^2} + \frac2{\lambda^3} - \frac6{\lambda^4} + \cdots + (-1)^k\frac{k!}{\lambda^{k + 1}} + \cdots$$
With $\lambda = 10$ this is our second sum, and with $\lambda = 1$ the first one.

[^watson]: That this is an asymptotic expansion for large $\lambda$ is Watson's lemma. [What if the highest point stands at the edge?](/read/dev.ana.asymptotics.edge.just-past-the-border)

:::pause nowhere
For which $\lambda > 0$ does this series converge? Look at the quotient of two neighbouring terms.
+++
For none. The size of the terms is multiplied by $\frac{k + 1}\lambda$ from one to the next. As soon as $k + 1 > \lambda$, they grow, and from then on without bound. If the partial sums tended to a number $S$, the terms, as differences of neighbouring sums, would tend to $S - S = 0$.
:::

For $\lambda = 10$ the terms fall at first. The eleventh is as large as the tenth, and then they grow. After forty terms the partial sum is about $-1\,625\,000$.

So the series cannot be *equal* to $F(10)$ in the usual sense. What are its first sums, then? We need to know the error.

## The error, exactly

:::write remainder proof | What is left after $N$ terms
Start from the finite sum $\frac1{1 + t} = 1 - t + \cdots + (-1)^{N - 1}t^{N - 1} + (-1)^N\frac{t^N}{1 + t}$, and show for the sum $S_N$ of the first $N$ terms:
$$F(\lambda) - S_N = (-1)^N\int_0^\infty\frac{t^N}{1 + t}\,e^{-\lambda t}\,dt .$$
How large can this be at most, and on which side of $S_N$ does $F(\lambda)$ lie?
+++ hint
To check the finite sum, multiply by $1 + t$.
+++
If one multiplies the right side of the finite sum by $1 + t$, all powers cancel except $1$. Multiply by $e^{-\lambda t}$ and integrate from $0$ to $\infty$. The powers give $S_N$, and the last term gives the remainder.

As $0 < \frac1{1 + t} < 1$ for $t > 0$, the integral lies between $0$ and $\int_0^\infty t^Ne^{-\lambda t}\,dt = \frac{N!}{\lambda^{N + 1}}$. So *the error is smaller than the first term left out*, and it has the sign of this term. The value $F(\lambda)$ lies between $S_N$ and $S_{N + 1}$, for every $N$.
:::

So every pair of neighbouring sums is a pair of bounds. For $\lambda = 10$ this gives $0.091545 < S_{10} < F(10) < S_{11} < 0.091582$. In fact $F(10) = 0.0915633\dots$, [as another calculation shows][^digits].

[^digits]: We have $F(\lambda) = \int_0^\infty\frac{e^{-s}}{\lambda + s}\,ds$. Integrate from $0$ to $40$ by Simpson's rule with $400\,000$ steps of the length $10^{-4}$. The part beyond $40$ is at most $e^{-40}$. For $\lambda \ge 1$ the fourth derivative has at most the size $1 + 4 + 12 + 24 + 24 = 65$, so the error of the rule is at most $\frac{40}{180} \cdot 10^{-16} \cdot 65 < 1.5 \cdot 10^{-15}$. We calculated with $25$ digits. This gives $F(1) = 0.596347362323\dots$, $F(10) = 0.091563333939\dots$ and $F(20) = 0.047718545496\dots$

::live ana-large/stop

:::recall guess
This was your guess about how many terms to add. Compare:
:::

For $\lambda = 10$ add ten terms. The bound for the error is the first term left out. It is smallest, and the same, after nine and after ten terms. [The error itself][^ten] is smallest after ten terms and nowhere else. After that each further term makes the result worse. After a hundred terms the sum is about $-8.5 \cdot 10^{55}$.

[^ten]: Let $\lambda = m$ be a whole number and $e_N = |F(m) - S_N|$, the integral above. Then $e_N - 2e_{N + 1} + e_{N + 2} = \int_0^\infty\frac{t^N(t - 1)^2}{1 + t}e^{-mt}\,dt > 0$. So the steps from $e_N$ to $e_{N + 1}$ increase with $N$. The terms with $k = m - 1$ and $k = m$ have the same size and opposite signs. So $S_{m - 1} = S_{m + 1}$ and $e_{m - 1} = e_{m + 1}$. Hence the errors fall up to $N = m$ and rise after it.

## How good is the best stop?

Let $\lambda = N$ be a whole number. The smallest term is $\frac{N!}{N^{N + 1}}$. By Stirling's formula this is about
$$\frac{\sqrt{2\pi N}\,N^Ne^{-N}}{N^{N + 1}} = \sqrt{\frac{2\pi}N}\,e^{-N} .$$

So the error at the best place is *exponentially small* for large whole $\lambda$.

| $\lambda$ | smallest term | error of $S_\lambda$ |
|---|---|---|
| $5$ | $0.0077$ | $0.0037$ |
| $10$ | $0.000036$ | $0.000018$ |
| $20$ | $1.2 \cdot 10^{-9}$ | $0.6 \cdot 10^{-9}$ |

:::pause compare
Two series, each for its own number. One converges, but slowly: $1 - \frac12 + \frac13 - \cdots$ for $\ln 2$. The other diverges, but after twenty terms its error is below $10^{-9}$: the one for $F(20)$, as in the last row of the table. Which of the two gives its number up to an error of $10^{-8}$ with less work?
+++
The divergent one. For $\ln 2$ integrate the finite sum for $\frac1{1 + t}$ from $0$ to $1$. After $n$ terms the error has the size $\int_0^1\frac{t^n}{1 + t}\,dt$, and this lies between $\frac1{2(n + 1)}$ and $\frac1{n + 1}$. So with fewer than $49\,999\,999$ terms the error is larger than $10^{-8}$. Convergence alone promises that *some* number of terms is enough. It does not say how many.
:::

But the divergent series has a price. *For a given $\lambda$ its partial sums [have a best accuracy][^best]*, and adding more terms does not lead beyond it. If you need more, you need a larger $\lambda$, or you must do something else with the terms. The next part shows an example.

[^best]: For whole $\lambda$ we have seen it. For every $\lambda > 0$ it follows from the problem "Two errors share a term" below.

:::atom ana.asymptotics.expansion | Asymptotic expansion
Let $\alpha_0 < \alpha_1 < \cdots$. One writes $F(\lambda) \sim \sum_{k \ge 0}c_k\lambda^{-\alpha_k}$ for $\lambda \to \infty$ if for every $N$ there are $C$ and $\Lambda$ with
$$\Bigl|F(\lambda) - \sum_{k < N}c_k\lambda^{-\alpha_k}\Bigr| \le C\lambda^{-\alpha_N} \qquad\text{for all } \lambda \ge \Lambda .$$
The series need not converge.
:::

Look at the order of the choices. *First $N$ is fixed, then $\lambda$ grows.* For convergence it is the other way round: $\lambda$ is fixed, and $N$ grows. The second promise does not follow from the first, and $C$ may depend on $N$ as badly as it likes.

::drills stop

## Half of the last term

In the table the error is about *half* of the smallest term. Is this an accident?

:::write half proof | Why one half
Let $\lambda = N$. The size of the error is $\int_0^\infty\frac1{1 + t}\,\bigl(te^{-t}\bigr)^N\,dt$. Which place wins for large $N$? Conclude that the size of the error, divided by the size of the first term left out, tends to $\frac12$.
+++ hint
Where is $te^{-t}$ largest? The size of the first term left out is the same integral without the factor $\frac1{1 + t}$.
+++
The function $te^{-t}$ has its highest point at $t = 1$. By [Laplace's method](/read/dev.ana.asymptotics.laplace.copy-of-a-copy) an integral $\int g(t)(te^{-t})^N\,dt$, divided by the one with $g = 1$, tends to $g(1)$, if $g$ is measurable and bounded, and continuous on $[\frac12, 2]$. For on this interval one can use the method, and we have seen for $n!$ that the parts with $t \le \frac12$ and $t \ge 2$ do not count. Here $g(t) = \frac1{1 + t}$, so $g(1) = \frac12$.
:::

So one can do better without any more terms: *add the next term with half its weight*. For $\lambda = 10$ this gives $0.09156378$, and the error falls from $18$ to $0.4$ millionths. For $\lambda = 20$ the result and $F(20)$ both round to $0.04771854550$ at eleven places.

With such thoughts, carried further, Euler could get a value even for $\lambda = 1$, where already the first terms are as large as the result. His number $0.5963$ is $F(1) = \int_0^\infty\frac{e^{-t}}{1 + t}\,dt = 0.59634\dots$, rounded. How one may give a value to a divergent series is [a question of its own][^summing]. Here we did something simpler. We asked what its first sums are good for.

[^summing]: There one takes averages of the partial sums, or lets the terms fade. [How far can a divergent series be summed?](/read/dev.ana.tauberian.methods.doubling-for-ever)

::drills half

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- An asymptotic series promises: with $N$ terms the error is at most of the size of the first power left out, for large $\lambda$. It does not promise to converge.
- For the series with $k!$ stop near the smallest term. For large whole $\lambda$ the error there is about $\sqrt{\frac\pi{2\lambda}}\,e^{-\lambda}$, and further terms spoil it.
- For this series and a fixed $\lambda$ the partial sums have a best accuracy. For a fixed number of terms the error falls as $\lambda$ grows. An average of two sums can be better than each of them.
- If the terms change their signs and the remainder has the sign of the next term, the truth lies between two neighbouring sums.
:::

## Problems

:::write pairs proof | Two errors share a term
Let $e_N = |F(\lambda) - S_N|$ be the error after $N$ terms. Show that $e_N + e_{N + 1} = \frac{N!}{\lambda^{N + 1}}$. Conclude that no stop can give an error much smaller than half of the smallest term twice in a row.
+++ hint
What is $\frac{t^N}{1 + t} + \frac{t^{N + 1}}{1 + t}$?
+++
The sum is $t^N$. Integrate it against $e^{-\lambda t}$. So the two errors add up to the term that lies between the two sums, as one also sees from the picture: the truth cuts the step from $S_N$ to $S_{N + 1}$ into two pieces. At least one of the two errors is at least half of the term, and every term is at least as large as the smallest one.

Take the same equation for $N + 1$ and subtract. Then $e_{N + 2} - e_N = \frac{(N + 1)!}{\lambda^{N + 2}} - \frac{N!}{\lambda^{N + 1}}$, and for $N + 1 \ge \lambda$ this is not negative. So from there on the errors do not fall any more, if one looks only at the even $N$ or only at the odd ones. Hence for every $\lambda$ the smallest error is among finitely many of them.
:::

:::write squares proof | Only even powers
Let $H(\lambda) = \int_0^\infty\frac{e^{-\lambda t}}{1 + t^2}\,dt$. Find its expansion with a bound for the error. Where should one stop to make this bound as small as possible, and about how small is it then?
+++ hint
Use the finite sum for $\frac1{1 + s}$ with $s = t^2$.
+++
As before
$$H(\lambda) = \sum_{k < N}(-1)^k\frac{(2k)!}{\lambda^{2k + 1}} + R_N, \qquad |R_N| \le \frac{(2N)!}{\lambda^{2N + 1}} .$$
From the term $k$ to the term $k + 1$ the size is multiplied by $\frac{(2k + 1)(2k + 2)}{\lambda^2}$. Let $k$ be the first number for which this is at least $1$. Then the term $k$ is the smallest one (if the factor is exactly $1$, the next is equally small), and one stops before it. The distance between $2k$ and $\lambda$ stays bounded, so by Stirling's formula this term is $\frac{(2k)!}{\lambda^{2k + 1}} \sim \sqrt{\frac{2\pi}\lambda}\,e^{-\lambda}$, as small as before. It takes only about half as many terms.

This is the best place for the *bound*. The error itself can be a little smaller one step later. For $\lambda = 3$ the factors are $\frac29$ and $\frac{12}9$, so the bound is smallest after one term. But $H(3) = 0.29196$, rounded, and after one term the sum is $\frac13$, after two $\frac7{27} = 0.259\dots$ The second is nearer.
:::

:::write tail proof | The tail of the bell curve
Let $Q(3)$ be the area to the right of $3$ under $e^{-t^2/2}$. The number $e^{9/2}Q(3)$ belongs to the divergent series $\frac13 - \frac1{27} + \frac3{243} - \frac{15}{2187} + \cdots$. The $k$th term, counted from $0$, has the size $\frac{1 \cdot 3 \cdots (2k - 1)}{3^{2k + 1}}$, and [the truth lies between any two neighbouring sums][^parts]. Which are the best bounds that this gives? Which value would you give?
+++ hint
By which factor does the size change from the term $k$ to the term $k + 1$?
+++
The factor is $\frac{2k + 1}9$. It is less than $1$ for $k < 4$ and exactly $1$ for $k = 4$. So the terms with $k = 4$ and $k = 5$ are the smallest, both of the size $\frac{105}{19683} = \frac{35}{6561} \approx 0.00533$. The sums after $4$, $5$ and $6$ terms are $\frac{220}{729}$, $\frac{2015}{6561}$ and again $\frac{220}{729}$. So
$$0.30178 < \tfrac{220}{729} < e^{9/2}Q(3) < \tfrac{2015}{6561} < 0.30712 .$$
With the last term at half weight one gets $\frac{3995}{13122} \approx 0.30445$, and the error of this fraction is less than half of the term, $\frac{35}{13122} < 0.0027$. The true value [is $0.30459$, rounded][^tail]. Since $3$ is not very large, the partial sums cannot do much better.
:::

[^tail]: With $t = 3 + \frac s3$ it is $\frac13\int_0^\infty e^{-s - s^2/18}\,ds$. Simpson's rule with the same steps as for $F(10)$ gives $0.304590298710\dots$ Here too the fourth derivative stays below $65$ and the part beyond $40$ below $e^{-40}$.

[^parts]: Let $I_j = \int_3^\infty t^{-2j}e^{-t^2/2}\,dt$. Integration by parts gives $I_j = \frac{e^{-9/2}}{3^{2j + 1}} - (2j + 1)I_{j + 1}$. Begin with $I_0 = Q(3)$ and use this $N$ times. Then $e^{9/2}Q(3)$ is the sum of the first $N$ terms plus $(-1)^N \cdot 1 \cdot 3 \cdots (2N - 1)\,e^{9/2}I_N$. As $I_N > 0$, the remainder has by turns the sign $+$ and $-$.

For large whole $\lambda$ the error at the best stop falls like $e^{-\lambda}$, apart from a slowly changing factor. Is this the place where something begins that the series cannot see at all? [What does an expansion know about its function?](/read/dev.ana.asymptotics.borel.what-falls-too-fast)
