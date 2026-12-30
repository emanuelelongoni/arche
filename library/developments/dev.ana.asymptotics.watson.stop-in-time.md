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
For none. The size of the terms is multiplied by $\frac{k + 1}\lambda$ from one to the next. As soon as $k + 1 > \lambda$, they grow, and from then on without bound. But the terms of a convergent series tend to $0$.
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

So every pair of neighbouring sums is a pair of bounds. For $\lambda = 10$ the sums $S_{10} = 0.0915456$ and $S_{11} = 0.0915819$ hold the truth between them. In fact $F(10) = 0.0915633\dots$

::live ana-large/stop

:::recall guess
This was your guess about how many terms to add. Compare:
:::

For $\lambda = 10$ add nine or ten terms. The bound for the error is the first term left out, and it is smallest where the terms are smallest. After that more work makes the result worse.

## How good is the best stop?

Let $\lambda = N$ be a whole number. The smallest term is $\frac{N!}{N^{N + 1}}$. By Stirling's formula this is about
$$\frac{\sqrt{2\pi N}\,N^Ne^{-N}}{N^{N + 1}} = \sqrt{\frac{2\pi}N}\,e^{-N} .$$

So the error at the best place is *exponentially small* in $\lambda$.

| $\lambda$ | smallest term | error of $S_\lambda$ |
|---|---|---|
| $5$ | $0.0077$ | $0.0037$ |
| $10$ | $0.000036$ | $0.000018$ |
| $20$ | $1.2 \cdot 10^{-9}$ | $0.6 \cdot 10^{-9}$ |

:::pause compare
Two series: one converges, but slowly, such as $1 - \frac12 + \frac13 - \cdots$ for $\ln 2$. The other diverges, but after twenty terms its error is below $10^{-9}$, as in the last row of the table. Which one do you take if you need eight digits?
+++
The divergent one. For $\ln 2$ one needs some hundred million terms before the bound for the error, the first term left out, is so small. Convergence is a promise about what happens *after infinitely many terms*. It says nothing about the first twenty.
:::

But the divergent series has a price. *For a given $\lambda$ it has a best accuracy*, and no patience leads beyond it. If you need more, $\lambda$ must be larger.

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
Let $\lambda = N$. The error is $\int_0^\infty\frac1{1 + t}\,\bigl(te^{-t}\bigr)^N\,dt$. Which place wins for large $N$? Conclude that the error, divided by the first term left out, tends to $\frac12$.
+++ hint
Where is $te^{-t}$ largest? The first term left out is the same integral without the factor $\frac1{1 + t}$.
+++
The function $te^{-t}$ has its highest point at $t = 1$. By [Laplace's method](/read/dev.ana.asymptotics.laplace.copy-of-a-copy) an integral $\int g(t)(te^{-t})^N\,dt$, divided by the one with $g = 1$, tends to $g(1)$. Here $g(t) = \frac1{1 + t}$, so $g(1) = \frac12$. (The interval is not bounded. But $g$ is bounded, and we have seen for $n!$ that the parts with $t \le \frac12$ and $t \ge 2$ do not count.)
:::

So one can do better without any more terms: *add the next term with half its weight*. For $\lambda = 10$ this gives $0.09156378$, and the error falls from $18$ to $0.4$ millionths. For $\lambda = 20$ eleven digits after the point are right.

With such thoughts, carried further, Euler could get a value even for $\lambda = 1$, where already the first terms are as large as the result. His number $0.5963$ is $F(1) = \int_0^\infty\frac{e^{-t}}{1 + t}\,dt$. How one may give a value to a divergent series is [a question of its own][^summing]. Here we did something simpler. We asked what its first sums are good for.

[^summing]: There one takes averages of the partial sums, or lets the terms fade. [How far can a divergent series be summed?](/read/dev.ana.tauberian.methods.doubling-for-ever)

::drills half

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- An asymptotic series promises: with $N$ terms the error is at most of the size of the first power left out, for large $\lambda$. It does not promise to converge.
- Stop near the smallest term. There the error is about $e^{-\lambda}$, and further terms spoil it.
- For fixed $\lambda$ the accuracy has a limit. For fixed $N$ it improves with $\lambda$.
- If the terms change their signs and the remainder has the sign of the next term, the truth lies between two neighbouring sums.
:::

## Problems

:::write pairs proof | Two errors share a term
Let $e_N = |F(\lambda) - S_N|$ be the error after $N$ terms. Show that $e_N + e_{N + 1} = \frac{N!}{\lambda^{N + 1}}$. Conclude that no stop can give an error much smaller than half of the smallest term twice in a row.
+++ hint
What is $\frac{t^N}{1 + t} + \frac{t^{N + 1}}{1 + t}$?
+++
The sum is $t^N$. Integrate it against $e^{-\lambda t}$. So the two errors add up to the term that lies between the two sums, as one also sees from the picture: the truth cuts the step from $S_N$ to $S_{N + 1}$ into two pieces. At least one of the two errors is at least half of the term, and every term is at least as large as the smallest one.
:::

:::write squares proof | Only even powers
Let $H(\lambda) = \int_0^\infty\frac{e^{-\lambda t}}{1 + t^2}\,dt$. Find its expansion with a bound for the error. Where should one stop, and about how small is the smallest term?
+++ hint
Use the finite sum for $\frac1{1 + s}$ with $s = t^2$.
+++
As before
$$H(\lambda) = \sum_{k < N}(-1)^k\frac{(2k)!}{\lambda^{2k + 1}} + R_N, \qquad |R_N| \le \frac{(2N)!}{\lambda^{2N + 1}} .$$
The quotient of neighbouring terms is $\frac{(2k + 1)(2k + 2)}{\lambda^2}$. So they fall as long as $2k + 2$ is not larger than $\lambda$, about, and one stops near $k = \frac\lambda2$. With $2k \approx \lambda$ the term is $\frac{(2k)!}{\lambda^{2k + 1}} \approx \sqrt{\frac{2\pi}\lambda}\,e^{-\lambda}$, as small as before. It takes only half as many terms.
:::

:::write tail proof | The tail of the bell curve
For the area $Q(3)$ to the right of $3$ under $e^{-t^2/2}$ one has $e^{9/2}Q(3) = \frac13 - \frac1{27} + \frac3{243} - \frac{15}{2187} + \cdots$. The $k$th term, counted from $0$, has the size $\frac{1 \cdot 3 \cdots (2k - 1)}{3^{2k + 1}}$, and the truth lies between two neighbouring sums. Which are the best bounds that this gives? Which value would you give?
+++ hint
By which factor does the size change from the term $k$ to the term $k + 1$?
+++
The factor is $\frac{2k + 1}9$. It is less than $1$ for $k < 4$ and exactly $1$ for $k = 4$. So the terms with $k = 4$ and $k = 5$ are the smallest, both $\frac{105}{19683} = 0.00533$. The sums after $4$, $5$ and $6$ terms are $0.30178$, $0.30712$ and again $0.30178$. So $e^{9/2}Q(3)$ lies between $0.3018$ and $0.3071$. With the last term at half weight one gets $0.3045$. The true value is $0.3046$. Since $3$ is not very large, two good digits and a bit is all the series can give.
:::

The error at the best stop is about $e^{-\lambda}$. Is this the place where something begins that the series cannot see at all? [What does an expansion know about its function?](/read/dev.ana.asymptotics.borel.what-falls-too-fast)
