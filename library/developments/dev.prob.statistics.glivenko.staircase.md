---
id: dev.prob.statistics.glivenko.staircase
title: What do very many observations tell?
status: draft
commission: the reading "what-many-observations-tell" of the inquiry "statistics" in docs/proposals/levels (issue 1645)
checks: dev.prob.statistics.glivenko.staircase/checks/
mathematics: dev.prob.statistics.glivenko.staircase/mathematics.yaml
assumes: []
raised: 2026-12-27
mathematics-changed: yes
---

Draw a staircase from your data, which are independent observations with the same law. Above each number $t$ let its height be the share of the observations that are at most $t$. The staircase goes up by $\frac1n$ for each of $n$ observations, and by $\frac kn$ where $k$ of them are equal. With ten observations it is coarse. In [this example][^stairs], where the law has a smooth curve, two hundred are enough to come close to it.

[^stairs]: ![stairs]
  Ten observations and two hundred, from the same law. The curve is the chance to observe at most $t$.

The curve is $F(t)$, the chance that a single observation is at most $t$. For one fixed $t$ this is no surprise. Each observation is at most $t$ with the chance $F(t)$, and by [the law of large numbers][^lln] the share of such observations tends to $F(t)$.

[^lln]: The average of independent numbers with the same law and a finite mean $m$ tends to $m$, with the chance $1$. Here each observation gives $1$ or $0$, and the mean is $F(t)$.

But there are infinitely many places $t$.

:::write guess line | Everywhere at once?
Each single place comes right in the end. Does it follow that the whole staircase comes near the curve, so that the supremum of the distances tends to $0$? What could go wrong?
:::

## A few places hold the rest

Each place has its own story. At one place the staircase may be close after a hundred observations, and at another one only after a million. If there are infinitely many places, perhaps at each moment some place is still far away. So the law of large numbers alone is not enough.

What helps is that both graphs only climb. Suppose that $F$ is continuous, and choose nine places with $F(t_1) = \frac1{10}$, $F(t_2) = \frac2{10}$ and so on up to $\frac9{10}$. These are finitely many, so after some time the staircase $F_n$ is within $\frac1{100}$ of $F$ at [all nine places][^posts].

[^posts]: ![posts]
  A piece of the picture, enlarged. Between the two posts the curve climbs by only $\frac{1}{10}$. The staircase climbs too, and at both posts it is within $\frac{1}{100}$ of the curve. So between them it cannot leave the box.

:::pause
Let $t$ lie between two neighbouring places $t_j$ and $t_{j+1}$. How far can $F_n(t)$ be from $F(t)$?
+++
As both climb, $F_n(t) \le F_n(t_{j+1}) \le F(t_{j+1}) + \frac{1}{100}$, and $F(t_{j+1}) = F(t_j) + \frac{1}{10} \le F(t) + \frac{1}{10}$. So $F_n(t) \le F(t) + 0.11$. In the same way $F_n(t) \ge F(t) - 0.11$. To the left of $t_1$ and to the right of $t_9$ the values $0$ and $1$ take the place of the missing posts.
:::

Nine places give a bound that does not go to $0$. So do the same for each $k \ge 2$ with the $k - 1$ places where $F$ is $\frac jk$. After some time the errors at all of them are below $\frac1k$, and then the distance is at most $\frac2k$ everywhere. This holds with the chance $1$ for each $k$, and so also for all $k$ at once. *Countably many places decide about all of them, since a monotone function has no time to run away in between.*

:::atom prob.statistics.glivenko | The data show the whole distribution
Let $X_1, X_2, \dots$ be independent real random numbers with the same distribution function $F(t) = P(X_1 \le t)$, and let $F_n(t)$ be the share of the first $n$ observations that are at most $t$. Then, with the chance $1$,
$$\sup_{t \in \mathbb{R}} |F_n(t) - F(t)| \to 0 .$$
:::

The theorem needs no assumption on $F$. If $F$ has jumps, there need not be a place with $F(t) = \frac jk$. Then take for each $j$ from $1$ to $k - 1$ the first place with $F(t) \ge \frac jk$. Some of these places can be the same. At each of them watch two shares, that of the observations below $t$ and that of the observations up to $t$. From one place to the next, without the two places themselves, $F$ rises by at most $\frac1k$, and the argument goes on as before.

:::pause no
Instead of the rays $(-\infty, t]$ take all sets whose chance has a meaning. Look at the supremum, over all these sets $A$, of the distance between the share of the observations in $A$ and the chance of $A$. Does it tend to $0$?
+++
Let the observations be spread evenly from $0$ to $1$. After $n$ observations let $A$ be the set of these $n$ numbers. All observations lie in $A$, so the share is $1$. But a finite set has the chance $0$. So the supremum is $1$, and it stays $1$ for ever. Even one single set can defeat the law of large numbers if it is chosen afterwards: the set of all the infinitely many observations is countable, so it has the chance $0$, and its share is always $1$.
:::

For each set that is fixed beforehand the share tends to the chance, with the chance $1$. But if one may choose the set *after* seeing the data, a rich family of sets can contain one that flatters them, as for the numbers that are spread evenly. (If the law allows only finitely many results, this cannot happen in the end: there are only finitely many shares to watch.) The rays are a poor family: a ray cannot pick out the second smallest observation without taking the smallest one too.

::drills curve

::live prob-statistics/own-stairs

## A duel of two explanations

Now suppose that one knows more: the law is one of finitely many. The observations are again independent, all with the true law. Take two laws, the true one $p_0$ and a wrong one $p_1$. At first let there be finitely many possible results, and let $p_0(x)$ and $p_1(x)$ be their chances. (For [laws with densities][^dens] one takes the densities.) Multiply the chances that the laws give to the data. The quotient

$$R_n = \frac{p_1(X_1) \cdots p_1(X_n)}{p_0(X_1) \cdots p_0(X_n)}$$

says how much better the wrong law explains the data. We hope that it tends to $0$.

[^dens]: The densities have to belong to the same measure, for example to the length on the line. Then all sums over the results become integrals. Under laws with a density for the length on the line the exact data themselves have the chance $0$, so a quotient of their chances would mean nothing. Where the denominator of $R_n$ is $0$, put $R_n = 0$. Under the true law this has the chance $0$.

:::pause
Calculate the mean of $\frac{p_1(X)}{p_0(X)}$, if $X$ has the true law $p_0$ and all $p_0(x)$ are positive. What does it say about $R_n$?
+++
The mean is $\sum p_0(x) \cdot \frac{p_1(x)}{p_0(x)} = \sum p_1(x) = 1$. By independence the mean of $R_n$ is $1$ too, for all $n$. So the mean does not become small! It is held up by very rare and very large values.
:::

The mean looks at the wrong thing. [Take the square root first][^root]. The mean of $\sqrt{\frac{p_1(X)}{p_0(X)}}$ is

$$\rho = \sum_x \sqrt{p_0(x)\,p_1(x)} ,$$

and $\rho < 1$ if the two laws are different. For

$$\begin{aligned}
0 &< \sum_x \left(\sqrt{p_0(x)} - \sqrt{p_1(x)}\right)^2 \\
&= 1 + 1 - 2\rho .
\end{aligned}$$

[^root]: The lists $\sqrt{p_0}$ and $\sqrt{p_1}$ are vectors of length $1$, since the squares have the sum $1$. So $\rho$ is the cosine of the angle between them.

By independence the mean of $\sqrt{R_n}$ is $\rho^n$. This goes to $0$ like a geometric sequence. If $R_n \ge 1$, then $\sqrt{R_n} \ge 1$, and so *this one wrong law is at least as good as the true one with a chance of at most $\rho^n$.* If there are several wrong laws, add these bounds.

Let a coin show heads with the chance $\frac12$, and let the wrong law say $\frac45$. Then $\rho^2 = \frac{9}{10}$, and after $100$ tosses the bound is $0.9^{50} \approx 0.005$.

:::atom prob.statistics.maximum | The parameter that explains the data best
Let finitely many different laws be given, one of them the true one, and for each wrong $\theta$ let $\rho_\theta < 1$ be the number above for the true law and the law with the parameter $\theta$. (For densities with respect to a common measure it is an integral.) From $n$ independent observations choose the law that gives them the greatest chance or density, and if there are several, the first one in a fixed order. The chance that this is a wrong one is at most the sum of the $\rho_\theta^n$ over all wrong $\theta$. With the chance $1$ only finitely many choices are wrong.
:::

The rule "take the law that explains the data best" is called *maximum likelihood*.

::drills duel

::live prob-statistics/duel

## A whole family of laws

Usually the parameter runs through an interval, for example the chance $\theta$ of heads with $0 < \theta < 1$. For the coin there are always wrong laws very close to the true one, and no duel with *all* of them is ever over. A good estimate $\hat\theta$ will miss the true $\theta_0$ a little. By how much?

Take the logarithm of the product and differentiate it for $\theta$. Let all the factors be positive and differentiable. If the product has a greatest value at a point inside the interval, this point is a zero of the sum

$$U_n(\theta) = \sum_{i=1}^n \frac{p_\theta'(X_i)}{p_\theta(X_i)} .$$

We look at a zero $\hat\theta$ of $U_n$ that comes near $\theta_0$. There may be other zeros far away. In a smooth family, as in the theorem below, each term has at the true parameter the mean $0$ and [the variance $I$][^info]. So $U_n(\theta_0)$ is a sum of $n$ independent terms, and its size is about $\sqrt{nI}$. The slope of $U_n$ at $\theta_0$ is a sum as well, and its terms have the mean $-I$. So it is close to $-nI$. [Look at the picture][^line]: near $\theta_0$ we have almost a straight line with a height that trembles and a slope that is almost sure. The zero near $\theta_0$ has from it a distance of about the size

$$\frac{\sqrt{nI}}{nI} = \frac{1}{\sqrt{nI}} .$$

[^info]: $I = I(\theta_0)$ is called the *information* of one observation. For a coin it is $\frac{1}{\theta(1-\theta)}$. See [How well can a parameter be estimated?](/read/dev.prob.statistics.rao-blackwell.largest-ticket)

[^line]: ![line]
  Three samples of the same size. The lines have almost the same slope, and their heights at $\theta_0$ differ. The zeros scatter around $\theta_0$.

:::atom prob.evidence.likelihood-limit | The error of a root of the likelihood equation
Let the observations be independent with the law of the parameter $\theta_0$. Let the densities be positive on the same set for all parameters of an open interval, with logarithms that have three continuous derivatives for $\theta$. Suppose that at the true $\theta_0$ the first derivative has the mean $0$ and the variance $I$ with $0 < I < \infty$, that the second one has the mean $-I$, and that near $\theta_0$ the third one is bounded by a function of the observation with a finite mean. Let $\hat\theta_n$ be calculated from the observations. Suppose that $U_n(\hat\theta_n) = 0$ with a chance that tends to $1$, and that for every $\eta > 0$ the chance of $|\hat\theta_n - \theta_0| < \eta$ tends to $1$. Then the law of $\sqrt n\,(\hat\theta_n - \theta_0)$ tends to the normal law with the mean $0$ and the variance $\frac1I$.
:::

Compare this with [the bound of Cramér and Rao](/atom/prob.statistics.cramer-rao). It has conditions of its own, on the estimator too. Where they hold, an unbiased estimator has at least the variance $\frac{1}{nI}$. The limit law above has the variance $\frac1I$ for the error times $\sqrt n$, so the same spread. This speaks of the limit law: the variance of $\hat\theta_n$ itself need not come close to $\frac{1}{nI}$, and $\hat\theta_n$ need not be unbiased.

But read what the theorem does *not* say. It does not say that the equation has only one solution, nor which one to take if there are several. Even a greatest value of the product can lie [at a wrong place][^two]. And "for large $n$" is no number.

[^two]: Take normal observations with the variance $1$ and the mean $\theta^2$. The parameters $\theta$ and $-\theta$ give the same law, and so the product has always the same value for both.

In practice one puts such a $\hat\theta$ into the unknown $I$. If $I$ is continuous and positive near $\theta_0$, this gives an interval that contains the true parameter with a chance that tends to $0.95$, rounded:

$$\hat\theta \pm \frac{1.96}{\sqrt{nI(\hat\theta)}} .$$

:::pause
A coin showed $400$ heads in $1000$ tosses. Calculate the interval. Then do the same for a coin that showed $0$ heads in $100$ tosses. Do you believe the result?
+++
For the first coin $\hat\theta = 0.4$ and $\frac{1}{nI(\hat\theta)} = \frac{0.4 \cdot 0.6}{1000} = 0.00024$. The root is about $0.0155$, so the interval is $0.4 \pm 0.03$.

For the second one the product $(1 - \theta)^{100}$ has no greatest value for $0 < \theta < 1$. If one allows $\theta = 0$ too, this is the best explanation. Put it blindly into $\frac{\theta(1-\theta)}{n}$, and the interval becomes $0 \pm 0$. This is absurd. The theorem does not speak about the edge, where $I$ is not even defined, and $100$ is not large if the coin shows heads very rarely. An exact calculation shows that [chances up to about $0.03$][^three] are not refuted.
:::

[^three]: If $(1 - \theta)^{100} > 0.05$, then the row without heads is not rare. This holds for $\theta < 0.0295$.

## Draw again from the data

There is another way to find out how far an average may be from the truth, without a formula. The unknown law has produced the data. If we could ask it for a thousand further samples, we would see how much the average varies. We cannot. But the data are almost the law, as the staircase shows! So [draw from the data][^boot]: choose $n$ times one of the $n$ observations, each time with equal chances and independently, so that repetitions are allowed. Take the average, and do this a thousand times.

[^boot]: This is called the *bootstrap*. One pulls oneself up by the straps of one's own boots.

For averages [this works](/atom/prob.statistics.bootstrap). Let $m$ be the true mean, $M_n$ the average of the data and $M_n^*$ the average of a new sample. If the observations are bounded and not constant, then with the chance $1$ the distribution function of $\sqrt n\,(M_n^* - M_n)$, for the given data, and that of $\sqrt n\,(M_n - m)$ come together: the supremum of their distance tends to $0$. A thousand new samples show the first of the two only approximately.

:::pause no
Does it work for the largest value too? Let $\theta$ be the unknown end of an interval from which numbers are drawn evenly, and let $M$ be the largest of $n$ observations. We want to know how far $M$ is below $\theta$. So we look how far the largest value $M^*$ of a new sample from the data is below $M$.
+++
Often it is not below $M$ at all. The observation $M$ is missing in the new sample with the chance $\left(1 - \frac1n\right)^n$, and this is less than $\frac1e \approx 0.37$. So $M^* = M$ with a chance above $0.63$. But $M = \theta$ has the chance $0$. The imitation says "no error" in more than six of ten cases, however many data there are. It does not help to multiply both errors by $n$, since $0$ remains $0$.
:::

An average listens to all observations a little. The largest value listens to one only, and there the staircase is not good enough: it is close to $F$, but it has steps, and an edge depends on the last step.

:::write whole-proof proof | Intervals in place of rays
Let $X_1, X_2, \dots$ be independent real numbers with the same continuous distribution function $F$. For $a < b$ let $S_n(a, b)$ be the share of the first $n$ observations with $a < X_i \le b$. Prove without looking back:

(a) With the chance $1$, $\sup_t |F_n(t) - F(t)| \to 0$. You may use the law of large numbers.

(b) With the chance $1$, $S_n(a, b)$ tends to $F(b) - F(a)$ uniformly for all $a < b$.

(c) Let $k$ be fixed. Is the same true for the sets that are unions of at most $k$ such intervals? What if any number of intervals is allowed?
+++ hint
(a) Choose places where $F$ has the values $\frac1k, \dots, \frac{k-1}{k}$. (b) Write the share as a difference.
+++
(a) Let $k \ge 2$. As $F$ is continuous with the limits $0$ and $1$, there are $t_1 < \dots < t_{k-1}$ with $F(t_j) = \frac jk$. By the law of large numbers $F_n(t_j) \to F(t_j)$ for all $j$, with the chance $1$. Let $d_n$ be the largest of the $|F_n(t_j) - F(t_j)|$. For $t_j \le t \le t_{j+1}$ monotonicity gives $F_n(t) \le F_n(t_{j+1}) \le F(t_{j+1}) + d_n \le F(t) + \frac1k + d_n$, and likewise $F_n(t) \ge F(t) - \frac1k - d_n$. For $t < t_1$ use $0 \le F_n(t) \le F_n(t_1)$ and $0 \le F(t) \le \frac1k$, and for $t > t_{k-1}$ use the bound $1$. So $\sup|F_n - F| \le \frac1k + d_n$. This holds with the chance $1$ for all $k$ at once, since these are countably many statements. So the limit is $0$.

(b) $S_n(a, b) = F_n(b) - F_n(a)$. So the distance from $F(b) - F(a)$ is at most $2\sup|F_n - F|$.

(c) Yes for fixed $k$. The union of at most $k$ such intervals is a union of at most $k$ disjoint ones, and the distance is at most $2k\sup|F_n - F|$. If any number is allowed, no: put a very short interval around each observation. Their union contains all observations, and since $F$ is continuous its chance can be made as small as one likes.
:::

:::recall guess
This was your guess about the staircase:
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- The staircase of independent data with one law comes near the true curve everywhere at once, because both only climb. For all sets at once this can be false.
- One given wrong law explains $n$ independent observations at least as well as the true one with a chance of at most $\rho^n$. For finitely many wrong laws add the bounds.
- In a smooth family a zero of $U_n$ that comes near the truth misses it by about $\frac{1}{\sqrt{nI}}$, if the conditions of the limit theorem hold, among them $0 < I < \infty$.
- One can draw again from the data and see how much an average varies, if the observations are independent with one law, bounded and not constant. For the largest of numbers that are spread evenly over an interval with an unknown end this fails.
:::

## Problems

:::write median-explains-best proof | Which law of errors likes the median?
The observations are $x_1, \dots, x_n$ with $n$ odd. The model says that they are independent with the density $\frac12 e^{-|x - \theta|}$.

(a) Show that the product of the densities is largest if $\theta$ is the middle one of the observations.

(b) For which law of the errors is the average the best explanation in this sense? Try the density $c\,e^{-(x-\theta)^2/2}$.

(c) Somebody has mistyped one observation, and in place of $3.1$ it is $31$. What happens to the two explanations? What do you conclude about the choice of a model?
+++ hint
(a) How does $\sum |x_i - \theta|$ change if $\theta$ moves a little to the right?
+++
(a) The product is largest where $\sum |x_i - \theta|$ is smallest. If $\theta$ is not an observation and moves to the right by a little, each observation to the left of $\theta$ adds as much, and each one to the right takes away as much. So the sum falls as long as more observations lie to the right than to the left, and it rises when it is the other way round. As $n$ is odd, the change comes at the middle observation.

(b) There the product is largest where $\sum (x_i - \theta)^2$ is smallest, and this is at the average.

(c) For $n = 1$ both are the one observation. For $n \ge 3$ the new middle one lies between the old one and its next neighbour in the order, and perhaps it does not move at all. The average moves by $\frac{27.9}{n}$. Of these two laws the one with the thicker tails, with $e^{-|x-\theta|}$, takes a far observation less seriously. So the model of the errors decides how much one bad number can do.
:::

:::write resampling-counts proof | How many new samples are there?
From $n$ different observations one chooses $n$ times at random, with repetitions, as in the bootstrap.

(a) How many lists are there, and how likely is it that every observation occurs exactly once?

(b) How many samples are there if the order does not count?

(c) What is the mean number of *different* observations in a new sample? What part of $n$ is it for large $n$?

(d) Now $n = 10$. Is it possible to go through all samples of (b) with a computer? And for $n = 30$?
+++ hint
(b) A sample tells how often each observation was chosen. Think of $n$ stars and $n - 1$ bars. (c) Add means, one for each observation.
+++
(a) A list is a map from $\{1, \dots, n\}$ to the set of the observations. There are $n^n$, and $n!$ of them are bijections. So the chance is $\frac{n!}{n^n}$.

(b) One needs numbers $k_1, \dots, k_n \ge 0$ with the sum $n$. These are the arrangements of $n$ stars and $n - 1$ bars, so there are $\binom{2n-1}{n}$. For $n \ge 2$ they are not equally likely.

(c) A given observation is missing with the chance $\left(1 - \frac1n\right)^n$. So the mean is $n\left(1 - \left(1 - \frac1n\right)^n\right)$. For large $n$ this is about the part $1 - \frac1e \approx 0.63$ of $n$.

(d) $\binom{19}{10} = 92378$ is easy. $\binom{59}{30} \approx 5.9 \cdot 10^{16}$ is not. So one draws some thousands of lists at random. This gives a useful approximation for chances that are not very small. For rare events one needs many more. Whoever goes through the samples of (b) instead must give each one its weight, the number of its orders divided by $n^n$.
:::

:::write circle-of-square-roots proof | Laws on a sphere
Let $p$ and $q$ be two laws on a finite set, and let $\sqrt p$ and $\sqrt q$ be the vectors of the square roots of the chances. Let $\alpha$ be the angle between them.

(a) Between which numbers does $\alpha$ lie? When is it $0$, and when is it a right angle?

(b) Now observe twice, independently. The laws on the pairs give the chances $p(x)p(y)$ and $q(x)q(y)$. Express the cosine of the new angle by $\alpha$. What happens with $n$ observations?

(c) Let $p$ and $q$ be coins with the chances $\cos^2 s$ and $\cos^2 t$ for heads, where $s$ and $t$ lie between $0$ and a right angle. Find $\alpha$. Let the two chances differ by the same small amount each time, and lie strictly between $0$ and $1$. Where is the angle smaller, near $\frac12$ or near $0$?
+++ hint
(c) Write down the two vectors. For the last question ask how far $t$ moves if $\cos^2 t$ changes a little.
+++
(a) The vectors have the length $1$ and no negative entries. So $\cos\alpha = \sum\sqrt{p(x)q(x)}$ lies between $0$ and $1$, and $\alpha$ between $0$ and a right angle. It is $0$ exactly for $p = q$, and a right angle exactly if no $x$ is possible for both laws.

(b) $\sum_{x,y}\sqrt{p(x)p(y)q(x)q(y)} = \left(\sum_x\sqrt{p(x)q(x)}\right)^2 = \cos^2\alpha$. For $n$ observations it is $\cos^n\alpha$. If $p \ne q$, this tends to $0$, so with many observations any two different laws become almost perpendicular.

(c) The vectors are $(\cos s, \sin s)$ and $(\cos t, \sin t)$. So $\alpha = |s - t|$. The derivative of $\cos^2 t$ is $-2\sin t\cos t$, so for a fixed $\theta = \cos^2 t$ strictly between $0$ and $1$ and a small change $h$ of this chance the angle $\alpha$ is about $\frac{|h|}{2\sqrt{\theta(1-\theta)}}$. (From $\theta = 0$ to $h$ it is much larger, about $\sqrt h$.) This first approximation is smallest for $\theta = \frac12$. So with this measure, and for the bound $\cos^n\alpha$ from many tosses, coins near $\frac12$ are the hardest to tell apart. *The information $\frac{1}{\theta(1-\theta)}$ is four times the square of the speed on this circle.*
:::
