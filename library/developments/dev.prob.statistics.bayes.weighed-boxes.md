---
id: dev.prob.statistics.bayes.weighed-boxes
title: What should one believe after seeing the data?
status: draft
commission: the reading "what-should-one-believe-after" of the inquiry "statistics" in docs/proposals/levels (issue 1645)
checks: dev.prob.statistics.bayes.weighed-boxes/checks/
mathematics: dev.prob.statistics.bayes.weighed-boxes/mathematics.yaml
assumes: []
raised: 2026-12-27
mathematics-changed: yes
---

A box holds tickets with the numbers $1, 2, \dots, N$, one of each. Four are drawn at random, without putting any back, and the largest is $30$. How likely is it that $N$ lies between $30$ and $61$?

If nothing else is known, this question has no answer. The number $N$ is what it is, and no chance has been mentioned for it. But now you hear something more. The box comes from a printer who makes boxes with $30$ up to $100$ tickets, all these sizes equally often, and yours was picked at random.

:::write guess line | A chance for the box
Now there is an answer. Is the chance that $N \le 61$ about one half, about nine tenths, or in between? The sizes up to $61$ are $32$ of the $71$ sizes.
:::

## Weigh every box again

Before the draw each size $N$ has [the same weight][^before] $\frac{1}{71}$. Now look how well each size explains what has happened. If the box holds $N$ tickets, a given set of four has the chance $1 : \binom N4$. For $N = 30$ this is $\frac{1}{27405}$, and for $N = 100$ it is $\frac{1}{3921225}$, which is about $143$ times smaller. So a small box explains the draw much better.

[^before]: ![before]
  Above each size its weight: before the draw as a line, and after the draw as bars. The sum is $1$ both times.

We have been told only the largest ticket. There are $\binom{29}{3} = 3654$ sets of four with the largest ticket $30$, and so the chance of this report is $3654 : \binom N4$. The factor $3654$ is the same for each $N$. So the chance that the size is $N$ *and* the largest ticket is $30$ is $3654$ times

$$\frac{1}{71} \cdot \frac{1}{\binom N4} .$$

The draw has happened. So we keep these products and forget all the other things that might have happened. Their sum is not $1$, so we divide by it.

:::pause
Let $w(N)$ be the product above. Write down the chance that $N \le 61$, given the draw. Do the factors $\frac{1}{71}$ and $3654$ matter?
+++
It is $\frac{w(30) + \dots + w(61)}{w(30) + \dots + w(100)}$. Both factors are in every term and cancel. A computer, or a patient person, finds $0.919$. The mean of $N$ with the new weights is $41.0$.
:::

*New weight = old weight times the chance of the data, and then divide so that the sum is $1$.* This is the rule of Bayes. The old weights are called the *prior*, and the new ones the *posterior*.

So the chance is $0.92$. The same list from $30$ to $61$ appears if one [tests each size][^list] and rejects $N$ if, for a box with $N$ tickets, a largest ticket of *at most* $30$ has a chance of at most $0.05$. As a confidence set it has at least the level $0.95$. But this is a promise of that method for each fixed box, and $0.92$ is a chance for the box, given this draw and this printer. There is no reason why the two should agree.

[^list]: See [What does ninety-five per cent refer to?](/read/dev.prob.evidence.duality.behind-a-curtain)

And if the printer makes small boxes more often? Suppose that the old weight of the size $N$ is proportional to $\frac1N$. Then the chance of $N \le 61$ becomes $0.958$, and the mean $38.3$.

::live prob-statistics/own-prior

## Is there a prior that says nothing?

People like to take equal weights if they know nothing. It seems to be modest. But equal weights say a lot.

:::pause no
A square is cut from paper. All that you know is that its side is between $0$ and $1$ metre. You say: "I know nothing, so the side is spread evenly from $0$ to $1$." Your friend says: "I know nothing, so the *area* is spread evenly from $0$ to $1$." Do you agree with each other?
+++
No. For you the side is at most $\frac12$ with the chance $\frac12$. For your friend a side of at most $\frac12$ is an area of at most $\frac14$, and this has the chance $\frac14$. Not knowing the side is the same as not knowing the area. So "even weights" cannot be the picture of not knowing.
:::

If all sizes from $30$ on are to have equal weights, one has to say how large the box may be at most, since infinitely many equal weights cannot have the sum $1$. If the printer makes the sizes from $30$ to $1000$ equally often, then the mean after the draw is $43.5$ in place of $41.0$. The difference is not large, because the draw makes the large boxes very light. But it is there. *The data say how the weights change, and never where they begin.*

## A coin

For a coin the calculation is so simple that one can do it in the head. Here and later, when the parameter has weights, the observations are supposed to be [independent for each given value of the parameter][^given]. Let $\theta$ be the unknown chance of heads, and spread its weight evenly from $0$ to $1$. Given $\theta$, a sequence of tosses with $k$ heads and $n - k$ tails has the chance $\theta^k(1-\theta)^{n-k}$. So [the new density][^beta] is a multiple of

$$\theta^k(1-\theta)^{n-k} .$$

[^given]: This does not make them independent once one takes the mean over the weights of $\theta$. With even weights for $\theta$ two heads have the chance $\int_0^1 \theta^2\,d\theta = \frac13$, and not $\frac12 \cdot \frac12$. The first head makes large $\theta$ more likely.

[^beta]: ![beta]
  The weights of $\theta$ after $3$ heads in $4$ tosses, and after $30$ heads in $40$ tosses. The share of heads is the same, and ten times as many tosses give a narrower hill here.

:::atom prob.statistics.bayes | Learning the chance of a coin
For $a, b > 0$ the *Beta law* with the parameters $a, b$ has a density on $(0, 1)$ that is a multiple of $\theta^{a-1}(1-\theta)^{b-1}$. Its mean is $\frac{a}{a+b}$. If this is the prior for the chance $\theta$ of heads, and $n$ independent tosses show $k$ heads, then the posterior is the Beta law with the parameters $a + k$ and $b + n - k$. Its mean is
$$\frac{a + k}{a + b + n} .$$
:::

The even weights are the case $a = b = 1$. The mean is then $\frac{k+1}{n+2}$. So a prior of this kind works [like tosses that were made before][^before2]: heads and tails are simply counted on. With $a = b = 100$ one begins with a strong belief that the coin is nearly fair, and a few tosses change little.

[^before2]: One can count the even prior as two tosses, with one head and one tail. Then the mean is the share of heads in all tosses together.

:::pause
A bridge has carried a hundred lorries without damage. Suppose that, given $\theta$, these lorries and the next one are independent with the same chance $\theta$ of damage, and take even weights for $\theta$. What is the mean of $\theta$ afterwards? What is the chance of damage under the next lorry?
+++
With $k = 0$ and $n = 100$ the mean is $\frac{1}{102}$. And this is also the chance for the next lorry: given $\theta$ it is $\theta$, so one takes the mean over the weights of $\theta$. The answer is not $0$, although nothing ever happened.
:::

A remarkable thing is what the posterior does *not* contain. Somebody tosses until the third tail comes, and has nine heads. Somebody else wanted twelve tosses from the start, and has nine heads too. A list of tosses that both plans allow has the chance $\theta^9(1-\theta)^3$ both times. If only the counts are reported, the chance is $220$ times this number for the second plan, and $55$ times for the first one, whose last toss must be a tail. Such a factor without $\theta$ cancels when the weights are divided by their sum. So with the same prior the posterior is the same, and for these two plans it does not matter which one it was. A test of the fair coin that adds up the chances of nine or more heads gives [two different answers][^plans] here.

[^plans]: With twelve tosses planned the chance is $\frac{299}{4096} \approx 0.073$, and with the third tail as the end it is $\frac{67}{2048} \approx 0.033$. See [Nine heads and three tails](/atom/x.prob.evidence.two-plans).

::drills weigh

## Does the beginning matter in the end?

Two people begin with different weights. Will they ever agree? Suppose that there are finitely many different laws, that one of them, with the parameter $\theta_0$, is the true one, and that the observations are independent and all have this law. Let $p_\theta(x)$ be the chance of $x$ under the law $\theta$, or its density with respect to a common measure. Both people give $\theta_0$ a positive weight.

:::pause
Let $\theta$ be a wrong parameter. By which factor does the quotient of the weights of $\theta$ and $\theta_0$ change after $n$ observations? What happens to this factor in the long run?
+++
By the factor $R_n = \frac{p_\theta(X_1) \cdots p_\theta(X_n)}{p_{\theta_0}(X_1) \cdots p_{\theta_0}(X_n)}$. The sum by which one divides cancels. The denominator is positive with the chance $1$, since $\theta_0$ is the true parameter. If the laws differ, then [$R_n$ tends to $0$][^root] with the chance $1$.
:::

[^root]: The mean of $\sqrt{R_n}$ is $\rho^n$, where $\rho < 1$ is the sum, or the integral, of $\sqrt{p_\theta(x)\,p_{\theta_0}(x)}$. So $P(R_n \ge \varepsilon) \le \frac{\rho^n}{\sqrt\varepsilon}$ for each $\varepsilon > 0$. The sum of these bounds over all $n$ is finite, so by the lemma of Borel and Cantelli $R_n \ge \varepsilon$ happens only finitely often, with the chance $1$. Take $\varepsilon = 1, \frac12, \frac13, \dots$ See [What do very many observations tell?](/read/dev.prob.statistics.glivenko.staircase)

So each wrong law loses its duel with the true one, whatever positive weights they had at the beginning. There are only finitely many duels.

:::atom prob.statistics.bayes-consistent | The posterior finds the truth
Let finitely many laws be given. One of them is the true one, and all the others differ from it. If the true law has a positive weight at the beginning, then its weight after $n$ independent observations tends to $1$, with the chance $1$.
:::

There is one beginning that cannot be repaired. If the true law has the weight $0$, it keeps the weight $0$ as long as the new weights are defined, since $0$ times something is $0$. *Whoever gives one of finitely many laws the weight $0$ at the start will not learn from any data that it is true.*

## Somebody who does not believe in parameters

What is the number $\theta$ of a coin? Nobody has ever seen it. One sees only heads and tails. A strict person might say: "I give chances only to things that can be observed. I know nothing about this coin except that the order of the results tells nothing. Heads, heads, tails is for me as likely as tails, heads, heads."

A sequence of results $X_1, X_2, \dots$ with the values $1$ and $0$ is called *exchangeable* if each finite list of values has the same chance as every rearrangement of it. This is all that the strict person says. Independent tosses of one coin have this property, but it is much weaker.

:::pause
Let $M_n$ be the share of ones among the first $n$ results. Let $a$ be the mean of $X_1$ and $b$ the mean of $X_1X_2$. Calculate the mean of $(M_1 - M_2)^2$, and guess what the mean of $(M_m - M_n)^2$ is for $m \le n$.
+++
$M_1 - M_2 = \frac{X_1 - X_2}{2}$. As $X_i^2 = X_i$, the mean of $(X_1 - X_2)^2$ is $2a - 2b$. So we get $\frac{a - b}{2}$. In general it is $(a - b)\left(\frac1m - \frac1n\right)$, and one finds it in the same way, by multiplying out.
:::

These numbers become small. So the shares $M_n$ [come closer and closer to each other][^cauchy], and they have a limit $Y$. Nobody has assumed a hidden chance, and here it is: *the limit of the shares*. It is a random number, and its law $\nu$ plays the role of the prior. The next theorem says how. (There $0^0 = 1$.)

[^cauchy]: Take the space of the random numbers whose square has a finite mean, with the distance "root of the mean of the squared difference". Two of them count as the same if they are equal with the chance $1$. This space is complete. The shares lie between $0$ and $1$, so they belong to it, and by the calculation above they form a Cauchy sequence.

:::atom prob.statistics.de-finetti | Exchangeable coin tosses
Let $X_1, X_2, \dots$ be an *infinite* exchangeable sequence with the values $0$ and $1$. Then there is exactly one law $\nu$ on $[0, 1]$ such that for all $n$ and all lists $e_1, \dots, e_n$ of zeros and ones with the sum $k$
$$P(X_1 = e_1, \dots, X_n = e_n) = \int_{[0,1]} p^k(1-p)^{n-k}\,d\nu(p) .$$
:::

It follows that the shares tend to a limit [with the chance $1$][^sure].

[^sure]: By the formula the sequence has the same law as one that is made like this: choose $p$ with the law $\nu$, and then toss a coin with the chance $p$ independently. For each $p$ the shares tend to $p$ with the chance $1$, by the strong law of large numbers. So they have a limit with the chance $1$, and its law is $\nu$. It is the same limit $Y$, up to the chance $0$.

So the strict person thinks exactly like somebody who believes in a coin with an unknown chance, and has weights for it. This is a theorem of Bruno de Finetti.

The word "infinite" is needed. [An urn holds two balls][^urn], one with $1$ and one with $0$, and both are drawn. The two orders are equally likely. But if the first ball is $1$, then the second is certainly $0$. With a hidden coin a first $1$ never makes a second $1$ less likely.

[^urn]: For a hidden chance $p$ with weights, the chance of two ones is the mean of $p^2$, and this is at least the square of the mean of $p$. In the urn it is $0$, and the mean is $\frac12$.

::drills belief

:::write whole-proof proof | The true law wins
Let $r \ge 1$, and let $p_0, \dots, p_r$ be different laws on a finite set. Let $\pi_0, \dots, \pi_r$ be weights with the sum $1$ and $\pi_0 > 0$. The observations $X_1, X_2, \dots$ are independent with the law $p_0$. Prove without looking back:

(a) If $\rho = \sum_x \sqrt{p_0(x)p_1(x)}$, then $\rho < 1$.

(b) With $R_n = \prod_{i \le n} \frac{p_1(X_i)}{p_0(X_i)}$ the mean of $\sqrt{R_n}$ is $\rho^n$, and for each $\varepsilon > 0$ the chance of $R_n \ge \varepsilon$ tends to $0$.

(c) For each $\delta > 0$ the chance that the weight of $p_0$ after $n$ observations is less than $1 - \delta$ tends to $0$.
+++ hint
(a) Multiply out $\sum\left(\sqrt{p_0} - \sqrt{p_1}\right)^2$. (c) Write the weight as $\frac{1}{1 + U_n}$.
+++
(a) $0 < \sum_x\left(\sqrt{p_0(x)} - \sqrt{p_1(x)}\right)^2 = 2 - 2\rho$, since the laws are different.

(b) With the chance $1$ all $p_0(X_i)$ are positive. The mean of $\sqrt{\frac{p_1(X_1)}{p_0(X_1)}}$ is the sum of $p_0(x)\sqrt{\frac{p_1(x)}{p_0(x)}} = \sqrt{p_0(x)p_1(x)}$ over all $x$ with $p_0(x) > 0$, so it is $\rho$. By independence the mean of the product is $\rho^n$. If $R_n \ge \varepsilon$, then $\sqrt{R_n} \ge \sqrt\varepsilon$. So the chance of this is at most $\frac{\rho^n}{\sqrt\varepsilon}$, and it tends to $0$.

(c) Divide the numerator and the denominator of the new weight of $p_0$ by the numerator. The weight is $\frac{1}{1 + U_n}$, where $U_n$ is the sum of the numbers $\frac{\pi_j}{\pi_0}R_n^{(j)}$ for $j = 1, \dots, r$, with $R_n^{(j)}$ formed with $p_j$. If the weight is less than $1 - \delta$, with $\delta < 1$, then $U_n > \frac{\delta}{1 - \delta}$, so one of the $r$ terms is larger than $\frac{\delta}{r(1-\delta)}$. By (b) the chance of this tends to $0$ for each $j$ with $\pi_j > 0$, and for $\pi_j = 0$ the term is $0$. There are finitely many $j$. For $\delta \ge 1$ there is nothing to show.
:::

:::recall guess
This was your guess about the box:
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- New weight is old weight times the chance of the data, divided by the sum.
- Then the unknown law has chances, but only because it had chances before. No prior says nothing.
- If the true law had a positive weight, there are finitely many different laws, and the observations are independent with the true law, its weight tends to $1$ with the chance $1$.
- If only the order of an endless row of results tells nothing, then one thinks as if there were a hidden coin.
:::

## Problems

:::write growing-urn proof | An urn that learns
An urn holds one red and one white ball. One draws a ball at random, puts it back, and adds another ball of the same colour. This is repeated without end.

(a) How likely is it that the first three balls are red, red, white, in this order? And white, red, red?

(b) Find the chance of a given list of $n$ colours with $k$ times red.

(c) Conclude that the sequence is exchangeable. Which law $\nu$ belongs to it?

(d) How likely is it that exactly $k$ of the first $n$ balls are red? What does the share of red do in the long run?
+++ hint
(b) What are the denominators, and what are the numerators of the red draws? (c) $\int_0^1 p^k(1-p)^{n-k}\,dp = \frac{k!(n-k)!}{(n+1)!}$.
+++
(a) $\frac12 \cdot \frac23 \cdot \frac14 = \frac{1}{12}$, and $\frac12 \cdot \frac13 \cdot \frac24 = \frac{1}{12}$.

(b) At the draw number $i$ there are $i + 1$ balls, so the denominators are $2, 3, \dots, n + 1$. The numerators of the red draws are $1, 2, \dots, k$, one after the other, and those of the white draws are $1, \dots, n - k$, wherever they stand in the list. So the chance is $\frac{k!(n-k)!}{(n+1)!}$.

(c) The chance depends only on $n$ and $k$, so every rearrangement has the same chance. By the hint it is $\int_0^1 p^k(1-p)^{n-k}\,dp$, so $\nu$ is the even law on $[0, 1]$. *The urn behaves like a coin whose chance was chosen evenly at the beginning, though nobody has chosen anything.*

(d) There are $\binom nk$ such lists, so the chance is $\frac{1}{n+1}$ for every $k$. As for every such sequence, the share has a limit with the chance $1$, and the law of the limit is $\nu$. So it is spread evenly from $0$ to $1$. The first draws give information about it, but they do not fix it. After $n$ draws with $k$ times red it has the Beta law with the parameters $k + 1$ and $n - k + 1$, and its variance is at most $\frac{1}{4(n+3)}$. For by the hint, with one and with two more red draws, the mean is $\frac{k+1}{n+2}$ and the mean of the square is $\frac{(k+1)(k+2)}{(n+2)(n+3)}$. So the variance is $\frac{(k+1)(n-k+1)}{(n+2)^2(n+3)}$. The two factors above have the sum $n + 2$, so their product is at most $\frac{(n+2)^2}{4}$.
:::

:::write belief-is-a-torsor proof | Learning is a group action
Let $\Theta$ be a finite set with $m \ge 1$ elements, and let $B$ be the set of all laws on $\Theta$ with only positive weights. Let $G$ be the group of all functions $L$ from $\Theta$ to the positive numbers, with the multiplication of values.

(a) For $\pi \in B$ and $L \in G$ let $L * \pi$ be the law with weights proportional to $L(\theta)\pi(\theta)$. Show that this is an action of $G$ on $B$.

(b) What does (a) say about two observations, one after the other, and about their order? They are independent for each given parameter, and their chances are positive for each parameter.

(c) Which $L$ leave a law fixed? Show that $G/C$, with the group $C$ of the constant functions, acts on $B$ so that for any two laws there is exactly one element that carries the first one to the second.

(d) Say in words what such an element is. Is there a distinguished law in $B$, a natural beginning?
+++ hint
For (c) compare the quotients $\frac{\pi'(\theta)}{\pi(\theta)}$.
+++
(a) The weights $L(\theta)\pi(\theta)$ are positive, so one can divide by their sum. The function $1$ changes nothing. For $K, L \in G$ the weights of $K * (L * \pi)$ and of $(KL) * \pi$ are both proportional to $K(\theta)L(\theta)\pi(\theta)$, and both have the sum $1$. So they are equal.

(b) Let $L(\theta)$ and $K(\theta)$ be the chances of the two observations, both positive for all $\theta$. Given $\theta$ they are independent, so both together have the chance $K(\theta)L(\theta)$. So one may use them one after the other, or their product at once. As $G$ is commutative, the order does not matter.

(c) $L * \pi = \pi$ means that $L(\theta)\pi(\theta)$ is a constant multiple of $\pi(\theta)$, so $L$ is constant. This holds for each $\pi$. For $\pi, \pi' \in B$ the function $\frac{\pi'}{\pi}$ carries $\pi$ to $\pi'$. If $K$ and $L$ both do, then $L^{-1}K$ fixes $\pi$, so it is constant.

(d) It is a piece of evidence: the chances of an observation for all $\theta$, up to a common factor. The difference between two beliefs is always exactly one such piece. The group $G/C$ acts so that any law can be carried to any other one. So for $m \ge 2$ no point of $B$ is distinguished by the action. *One can say what the data add. Where to begin, the group does not say.* For $m = 1$ there is only one law. For every $m$ the even law is singled out if one also asks that any two names of parameters may be exchanged, since then any two weights are equal.
:::
