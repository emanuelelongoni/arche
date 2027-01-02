---
id: dev.prob.evidence.duality.behind-a-curtain
title: What does ninety-five per cent refer to?
status: draft
commission: the reading "what-does-level-promise" of the inquiry "statistics" in docs/proposals/levels (issue 1645)
checks: dev.prob.evidence.duality.behind-a-curtain/checks/
mathematics: dev.prob.evidence.duality.behind-a-curtain/mathematics.yaml
assumes: []
raised: 2026-12-27
mathematics-changed: yes
---

Somebody thinks of a number and does not tell you which. Behind a curtain two fair coins are tossed, independently. For each coin you are told a result: the number plus $1$ if the coin shows heads, and the number minus $1$ if it shows tails.

If you hear $7$ and $9$, [the number is $8$][^middle]. If you hear $9$ twice, it can be $8$ or $10$. In such a case you always guess the smaller one, here $8$.

[^middle]: ![middle]
  Each result lies one step beside the number. If the two results differ, the number is in the middle.

This way of answering is right in three of four cases, whatever the number is. Now you have just heard $7$ and $9$, and you answer $8$. How sure are you?

:::write guess line | How sure?
Three quarters, or another number? And how sure would you be if you had heard $9$ and $9$?
:::

## The promise comes before the data

Call the number $\theta$. The coins can fall in four ways, and they are equally likely:

| coins | you hear | your answer is |
|---|---|---|
| heads, tails | two different numbers | right |
| tails, heads | two different numbers | right |
| heads, heads | $\theta + 1$ and $\theta + 1$ | right |
| tails, tails | $\theta - 1$ and $\theta - 1$ | wrong |

So three quarters is correct as a statement about the method. But if you have heard $7$ and $9$, you are not three quarters sure. You are completely sure. And if you have heard $9$ and $9$, you know that the number is $8$ or $10$. Each of the two gives this pair with the chance $\frac14$, so the pair does not prefer one of them.

*A chance that is correct before the data are seen need not fit the data that have come.*

Statistics is full of such promises. A newspaper writes that a number lies between $30$ and $61$, "with ninety-five per cent". Let us see how one gets such a statement, and what it says.

:::atom prob.evidence.confidence | Confidence sets
A model gives a law $P_\theta$ for the observation $X$ to each parameter $\theta$. Let $0 < \alpha < 1$. A rule $C$ that assigns to each observation $x$ a set $C(x)$ of parameters is a *confidence set of the level $1 - \alpha$* if
$$P_\theta\left(\theta \in C(X)\right) \ge 1 - \alpha \quad \text{for all } \theta .$$
:::

Look at what is random here. The parameter $\theta$ is fixed. The *set* is random, since it depends on $X$. The condition has to hold for each $\theta$, because we do not know which one is true. (We always suppose that "$C(X)$ contains $\theta$" is an event of the model, so that it has a chance.)

## One table, two directions

A box contains tickets with the numbers from $1$ to $N$, one of each. Four are drawn without putting any back, so that each set of four tickets is equally likely, and the largest of them is $M = 30$. Which $N$ are still possible? Certainly $N \ge 30$. But also $N = 1000$ is possible, though it would be a strange accident.

We do it like a judge. For each $N \ge 30$ we ask separately: would the largest ticket $30$ be too small for this box? We reject $N$ if a largest number of at most $30$ has a chance of $0.05$ or less, that is, if

$$\frac{\binom{30}{4}}{\binom{N}{4}} \le 0.05 .$$

For $N = 61$ the chance is $0.0525$, and for $N = 62$ it is $0.0491$. So the numbers from $30$ to $61$ are not rejected.

Why does this list have the level $0.95$? [Draw a table][^table]. Each box $N$ is a row, and each possible largest ticket $m$ is a column. In the row of $N$ mark the values $m \le N$ for which $N$ is *not* rejected. For small $N$, as $N = 4$, none is left out. Otherwise the values that are left out go from $4$ to some last value $r$. Together they have the chance $P(M \le r)$, and this is at most $0.05$, since $r$ itself is rejected. So the marked part of each row has at least the chance $0.95$, if this $N$ is true. Now read the same marks downwards. In the column of $30$ the marks stand in the rows from $30$ to $61$. This column is our list.

[^table]: ![table]
  To the right the largest ticket, upwards the size of the box. The rows are tests, and the columns are confidence sets.

:::pause
Let $N$ be the true number of tickets. When does the list contain it?
+++
Exactly if the observed largest ticket lies in the marked part of the row $N$. For it is the same mark, once seen from its column and once from its row. And this has at least the chance $0.95$.
:::

:::atom prob.evidence.duality | A confidence set is a list of the parameters that were not rejected
For each parameter $\theta$ let $A_\theta$ be an event, a set of observations with $P_\theta(X \in A_\theta) \ge 1 - \alpha$. Then $C(x) = \{\theta : x \in A_\theta\}$ is a confidence set of the level $1 - \alpha$. Every confidence set of this level comes from exactly one such family.
:::

The whole proof is that $\theta \in C(x)$ and $x \in A_\theta$ are two ways to say the same thing. The step is small, but it is useful: *whoever can test each single parameter can also give a list.*

::live prob-evidence/own-table

## What the list does not say

:::pause no
The largest ticket was $30$, and the list goes from $30$ to $61$. Does this mean that $N$ now lies between $30$ and $61$ with the chance $0.95$?
+++
It does not follow. It is the same mistake as saying "three quarters" after $7$ and $9$. The number $N$ is not random in this model. It lies in the list or not, and the model gives no chance for it. The promise of at least $0.95$ belongs to the method: if one draws again and again, independently and from whatever boxes, and makes the list each time, then the share of the lists that contain the number of their box [does not stay below $0.95$ by more than one likes][^share].
:::

[^share]: Name any number below $0.95$. With the chance $1$ the share lies above it from some draw on. For let each list fail with a chance of at most $0.05$. Spoil some of the good lists by an additional independent accident, so that each fails with the chance $0.05$ exactly. Now the law of large numbers holds, and the share of the unspoilt lists tends to $0.95$. The true share is never smaller.

The sentence about $N$ is not nonsense. One can make a model in which it has a meaning: somebody chooses the box at random, and one knows with which chances. If this gives some positive chance to the boxes with at least $30$ tickets, then there is a chance for $N$, given the draw. But it depends on how the box was chosen, and in general it is not $0.95$.

How far the promise can be from the data is shown by a method that nobody would use.

:::pause
Throw a fair die with twenty faces, without looking at the tickets at all. What the die shows now counts as part of the observation. If it shows $20$, say "no number at all". Otherwise say "some number". Is this a confidence set?
+++
Yes, and its level is exactly $0.95$. For each $N$ the set of all numbers contains $N$, and it is given in nineteen of twenty cases. If the die shows $20$, one knows that the answer is wrong. If it does not, one knows that it is right and says nothing.
:::

So the level is not everything. One also wants the lists to be short, and one wants that no kind of data can be recognised for which the method is much worse than promised.

::drills lists

## It never happened

A bridge has carried a hundred heavy lorries, and nothing broke. What does this say about the chance $\theta$ that something breaks under one lorry? We suppose that the lorries are independent and that $\theta$ is the same for all.

Zero times out of a hundred: the best guess seems to be $\theta = 0$. But nobody would promise this. So we make the list of all $\theta$ that are not rejected.

:::pause
Reject $\theta$ if a hundred lorries without damage have a chance of $0.05$ or less. Which $\theta$ remain?
+++
The chance is $(1 - \theta)^{100}$. It is larger than $0.05$ exactly for $\theta < 1 - 0.05^{1/100} \approx 0.0295$.
:::

There is [a rule for the head][^three]: *after $n$ independent trials with the same chance of a failure, and with no failure, all chances from $\frac3n$ on are excluded* at the level $0.95$. If a treatment had no bad effect for $30$ such patients, a chance of one in ten for a bad effect is just barely excluded, and one in twenty is not.

[^three]: $(1-\theta)^n \le e^{-n\theta}$, and $e^{-3} < 0.05$. So for $\theta \ge \frac3n$ the row without a failure has a chance below $0.05$.

And of course a chance of $0.02$ is not refuted by the hundred lorries. With this chance the hundred would pass without damage with the chance $0.13$. That nothing has happened is only weak evidence that nothing can happen.

## Without knowing the law

It is surprising how little one sometimes has to know. Let $X_1, \dots, X_n$ be independent with the same law, about which we know nothing except that it is continuous, so that no single value has a positive chance. Its *median* is a number $m$ with $P(X_1 < m) = P(X_1 > m) = \frac12$.

:::pause
How likely is it that $m$ lies between the smallest and the largest of six observations?
+++
[It fails only if all six are above $m$ or all six are below.][^six] Each of these has the chance $\frac{1}{64}$. So $m$ lies between them with the chance $1 - \frac{2}{64} = \frac{31}{32} \approx 0.97$.
:::

[^six]: ![six]
  Each observation tosses a fair coin: left or right of the median. Only if all coins agree does the interval miss it. That an observation is equal to $m$ has the chance $0$, and we leave this case out.

*From the smallest to the largest of six observations* is a confidence interval for the median with a level above $0.95$, for every continuous law. Here the level is exact, and one did not have to say which continuous law it is. That the observations are independent was needed: six copies of one observation have $m$ between them with the chance $0$. The trick is the one that is behind most exact intervals: find something whose chance is the same for all parameters. Here it is the number of the observations below $m$.

::drills intervals

:::write whole-proof proof | From p-values to a list
For each parameter $\theta$ let $p_\theta$ be a random variable, a measurable function of the observation, with values from $0$ to $1$ and with $P_\theta(p_\theta(X) \le u) \le u$ for $0 \le u \le 1$. Let $0 < \alpha < \beta < 1$. Prove without looking back:

(a) $C_\alpha(x) = \{\theta : p_\theta(x) > \alpha\}$ is a confidence set of the level $1 - \alpha$.

(b) $C_\beta(x) \subseteq C_\alpha(x)$ for each $x$. What does this say in words?

(c) Give an example in which $C_\alpha(x)$ is empty for some $x$. What do you conclude from such an observation?
+++ hint
(a) When does $C_\alpha(X)$ fail to contain $\theta$? (c) Take a model with one parameter only.
+++
(a) $\theta \notin C_\alpha(X)$ means $p_\theta(X) \le \alpha$. If $\theta$ is the parameter, this has at most the chance $\alpha$.

(b) If $p_\theta(x) > \beta$, then $p_\theta(x) > \alpha$. Whoever promises more, and uses the same $p_\theta$, gives a longer list, or at least not a shorter one.

(c) Let there be one parameter only, and let $X$ be a number that is spread evenly from $0$ to $1$, with $p(x) = x$. For $x \le \alpha$ the list is empty. Whichever $\theta$ is the true parameter, an empty list means in particular that $p_\theta(X) \le \alpha$ has happened, and this event has at most the chance $\alpha$. If $\alpha$ is small, then either something rare has happened, or the model is wrong.
:::

:::recall guess
This was your answer at the beginning:
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- The level is a promise of the method, before the data are seen: for each parameter the list contains it with at least this chance.
- Test every parameter, and list those that are not rejected. The tests are the rows and the lists are the columns of one table.
- After the data have come, the level is not the chance that the true parameter lies in the list.
- If it never happened in $n$ independent trials with the same chance, a chance of $\frac3n$ or more is excluded at the level $0.95$, and smaller ones may well be there.
:::

## Problems

:::write no-better-guess proof | Can one do better behind the curtain?
The number is $\theta$, any real number, and you hear $\theta \pm 1$ twice, as in the opening. A rule names one number for each pair of results.

(a) Consider the parameters $0, 2, 4, \dots, 2K - 2$. Add up the chances to be right for all of them. Show that the cases in which the two results agree contribute at most $\frac{K+1}{4}$.

(b) Conclude that for each rule and each $\varepsilon > 0$ there is a $\theta$ for which the chance to be right is at most $\frac34 + \varepsilon$.

(c) Now take again the rule of the opening. Somebody uses it and reports after each result how sure they are: "certain" if the results differ, and "one half" if they agree. Why is this a better report than "three quarters", although this rule is right with the chance $\frac34$?
+++ hint
If the result is $x$ twice, only $x - 1$ and $x + 1$ are possible. Your rule names at most one of them.
+++
(a) If both results are $x$, then $\theta = x - 1$ or $\theta = x + 1$. For the parameters in question $x$ is one of the $K + 1$ numbers $-1, 1, 3, \dots, 2K - 1$. For each $x$ the rule is right for at most one $\theta$, and for this $\theta$ the result $x, x$ has the chance $\frac14$. So the sum is at most $\frac{K+1}{4}$.

(b) The cases with two different results contribute at most $\frac12$ for each $\theta$. So the sum of all the chances to be right is at most $\frac K2 + \frac{K+1}{4}$, and the average over the $K$ parameters is at most $\frac34 + \frac{1}{4K}$. At least one parameter is not above the average. Choose $K$ with $\frac{1}{4K} \le \varepsilon$.

(c) Each number is a chance that the rule of the opening is right. Over all cases it is $\frac34$. Given that the results differ it is $1$, and given that they agree it is $\frac12$, since heads twice and tails twice are equally likely and only the first makes the rule right. So the new report is calculated for the cases that resemble the observed one. Whether the two results agree says nothing about $\theta$, since it has the chance $\frac12$ for each $\theta$. But it says how much the data are worth. So one loses nothing if one takes it as known, and the statement fits the data. It is still a statement about the rule, for each $\theta$. It gives no chance to the number itself after one has heard $9$ and $9$.
:::

:::write shorter-interval proof | More observations, a shorter interval
Let $X_1, \dots, X_n$ be independent with the same continuous law and the median $m$, and let $n \ge 4$. Put them in order: $X_{(1)} < X_{(2)} < \dots < X_{(n)}$.

(a) How likely is $X_{(2)} < m < X_{(n-1)}$?

(b) What is the smallest $n$ for which this chance is at least $0.95$?

(c) The interval from $X_{(1)}$ to $X_{(n)}$ has a level near $1$ if $n$ is large. Why is it nevertheless a bad choice for a thousand observations?
+++ hint
Let $K$ be the number of observations below $m$. Which law does it have, and which values are allowed?
+++
(a) With the chance $1$ no observation is equal to $m$ and no two are equal. Let $K$ be the number of the observations below $m$. It is distributed like the number of heads in $n$ tosses of a fair coin. The condition says $2 \le K \le n - 2$. So the chance is $1 - 2 \cdot \frac{1 + n}{2^n}$.

(b) One needs $\frac{1+n}{2^{n-1}} \le 0.05$. For $n = 8$ it is $\frac{9}{128} \approx 0.07$, and for $n = 9$ it is $\frac{10}{256} \approx 0.04$. From $n$ to $n + 1$ the number $\frac{1+n}{2^{n-1}}$ is multiplied by $\frac{n+2}{2(n+1)} < 1$, so it becomes smaller at each step. So $n = 9$.

(c) The interval never becomes shorter with a new observation, and it becomes longer whenever a new extreme appears. With a thousand observations it reaches from one extreme to the other. One can cut off very many observations at both ends and still keep the level $0.95$. This gives a shorter interval for the same data. Suppose that the median is unique, and that the share of the data that remains on each side of the middle goes to $0$. Then the ends converge to the median with the chance $1$: for each $\varepsilon > 0$ less than one half of the law lies below $m - \varepsilon$, and less than one half above $m + \varepsilon$, and by the law of large numbers the same holds for the data from some $n$ on, with a fixed margin.
:::

:::write rows-and-columns proof | Rows and columns without chances
Let $X$ and $\Theta$ be any two sets, and mark some of the pairs $(x, \theta)$. For a set $S \subseteq \Theta$ let $S'$ be the set of all $x$ that are marked together with *every* $\theta \in S$. For a set $D \subseteq X$ let $D'$ be the set of all $\theta$ that are marked together with every $x \in D$.

(a) What is $\{x\}'$, if marked means "not rejected"? What is $D'$ if several people have made independent observations of the same parameter?

(b) Show that $S \subseteq T$ gives $T' \subseteq S'$, and that $S \subseteq S''$.

(c) Conclude that $S''' = S'$.

(d) Let $\Theta = X$ be the plane, with a pair marked if the two points have a distance of at most $1$. What is $\{x\}'$, and what is $S''$ for a set $S$ of two points with the distance $1$? A sketch is enough.
+++ hint
For (c) use (b) twice. The two sets $X$ and $\Theta$ may exchange their roles.
+++
(a) $\{x\}'$ is the confidence set of $x$. And $D'$ is the set of the parameters that none of the observations rejects, so it is the intersection of their confidence sets. Its level can be smaller: if each $\{x\}'$ comes from tests of the level $\alpha$, and two observations are independent, the intersection contains the true parameter with at least the chance $(1-\alpha)^2$.

(b) If $x$ is marked with all of $T$, then also with all of the smaller set $S$. And each $\theta \in S$ is marked together with every $x \in S'$, by the definition of $S'$. This says $\theta \in S''$.

(c) What was shown in (b) holds also with the roles of $X$ and $\Theta$ exchanged. So for the set $S'$ we have $S' \subseteq S'''$. From $S \subseteq S''$ we get $S''' \subseteq S'$ by turning the inclusion round.

(d) $\{x\}'$ is the disc with the radius $1$ around $x$. $S'$ is the intersection of the two discs around the two points, a lens. $S''$ is the set of all points that have at most the distance $1$ from every point of the lens. It consists of all points that lie in every disc of radius $1$ that contains both points: a thin lens between the two points, bounded by two arcs of radius $1$. *No chance was used here. The table with its rows and columns is the same one that joins fields and groups in Galois theory.*
:::
