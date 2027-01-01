---
id: dev.prob.independence.conditioning.two-hosts
title: What does new information do to a chance?
status: draft
commission: the reading "what-new-information-chance" of the inquiry "independence" in docs/proposals/levels (issue 3774)
mathematics: dev.prob.independence.conditioning.two-hosts/mathematics.yaml
raised: 2027-01-01
mathematics-changed: yes
assumes: [dev.prob.chance.symmetry.nine-or-ten, dev.prob.chance.functional.two-buses]
---

A prize lies behind one of three doors, each with the same chance. You choose door $1$. The host opens door $3$. It is empty. "Would you like to change to door $2$?"

Yesterday's host knew where the prize was. This host always opened one of the two other doors, and always an empty one. If both were empty, a fair coin decided.

Today's host knows nothing. This one tossed a fair coin between the two other doors, wherever the prize was, and it only happened that the door was empty.

You see exactly the same on both days.

:::write guess line | Your guess
How likely is it that the prize is behind your door, yesterday and today?
:::

## The news has a story

The prize is not behind door $3$. So doors $1$ and $2$ are left, and they were equally likely. This gives $\frac12$ for each, on both days. Many people stop here, and for one of the two days they are wrong.

What you have learned is not only *that door $3$ is empty*. You have learned that *the host opened door $3$, and it was empty*. This is news about a host, too, and what the host does depends on chance. So an outcome must say both: where the prize is, and which door is opened.

:::pause
Think of the whole chance $1$ as one unit of sand. Spread it over these pairs for yesterday, and then for today. How much lies on "prize behind $1$, door $3$ opened"? How much on "prize behind $2$, door $3$ opened"?
+++
Each place of the prize has $\frac13$. *Yesterday:* if the prize is behind door $1$, both other doors are empty, and door $3$ is opened with the chance $\frac12$. So this pair has the weight $\frac16$. If it is behind door $2$, the host *must* open door $3$. This pair has the whole $\frac13$.

*Today:* the coin decides in any case. Both pairs have the weight $\frac16$.
:::

Now the news comes. It [crosses out every outcome that would not have brought it][^hosts], and it says nothing more. Yesterday $\frac16$ and $\frac13$ are left for the doors $1$ and $2$, one to two. Today $\frac16$ and $\frac16$ are left, one to one. What is left has to be one whole unit again. So yesterday your door had the chance $\frac13$ and the other one $\frac23$. Today each has $\frac12$.

[^hosts]: ![hosts]
  A column for each place of the prize. Each cell says what the host does. The dark cells are left when door $3$ is opened and empty. Yesterday their areas are as $1$ to $2$, today they are equal.

*The same sight, and two different chances.* With yesterday's host the chance to win is twice as large for whoever changes as for whoever stays. That game is known as the *Monty Hall problem*.

## Why everything grows by the same factor

We enlarged the two weights by the same factor. Is this only a convention?

Suppose that $\omega$ had twice the weight of $\omega'$, and that the news fits both. What the news says about them, it says about both alike: they are still possible. So it gives no reason to change the proportion. If we accept only this, there is no choice left. In part (b) below, $E(X \mid B_j)$ is the average of $X$ for the new weights, after the news $B_j$. On a finite set every random variable has an expectation. On a countable set the weights are numbers $\ge 0$ with the sum $1$, and $X$ has an expectation if the sum of all $|X(\omega)|P(\omega)$ is finite.

:::atom prob.independence.conditioning | What learning an event does to the weights
Let $P$ be a probability on a countable set $\Omega$, and let $B$ be an event with $P(B) > 0$.

(a) There is exactly one probability $Q$ on $\Omega$ with $Q(B) = 1$ that keeps the proportions in $B$, so that $Q(\omega)\,P(\omega') = Q(\omega')\,P(\omega)$ for all $\omega, \omega' \in B$. For every event $A$ it gives
$$Q(A) = \frac{P(A \cap B)}{P(B)} .$$

(b) Let $B_1, B_2, \dots$ be finitely or countably many disjoint events with positive chances whose union is $\Omega$, and let $X$ be a random variable with an expectation. Then
$$E(X) = \sum_j P(B_j)\,E(X \mid B_j) .$$
:::

:::pause
Prove part (a). Fix $\omega \in B$ and add the equation over all $\omega' \in B$.
+++
On the left we get $Q(\omega)P(B)$, and on the right $Q(B)P(\omega) = P(\omega)$. So $Q(\omega) = \frac{P(\omega)}{P(B)}$ on $B$. Outside $B$ nothing is left, since $Q(B) = 1$. This shows that there is at most one such $Q$.

And these weights do what we want: they are not negative, their sum is $\frac{P(B)}{P(B)} = 1$, and they keep the proportions. The weights in $A$ have the sum $\frac{P(A \cap B)}{P(B)}$.
:::

The number $\frac{P(A \cap B)}{P(B)}$ is called the *conditional probability* of $A$ given $B$, and one writes $P(A \mid B)$. We also say "the chance of $A$ given $B$". 

The formula for $E(X)$ is called the *law of total expectation*. In $P(B_j)\,E(X \mid B_j)$ the factor $P(B_j)$ cancels, and the sum of $X(\omega)P(\omega)$ over $B_j$ is left. Together these sums go over all of $\Omega$. (For infinitely many outcomes one may group the terms in this way because the sum of all $|X(\omega)|P(\omega)$ is finite.) Think of [the two buses](/read/dev.prob.chance.functional.two-buses), and let every child name a number, say its age. The average over all children is the average of the averages in the buses, weighted by the numbers of children. Here the events $B_j$ are the buses. It looks harmless. It will soon forbid something that every guest of a game show would like to have.

## A host of your own

The two hosts differ only in how they choose. So let us describe any host by three numbers: how likely it is that door $3$ is opened if the prize is behind door $1$, behind door $2$, behind door $3$. Otherwise this host opens door $2$.

:::pause
You see door $3$ open and empty. Which of the three numbers do you need, in order to compare the doors $1$ and $2$? What about them matters?
+++
The third one is of no use. Outcomes with the prize behind door $3$ are crossed out, however many there were.

Let the first two be $h_1$ and $h_2$. The weights that are left are $\frac13h_1$ and $\frac13h_2$. So the chances of the doors $1$ and $2$ are as $h_1$ to $h_2$. Only this proportion matters.
:::

The lower field shows everything that such a host might let you see. If the prize itself is seen, this is drawn there as one case, behind whichever door it is. Make a host for whom it is better to stay. Then look for a true friend: a host with whom *every* sight, whatever it is, raises the chance of your door.

::live prob-independence/own-host

:::pause
There is no such friend. Which formula forbids it?
+++
The one with the buses. Let $X$ be $1$ if the prize is behind your door, and $0$ otherwise. Then $E(X) = \frac13$. So the chances of your door after each possible sight have the average $\frac13$, if each sight is weighted by its own chance. They cannot all be larger than $\frac13$.
:::

*Before the news, a chance is the average of what it can become.* This gives both answers once more, and now one sees why.

Yesterday you were sure to see an empty door. It could be door $2$ or door $3$, and with the fair coin these two sights treat your door alike. So both leave it the same chance. The average is $\frac13$, and so each of them is $\frac13$.

Today you might also have seen the prize itself, behind door $2$ or door $3$. We count this as one case, for both ways leave your door without a chance. It has the chance $\frac13$. Then the chance of your door falls to $0$. The coin treats the doors $2$ and $3$ alike, so an empty door $2$ and an empty door $3$ leave your door the same chance. In these two other games it has to rise to $\frac12$, or the average would be wrong.

*Yesterday the empty door was promised to you. Today you were lucky to see one.*

And how strongly does the empty door $3$ speak for door $2$ against door $1$? As $h_2$ to $h_1$. *The more likely a possibility makes the news, the more strongly the news speaks for it.* That is good for more than doors.

::drills news

## Back from the effect to the cause

A disease affects one person in a thousand. A test finds it in $99$ of $100$ ill people. It also gives a false alarm for $2$ of $100$ healthy ones. Somebody is tested positive. How worried should this person be?

:::pause
Guess first. Then think of $100\,000$ people, and count all those who are tested positive.
+++
There are $100$ ill people among them, and $99$ of these are tested positive. There are $99\,900$ healthy ones, and $2$ per cent of them, $1998$, get a false alarm. So of $2097$ people with a positive test only $99$ are ill. That is less than $5$ per cent.
:::

The test is good, and still it is nearly always wrong when it says "ill", because there are so many healthy people. Written as a rule, it is this. Its equation for $P(A)$ is called the *law of total probability*.

:::atom prob.finite.bayes | Bayes' formula
Let $B_1, \dots, B_n$ be disjoint events with positive chances whose union is $\Omega$, and let $A$ be an event with $P(A) > 0$. Then
$$P(A) = \sum_j P(A \mid B_j)\,P(B_j) ,$$
$$P(B_i \mid A) = \frac{P(A \mid B_i)\,P(B_i)}{\sum_j P(A \mid B_j)\,P(B_j)} .$$
:::

The weight of "cause $i$ and effect $A$" is $P(A \mid B_i)P(B_i)$, and the effect crosses out everything else. For two causes one can read it without any sum:

$$\frac{P(B_1 \mid A)}{P(B_2 \mid A)} = \frac{P(A \mid B_1)}{P(A \mid B_2)} \cdot \frac{P(B_1)}{P(B_2)} ,$$

if none of the three numbers below a line is zero. The proportion before the news is multiplied by one number. For the doors it was $h_1$ to $h_2$. For the test it is $0.99$ to $0.02$, and that is $49.5$.

:::pause
Before the test the chances for "ill" and "healthy" are as $1$ to $999$. How are they after a positive test? And how are they if the same test is positive a second time? Suppose that among the ill, and also among the healthy, the second result is independent of the first.
+++
After the first they are as $49.5$ to $999$, and this is the small chance from above. The second test multiplies once more by $49.5$. Then they are as $2450.25$ to $999$, and the chance of being ill is about $71$ per cent.
:::

So one positive test is no verdict, and two are a serious matter. *Evidence multiplies.* If the causes are the possible laws behind some data, this is a whole way of doing statistics. [What should one believe after seeing the data?](/read/dev.prob.statistics.bayes.weighed-boxes)

::drills causes

## Better in each part, and worse in all

Two treatments for kidney stones were compared, and $350$ patients got each of them. These are the numbers of successes.

| | treatment $A$ | treatment $B$ |
|---|---|---|
| small stones | $81$ of $87$, $93\,\%$ | $234$ of $270$, $87\,\%$ |
| large stones | $192$ of $263$, $73\,\%$ | $55$ of $80$, $69\,\%$ |
| all | $273$ of $350$, $78\,\%$ | $289$ of $350$, $83\,\%$ |

$A$ is better for small stones and better for large ones, and $B$ is better for all. There is no error in the table. This is called *Simpson's paradox*.

:::pause
Each total rate is an average of the two rates above it. With which weights?
+++
With the shares of small and large stones among the patients *of this treatment*. For $A$ these are about $25$ and $75$ per cent, and for $B$ about $77$ and $23$ per cent.
:::

:::atom prob.finite.false-simpson | Better in every part is not better in all
*It is false* that a treatment with the higher rate of success for small stones, and also for large stones, must have the higher rate for all patients together.
:::

Large stones are harder to cure, and the doctors gave $A$ mostly to [the patients with large ones][^areas]. So the two totals do not compare the treatments. They compare $A$ on difficult cases with $B$ on easy ones.

[^areas]: ![areas]
  The width is the share of the patients, small stones left, large stones right, and the height is the rate of success. The shaded area is the total rate. Each block of $A$ is higher, and $B$ still has the larger area, because its wide block is a high one.

With equal weights nothing can turn round, for then the better rate in each part gives the better average. Of all $700$ patients $357$ had small stones, which is $51$ per cent. Take these weights for both treatments. Then $A$ has a rate of $0.51 \cdot \frac{81}{87} + 0.49 \cdot \frac{192}{263} \approx 0.83$, and $B$ has $0.51 \cdot \frac{234}{270} + 0.49 \cdot \frac{55}{80} \approx 0.78$. *The two totals have changed places.*

So should one never trust the total? That would be wrong, too. Suppose that a fair coin decides who gets a drug, that the drug works by lowering the blood pressure, and that somebody sorts the patients by their pressure *after* the treatment. Then the drug itself has put people into the better group, and the comparison within the groups hides just what it does. Here one should look at the total.

A table for the drug could show exactly the same numbers as the one for the stones. So no calculation tells which of the two cases it is. One has to ask, as with the host, *how the table came about, and who chose the weights.*

:::recall guess
Your door had the chance $\frac13$ yesterday and has $\frac12$ today. Whoever wrote the same number twice has looked at the door and not at the host. You wrote:
:::

News can move a chance up or down, but nobody can know beforehand that it will go up. It can also leave it exactly as it was. [When does one observation say nothing about another?](/read/dev.prob.independence.product.sum-seven)

:::write whole-proof proof | There is only one way
Let $P$ be a probability on a countable set $\Omega$ and $B$ an event with $P(B) > 0$. Show without looking back that there is exactly one probability $Q$ with $Q(B) = 1$ that keeps the proportions of the weights within $B$. What is $Q(A)$ for an event $A$?
+++ hint
Write "keeps the proportions" without a fraction, since some weights may be zero. Then add.
+++
The condition is $Q(\omega)P(\omega') = Q(\omega')P(\omega)$ for all $\omega, \omega' \in B$. Let $Q$ be as wanted. Add over all $\omega' \in B$: $Q(\omega)P(B) = Q(B)P(\omega) = P(\omega)$. So $Q(\omega) = \frac{P(\omega)}{P(B)}$ for $\omega \in B$. Outside $B$ the weights of $Q$ have the sum $1 - Q(B) = 0$, so each of them is $0$. Hence there is at most one $Q$.

Conversely, define $Q$ by these weights. They are not negative, and their sum is $\frac{P(B)}{P(B)} = 1$. Both sides of the condition are $\frac{P(\omega)P(\omega')}{P(B)}$. So there is such a $Q$. The weights in $A$ have the sum $Q(A) = \frac{P(A \cap B)}{P(B)}$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- News crosses out the outcomes that would not have brought it, and enlarges all others by the same factor. This is the only way to keep their proportions.
- If chance helped to decide which news you would hear, each outcome must also say how that chance fell. Ask how you came to know.
- Before the news, a chance is the average of what it can become. If one possible sight raises it, another one lowers it.
- For two possible causes, the proportion of their chances is multiplied by the proportion in which they would have brought the news.
- A total rate is an average with weights. Before you compare two totals, ask where their weights come from.
:::

## Problems

::problem x.prob.independence.two-children

:::write prisoners proof | The guard's answer
Three prisoners $a$, $b$ and $c$ sit in separate cells. One of them will be set free tomorrow, chosen with equal chances, and the guard knows which one. Prisoner $a$ says to the guard: "At least one of $b$ and $c$ will stay. So you tell me nothing about myself if you name one of them who will stay." The guard always answers by naming exactly one of $b$ and $c$, and only one who will stay. Prisoner $a$ knows this. The guard says: "$b$ will stay." Now $a$ thinks: "Only $c$ and I are left. So my chance has risen from $\frac13$ to $\frac12$."

(a) If both $b$ and $c$ stay, let the guard name $b$ with the chance $h$. What is the chance of $a$ after this answer, and what is that of $c$?

(b) For which $h$ has the answer told $a$ nothing about their own chance? For which $h$ is $a$ right about $\frac12$?

(c) Prisoner $a$ thinks on: "If the guard had named $c$, my chance would have risen to $\frac12$ as well. So I only have to ask, and I am better off." How does one see without any calculation that this is wrong? Then calculate the chance of $a$ after the answer "$c$", and check it.
+++ hint
(a) This is the game of the doors, with another ending. Which outcomes bring the answer "$b$ will stay"?
+++
(a) The answer "$b$" comes with the weight $\frac13h$ if $a$ is set free, with $\frac13$ if $c$ is, and never if $b$ is. So the chances of $a$ and $c$ are $\frac h{1 + h}$ and $\frac1{1 + h}$.

(b) $\frac h{1 + h} = \frac13$ exactly if $h = \frac12$, so for a guard who tosses a fair coin. And $\frac h{1 + h} = \frac12$ exactly if $h = 1$, for a guard who names $b$ whenever this is true.

(c) One of the two answers is sure to come. So $\frac13$ is the average of the two chances that $a$ can have afterwards, and they cannot both be $\frac12$.

The answer "$b$" has the chance $\frac{1 + h}3$. The answer "$c$" comes with $\frac13(1 - h)$ if $a$ is set free and with $\frac13$ if $b$ is, together $\frac{2 - h}3$, and then $a$ has the chance $\frac{1 - h}{2 - h}$. Both answers have a positive chance. The average is $\frac{1 + h}3 \cdot \frac h{1 + h} + \frac{2 - h}3 \cdot \frac{1 - h}{2 - h} = \frac h3 + \frac{1 - h}3 = \frac13$. *If one answer would raise your hopes, another possible answer must lower them.*
:::
