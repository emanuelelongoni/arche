---
id: dev.prob.chance.no-equal-weights.mine-or-yours
title: Can one draw a whole number, all with the same chance?
status: draft
commission: the reading "can-any-number-be-drawn" of the inquiry "chance-means" in docs/proposals/levels (issue 3774)
mathematics: dev.prob.chance.no-equal-weights.mine-or-yours/mathematics.yaml
raised: 2027-01-01
mathematics-changed: yes
assumes: [dev.prob.chance.symmetry.nine-or-ten, dev.ana.exchange.double-sum.coins-and-debts, dev.ana.series.blocks.over-the-edge]
---

We play a game. Each of us draws a positive whole number, you one and I one, and all numbers have the same chance. The larger number wins.

I look at mine. It is $1\,000\,000$. That sounds large, but only $999\,999$ numbers are smaller, and infinitely many are larger. So I am sure that yours is larger, and I would like to give up.

You look at yours, and whatever it is, you think the same. *You* are sure that mine is larger.

:::write guess line | Your guess
Who is right?
:::

## Both of us are sure

Two numbers cannot each be larger than the other. But your argument is mine, with the names exchanged. Where is the mistake?

Begin with something harmless. Draw both numbers from $1, 2, \dots, n$, all with the same chance, and mine without regard to yours. If mine is $k$, then $n - k$ of the $n$ numbers are larger. So yours wins with the chance $1 - \frac kn$.

:::pause
Keep $k = 1\,000\,000$ and let $n$ grow. What happens to this chance? And what is the chance that you win if we have *not yet* looked at any number?
+++
$1 - \frac kn$ tends to $1$. So if $n$ is large enough, I can say of this one number $k$ that you win, and the chance that I am wrong is as small as I like. But it is never $0$.

Before anybody looks, there are $n^2$ pairs of numbers, all equally likely. In $n$ of them both numbers are equal. The others go in twos, $(a, b)$ with $(b, a)$, and you win in one of each two. So you win with the chance $\frac{n^2 - n}{2n^2} = \frac12 - \frac1{2n}$, always less than one half.
:::

::live prob-chance/own-number

For each $n$ all is well. If $n$ is large, the number that is drawn is usually large, and a number up to a fixed $k$ becomes rare. The trouble only begins if one says "and now $n$ is infinite" and keeps both statements: that after looking I am sure to lose, and that before looking we are equally good. So we have to ask whether there is such a draw at all.

## Lay out the sand

A draw from all positive whole numbers has the outcomes $1, 2, 3, \dots$ They can be listed, and each should get a weight. Again think of one unit of sand, to be laid out along an endless road.

What must hold for infinitely many outcomes? For finitely many we added the weights. We go on doing so, one step further: if $A_1, A_2, A_3, \dots$ is a sequence of events that exclude one another, then

$$P(A_1 \cup A_2 \cup \cdots) = P(A_1) + P(A_2) + \cdots$$

This is called [*countable additivity*][^why]. The whole road has the chance $1$, and no event has a chance below $0$.

[^why]: *Why ask for this?* It says that no sand gets lost. All that lies on the road lies at some place of the road. Without the rule, each single place could be empty and the whole road still hold one unit.

:::pause
Every number gets the same weight $c$. Can $c$ be positive? Can it be $0$?
+++
If $c > 0$, take more than $\frac1c$ numbers. Together they already have a chance above $1$. That is too much.

If $c = 0$, then the whole road has the chance $0 + 0 + 0 + \cdots = 0$, and not $1$. That is too little.
:::

*Zero is too little, and everything else is too much.*

:::atom prob.chance.no-equal-weights | No fair draw from an endless list
Let $\Omega$ be a set that is finite or can be listed. Let $P$ give each subset a number $\ge 0$, with $P(\Omega) = 1$, such that $P$ is additive for every sequence of subsets of which no two have an element in common.

Then $P$ is given by its weights: they have the sum $1$, and $P(A)$ is the sum of the weights of the elements of $A$. Conversely, all weights $\ge 0$ with the sum $1$ give such a $P$.

If $\Omega$ is infinite, the weights are not all equal.
:::

The part about weights holds for a simple reason. First, the empty set has the chance $0$: put the empty set again and again after $\Omega$, and the sum must still be $1$. Now the set $A$ is the union of its single elements, and these can be listed, with empty sets after them if there are only finitely many. So the rule for sequences adds them up. Conversely, if weights are given and $A$ is cut into $A_1, A_2, \dots$, one may add the weights of $A$ in groups, first within each $A_i$ and then over $i$. [This is allowed because no weight is negative.](/read/dev.ana.exchange.double-sum.coins-and-debts)

A set of outcomes that is finite or can be listed, with weights of the sum $1$, is called a *discrete* or *countable probability space*.

## Heaps that halve

If the weights are not equal, the road can be endless without any trouble. [Lay half of the sand][^heaps] on $1$, half of the rest on $2$, half of what is left on $3$, and so on. The number $n$ gets $\frac1{2^n}$, and [the sum of all is $1$](/read/dev.ana.series.blocks.over-the-edge).

[^heaps]: ![heaps]
  Above: heaps that halve. All the sand finds a place. Below: equal heaps on the first $5$, the first $10$ and the first $20$ numbers. The more numbers, the thinner the layer, and in the limit nothing is left at any single place.

This is a real draw. Toss a fair coin, each time independently of all other tosses, until heads comes for the first time, and let the number of tosses be the outcome. Imagine that one goes on tossing after that. Then the first $n$ tosses can show $2^n$ words, all equally likely, and exactly one of them has heads in the last place only. So the number $n$ has the chance $\frac1{2^n}$. These chances have the sum $1$, so for the case that heads never comes only the chance $0$ is left. These weights are called the *geometric distribution*.

:::pause
We play our game with this draw, and now I look at my number and it is $k$. How likely is it that yours is larger, if your tosses are independent of mine? For which $k$ would I give up?
+++
Yours is larger if your first $k$ tosses are all tails. This has the chance $\frac1{2^k}$, so I am never sure that you win. With $k = 1$ I may give up, for I cannot win. But already with $k = 2$ you beat me with the chance $\frac14$, and I beat you with the chance $\frac12$. With my million I would be delighted.
:::

"Only finitely many numbers are smaller, and infinitely many are larger" is still true. But it is not the *number* of larger numbers that counts. It is the sand that lies on them.

::drills weights

## Shifts

Where did the equal weights come from? On a die they come from symmetries. If a group of symmetries that change no chance carries each outcome to every other one, [then all outcomes are equally likely](/read/dev.prob.chance.symmetry.nine-or-ten).

The integers $\dots, -2, -1, 0, 1, 2, \dots$ have shifts. A shift $x \mapsto x + a$ carries $x$ wherever we like. Suppose that no shift changes a chance. As for the die, all weights must then be equal. What breaks here? *The last step, where $1$ is divided by the number of outcomes.* Now the argument works against us: a probability that no shift changes would have equal weights, and there is none.

:::pause
Let a group move the elements of a set that can be listed. For which groups is there no probability at all that they leave unchanged? Look at the orbits.
+++
For those whose orbits are all infinite. Suppose that the group changes no chance. Then the weights are equal within each orbit. An orbit is infinite, so its weights must all be $0$. If this holds for every orbit, all weights are $0$, and their sum is not $1$.

As soon as there is one finite orbit, one can give all the sand to it, in equal parts, and nothing changes. So the question is only whether there is a finite orbit.
:::

This is the whole truth about symmetries and lists: *a group that acts on a set which can be listed leaves some probability unchanged exactly if it has a finite orbit.* Turning a coin over has one. Shifting the integers has none.

## But half of all numbers are even

Something in you may still protest. Surely a whole number is even with the chance $\frac12$. Everybody says so. What do they mean?

They mean this. Among the numbers $1, \dots, n$ count those that belong to a set $A$, and divide by $n$. Call this part $a_n(A)$. If it tends to a limit as $n$ grows, we call the limit the *share* of $A$. It is also known as the *natural density*. The even numbers have the share $\frac12$, and the multiples of $7$ have the share $\frac17$. A shift does not change a share, since it changes the count by at most a fixed number.

That looks exactly like the fair draw that cannot exist. So one of the rules must break.

:::pause
Two sets without a common element have shares. What is the share of their union? And now think of the set $\{1\}$, the set $\{2\}$, the set $\{3\}$, and so on. What is the share of each, and what is the share of all together?
+++
For two sets the parts $a_n$ are added for each $n$, and the limit of a sum is the sum of the limits. So the shares are added, and the same holds for any finite number of sets.

The set $\{k\}$ has the part $\frac1n$ as soon as $n \ge k$, and its share is $0$. All of them together are all numbers, with the share $1$. But $0 + 0 + 0 + \cdots = 0$.
:::

:::atom prob.chance.false-frequency | Shares are not chances
*It is false* that shares may be added along a sequence of sets that exclude one another. Each single number has the share $0$, and all numbers together have the share $1$.
:::

For each $n$ the unit of sand is all there, but it is spread over $n$ places. A fixed place sees less and less of it. *In the limit the sand has not vanished. It has moved away along the road, past every place that one watches.* If one first adds over all places and then lets $n$ grow, one gets $1$. If one first lets $n$ grow at each place and then adds, one gets $0$.

So "half of all numbers are even" is a true sentence about shares. It is not the chance of an event for some draw with equal weights.

One can choose to give up the rule for sequences, and only ask for sums of finitely many events. Then one *can* give every set of positive whole numbers a chance, in such a way that no shift changes any chance. [For this one gives a limit also to bounded sequences that have none](/read/dev.ana.duality.banach-limit.never-settles), and in such a way that the limit of a sum is the sum of the limits and that a shift of the sequence changes no limit. The chance of $A$ is then the limit that is given to the sequence which is $1$ on $A$ and $0$ elsewhere. The proof linked here uses a form of the axiom of choice and does not tell how to write such a limit down. We keep the rule. Without it our game would be strange. Every number up to $k$ together would have the chance $0$, for each $k$. So if each of us, after looking, leaves the chances for the other number as they were, we both know already now that after looking we shall feel sure to lose.

::drills shares

## Who is right?

Neither of us. There is no such draw, and from an impossible assumption one can prove anything, also that each of us wins.

One can even watch the game destroy itself. Let the two numbers be drawn independently, with the rule for sequences. Suppose that yours is larger with the chance $1$, *whatever* $k$ I find. What do I know before I look? I have to add over all $k$ the chance that I find it, times $1$. The sum is $1$, so yours is surely larger. You do the same, and mine is surely larger. Both cannot be. *To go from "whatever I may see" to "before I look", one adds along a sequence.* That step is the rule that an equal draw breaks.

:::recall guess
If your answer was "nobody", ask yourself what you had against the game. It was not that people cannot name huge numbers. *There are no weights for it.* You wrote:
:::

The question comes in disguise, too. Somebody says "choose any whole number at random", or "I know nothing about this number, so all are equally likely". The last problem is a famous case.

## A game that does exist

Here is a game that begins almost like ours. I write two different positive whole numbers on two cards, any two I like, and lay them face down. You choose a card with a fair coin and look at it. Then you have to say whether the number on the *other* card is larger or smaller.

:::pause yes
You know nothing about how I choose my numbers. Is there a way to be right with a chance above one half, whatever I have written?
+++
Yes, and the heaps that halve are all you need. Before you look, toss a fair coin until heads comes, independently of everything else, and let $T$ be the number of tosses. If the card shows a number that is at most $T$, say "the other one is larger". If it shows more than $T$, say "smaller".

Let my numbers be $a < b$. If $T$ is less than both, you say "smaller" in any case, and you are right for one card of the two. If $T$ is at least $b$, you always say "larger", and again you are right for one of the two. But if $a \le T < b$, you are right *whichever* card you see. So your chance is
$$\frac12 + \frac12\,P(a \le T < b) ,$$
and this is more than $\frac12$, because $T = a$ has a chance above zero.
:::

So toss a fair coin until heads comes, let $T$ be the number of tosses, and then look at your card. Say "larger" exactly if your card shows at most $T$. Here you can test it on any two different numbers from $1$ to $9$.

::live prob-chance/own-cards

If my numbers are near a million, your advantage is unimaginably small. It is never zero, even if I know your rule. Nobody had to assume anything about my numbers. Both draws in the game are your own. The calculation uses that the coin that chooses the card is fair, and that $T$ is independent of it. But $T$ does not need equal weights. With such a coin you win against every pair of numbers exactly if $T$ has a chance above zero for every number. *An endless list cannot give all numbers the same positive chance. But it can give every number some positive chance, and this is enough to win.*

::drills cards

:::write whole-proof proof | No equal weights
Let $P$ give each set of positive whole numbers a number $\ge 0$, with $P = 1$ for the set of all, and additive for sequences of sets of which no two have an element in common. Show without looking back that the single numbers do not all have the same chance.
+++ hint
Call the common chance $c$. There are two cases.
+++
Suppose that $P(\{n\}) = c$ for all $n$. The set of all positive whole numbers is the union of the sequence $\{1\}, \{2\}, \{3\}, \dots$, of which no two have an element in common. So
$$1 = c + c + c + \cdots .$$
If $c = 0$, the right side is $0$. If $c > 0$, choose a whole number $m > \frac1c$. The first $m$ terms have the sum $mc > 1$, and the others are not negative. So the right side is larger than $1$. Both are impossible.
:::

With infinitely many outcomes in a list an average is an infinite sum, too, and it need not exist. [Which rules for finite sums does it keep?](/read/dev.prob.chance.tail-sum.double-until-you-win) And there are chances on sets that cannot be listed. [There each single outcome can have the chance zero, without any contradiction.](/read/dev.prob.chance.endless.whatever-comes)

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Before you use a chance, ask whether it exists. Weights on a list must have the sum $1$.
- Equal weights on an endless list are too little if they are zero, and too much if they are not.
- What counts is not how many outcomes an event has, but how much weight lies on them.
- Shares of sets of numbers add up for finitely many sets of which no two have an element in common. Along a sequence of such sets this can fail.
- Weights that are all positive do exist, and sometimes this is all that one needs. With them one can even guess which of two unknown numbers is larger, and be right more than half of the time.
:::

## Problems

::problem x.prob.chance.first-digit

:::write two-envelopes proof | The other envelope
There are two envelopes, and one holds twice as many coins as the other. Whatever amounts were prepared, a fair coin then decides which of the two you get. You open it and find $a$ coins. You think: "The other one holds $2a$ or $\frac a2$ coins, each with the chance $\frac12$. On average that is $\frac54a$, more than I have. So I should change." But you would think so for every $a$, and then you need not even open the envelope. And the owner of the other envelope thinks the same.

Suppose that the smaller amount is always one of $1, 2, 4, 8, \dots$, and that it is $2^k$ with the chance $w_k$, for $k = 0, 1, 2, \dots$

(a) How likely is it that you find $2^k$ coins and the other envelope holds more? How likely is it that you find $2^k$ and the other one holds less, for $k \ge 1$?

(b) For which weights is the first line of your thought right for every $a = 2^k$ with $k \ge 1$? Conclude that there are none.

(c) Now let $w_k = \frac1{2^{k+1}}$. You find $2^k$ coins with $k \ge 1$. For which of these $k$, if for any, is it good to change, if one compares averages?
+++ hint
(a) Which pair of amounts was prepared, and which of the two envelopes did you get?
+++ hint
(b) "Each with the chance $\frac12$" means that the two chances in (a) are equal and not $0$.
+++
(a) The other envelope holds more if the pair $2^k, 2^{k+1}$ was prepared and you got the smaller amount: $\frac12w_k$. It holds less if the pair $2^{k-1}, 2^k$ was prepared and you got the larger one: $\frac12w_{k-1}$.

(b) If $w_k = w_{k-1} = 0$, one never finds $2^k$ coins. Otherwise, if one finds them, both cases are equally likely exactly if $w_k = w_{k-1}$. If this holds for every $k \ge 1$, all weights are equal. But there are infinitely many of them, so their sum is not $1$. Hence the thought is wrong for at least one amount, whatever the weights are. *Its first line is the impossible draw in disguise: it takes all powers of two to be equally likely.*

(c) That you find $2^k$ and the other one holds more has the chance $\frac12w_k$, and that it holds less has the chance $\frac12w_{k-1} = w_k$. So among the draws in which you find $2^k$, "more" has the chance $\frac13$ and "less" the chance $\frac23$. If one changes, the average gain is $\frac13 \cdot 2^k - \frac23 \cdot 2^{k-1} = 0$. So for these weights it makes no difference for any $k \ge 1$. If you find a single coin, the other envelope holds two, and you change.

*If the weights fall more slowly, say $w_k = \frac13 \cdot \left(\frac23\right)^k$, then it is good to change for every amount that you may find. With one coin this is certain. And for $k \ge 1$ we have $w_k \cdot 2^k = \frac43 \cdot w_{k-1} \cdot 2^{k-1}$, so the gains outweigh the losses. Here the chances exist, and the riddle comes back. What breaks now is the average: already the smaller amount has the average $\frac13 + \frac13 \cdot \frac43 + \frac13 \cdot \left(\frac43\right)^2 + \cdots$, and this is infinite.*
:::
