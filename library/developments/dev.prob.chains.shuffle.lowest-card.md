---
id: dev.prob.chains.shuffle.lowest-card
title: How many shuffles are enough?
status: draft
commission: the reading "how-many-shuffles" of the inquiry "chains" in docs/proposals/levels (issue 3234)
mathematics: dev.prob.chains.shuffle.lowest-card/mathematics.yaml
raised: 2026-12-30
mathematics-changed: yes
assumes: [dev.prob.chains.forget.six-starts]
---

Here is a very simple way to shuffle. Take the top card of the deck and put it back at any place, each place with the same chance. Do this again and again.

The orders of $52$ cards are the states of a chain. Its matrix $P$ has $52!$ rows, and nobody can write it down. But this chain forgets its start: the rows of $P^t$ become more and more equal, and in the end every order is equally likely. But when is the end?

*Is the deck shuffled after $52$ of these moves, one for each card?*

:::write guess line | Write your guess
How many moves are needed until the deck is as good as random? And how would you find out that it is not?
:::

::live prob-chains/own-deck

## One event is enough

Look at the card that is lowest at the beginning. It stays the lowest as long as nothing is put below it.

:::pause
What is the chance that this card is still the lowest after $52$ moves, at least? What is it in a random deck?
+++
As long as no card has gone below it, only one of the $52$ places is below it. So in each move, if it has not happened before, it happens with the chance $\frac1{52}$ only. The chance that it never happens in $52$ moves is $\left(\frac{51}{52}\right)^{52} \approx 0.364$. In a random deck each card is the lowest with the chance $\frac1{52}$, which is less than $0.02$.
:::

So whoever bets on the old lowest card wins more than eighteen times as often as they should. *After $52$ moves the deck is far from shuffled*, and we have not even looked at the other cards.

This tells us what "as good as random" should mean. No bet of any kind should win more often than it should, up to a small difference. A bet is an event, a set $A$ of orders. So we compare two distributions $\mu$ and $\nu$ by their *worst* event.

:::atom prob.mixing.distance | The distance of two distributions
The *total variation distance* of two distributions $\mu$ and $\nu$ on a finite set is the largest difference that an event can have:
$$\|\mu - \nu\| = \max_A|\mu(A) - \nu(A)| = \tfrac12\sum_x|\mu_x - \nu_x| .$$
It is also the least chance with which two walkers can be at different places, if one is distributed by $\mu$ and the other one by $\nu$.
:::

:::pause
There are more than $10^{67}$ orders. Which event $A$ is the worst?
+++
Take all $x$ with $\mu_x > \nu_x$ and no others. Each of them makes the difference larger, and none of the others would make it larger. *Draw the two distributions as heaps on one board. The distance is what one of them has outside of the other.* The two parts outside are equally large, because both heaps have the size $1$. This is where the factor $\frac12$ comes from.
:::

:::figure heaps
Two distributions as heaps on one board. The pale part belongs to both. Green is what the first has more, brown what the second has more. These two parts are equally large, and each of them is the distance.
:::

One event is enough to show that a deck is *not* shuffled. To show that it is, one needs all events at once. How can one do this for so many orders?

::drills distance

## Below the red card

Mark the lowest card in red. Now and then a card is put below it, and slowly the red card rises.

:::pause
Three cards have come below the red one. What do we know about their order?
+++
All six orders are equally likely. The first card came alone. The second one was put above or below it, with the same chance. The third one had three places, with equal chances. *Below the red card there is perfect chance.*
:::

Above the red card there lies history, below it only chance. One day the red card is at the top.

:::pause
At this moment all $51$ other cards are in a perfectly random order. Is the deck shuffled now?
+++
No, because one knows the top card: it is red. But *make one more move*. Now the red card comes to any place, and every order of the whole deck has exactly the same chance.
:::

Let $T$ be the number of moves up to and including this last one. After $T$ moves the order is not only nearly random, but exactly. This holds whatever the value of $T$ is, early or late. And further moves do no harm.

So we may argue like this. After $k$ moves either $T \le k$, and then the order is perfectly random. Or $T > k$, and then we know nothing. For every event the chance therefore differs from the right one by at most the chance of the second case:
$$\text{distance after } k \text{ moves} \le P(T > k) .$$

*We have not calculated a single chance of an order. We have waited for the right moment.*

## How long does the red card need?

If $i - 1$ cards lie below the red one, the next card comes below it with the chance $\frac in$. For this one waits $\frac ni$ moves on average. These are the waits for $i = 1, \ldots, n - 1$, and the one last move is $\frac nn$. So on average $T$ is
$$n\left(1 + \tfrac12 + \tfrac13 + \cdots + \tfrac1n\right) ,$$
and this is about $n\log n$. For between $i$ and $i + 1$ the function $\frac1x$ lies between $\frac1{i+1}$ and $\frac1i$. If one adds up the areas from $1$ to $n$, one sees that $\log n$ is at most the sum in the bracket and at least this sum minus $1$. So the mean is at least $n\log n$ and at most $n\log n + n$. For $52$ cards it is about $236$.

These waits are known from collecting pictures. Let there be $n$ different ones, and let each purchase give each of them with the same chance, independently of the other purchases. Then the last new one takes $n$ purchases on average, the one before it $\frac n2$, and so on. The same chances occur, in the reversed order. And in both cases the waits are independent of each other, because each one uses only new purchases or new moves. So $T$ has the same distribution as the number of purchases until the album is full.

:::pause
What is the chance that the album is not full after $k$ purchases? Find a bound: one given picture is missing with the chance $\left(1 - \frac1n\right)^k$.
+++
At least one of the $n$ pictures must be missing. So the chance is at most $n\left(1 - \frac1n\right)^k \le n\,e^{-k/n}$.
:::

:::atom prob.chains.shuffle | Enough
After $k \ge n\log n + cn$ moves with $c \ge 0$ the chance of every event differs from the right one by at most $e^{-c}$.
:::

For $52$ cards this gives at most $1$ percent after $445$ moves.

::drills red

## And before that?

Perhaps the deck is ready much earlier, and only our proof is clumsy. But the opening shows how to go on. There we looked at one low card. Now we look at several of them.

Take the $j$ lowest cards. As long as the highest one of them has not come to the top, none of them has been moved. So *they still lie in their old order*, perhaps with other cards in between. In a random deck this has the chance $\frac1{j!}$. And a calculation with averages shows that the highest one of them is still under way for a long time.

:::atom prob.mixing.top-to-random | Not enough
If $0 \le k \le n\log n - cn$ with $c \ge 0$, then after $k$ moves the $j$ lowest cards are in their old order with a chance of at least $1 - j\,e^{-c}$. In a random deck the chance is $\frac1{j!}$.
:::

:::pause
Take $j = 8$ and $c = 6$. What are the two chances? For which decks does this say something?
+++
At least $1 - 8e^{-6} > 0.98$ against $\frac1{40320}$. So a bet on these eight cards is nearly always won, and in a random deck nearly never. But the number $n\log n - 6n$ must not be negative, so there must be more than $e^6 \approx 403$ cards. *For $52$ cards one takes fewer.* After $100$ moves the three lowest cards are in their old order with a chance of at least $0.6$, against $\frac16$.
:::

For a million cards $n\log n$ is about $13.8$ million. A time of $6n$ moves before it the deck is nearly untouched in one respect, and $6n$ moves after it no event is wrong by more than $e^{-6} < 0.0025$. *The deck does not become random little by little. It is not shuffled for a long time, and then it is, rather suddenly.*

This holds for every accuracy, if the deck is large enough. Let $\varepsilon > 0$. Take $j$ with $\frac1{j!} < \frac\varepsilon2$ and then $c$ with $j\,e^{-c} < \frac\varepsilon2$. For all large $n$ the distance is more than $1 - \varepsilon$ after $n\log n - cn$ moves, rounded down to a whole number, and less than $\varepsilon$ after $n\log n + cn$ moves, rounded up. Between them lie less than $2cn + 2$ moves, and this is a smaller and smaller part of $n\log n$. This is called a *cutoff*.

:::figure cutoff
The exact distance for 13, 52 and 1000 cards, calculated after every move, after every second and after every 77th move and joined by lines. The time is measured in units of n log n moves.
:::

Our simple way to shuffle is a slow one. For the usual riffle shuffle one cuts the deck near the middle and lets the two parts fall into each other. In the model of Gilbert, Shannon and Reeds the size of the first part is the number of heads in $52$ tosses of a fair coin, and all ways to put the two parts into each other are equally likely. Dave Bayer and Persi Diaconis found an exact formula for the distance in 1992. With $52$ cards it is still about $0.334$ after seven shuffles, and from then on each further shuffle makes it about half as large. Only after $13$ shuffles it is less than $1$ percent.

:::write whole-proof proof | At most the chance that one still waits
A deck of $n \ge 2$ cards is shuffled by taking the top card and putting it back at any place, each with the chance $\frac1n$. Let $T$ be the number of the first move in which the card that was lowest at the beginning is taken from the top. Prove that after $k$ moves the chance of every set $A$ of orders differs from $\frac{|A|}{n!}$ by at most $P(T > k)$.
+++ hint
Show first that the cards below the marked one are always in a perfectly random order.
+++
*Below the marked card.* Keep a protocol of the moves before $T$. For a card that is put above the marked one write down its place. For a card that is put below it write down only that it goes below, and not where. The protocol tells which card is on top each time, because the places below the marked card have no influence on the cards above it. So it tells which cards came below, and when.

Let the protocol be given. If $i$ cards lie below the marked one and another one comes, it is at each of the $i + 1$ places there with the same chance, independently of the places before. If all $i!$ orders of the cards below were equally likely before, now all $(i + 1)!$ orders are. With $i = 0$ this begins. So *for every protocol* all orders of the cards below are equally likely.

*The move $T$.* The protocol also tells the value of $T$. Just before this move the marked card is at the top, and the $n - 1$ others lie below it in a perfectly random order, whatever the protocol is. It is put at any of the $n$ places with the same chance. So after the move all $n!$ orders are equally likely, *for every value of $T$*. Each further move is independent of the order and leaves it so: for every place of the card that is moved, different orders become different orders.

*The end.* Let $q$ be the chance of $A$ after $k$ moves, and $u = \frac{|A|}{n!}$. If $T \le k$, the chance of $A$ is $u$. If $T > k$, it is some number $q'$ between $0$ and $1$. So $q = P(T \le k)\,u + P(T > k)\,q'$, and $q - u = P(T > k)(q' - u)$. The absolute value is at most $P(T > k)$.
:::

:::recall guess
Fifty-two moves are not enough, and this is shown by one single card. On average the perfect moment comes after about $236$ moves, and after $445$ no event is wrong by more than $1$ percent. An [exact calculation][^exact] shows that $281$ are enough for this. If you guessed "one move for each card", then think of the collector: with $52$ purchases hardly anybody has $52$ different pictures. This was your guess:
:::

[^exact]: Reverse each move and the order of the moves. Then each time any card, chosen with equal chances, goes to the top. The distance from the uniform distribution stays the same, because each order is only replaced by its inverse. Let $p_j$ be the chance that after $k$ of these moves exactly $j$ cards have never been chosen. At the beginning $p_n = 1$, and after one more move $p_j$ becomes $\frac{(n - j)\,p_j + (j + 1)\,p_{j+1}}n$. The cards that were never chosen lie at the bottom in their old order, and every set of $j$ cards is equally likely for them. The others lie above in any order, with equal chances. So for given $j$ each order whose last $j$ cards are in their old order has $j!$ times the chance $\frac1{n!}$, and the other orders have the chance $0$. If the longest such end of an order has $l$ cards, its chance is $r_l = p_0 + 1!\,p_1 + \cdots + l!\,p_l$ times $\frac1{n!}$. In a random deck the longest end has at least $l$ cards with the chance $\frac1{l!}$. So the distance is the sum over $l$ of $\bigl(\frac1{l!} - \frac1{(l+1)!}\bigr)\max(1 - r_l, 0)$, for $l = n$ with $\frac1{n!}$ in place of the difference. For $n = 52$ this is about $0.01004$ after $280$ moves and $0.00967$ after $281$.

We were lucky to find a moment at which everything is perfect. What if there is none in sight? Then one can ask [what the chain forgets last](/read/dev.prob.chains.slowest.last-memory). And why was it allowed to stop at a moment that depends on chance? This is not always so, as [two rooms and one coin](/read/dev.prob.chains.past.two-rooms) show.

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- "Nearly random" is a statement about all bets at once. One good bet refutes it.
- To prove it, look for a moment at which the order is exactly random, whatever this moment is.
- Whoever wants to have every card at least once, with a new card each time, drawn with equal chances and independently of the earlier ones, needs about $n\log n$ steps on average and not $n$. The last missing card alone costs $n$ steps on average.
- A chain can be far from random for a long time and be ready all at once.
:::

## Problems

:::write top proof | From anywhere to the top
Here is the reversed way to shuffle: in each move choose a card, each with the same chance and independently of all earlier choices, and put it on top. Let $T$ be the first time at which every card has been chosen at least once. Show that after $T$ moves all orders of the $n$ cards are equally likely, whatever $T$ is.
+++ hint
What decides the order of the deck at this moment? Then give the cards other names.
+++
At the time $T$ each card has been chosen. The card that was chosen last lies on top, below it the one whose last choice was just before, and so on. So the order depends only on the list of the choices, and not on the order at the beginning.

If one gives the cards new names by a permutation, each list of choices becomes another list with the same chance and the same value of $T$. The order at the end is renamed in the same way. So for each value of $T$ an order and every renamed order have the same chance. Each order can be renamed into every other one. *So all orders are equally likely.* The time is again that of the collector. Its mean is $n\left(1 + \frac12 + \cdots + \frac1n\right)$, and this differs from $n\log n$ by at most $n$, as we saw with the red card.
:::

:::write between-two proof | Two walkers and the distance
Let $\mu$ and $\nu$ be distributions on a finite set.

(a) Two walkers $X$ and $Y$ are distributed by $\mu$ and $\nu$, and in any way connected with each other. Show that $P(X \ne Y) \ge \|\mu - \nu\|$.

(b) For three places let $\mu = \left(\frac12, \frac12, 0\right)$ and $\nu = \left(\frac14, \frac14, \frac12\right)$. Find the distance, and a pair of walkers for which $P(X \ne Y)$ is equal to it.
+++ hint
For (a), look at an event $A$ with $X \in A$ and $Y \notin A$.
+++
(a) For every $A$ we have $\mu(A) - \nu(A) = P(X \in A) - P(Y \in A) \le P(X \in A,\ Y \notin A) \le P(X \ne Y)$. In the same way for $\nu(A) - \mu(A)$. Take the largest value over all $A$.

(b) The distance is $\frac12\left(\frac14 + \frac14 + \frac12\right) = \frac12$. Let $X$ be at the first or the second place by a fair coin. Then toss a second coin: for heads $Y$ stays with $X$, for tails $Y$ goes to the third place. So $Y$ has the distribution $\nu$, and $P(X \ne Y) = \frac12$. *One leaves in common what the two have in common.*
:::

:::write never-back proof | Never further away
Let $\pi$ be a stationary distribution of a chain on finitely many states with the matrix $P$. Show that $\|\mu P - \pi\| \le \|\mu - \pi\|$ for every distribution $\mu$. So one more move never makes a deck worse. Why does this not say that the distance tends to $0$?
+++ hint
$\mu P - \pi = (\mu - \pi)P$. Take absolute values.
+++
The entry of $(\mu - \pi)P$ at $y$ is $\sum_x(\mu_x - \pi_x)p_{xy}$, and its absolute value is at most $\sum_x|\mu_x - \pi_x|p_{xy}$. Add up over $y$ and use $\sum_yp_{xy} = 1$. This gives $\sum_x|\mu_x - \pi_x|$. Half of it is the distance.

A number that never grows can stay where it is. For a walker who always changes between two rooms, and who begins in the first one, the distance from $\left(\frac12, \frac12\right)$ is $\frac12$ for ever.
:::
