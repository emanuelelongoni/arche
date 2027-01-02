---
id: dev.ana.series.rearrangement.the-head-start
title: May the terms of an infinite sum be moved?
status: draft
commission: the reading "may-terms-moved" of the inquiry "series" in docs/proposals/levels, written in the lane "analysis" of docs/commissions/first-readings/README.md
checks: dev.ana.series.rearrangement.the-head-start/checks/
mathematics: dev.ana.series.rearrangement.the-head-start/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

You are given $1$ euro, and you give back a half. You are given a third, and give back a quarter. Then you are given a fifth and give back a sixth, and so on without end.

$$1 - \frac12 + \frac13 - \frac14 + \frac15 - \frac16 + \cdots$$

Your friend gets exactly the same amounts and gives back exactly the same amounts. Only the order is different: always the next two amounts are taken, and then the next one is given back.

$$1 + \frac13 - \frac12 + \frac15 + \frac17 - \frac14 + \frac19 + \frac1{11} - \frac16 + \cdots$$

No amount is left out, and none comes twice. For both of you every single payment comes at some time.

:::write guess line
Do you and your friend come to the same amount in the end? Guess in one line, and say why.
:::

## Steps that get shorter

First we should know whether there is such a thing as "in the end". The sum of the sizes $1 + \frac12 + \frac13 + \cdots$ [passes every bound][^bound]. But here you go forward and back.

[^bound]: [Books pushed over the edge of a table](/read/dev.ana.series.blocks.over-the-edge) reach as far as one likes. There you also find what the *value* of a sum without end is: the limit of its partial sums $S_1, S_2, S_3, \dots$

[Each step][^zigzag] is shorter than the one before. So after a step back you are not behind the place where you stood two steps ago, and after a step forward you are not ahead of it. The sums $S_1, S_3, S_5, \dots$ fall, the sums $S_2, S_4, S_6, \dots$ rise, and every sum of the first kind is larger than every one of the second. So [both kinds have a limit][^limit]. Between two neighbours there is only one step, and the steps go to $0$. So it is the same limit, and both kinds close in on it.

[^limit]: [A rising sequence under a ceiling settles](/read/dev.ana.line.supremum.the-missing-border), and so does a falling one above a floor.

[^zigzag]: ![zigzag]
  From top to bottom: you start at $0$ (ring), and then come the first partial sums. The vertical line marks the value. It lies between any two neighbours.

:::atom ana.series.dirichlet-test | Forward and back
Let $b_1 \ge b_2 \ge b_3 \ge \cdots$, and let $b_n$ go to $0$. Then $b_1 - b_2 + b_3 - b_4 + \cdots$ has a value. It differs from the partial sum $S_n$ by $b_{n + 1}$ at most.
:::

So you come to a certain amount $S$ in the end. It lies [between $S_4 = \frac7{12}$ and $S_3 = \frac56$][^log].

[^log]: It is $0.6931\dots$, the natural logarithm of $2$. We shall not need this.

::drills signs

## The head start

Now your friend. After $3$ payments they have been given twice and have given back once. After $3n$ payments they have been given $2n$ times and have given back $n$ times. Compare this with yourself after $2n$ payments: you have been given $n$ times and have given back $n$ times. What both of you gave back is the same. But your friend is ahead with what they were given, by the amounts

$$\frac1{2n + 1} + \frac1{2n + 3} + \cdots + \frac1{4n - 1} .$$

They will come to you as well, only later. So it is just a head start, and of amounts that become tiny.

:::pause
How many amounts are these? Find a lower and an upper bound for what they are worth together, so that the bounds are the same for all $n \ge 1$.
+++
There are $n$ of them. Each is larger than $\frac1{4n}$, and none is larger than $\frac1{2n + 1}$. So together they are worth more than $\frac14$ and less than $\frac12$. This holds for every $n \ge 1$. If $n$ grows, even the largest amount, $\frac1{2n + 1}$, goes to $0$, but the head start does not. There are more and more amounts in it.
:::

That is the whole secret. The amounts in the head start come later and later in the row and become tiny, but there are more and more of them, and the head start never melts away. After $3n$ payments your friend is always more than a quarter of a euro ahead of you after $2n$. And this *with the same payments*.

How much more exactly? For this there is a small trick. Your sum after $2n$ payments can be written without any minus:

$$1 - \frac12 + \frac13 - \cdots - \frac1{2n} = \frac1{n + 1} + \frac1{n + 2} + \cdots + \frac1{2n} .$$

For on the left we take $1 + \frac12 + \cdots + \frac1{2n}$, and subtract the even terms *twice*. Twice the even terms is $1 + \frac12 + \cdots + \frac1n$.

:::pause
Write $H_n = 1 + \frac12 + \cdots + \frac1n$. Then your amount after $2n$ payments is $H_{2n} - H_n$. Show that your friend has $\left(H_{4n} - H_{2n}\right) + \frac12\left(H_{2n} - H_n\right)$ after $3n$ payments. Where does this lead?
+++
What your friend was given is $1 + \frac13 + \cdots + \frac1{4n - 1}$. These are all terms up to $\frac1{4n}$ without the even ones, so $H_{4n} - \frac12H_{2n}$. They gave back $\frac12 + \frac14 + \cdots + \frac1{2n} = \frac12H_n$. Together this is
$$H_{4n} - \tfrac12H_{2n} - \tfrac12H_n = \left(H_{4n} - H_{2n}\right) + \tfrac12\left(H_{2n} - H_n\right) .$$
The brackets are your own amounts after $4n$ and after $2n$ payments, so both go to $S$. So your friend comes to $S + \frac12S = \frac32S$. (Between $3n$ and $3n + 3$ payments there are at most two more, and the single amounts go to $0$. So the sums in between go to $\frac32S$ too.)
:::

In the end your friend has exactly one and a half times as much as you.

:::atom ana.series.false-rearrangement | Not true
"If the value of a sum without end is $S$, then it is $S$ in every other order too." This is false. The sum $1 - \frac12 + \frac13 - \frac14 + \cdots$ has the value $S$, and $1 + \frac13 - \frac12 + \frac15 + \frac17 - \frac14 + \cdots$ has the value $\frac32S$.
:::

For a finite sum the order does not matter, because in the end nobody has a head start any more. In a sum without end there is no such end. There is only the limit, and it changes if a head start does not go to $0$.

## When no head start counts

So the order does not matter if every head start becomes worthless. When is this so? Suppose that the *sizes* $|a_1| + |a_2| + |a_3| + \cdots$ have a value. (One says: the sum converges *absolutely*.) Then $a_1 + a_2 + a_3 + \cdots$ has a value too, [by comparison][^compare]. And for every $\varepsilon > 0$ there is a number $N$ such that the sizes of all the terms after $a_N$ are *together* less than $\varepsilon$. However many of these terms somebody is ahead with, and whatever their signs are, they are worth less than $\varepsilon$ in size.

[^compare]: [The positive terms, and the sizes of the negative ones,](/read/dev.ana.series.blocks.over-the-edge) each lie under the sum of the sizes.

:::pause
Take any other order of the same terms. Finish the proof: why do both sums have the same value?
+++
The terms $a_1, \dots, a_N$ all come at some time in the new order. After the last of them has come, compare the partial sums of the new order with those of the old one that have at least $N$ terms. In both sums $a_1, \dots, a_N$ occur. Where the two differ, there are only terms $a_k$ with $k > N$, each at most once. So the difference is less than $\varepsilon$ in size. The old partial sums go to the old value, and $\varepsilon$ was any positive number. So the new ones go there too.
:::

:::atom ana.series.rearrangement | Every order, one value
If $|a_1| + |a_2| + |a_3| + \cdots$ has a value, then $a_1 + a_2 + a_3 + \cdots$ has a value too, and it is the same in every order.
:::

::live ana-series/head-start

If no term is negative, the sizes are the terms themselves. So as soon as such a sum has a value in one order, it has the same value in every order. Then one can speak of the sum of a heap of numbers, without saying in which order they lie. (If a number lies in the heap more than once, it counts as often as it lies there.)

## Any amount you like

And if the sizes have no value, though the sum has one? How much can your friend get by a clever order?

Look at what is given and what is given back separately. If each of the two had a finite sum, the sizes would have one too. If only one of them had, the whole sum would run away. So *both* pass every bound: $1 + \frac13 + \frac15 + \cdots$ and $\frac12 + \frac14 + \frac16 + \cdots$ There is an endless supply in both directions, and not only of payments, but of money.

Your friend wants to have $2$ euros in the end, no more and no less. They follow [one simple rule][^steer]. *As long as I have at most $2$, I take the next payment that is given to me. If I have more than $2$, I pay the next one back.*

[^steer]: ![steer]
  The way to $2$, from the $0$ at the bottom left. Eight payments in, one out, then many in and one out again. Each step down is smaller than the one down before it, and the steps go to $0$.

:::pause
Why does every payment come at some time? And why does this lead to $2$?
+++
Neither half of the rule can be used for ever without the other. If your friend only took from some time on, they would pass every bound, and so they would pass $2$ and have to pay back. In the same way with paying back. So both kinds are used again and again, each in its order, and no payment is forgotten. Once your friend has passed $2$ for the first time, the distance from $2$ is never larger than the last step that crossed the line. These steps go to $0$, because all payments do and each comes only once.
:::

The $2$ has played no part in this, and neither have the special payments. (If there are terms $0$, count them as payments that are given.) And whoever wants to get above every bound and stay there takes until they have more than $1$, pays back once, takes again, at least once, until they have more than $2$, pays back once, and so on. For all payments are smaller than some fixed number, and so one payment back does no harm.

:::atom ana.second-proofs.rearrangement | Every value
Let $a_1 + a_2 + a_3 + \cdots$ be a sum of real numbers that has a value, while $|a_1| + |a_2| + |a_3| + \cdots$ has none. Then for every real number there is an order in which the sum has this number as value. There is also one in which the partial sums pass every bound.
:::

So if a sum of real numbers has a value, there are only two cases. Either all orders give this value, or every number is the value of some order. (This was found by Riemann. In the plane, where the steps have directions, [there is something between][^plane].)

[^plane]: [Lévy and Steinitz](/atom/ana.second-proofs.levy-steinitz): if a sum of vectors in the plane has a value, then the values of all its orders fill one point, one line or the whole plane. (Orders without a value are left out.) For a line, take the payments $1, -\frac12, \frac13, \dots$ as steps to the right and left, and between them steps $\frac12, \frac14, \frac18, \dots$ upwards. The height is $1$ in the end, in every order. And how far one gets to the right or left can be steered as before.

::drills orders

::live ana-series/steering

## Two sums multiplied

How does one multiply $(a_0 + a_1 + a_2 + \cdots)(b_0 + b_1 + b_2 + \cdots)$? Every term of the one with every term of the other. That gives a [table without end][^table], and one must say in which order it is added. Usually one goes along the diagonals and puts together the products $a_ib_k$ with the same $i + k$:

$$c_n = a_0b_n + a_1b_{n - 1} + \cdots + a_nb_0 .$$

[^table]: ![table]
  The products $a_ib_k$, with $i$ to the right and $k$ downwards. The partial sums multiplied give the square. The diagonals give the triangle. [Whoever only calculates with series](/read/dev.comb.genfun.operations.series-multiply), and does not ask for a value, multiplies in the same way.

If one multiplies the partial sums up to $a_n$ and $b_n$, one gets a *square* of the table. If one adds $c_0 + \cdots + c_n$, one gets a *triangle*. The square has a head start: the part that the triangle does not have yet. Is it worth nothing in the end? If both sums have a value, and one of them converges absolutely, yes.

:::atom ana.series.cauchy-product | The product
Let $a_0 + a_1 + a_2 + \cdots$ converge absolutely, with the value $A$, and let $b_0 + b_1 + b_2 + \cdots$ have the value $B$. Then $c_0 + c_1 + c_2 + \cdots$ has the value $AB$.
:::

:::pause
Sort the triangle by the $a_i$. With $B_n = b_0 + \cdots + b_n$ it is
$$c_0 + \cdots + c_n = a_0B_n + a_1B_{n - 1} + \cdots + a_nB_0 .$$
Why does this go to $AB$?
+++
Compare it with $(a_0 + \cdots + a_n)B$, which goes to $AB$. The difference is the sum of all $a_i(B_{n - i} - B)$ with $i$ from $0$ to $n$. Let $n$ be large. For the first half of the $a_i$ the number $n - i$ is large, so $B_{n - i}$ is within $\varepsilon$ of $B$, and these terms together have at most the size $\varepsilon\,(|a_0| + |a_1| + \cdots)$. For the second half the sizes of the $B_{n - i} - B$ are at least below one bound $L$, the same for all $n$, and the sizes of all late $a_i$ are together as small as we like. So the difference goes to $0$.
:::

Take for both the powers $1 + q + q^2 + \cdots$ of a number with $|q| < 1$. In $c_n$ there are $n + 1$ products, and each is $q^n$. So without any effort we have a new sum:

$$1 + 2q + 3q^2 + 4q^3 + \cdots = \frac1{(1 - q)^2} .$$

And if neither of the two converges absolutely? Then the sum of the $c_n$ may have no value at all.

:::atom ana.series.false-product | Not true
"If two sums without end have a value, then so has the sum of the $c_n$." This is false. Take for both $1 - \frac1{\sqrt2} + \frac1{\sqrt3} - \frac1{\sqrt4} + \cdots$
:::

:::pause
Why? How large is $c_n$ here?
+++
Both sums have a value, for they go forward and back in steps that get shorter and go to $0$. All products in $c_n$ have the same sign, plus for even $n$ and minus for odd $n$. Their sizes are $\frac1{\sqrt{(k + 1)(n - k + 1)}}$ with $k = 0, 1, \dots, n$. The two factors under the root have the sum $n + 2$, so [the root is at most $\frac{n + 2}2$][^means]. There are $n + 1$ products, so the size of $c_n$ is at least $\frac{2(n + 1)}{n + 2} \ge 1$. The terms of a sum that has a value go to $0$, since $S_n - S_{n - 1}$ does. These do not, so there is no value.
:::

[^means]: [For positive numbers the geometric mean is at most the arithmetic mean.](/atom/ana.ineq.amgm-two)

::proofs supplies

::drills products

::live ana-series/tableau

:::write rhythm proof | Another rhythm
Let $b_1 \ge b_2 \ge b_3 \ge \cdots$ go to $0$. In the first section the signs were $+ - + - \cdots$ Now let the signs be $s_1, s_2, s_3, \dots$, each $1$ or $-1$, in any rhythm. We only demand that their sums do not run away: there is an $M$ such that all sums $T_n = s_1 + s_2 + \cdots + s_n$ lie between $-M$ and $M$.

1. Check that $+ + - - + + - - \cdots$ is such a rhythm, and that $+ + - + + - \cdots$ is not.
2. Show that
$$\begin{aligned}&s_1b_1 + s_2b_2 + \cdots + s_nb_n \\ &\quad = T_nb_n + T_1(b_1 - b_2) + \cdots + T_{n - 1}(b_{n - 1} - b_n) .\end{aligned}$$
3. Conclude that $s_1b_1 + s_2b_2 + s_3b_3 + \cdots$ has a value.
4. Did you use in parts 2 and 3 that the $s_n$ are signs?
+++ hint
In the second part write $s_k = T_k - T_{k - 1}$. In the third part look at the sizes.
+++
1. In the first rhythm the $T_n$ are $1, 2, 1, 0$, again and again. In the second one $T_{3m} = m$.
2. Put $T_0 = 0$. The left side is the sum of all $(T_k - T_{k - 1})b_k$. Each $T_k$ with $1 \le k < n$ occurs in it twice, with $b_k$ and with $-b_{k + 1}$, and $T_n$ occurs once, with $b_n$.
3. $T_nb_n$ goes to $0$, because $|T_nb_n| \le Mb_n$. The other terms have at most the size $M(b_k - b_{k + 1})$, and the sum of these bounds collapses: it is at most $Mb_1$. So the sum of the $T_k(b_k - b_{k + 1})$ converges absolutely, and has a value. So the right side goes to a limit, and with it the left side.
4. No. It is enough that the sums $T_n$ are bounded. The $s_n$ may be any real numbers for which they are.
:::

:::recall guess
No. Your friend comes to one and a half times as much. After $3n$ payments they have given back the same as you after $2n$, and they are ahead by $n$ amounts. If $n$ grows, even the largest of these goes to $0$, but together they are always worth more than $\frac14$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- One step forward, one step back, and so on, in steps that get shorter and go to $0$: this always leads to a value.
- Another order can mean a head start. The question is whether the head start is worth nothing in the end.
- If the sizes have a finite sum, every head start becomes worthless, and all orders give one value.
- If they have none, but the sum itself has a value (and the terms are real numbers), there is an endless supply in both directions, and one can steer to every number.
- One may multiply two sums without end along the diagonals, if both have a value and one of them converges absolutely.
:::

## Problems

:::write four proof | One forward, four back
Another friend gets the same payments, but gives back four times after each time they are given something:

$$1 - \frac12 - \frac14 - \frac16 - \frac18 + \frac13 - \frac1{10} - \frac1{12} - \frac1{14} - \frac1{16} + \frac15 - \cdots$$

1. Where does this lead? Use the $H_n$.
2. Find an order in which the value is $2S$, and one in which it is $\frac12S$.
3. Always the next $p$ amounts taken and then the next $q$ given back, with whole numbers $p, q \ge 1$: what changes in your calculation? For which $p$ and $q$ can you find the value with the same trick?
+++ hint
A round is one payment in and four back. After $n$ rounds, what has been given is $H_{2n} - \frac12H_n$. What has been given back?
+++
1. After $n$ rounds this friend has $H_{2n} - \frac12H_n - \frac12H_{4n} = \frac12\left(H_{2n} - H_n\right) - \frac12\left(H_{4n} - H_{2n}\right)$. Both brackets go to $S$, so this goes to $0$. Inside a round there are at most five payments, each of which goes to $0$. The value is $0$.
2. After $n$ rounds with $p$ and $q$ the amount is $H_{2pn} - \frac12H_{pn} - \frac12H_{qn}$. With $p = 4$ and $q = 1$ it is $\left(H_{8n} - H_{4n}\right) + \frac12\left(H_{4n} - H_{2n}\right) + \frac12\left(H_{2n} - H_n\right)$, and this goes to $2S$. With $p = 1$ and $q = 2$ it is $\frac12\left(H_{2n} - H_n\right)$, and this goes to $\frac12S$.
3. The trick needs that one gets from $pn$ to $qn$ by doubling or halving, so that $\frac pq$ is a power of $2$. If $p = 2^mq$, with a whole number $m$ that may be negative, the value is $\left(1 + \frac m2\right)S$. For the amount is $\left(H_{2pn} - H_{pn}\right) + \frac12\left(H_{pn} - H_{qn}\right)$. The first bracket goes to $S$, and the second is a sum of $m$ brackets that go to $S$, one for each doubling (or, if $m$ is negative, minus such a sum). For the other $p$ and $q$ this trick is not enough, but the logarithm helps. ([The value is $\ln 2 + \frac12\ln\frac pq$.](/atom/x.ana.second-proofs.p-and-q-signs))
:::

:::write little proof | Everybody may move a little
Let $a_1 + a_2 + a_3 + \cdots$ have a value. Whether the sizes have a finite sum is not known. Now the terms are put in another order, but no term moves by more than $100$ places.

1. Show that the value stays the same.
2. How far does the payment $-\frac1{2n}$ move when the order of your first friend (two in, one out) is made from yours?
3. Cut your sum $1 - \frac12 + \frac13 - \cdots$ into the blocks with the places $1$, then $2$ and $3$, then $4$ to $7$, then $8$ to $15$, and so on, and turn the order round inside each block. Is the value kept?
+++ hint
Which terms can be among the first $n$ of the new order, and which must be?
+++
1. Let $n > 100$. Among the first $n$ terms of the new order there are all of $a_1, \dots, a_{n - 100}$, and none after $a_{n + 100}$. So the new partial sum and the old one with $n$ terms differ by at most $200$ terms, all with numbers larger than $n - 100$. The terms go to $0$, so $200$ late ones together do as well.
2. In your order it has the place $2n$, in your friend's the place $3n$. It moves by $n$ places, more and more.
3. Yes, although there is no bound for how far the terms move. At the end of a block both orders have the same sum. Inside a block that begins with an even number $m$ the new partial sum differs from the one at the beginning by the last terms of the block. Put these back into their old order. Then they are neighbours with alternating signs, and their sizes fall. As at the beginning of this page, a sum $\frac1k - \frac1{k + 1} + \cdots$ of such neighbours lies between $0$ and its first term, and this is at most $\frac1m$. So the difference goes to $0$. (The signs only make this shorter. Such blocks may be turned round in every sum that has a value: what has been added since the beginning of the block is a difference of two old partial sums.)
:::
