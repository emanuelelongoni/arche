---
id: dev.prob.independence.only-sums.ten-million-hats
title: Why may expectations always be added?
status: draft
commission: the reading "why-may-expectations-always-added" of the inquiry "independence" in docs/proposals/levels (issue 3774)
mathematics: dev.prob.independence.only-sums.ten-million-hats/mathematics.yaml
raised: 2027-01-01
mathematics-changed: yes
assumes: [dev.prob.chance.functional.two-buses, dev.prob.independence.product.sum-seven]
---

Ten guests leave their hats at the door. At the end of the evening the hats are handed out at random, and all orders are equally likely. Some guests may get their own.

Now let there be ten million guests.

:::write guess line | Your guess
How many of ten guests get their own hat, on average? And how many of ten million?
:::

## Three guests first

With three guests there are only six orders. Write each as a row, and put a $1$ where somebody gets their own hat.

| hats | guest $1$ | guest $2$ | guest $3$ | right hats |
|---|---|---|---|---|
| $1\,2\,3$ | $1$ | $1$ | $1$ | $3$ |
| $1\,3\,2$ | $1$ | $0$ | $0$ | $1$ |
| $3\,2\,1$ | $0$ | $1$ | $0$ | $1$ |
| $2\,1\,3$ | $0$ | $0$ | $1$ | $1$ |
| $2\,3\,1$ | $0$ | $0$ | $0$ | $0$ |
| $3\,1\,2$ | $0$ | $0$ | $0$ | $0$ |

:::pause
The average number of right hats is the sum of the last column, divided by $6$. Find this sum without the last column.
+++
Count the ones by columns. Each guest gets the own hat in two of the six orders. So there are $2 + 2 + 2 = 6$ ones, and the average is $1$.
:::

By rows one has to know how many right hats each order has, and this soon becomes hopeless. By columns there is almost nothing to know. With $n$ guests, guest $i$ gets each of the $n$ hats equally often. So the own hat comes with the chance $\frac1n$, and there are $n$ guests: $n \cdot \frac1n = 1$.

*One hat, for ten guests and for ten million.*

## But the hats know of each other

Here somebody should protest. The guests are not independent. If all but one have their own hat, the last one has it, too. May one add their chances as if they had nothing to do with each other?

:::pause
Look at the table again. Where did we use anything about how the three columns hang together?
+++
Nowhere. We added the same ones in another order. The rule is not about chance at all. In a table with weights, a sum over all cells may be taken by rows or by columns.
:::

:::atom prob.finite.expectation | Adding expectations and variances
Let $X, Y, X_1, \dots, X_n$ be random variables with real values on a finite probability space, and let $a, b$ be real numbers.

(a) $E(aX + bY) = aE(X) + bE(Y)$. The variables need not be independent.

(b) If $X$ and $Y$ are independent, then $E(XY) = E(X)\,E(Y)$.

(c) If any two of $X_1, \dots, X_n$ are independent, then $\operatorname{Var}(X_1 + \dots + X_n) = \operatorname{Var}(X_1) + \dots + \operatorname{Var}(X_n)$.
:::

Part (a) is one line: $\sum_\omega \bigl(aX(\omega) + bY(\omega)\bigr)P(\omega) = a\sum_\omega X(\omega)P(\omega) + b\sum_\omega Y(\omega)P(\omega)$. Whatever a question about a number may be, one can try to write this number as a sum of many small ones. Often they take only the values $0$ and $1$, one for each place where something may happen. Then only their single chances are needed.

To see how little the rule cares, change the party. The ten million guests now sit round an enormous table, each in front of their own hat. The table top is turned by a random number of places, all equally likely.

:::pause
How many guests have their own hat in front of them, on average? And how many are there on a typical evening?
+++
Each guest gets each hat with the same chance, so again the average is $10\,000\,000 \cdot \frac1{10\,000\,000} = 1$. But now either all hats are right, or none is. On nearly every evening there is none, and once in ten million evenings there are ten million.
:::

*The same average, and nothing else in common.* In both games each hat reaches each guest equally often, and the average sees only this. If you know groups acting on sets, you have met the general law: [the average number of points that an element leaves in place is the number of orbits](/read/dev.grp.actions.burnside.counting-orbits). Here there is one orbit.

::drills ones

## What the average does not see

How far is the number of right hats from $1$, usually? The *variance* measures this. It is $\operatorname{Var}(X) = E\bigl((X - m)^2\bigr)$, where $m = E(X)$, and multiplying out gives $E(X^2) - m^2$.

For this, single chances are not enough. In $X^2 = (X_1 + \dots + X_n)^2$ there are the products $X_iX_j$. So *the variance needs to know the pairs.*

:::atom prob.finite.fixed-points | Fixed points of a random permutation
Let $n \ge 1$, and let a permutation of $\{1, \dots, n\}$ be chosen uniformly at random. The number of its fixed points has the expectation $1$. For $n \ge 2$ its variance is $1$.
:::

:::pause
Prove the second part. How likely is it that the guests $i$ and $j$ both get their own hat, for $i \ne j$? What is $X_i^2$?
+++
Two hats are fixed, and the other $n - 2$ may be in any order. So the chance is $\frac{(n-2)!}{n!} = \frac1{n(n-1)}$. This is $E(X_iX_j)$, and it is a little more than $\frac1n \cdot \frac1n$. The guests do know of each other. And $X_i^2 = X_i$, because $X_i$ is $0$ or $1$.

So $E(X^2) = n \cdot \frac1n + n(n-1) \cdot \frac1{n(n-1)} = 2$, and the variance is $2 - 1 = 1$.
:::

With ten million guests the number of right hats hardly ever goes far from $1$. In [about $37$ of $100$ evenings][^none] nobody has the right one. At the round table $X^2$ is $n^2$ with the chance $\frac1n$ and $0$ otherwise. So $E(X^2) = n$, and the variance is $n - 1$. That is enormous.

[^none]: The chance that nobody gets the own hat is $1 - 1 + \frac1{2!} - \frac1{3!} + \dots \pm \frac1{n!}$. This comes very fast to $\frac1e \approx 0.368$. For ten guests it is already right to seven decimal places.

If any two of the variables are independent, the products cause no trouble. $E(X_iX_j) = E(X_i)E(X_j)$, and everything mixed cancels. This is part (c) of the theorem about adding, and it needs only the pairs. [Are pairs always enough?](/read/dev.prob.independence.room.the-lamp)

## Only sums

So for sums one needs to know nothing about how two variables hang together. Are there other calculations with this gift? Let us try a product.

Let $X$ and $Y$ be $0$ or $1$, each with the chance $\frac12$. If always $X = Y$, the average of $XY$ is $\frac12$. If always $Y = 1 - X$, it is $0$. Both times $X$ has the same law, and so has $Y$. So a product has to know more.

Try other functions. The $18$ grains lie on a table for $X$ and $Y$, both with the values $1, 2, 3$. You may move grains, but so that no row and no column notices it.

::live prob-independence/own-corners

*One grain moves from each of two opposite corners to the two others.* This is the smallest change that nobody can see who looks at $X$ alone or at $Y$ alone. If the average of $g(X, Y)$ does not notice it either, then
$$g(s,t) + g(s',t') = g(s,t') + g(s',t) .$$

:::atom prob.independence.only-sums | Which averages ignore how two variables hang together
Let $S$ and $T$ be finite sets, not empty, and $g: S \times T \to \mathbb R$ a function. The following are equivalent.

(a) $E(g(X,Y))$ depends only on the law of $X$ and the law of $Y$, for all $X$ with values in $S$ and $Y$ with values in $T$ on a common finite probability space.

(b) $g(s,t) + g(s',t') = g(s,t') + g(s',t)$ for all $s, s' \in S$ and $t, t' \in T$.

(c) There are functions $a: S \to \mathbb R$ and $b: T \to \mathbb R$ with $g(s,t) = a(s) + b(t)$ for all $s \in S$, $t \in T$.
:::

:::pause
We have (a) implies (b), by moving weight round four corners. Why does (b) imply (c)? Keep $s'$ and $t'$ fixed.
+++
Fix $s_0 \in S$ and $t_0 \in T$, and solve (b) with $s' = s_0$, $t' = t_0$ for the first term: $g(s,t) = g(s,t_0) + g(s_0,t) - g(s_0,t_0)$. The first number depends only on $s$, and the rest depends only on $t$. And (c) implies (a) by adding expectations.
:::

Compare this with [the four corners of independence](/read/dev.prob.independence.product.sum-seven). There one multiplies along the corners, and here one adds. *Products of weights belong to independence, and sums of values need nothing. And nothing but sums has this freedom.*

::drills corners

## A long wait is a sum of waits

The trick also works along time. In every packet there is one of $6$ pictures, each with the same chance, and no packet knows of another. How many packets must one buy on average to have all six?

:::pause
Suppose that $m$ pictures are still missing. How long does one wait on average for a new one? Then add.
+++
Each packet brings a new picture with the chance $\frac m6$. So one waits $\frac6m$ packets on average, [as one waits six throws for a six](/read/dev.prob.chance.tail-sum.double-until-you-win). [Altogether][^waits] this is $\frac66 + \frac65 + \frac64 + \frac63 + \frac62 + \frac61 = 14.7$.
:::

[^waits]: ![waits]
  The average waits for the first, the second, up to the sixth picture, one after the other. Their sum is $14.7$.

The last picture alone takes $6$ of these $14.7$ packets. Collectors know it. For [$n$ kinds][^coupons] the sum is $n\left(1 + \frac12 + \dots + \frac1n\right)$.

[^coupons]: Here the sum is over waiting times without a bound, so the finite theorem is not quite enough. All terms are positive, and so one may [add outcome by outcome as before](/read/dev.prob.chance.tail-sum.double-until-you-win).

## An average that proves something

Nine tenths of the surface of a ball are painted red, and one tenth is blue. The blue may be spread as cleverly as you like, in spots, in rings, in the finest dust, as long as its area can be measured.

Is there always a cube with its eight corners on the surface of the ball, and all eight corners red?

:::pause
Put one such cube into the ball and turn it at random, so that each corner comes to every part of the surface with a chance proportional to the area. How many blue corners are there on average?
+++
Each corner is blue with the chance $\frac1{10}$. The corners hang together as strongly as anything can, for one of them and a neighbour fix all the others. But for the average this does not matter. It is $8 \cdot \frac1{10} = 0.8$.

An average of $0.8$ is less than $1$. So not every position can have a blue corner. *There is a position with none.*
:::

Nobody has found this cube, and nobody has to. We did not even look at the painting. [*If an average is below one, then something below one exists.*][^ball] This thought has become a method of its own. It proves that things exist which nobody can show.

[^ball]: The turnings of a ball cannot be listed, so this is a little outside our theorem. But there are only eight events, one for each corner. The chance that at least one of them happens is at most the sum of their chances, $\frac8{10}$, and this is less than $1$.

:::recall guess
One, both times. The number of guests makes the single chance small and the number of chances large, and the two cancel. You wrote:
:::

:::write whole-proof proof | Hats, without looking back
The $n$ hats of $n \ge 2$ guests are handed out at random, all orders being equally likely. Show that the number of guests who get their own hat has the average $1$ and the variance $1$. Say where you use that the variables are independent, if you use it at all.
+++ hint
Write the number as a sum of variables that are $0$ or $1$.
+++
Let $X_i$ be $1$ if guest $i$ gets the own hat, and $0$ otherwise, and $X = X_1 + \dots + X_n$. There are $(n-1)!$ orders in which guest $i$ has the own hat, so $E(X_i) = \frac{(n-1)!}{n!} = \frac1n$ and $E(X) = n \cdot \frac1n = 1$.

We have $X_i^2 = X_i$, and for $i \ne j$ there are $(n-2)!$ orders in which both have their own hats, so $E(X_iX_j) = \frac1{n(n-1)}$. Hence
$$E(X^2) = \sum_i E(X_i) + \sum_{i \ne j} E(X_iX_j) = 1 + n(n-1) \cdot \frac1{n(n-1)} = 2 ,$$
and $\operatorname{Var}(X) = 2 - 1^2 = 1$.

Independence was never used, and it would be false: $\frac1{n(n-1)} \ne \frac1{n^2}$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- The expectation of a sum is the sum of the expectations, whether the variables are independent or not. One adds the same table by rows and by columns.
- To find an average number of something, give a $0$ or a $1$ to each place where it may happen, and add the chances.
- Among functions of two variables with finitely many values, only those of the form $a(x) + b(y)$ have an average that does not ask how the two hang together. The variance of a sum needs the pairs.
- If the average of a whole number is below $1$, then for some outcome it is at most $0$. So an average can prove that something exists.
:::

## Problems

::problem x.prob.independence.records

:::write noodles proof | A hundred noodles
A hundred cooked noodles lie in a bowl. You close your eyes, take two loose ends, all pairs of ends being equally likely, and knot them together. You go on until there are no loose ends. Then there are only closed loops in the bowl.

(a) How many knots do you make?

(b) Suppose that there are $k$ pieces with loose ends in the bowl. How likely is it that the next knot closes a loop?

(c) How many loops are there on average? Write it as a sum.

(d) The sum is about $3.28$. How many loops are there on average with $200$ noodles? Do not add up again, but say how many more there are, roughly.
+++ hint
(b) Hold one end. How many other ends are there, and which of them closes the loop?
+++
(a) There are $200$ ends, and each knot uses two. So there are $100$ knots.

(b) Each of the $k$ pieces has two loose ends. Of the $2k$ ends you hold one. Among the $2k - 1$ others just one belongs to the same piece. So the chance is $\frac1{2k-1}$.

(c) Each knot leaves one piece with loose ends less, whether two pieces become one or a loop is closed. So the knots are made with $k = 100, 99, \dots, 1$ pieces. Give each knot a $1$ if it closes a loop. The average number of loops is the sum of the chances,
$$1 + \tfrac13 + \tfrac15 + \dots + \tfrac1{199} .$$

(d) The new terms are $\frac1{201} + \frac1{203} + \dots + \frac1{399}$. These are $100$ numbers between $\frac1{400}$ and $\frac1{200}$, and their sum is about $\frac12 \ln 2 \approx 0.35$. So there are about $3.63$ loops. *A bowl with twice as many noodles has hardly a third of a loop more. And we never asked whether the knots are independent.*
:::
