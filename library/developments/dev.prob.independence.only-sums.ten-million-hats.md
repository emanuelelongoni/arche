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
Count the ones by columns. Each guest gets their own hat in two of the six orders. So there are $2 + 2 + 2 = 6$ ones, and the average is $1$.
:::

By rows this soon becomes hopeless. By columns there is almost nothing to know. With $n \ge 1$ guests, guest $i$ gets each of the $n$ hats equally often. So it is their own with the chance $\frac1n$, and there are $n$ guests: $n \cdot \frac1n = 1$.

*One hat, for ten guests and for ten million.*

## But the hats know of each other

Here somebody should protest. The guests are not independent, as soon as there are two of them. If all but one have their own hat, the last one has it, too. May one add their chances as if they had nothing to do with each other?

:::pause
Look at the table again. Where did we use anything about how the three columns hang together?
+++
Nowhere. We added the same ones in another order. In a table with weights, a sum over all cells may be taken by rows or by columns.
:::

:::atom prob.finite.expectation | Adding expectations and variances
Let $X, Y, X_1, \dots, X_n$ be random variables with real values on a finite probability space, and let $a, b$ be real numbers.

(a) $E(aX + bY) = aE(X) + bE(Y)$. The variables need not be independent.

(b) If $X$ and $Y$ are independent, then $E(XY) = E(X)\,E(Y)$.

(c) If every two of $X_1, \dots, X_n$ are independent, then $\operatorname{Var}(X_1 + \dots + X_n) = \operatorname{Var}(X_1) + \dots + \operatorname{Var}(X_n)$.
:::

Part (a) is called the *linearity of expectation*, and it is one line: $\sum_\omega \bigl(aX(\omega) + bY(\omega)\bigr)P(\omega) = a\sum_\omega X(\omega)P(\omega) + b\sum_\omega Y(\omega)P(\omega)$. So to find an average number, try to write the number as a sum of many small ones, best of zeros and ones, one for each place where something may happen. Such a variable is called an *indicator*. Then only their single chances are needed. Part (b) was shown [where independence was defined](/read/dev.prob.independence.product.sum-seven), and part (c) speaks of the variance, which comes in the next section.

To see how little the rule cares, change the party. The ten million guests now sit round an enormous table, each in front of their own hat. The table top is turned by a random number of places, all equally likely.

:::pause
How many guests have their own hat in front of them, on average? And how many are there on a typical evening?
+++
Each guest gets each hat with the same chance, so again the average is $10\,000\,000 \cdot \frac1{10\,000\,000} = 1$. But now either all hats are right, or none is. On nearly every evening there is none, and once in ten million evenings there are ten million.
:::

*The same average, and quite another game.* In both games each hat reaches each guest equally often, and the average sees only this. If you know groups acting on sets, you have met the general law: [if a finite group acts on a finite set and one draws an element, all with the same chance, then the average number of points that it leaves in place is the number of orbits](/read/dev.grp.actions.burnside.counting-orbits). Here there is one orbit.

::drills ones

## What the average does not see

How far is the number of right hats from $1$, usually? The *variance* measures this. It is $\operatorname{Var}(X) = E\bigl((X - m)^2\bigr)$, where $m = E(X)$, and multiplying out gives $E(X^2) - m^2$.

For this, single chances are not enough. In $(X_1 + \dots + X_n)^2$ there are the products $X_iX_j$. So *the variance needs to know the pairs.*

:::atom prob.finite.fixed-points | Fixed points of a random permutation
Let $n \ge 1$, and let a permutation of $\{1, \dots, n\}$ be chosen uniformly at random. The number of its fixed points has the expectation $1$. For $n \ge 2$ its variance is $1$.
:::

:::pause
Prove the second part. How likely is it that the guests $i$ and $j$ both get their own hat, for $i \ne j$? What is $X_i^2$?
+++
Two hats are fixed, and the other $n - 2$ may be in any order. So the chance is $\frac{(n-2)!}{n!} = \frac1{n(n-1)}$. This is $E(X_iX_j)$, and it is a little more than $\frac1n \cdot \frac1n$. The guests do know of each other. And $X_i^2 = X_i$, because $X_i$ is $0$ or $1$.

So $E(X^2) = n \cdot \frac1n + n(n-1) \cdot \frac1{n(n-1)} = 2$, and the variance is $2 - 1 = 1$.
:::

The number of right hats hardly ever goes far from $1$. With ten guests, and with ten million, nobody has the right one [with a chance of about $37$ per cent][^none]. At the round table $X^2$ is $n^2$ with the chance $\frac1n$ and $0$ otherwise. So the variance is $n - 1$, and that is enormous.

[^none]: The product $(1 - X_1)(1 - X_2)\cdots(1 - X_n)$ is $1$ if nobody has the right hat, and $0$ otherwise. Multiply it out. A product of $k$ different $X_i$ has the average $\frac{(n-k)!}{n!}$, and there are $\frac{n!}{k!\,(n-k)!}$ such products. So together they give $\frac1{k!}$, with the sign $(-1)^k$, and the chance is $1 - 1 + \frac1{2!} - \frac1{3!} + \dots \pm \frac1{n!}$. This is the beginning of the series for $\frac1e \approx 0.368$, and it differs from $\frac1e$ by less than the next term $\frac1{(n+1)!}$. For ten guests this is less than $0.00000003$.

If every two of the variables are independent, then $E(X_iX_j) = E(X_i)E(X_j)$ for $i \ne j$, and everything mixed cancels. So the variances may be added, and this needs only the pairs. [Are pairs always enough?](/read/dev.prob.independence.room.the-lamp)

## Only sums

For sums one needs to know nothing about how two variables hang together. Are there other calculations with this gift? Try a product. Let $X$ and $Y$ be $0$ or $1$, each with the chance $\frac12$. If always $X = Y$, the average of $XY$ is $\frac12$. If always $Y = 1 - X$, it is $0$. Both times $X$ has the same *law*, the same values with the same chances, and so has $Y$. So a product has to know more.

The $18$ grains lie on a table for $X$ and $Y$, both with the values $1, 2, 3$. You may move grains, but so that no row and no column notices it. How large can you make the average of $X \cdot Y$, and how small?

::live prob-independence/own-corners

:::pause
Where do the grains lie when the average of $XY$ is largest? Use $(X - Y)^2 \ge 0$ to show that no one can do better.
+++
On the diagonal, where $X = Y$. Always $XY = \frac12\bigl(X^2 + Y^2 - (X - Y)^2\bigr)$. The average of $X^2 + Y^2$ does not notice any move, because it is $E(X^2) + E(Y^2)$. So $E(XY)$ is largest when $(X - Y)^2$ is always $0$, and then it is $\frac{1 + 4 + 9}3 = \frac{14}3$. The smallest value is $\frac{10}3$, on the other diagonal. For there $X + Y$ is always $4$. In general $X + Y$ has the average $4$, so the average of $(X + Y)^2$ is at least $16$, and $XY = \frac12\bigl((X + Y)^2 - X^2 - Y^2\bigr)$.
:::

*Each move takes one grain from $(s, t)$ to $(s, t')$ and one from $(s', t')$ to $(s', t)$.* Somebody who looks only at $X$, or only at $Y$, sees no change. If the average of $g(X, Y)$ does not change either, then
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

Compare this with [the four corners of independence](/read/dev.prob.independence.product.sum-seven). There one multiplies along the corners, and here one adds. *The average of $a(X) + b(Y)$ is known from the two laws alone, however $X$ and $Y$ hang together. For functions of any other form the two laws are not enough.*

::drills corners

## A needle and a bent wire

Parallel lines are drawn on a wide floor, each at the distance $d$ from the next. A thin needle of the length $d$ falls on it at random. All directions are equally likely. Mark one point of the needle. Its height above the next line below is a number from $0$ to $d$, all equally likely, whatever the direction is. How likely is it that the needle lies across a line?

This looks like a calculation with angles. But let us ask for the average *number of crossings*, and throw any wire made of straight pieces, bent as you like.

:::pause
Bend the same wire in another way. Why does the average number of its crossings stay the same?
+++
Cut the wire in thought into its straight pieces. We count each passage of the wire across a line, also if it comes twice through the same point. Then the crossings of the wire are the sum of the crossings of the pieces, for a corner lies on a line only with the chance $0$. And each piece alone falls like a needle of its own length, wherever it sits in the wire. For in each direction the height of any other point differs from that of the marked point by a fixed number, where one begins again at $0$ when $d$ is reached. So all its heights are equally likely, too. The bends decide only how the pieces hang together, and the average does not ask for this.
:::

So only the length $L$ counts. Twice the length has twice the average, and altogether the average is $cL$, with [one number $c$ for all wires][^monotone]. It is enough to find $c$ for a single one.

:::pause
Choose a shape for which chance has nothing left to decide.
+++
A ring with the diameter $d$. Wherever it falls, it meets the lines in exactly two points. (If it only touches two lines, these are no crossings. But this has the chance $0$.) Its length is $\pi d$. So $2 = c \cdot \pi d$, and $c = \frac2{\pi d}$.
:::

[The ring is not made of straight pieces][^ring], but it may be used here as well. [The needle][^needle] of the length $d$ crosses at most one line, except with the chance $0$. So its average is a chance, and it is $\frac2\pi \approx 0.64$. *Throw a needle often enough, and it will tell you $\pi$, roughly.* This is *Buffon's needle*, and [the bent wires](/atom/geo.integral.buffon) are an idea of Barbier.

[^needle]: ![needle]
  A needle, a bent wire and a ring with the diameter $d$. The dots are the crossings.

[^ring]: The ring lies between two polygons with many sides. The inner one meets the lines at most twice, except with the chance $0$, and the outer one at least twice. Both lengths come as near to $\pi d$ as one likes. The throws cannot be listed, but averages may be added here as well.

[^monotone]: Let $F(L)$ be the average for a straight piece of the length $L$, and $c = F(1)$. For two pieces the averages add up. So $q\,F(\frac pq) = F(p) = p\,F(1)$, and $F(L) = cL$ for each fraction $L = \frac pq$. And $F$ does not fall when $L$ grows. So for any $L$ the number $F(L)$ lies between $cr$ and $cs$ for all fractions $r < L < s$, and only $cL$ does.

## An average that proves something

Nine tenths of the surface of a ball are painted red, and one tenth is blue. The blue may be spread as cleverly as you like, in spots, in rings or in fine dust, as long as its area can be measured.

Is there always a cube with its eight corners on the surface of the ball, and all eight corners red?

:::pause
Put one such cube into the ball and turn it at random, so that each corner comes to every part of the surface with a chance proportional to the area. How many blue corners are there on average?
+++
Each corner is blue with the chance $\frac1{10}$. One corner and a neighbour fix all the others, but for the average this does not matter. It is $8 \cdot \frac1{10} = 0.8$.

An average of $0.8$ is less than $1$. So not every position can have a blue corner. *There is a position with none.*
:::

We have not found this cube, and we never looked at the painting. [*If an average is below one, then something below one exists.*][^ball] This thought has grown into the *probabilistic method*.

[^ball]: The turnings of a ball cannot be listed either. But there are only eight events, one for each corner. The chance that at least one of them happens is at most the sum of their chances, $\frac8{10}$.

:::recall guess
One, both times. More guests make each single chance smaller and the number of chances larger, and the two cancel. You wrote:
:::

:::write whole-proof proof | Hats, without looking back
The $n$ hats of $n \ge 2$ guests are handed out at random, all orders being equally likely. Show that the number of guests who get their own hat has the average $1$ and the variance $1$. Say where you use that the variables are independent, if you use it at all.
+++ hint
Write the number as a sum of variables that are $0$ or $1$.
+++
Let $X_i$ be $1$ if guest $i$ gets their own hat, and $0$ otherwise, and $X = X_1 + \dots + X_n$. There are $(n-1)!$ orders in which guest $i$ has their own hat, so $E(X_i) = \frac{(n-1)!}{n!} = \frac1n$ and $E(X) = n \cdot \frac1n = 1$.

We have $X_i^2 = X_i$, and for $i \ne j$ there are $(n-2)!$ orders in which both have their own hats, so $E(X_iX_j) = \frac1{n(n-1)}$. Hence
$$\begin{aligned} E(X^2) &= \sum_i E(X_i) + \sum_{i \ne j} E(X_iX_j) \\ &= 1 + n(n-1) \cdot \frac1{n(n-1)} = 2 , \end{aligned}$$
and $\operatorname{Var}(X) = 2 - 1^2 = 1$.

Independence was never used, and it would be false: $\frac1{n(n-1)} \ne \frac1{n^2}$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- For finitely many variables with finite expectations, the expectation of the sum is the sum of the expectations, whether they are independent or not. With finitely many outcomes, as for the hats, one adds the same table by rows and by columns. In general an integral takes the place of the table, and it respects sums as well.
- To find an average number, give a $0$ or a $1$ to each place where something may happen, and add the chances.
- For functions of two variables with finitely many values, only those of the form $a(x) + b(y)$ have this freedom. The variance of a sum needs the pairs.
- The average of a sum does not see how its parts hang together. So you may choose the way in which it is easiest to find, as with the ring.
- If the average of a whole number is below $1$, then for some outcome it is at most $0$. So an average can prove that something exists.
:::

## Problems

::problem x.prob.independence.records

:::write noodles proof | A hundred noodles
A hundred cooked noodles lie in a bowl. You close your eyes, take two loose ends, all pairs of ends being equally likely, and knot them together. You go on until there are no loose ends. Then there are only closed loops in the bowl.

(a) How many knots do you make?

(b) Suppose that there are $k$ pieces with loose ends in the bowl. How likely is it that the next knot closes a loop?

(c) How many loops are there on average? Write it as a sum.
+++ hint
(b) Hold one end. How many other ends are there, and which of them closes the loop?
+++
(a) There are $200$ ends, and each knot uses two. So there are $100$ knots.

(b) Each of the $k$ pieces has two loose ends. Of the $2k$ ends you hold one. Among the $2k - 1$ others just one belongs to the same piece. So the chance is $\frac1{2k-1}$.

(c) After each knot there is one piece fewer with loose ends, whether two pieces become one or a loop is closed. So the knots are made with $k = 100, 99, \dots, 1$ pieces. Give each knot a $1$ if it closes a loop. The average number of loops is the sum of the chances,
$$1 + \tfrac13 + \tfrac15 + \dots + \tfrac1{199} .$$

This is about $3.28$. *A hundred noodles, and hardly more than three loops. And we never asked whether the knots are independent.*
:::
