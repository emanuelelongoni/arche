---
id: dev.lin.inequalities.best.two-offers
title: What is the best value of a linear function?
status: draft
commission: the reading "what-best-value-linear-function" of the inquiry "inequalities" in docs/proposals/levels (issue 1651)
checks: dev.lin.inequalities.best.two-offers/checks/
mathematics: dev.lin.inequalities.best.two-offers/mathematics.yaml
raised: 2026-12-28
mathematics-changed: yes
assumes: []
---

A small bakery makes bread and cake. A tray of bread needs $1$ hour in the oven and $1$ kilogram of sugar and butter, a tray of cake needs $1$ hour and $3$ kilograms. There are $4$ hours and $6$ kilograms. A tray of bread earns $3$, a tray of cake $5$. Trays may also be filled in part.

The baker says: "I make $3$ trays of bread and $1$ of cake and earn $14$. More is not possible."

:::write guess line | Write your guess
Is the baker right? How could one be sure, without trying all possibilities?
:::

## One line

Let $x_1$ be the trays of bread and $x_2$ the trays of cake. The conditions are

$$\begin{aligned} x_1 + x_2 &\le 4, \\ x_1 + 3x_2 &\le 6, \\ x_1, x_2 &\ge 0 , \end{aligned}$$

and $3x_1 + 5x_2$ is to become as large as possible.

:::pause
Add twice the first condition and once the second. What do you see?
+++
$$\begin{aligned} 3x_1 + 5x_2 &= 2(x_1 + x_2) + (x_1 + 3x_2) \\ &\le 2 \cdot 4 + 6 = 14 . \end{aligned}$$

This holds for every possible plan. The baker's plan reaches $14$, and so nothing is better.
:::

*The two numbers $2$ and $1$ prove more than all trials together.* Other numbers prove something too. Let $y_1$ and $y_2$ be the factors, not negative, of the two conditions. In the sum stands

$$(y_1 + y_2)x_1 + (y_1 + 3y_2)x_2 \le 4y_1 + 6y_2 .$$

:::pause
For which $y_1, y_2 \ge 0$ does this give a bound for $3x_1 + 5x_2$? Remember that $x_1$ and $x_2$ are not negative.
+++
It is enough that the factors on the left are not too small: $y_1 + y_2 \ge 3$ and $y_1 + 3y_2 \ge 5$. Because of $x_1, x_2 \ge 0$ the left side is then at least $3x_1 + 5x_2$. So the bound is $4y_1 + 6y_2$. The sum need not be exactly $3x_1 + 5x_2$.
:::

So there are two problems. In the first one looks for a plan $x$ with a large value. In the second one looks for factors $y$ with a small bound. Every value is at most every bound.

::drills proofs

## Two offers

The second problem has a meaning of its own. Somebody comes to the bakery and wants to buy all the oven time and all the ingredients. They offer the price $y_1$ for each hour and $y_2$ for each kilogram, and the baker may sell as much or as little as they like.

:::pause
At which prices is no tray worth baking? What does the buyer want? What does this say about the two problems?
+++
The baker compares: what goes into a tray of bread would bring $y_1 + y_2$, and the tray itself earns $3$. For cake it is $y_1 + 3y_2$ and $5$. If neither of the two trays earns more than what goes into it would bring, no tray is worth baking, and the baker can sell everything. The buyer then has to pay $4y_1 + 6y_2$ and wants to pay as little as possible. *These are exactly the conditions and the bound of the second problem.*
:::

::live lin-inequalities/offers

At the prices $2$ and $1$ the baker gets $14$ for everything, as much as from the best plan. In this bakery the price $2$ also says what more time is worth: with one more hour [the best plan would earn $2$ more][^hour].

[^hour]: Why this is so, and for how many hours it remains so, is the first problem at the end.

## Do the two meet?

Now in general. Let $A$ be a real matrix with $m$ rows and $n$ columns, $b$ a column of length $m$ and $c$ a column of length $n$. For columns, $x \ge 0$ means that no entry is negative. The plans and the prices form the sets

$$\begin{aligned} X &= \{x \ge 0 : Ax \le b\}, \\ Y &= \{y \ge 0 : A^{\mathsf T}y \ge c\} . \end{aligned}$$

For $x \in X$ and $y \in Y$ we have, as in the bakery,

$$c \cdot x \le (A^{\mathsf T}y) \cdot x = y \cdot Ax \le y \cdot b .$$

[The values lie on the left, the bounds on the right.][^gap] Could there be a gap between them, so that the best plan remains below every bound that can be proved in this way?

[^gap]: ![gap]
  Each plan gives a point from below, each list of prices one from above. In the bakery they meet at $14$.

To look for the largest or the least value of a linear function under linear inequalities is called a *linear program*. Here two such programs belong together, one for $x$ and one for $y$, and this pairing is called *duality*.

:::atom geo.convex.duality | Duality of linear programs
Let $A$, $b$, $c$, $X$ and $Y$ be as above.

(a) For all $x \in X$ and $y \in Y$ we have $c \cdot x \le b \cdot y$.

(b) If $X$ is not empty and $c \cdot x$ is bounded above on $X$, then $c \cdot x$ has a largest value on $X$, $b \cdot y$ has a least value on $Y$, and the two are equal.
:::

Let $M$ be the least upper bound of the values $c \cdot x$. We look for prices with $b \cdot y \le M$. This is a system of linear inequalities for $y$:

$$-A^{\mathsf T}y \le -c, \qquad -y \le 0, \qquad b \cdot y \le M .$$

*If it had no solution, [there would be weights that prove it](/read/dev.lin.inequalities.none.zero-below-minus-two).* Let $x \ge 0$ be the weights for the first group, $s \ge 0$ those for the second, and $t \ge 0$ the one for the last inequality.

:::pause
What do these weights say? Write down that the unknowns $y$ cancel and that the right side is negative. Can you recognise a plan in it?
+++
$-Ax - s + tb = 0$ and $-c \cdot x + tM < 0$. So

$$Ax \le tb, \qquad c \cdot x > tM, \qquad x \ge 0 .$$

If $t > 0$, then $\frac1tx$ is a plan with a value above $M$. But $M$ is an upper bound for all values.
:::

And if $t = 0$? Then $x$ is no plan, but a direction: $Ax \le 0$ and $c \cdot x > 0$. Here we need that $X$ is not empty.

:::pause
Take a plan $x_0 \in X$ and go from there in the direction $x$. What happens?
+++
$A(x_0 + rx) \le b$ for all $r \ge 0$, and $x_0 + rx \ge 0$. So all these are plans. Their values $c \cdot x_0 + r\,c \cdot x$ grow beyond every bound. But the values were supposed to be bounded.
:::

So there are prices $y \in Y$ with $b \cdot y \le M$. No smaller bound than $M$ is possible, so $b \cdot y = M$, and this is the least value on $Y$.

That $M$ itself is reached by a plan is shown in the same way. If the system $Ax \le b$, $-x \le 0$, $-c \cdot x \le -M$ had no solution, its weights $y$, $s$ and $t$ would satisfy $A^{\mathsf T}y \ge tc$ and $b \cdot y < tM$, with $y \ge 0$. For $t > 0$ the prices $\frac1ty$ would give a bound below $M$. For $t = 0$ we take a plan $x_0$ and get $0 \le (A^{\mathsf T}y) \cdot x_0 = y \cdot Ax_0 \le y \cdot b < 0$. Neither is possible.

:::recall guess
This was your guess about the baker:
:::

## Where equality must hold

The baker's plan uses all hours and all kilograms. It had to, as the chain shows. Look at it once more at the chain

$$c \cdot x \le (A^{\mathsf T}y) \cdot x = y \cdot Ax \le y \cdot b .$$

:::pause
Let $x \in X$ and $y \in Y$. When is there equality at both places? Write the first difference as a sum over the goods $j$ and the second as a sum over the conditions $i$.
+++
The first difference is $\sum_j x_j(A^{\mathsf T}y - c)_j$, the second is $\sum_i y_i(b - Ax)_i$. No term is negative. So a sum is $0$ only if each of its terms is $0$, and in each term one factor must be $0$.
:::

If the value of a plan is equal to the bound of some prices, both are the best. Conversely, if both are the best, the theorem says that they are equal. So a plan $x \in X$ and prices $y \in Y$ are both the best if and only if

- a good that is made ($x_j > 0$) earns exactly what goes into it is worth, and
- a condition whose price is not $0$ ($y_i > 0$) is satisfied with equality.

In the bakery both best prices are positive, so nothing can be left over in a best plan. Suppose there is a third good, a tray of biscuits that needs $1$ hour and $2$ kilograms and earns $3\frac12$. At the prices $2$ and $1$ what goes into it is worth $4$. So the old plan remains the best one, with no biscuits. One need not calculate anything else.

::drills equality

## When there is no best value

The theorem assumes that there is a plan and that the values are bounded. If the values are not bounded, then no prices can exist, because each list of prices would be a bound. If there is no plan at all, two things can happen.

:::pause
Look at the conditions $x_1 - x_2 \le -1$ and $-x_1 + x_2 \le 0$ with $x_1, x_2 \ge 0$, and let $x_1$ be what is to become large. Is there a plan? Are there prices?
+++
The sum of the conditions is $0 \le -1$, so there is no plan. For the prices one needs $y_1 - y_2 \ge 1$ and $-y_1 + y_2 \ge 0$. The sum is $0 \ge 1$. So there are no prices either.
:::

Or there are prices, but the bounds fall below every number. The single condition $x \le -1$ with $x \ge 0$ and the value $x$ is an example: every $y \ge 1$ is allowed, and its bound is $-y$. This must happen if there is no plan but some prices. For if the bounds $b \cdot y$ were bounded from below, one could use the theorem for the second problem, written as: make $-b \cdot y$ large for $y \ge 0$ with $-A^{\mathsf T}y \le -c$. The prices of this problem are the $x \ge 0$ with $-Ax \ge -b$, that is, the plans. So there would be a plan.

And whole numbers? If trays cannot be filled in part, the best value can lie below the best bound. For $2x \le 1$ and $x \ge 0$ the largest real $x$ is $\frac12$, and the best bound is $\frac12$ too. But the largest whole $x$ is $0$. *Prices see only the problem with fractions.*

:::write meet proof | A proof of optimality, from memory
Let $A$, $b$, $c$, $X$ and $Y$ be as above, and let $x \in X$ and $y \in Y$.

(a) Prove that $c \cdot x \le b \cdot y$.

(b) Suppose that for each $j$ one of the numbers $x_j$ and $(A^{\mathsf T}y - c)_j$ is $0$, and that for each $i$ one of the numbers $y_i$ and $(b - Ax)_i$ is $0$. Conclude that $x$ has the largest value on $X$ and $y$ the least bound on $Y$.
+++ hint
Calculate $b \cdot y - c \cdot x$ and write it as a sum of two sums.
+++
We have

$$b \cdot y - c \cdot x = y \cdot (b - Ax) + (A^{\mathsf T}y - c) \cdot x ,$$

because $y \cdot Ax = (A^{\mathsf T}y) \cdot x$.

(a) All entries of $y$, $b - Ax$, $A^{\mathsf T}y - c$ and $x$ are at least $0$. So the right side is at least $0$.

(b) Now every term in both sums is $0$, so $c \cdot x = b \cdot y$. For every $x' \in X$ we have $c \cdot x' \le b \cdot y = c \cdot x$ by (a). For every $y' \in Y$ we have $b \cdot y' \ge c \cdot x = b \cdot y$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Factors $y \ge 0$ with $A^{\mathsf T}y \ge c$ prove that $c \cdot x \le b \cdot y$ for all $x \ge 0$ with $Ax \le b$.
- If there is such an $x$ and the values are bounded above, there is a best plan and a best bound, and they are equal. So a best plan comes with a short proof that it is the best.
- The factors can be read as prices for the supplies. In the bakery the best prices also say how much a little more of each supply would earn.
- A plan and prices are both the best exactly if what is made earns what goes into it is worth, and what has a price other than $0$ is used up.
- If there is no plan, there may also be no prices. With whole numbers the best value can be smaller than the best bound.
:::

## Problems

:::write hour proof | One more hour
(a) The bakery has $4 + h$ hours and $6$ kilograms, with a real $h \ge -4$. Show that the best value is at most $14 + 2h$.

(b) For which $h$ is it equal to $14 + 2h$?

(c) What is the best value for $h = 3$? Give a proof with new prices.
+++ hint
(a) Do the conditions on the prices depend on $h$? (b) Which plan uses up everything? When is it possible?
+++
(a) The conditions on the prices, $y_1 + y_2 \ge 3$ and $y_1 + 3y_2 \ge 5$, do not contain $h$. So $(2, 1)$ still proves a bound, and it is $2(4 + h) + 6 = 14 + 2h$.

(b) If the value is $14 + 2h$, plan and prices are both the best. Both prices are positive, so everything must be used up: $x_1 + x_2 = 4 + h$ and $x_1 + 3x_2 = 6$. This gives $x_2 = 1 - \frac h2$ and $x_1 = 3 + \frac{3h}2$. Both are at least $0$ exactly for $-2 \le h \le 2$. For these $h$ it is a plan with the value $9 + \frac{9h}2 + 5 - \frac{5h}2 = 14 + 2h$. So the answer is $-2 \le h \le 2$.

(c) With $7$ hours the sugar and butter are the only limit. Six trays of bread need $6$ hours and $6$ kilograms and earn $18$. The prices $0$ and $3$ satisfy $0 + 3 \ge 3$ and $0 + 9 \ge 5$, and the bound is $18$. An hour is left over, and it is worth nothing.
:::

:::write consequences proof | Every consequence is a sum
Let $Ax \le b$ be a system of $m \ge 1$ linear inequalities for $x \in \mathbb{R}^n$. This time the entries of $x$ may be negative. Suppose that it has a solution, and that every solution satisfies $c \cdot x \le d$. Show that there is a $y \ge 0$ with

$$A^{\mathsf T}y = c \quad \text{and} \quad b \cdot y \le d .$$

So every linear inequality that follows from a system with a solution can be obtained by adding the inequalities of the system with factors that are not negative, and by making the right side larger.
+++ hint
Every real number is a difference of two numbers that are not negative. Write $x = u - v$.
+++
Write $x = u - v$ with $u, v \ge 0$. The columns $u$ and $v$ together are a column of length $2n$. We look for the largest value of $c \cdot u - c \cdot v$ under the conditions $Au - Av \le b$ and $u, v \ge 0$.

The set of these pairs is not empty. For if $x$ is a solution of $Ax \le b$, one can take the positive entries of $x$ for $u$ and the negative ones, with the sign changed, for $v$, and $0$ in the other places. For each pair $(u, v)$ the difference $u - v$ is a solution of the system, so the values are at most $d$.

By the theorem on duality there are prices $y \ge 0$ whose bound $b \cdot y$ is the largest value, and so $b \cdot y \le d$. The matrix has the columns of $A$ and of $-A$. So the conditions on the prices are $A^{\mathsf T}y \ge c$ and $-A^{\mathsf T}y \ge -c$. Together they say $A^{\mathsf T}y = c$.
:::
