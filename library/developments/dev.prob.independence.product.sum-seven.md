---
id: dev.prob.independence.product.sum-seven
title: When does one observation say nothing about another?
status: draft
commission: the reading "when-does-one-say-nothing" of the inquiry "independence" in docs/proposals/levels (issue 3774)
mathematics: dev.prob.independence.product.sum-seven/mathematics.yaml
raised: 2027-01-01
mathematics-changed: yes
assumes: [dev.prob.independence.conditioning.two-hosts, dev.prob.chance.transport.two-pages]
---

A red and a white die, both fair, are thrown out of your sight. Neither influences the other. A friend looks at them and says: "The sum is $6$."

Now you know something about the red die. It does not show $6$.

They are thrown again. This time the friend says: "The sum is $7$."

:::write guess line | Your guess
Which numbers of the red die have become more likely now, and which less?
:::

## Seven keeps silent

:::pause
List the outcomes that bring the sum $6$, and those that bring the sum $7$. What are the chances of the red numbers in each case?
+++
For $6$ there are five pairs, with red $1, 2, 3, 4, 5$. All pairs had the same chance. So each of these red numbers now has $\frac15$, and $6$ has nothing.

For $7$ there are six pairs, and each red number stands in exactly one of them. So each has $\frac16$, as before.
:::

The sum $7$ says nothing at all about the red die, which has *made* this sum, together with the white one. How can an effect know nothing of its cause?

Look from the red die. Whatever it shows, [exactly one white number completes it to $7$][^sums], and this has the chance $\frac16$. So no red number would have brought the news "seven" more readily than another, and [news speaks for a possibility only as strongly as this possibility would have brought it](/read/dev.prob.independence.conditioning.two-hosts). The sum $6$ is different only because of one red number, the $6$, which can never bring it.

[^sums]: ![sums]
  A column for each red number, a row for each white one. The sum $7$ has one cell in each column. The sum $6$ leaves out one column, and just there stands the $12$.

:::pause
Now let the red die be loaded, and the white one still be fair. Does the sum $7$ say something about the red number? And what if the white one is loaded and the red one is fair?
+++
If the red one is loaded, nothing changes in the argument. Every red number brings the sum $7$ with the chance $\frac16$, so the news leaves all proportions as they were.

If the white one is loaded, the red number $i$ brings the sum $7$ with the chance of the white number $7 - i$. These are not all equal, and so the news says something about red.
:::

*It is not the red die that keeps the secret. It is the white one, by being fair.*

:::pause
The sum $6$ tells you something about the red die, and the sum $12$ tells you everything. Now the friend says: "It is $6$ or $12$." What have you learned about the red die?
+++
Nothing at all. The red numbers $1$ to $5$ each have one white partner for the sum $6$, and the red $6$ has one for the sum $12$. So each red number brings this news with the chance $\frac16$.
:::

In the same way $2$ or $8$ is silent, $3$ or $9$, $4$ or $10$, $5$ or $11$. So the friend may always tell you the remainder of the sum modulo $6$, and the red die is still a secret, even a loaded one.

This is how one sends a secret. Let the red number be your message, and throw the white die where only you and your partner see it. Then shout the remainder across the street. The partner takes away the white number, modulo $6$, and has the message. Everybody else has learned nothing. It is the cipher of [the honest die among the loaded ones](/read/dev.prob.chance.symmetry.nine-or-ten), the *one-time pad*.

## Columns cut alike

Let $X$ and $Y$ be two observations, random variables with any values. Lay the unit of sand [on a rectangle][^bands], with a column for each value $s$ of $X$ and a row for each value $t$ of $Y$. The cell gets the weight $W(s, t) = P(X = s, Y = t)$. To learn $X$ is to cut out one column and to enlarge it to one unit.

[^bands]: ![bands]
  Above: each column is divided in the same proportions, and the lines run through. Below: they make steps. Here it says something about the row if one learns the column.

So $X$ says nothing about $Y$ if all columns are divided in the same proportions. Draw each column as wide as its weight. Then the borders between the rows run straight through from left to right, and each cell is a rectangle whose area is *width times height*.

:::atom prob.independence.product | Independence of two variables in four forms
Let $X: \Omega \to S$ and $Y: \Omega \to T$ be random variables on a countable probability space, and let $W(s,t) = P(X = s, Y = t)$. The following are equivalent.

(a) $W(s,t) = P(X = s)\,P(Y = t)$ for all $s \in S$, $t \in T$.

(b) For each $t \in T$ the number $P(Y = t \mid X = s)$ is the same for all $s$ with $P(X = s) > 0$.

(c) $W(s,t)\,W(s',t') = W(s,t')\,W(s',t)$ for all $s, s' \in S$ and $t, t' \in T$.

(d) $E(f(X)g(Y)) = E(f(X))\,E(g(Y))$ for all bounded functions $f: S \to \mathbb R$ and $g: T \to \mathbb R$.
:::

If this holds, $X$ and $Y$ are called *independent*.

The first form does not change if the two variables change places. So *if $X$ says nothing about $Y$, then $Y$ says nothing about $X$.* That is why the seven puzzled us. Seen from the sum, its silence was strange. Seen from the red die it was plain, because whoever knows the red number has the chance $\frac16$ for a seven, whatever the number is.

From the columns to the product there is only one step: if every column is divided in the proportions $r(t)$, then adding all columns gives $P(Y = t) = r(t)$. The corners are the surprise, for they never speak of columns or rows as a whole.

:::pause
Prove that (c) implies (a). The equation has four places. Keep $s$ and $t$, and add over the opposite corner $s', t'$.
+++
On the left $W(s,t)$ stands in front, and the sum of all $W(s', t')$ is $1$. So the left side becomes $W(s,t)$.

On the right, $\sum_{t'} W(s, t')$ is the whole column $s$, so $P(X = s)$. And $\sum_{s'} W(s', t)$ is the whole row $t$, so $P(Y = t)$. This is (a). The other direction is clear, since both sides are the product of the same four numbers.
:::

For finitely many values $W$ is a matrix. The corners say that [all its rows are multiples of one row](/read/dev.lin.rank.rows.thousand-rows), and so $X$ and $Y$ are independent exactly if it has the rank one.

The last form is the one for calculations. Put the values of $X$ and $Y$ themselves in the place of $f$ and $g$: if two independent variables take finitely many numbers as values, *the average of the product is the product of the averages.* For a [sum](/read/dev.prob.independence.only-sums.ten-million-hats) one does not even need independence.

## Events

An event $A$ is an observation with two answers, yes and no. So its rectangle has only two columns. Two events $A$ and $B$ are independent exactly if
$$P(A \cap B) = P(A)\,P(B) .$$
The other three cells then come out right by themselves, since each column has a given sum and so has each row.

:::pause no
Two events that exclude each other have nothing in common. Are they independent?
+++
Quite the contrary, as a rule. Toss a coin once. Whoever learns that heads has come knows for certain that tails has not. Here $P(A \cap B) = 0$ and $P(A)P(B) = \frac14$.
:::

:::atom prob.independence.false-disjoint | To exclude each other is to know much of each other
*It is false* that two events without a common outcome are independent. They are independent only if one of them has the chance $0$.
:::

The word is to blame, and a picture. We draw sets as circles, and "nothing to do with each other" looks like two circles far apart. In the rectangle, one event is a band from top to bottom and the other a band from left to right. *Independent events cross*, unless one of them has the chance $0$.

Now try to find such events yourself. You have one fair die, and may choose how many sides it has. First make two independent events on six sides, neither of them impossible or certain. Then do it on seven.

::live prob-independence/own-events

:::pause
Give $A$ some sides, but not all, and change their number. The impossible event and the certain one are always independent of $A$. On which dice are there never any others?
+++
On those with $2$, $3$, $5$, $7$ or $11$ sides, whatever $A$ is. On six sides $A = \{2, 4, 6\}$ has $20$ partners among the $64$ events, and on seven sides it has only two. *So independence can see whether a number is prime.* The first problem asks for the reason.
:::

::drills bands

## Two questions about one number

With six sides you may have found this pair: "the number is even" and "the number is divisible by $3$". Both speak of the same throw, and they are independent. So independence does not mean that two things have different causes.

Take one of the numbers $0, 1, \dots, n - 1$, all with the same chance. Let $a$ and $b$ be positive divisors of $n$. When does it say nothing about divisibility by $b$ if one learns that the number is divisible by $a$?

:::pause
How likely is each event, and how likely are both together? What must hold for $a$ and $b$?
+++
There are $\frac na$ multiples of $a$ among the numbers, so the chance is $\frac1a$, and for $b$ it is $\frac1b$. A number is divisible by both exactly if it is divisible by their least common multiple $m$, which also divides $n$. So the chance of both is $\frac1m$.

The events are independent exactly if $m = ab$. This means that $a$ and $b$ have no common divisor except $1$.
:::

Behind this there is a fact about [remainders](/read/dev.nt.division.linear-congruence.what-remainders-keep): if $a$ and $b$ have no common divisor except $1$, each pair of remainders belongs to equally many numbers.

If you know [groups][^group], you see more. The multiples of $a$ form a subgroup of the numbers modulo $n$.

[^group]: A *subgroup* of a group is a subset that is itself a group with the same operation. If you have not met groups, think of the multiples of $a$ and of $b$, with addition modulo $n$.

:::atom prob.independence.subgroups | When two subgroups are independent
Let $G$ be a finite group, and let one of its elements be chosen uniformly. Let $H$ and $K$ be subgroups.

(a) The events "the element lies in $H$" and "the element lies in $K$" are independent if and only if $HK = G$, that is, if each element of $G$ is a product $hk$ with $h \in H$ and $k \in K$.

(b) If the indices $[G : H]$ and $[G : K]$ have no common divisor except $1$, then the two events are independent.
:::

Part (a) is a count that one reads as a chance. [The set $HK$ has $\frac{|H|\,|K|}{|H \cap K|}$ elements.](/read/dev.grp.cosets.product-formula.size) Independence means $\frac{|H \cap K|}{|G|} = \frac{|H|}{|G|} \cdot \frac{|K|}{|G|}$. Solve this for $|G|$, and it says $|G| = |HK|$. A subset of a finite set with as many elements as the whole is the whole.

*A question about chances has become the question whether two subgroups together reach everything.*

## News can tie together what was free

The red and the white die know nothing of each other. But then the friend says "seven". From now on, whoever sees the red die knows the white one. The seven says nothing about red and nothing about white, and it ties the two together completely. Just this is what your partner across the street makes use of.

So independence need not survive the news. This has an everyday form that misleads many people.

:::pause
In a town every second person can sing, and every second person can act, and the one says nothing about the other. The theatre takes everybody who can do at least one of the two. You talk to the people of the theatre. What share of the singers can act? And of those who cannot sing?
+++
Of four equally frequent kinds of people, three are in the theatre. Among the singers there is one half who can act. But those who cannot sing are only there *because* they can act. So among them it is all.
:::

Looking round in the theatre, one would swear that singing is bad for acting. Nothing of the kind is true in the town. *The door has done it.* Statisticians call this *Berkson's paradox*. If one of two properties is enough to be let in, they look like enemies inside, even if they have never heard of each other outside.

News can also create independence. Take a fair coin and a coin with two heads, choose one of them at random and toss it twice. The first toss says something about the second, because it says something about the coin. But whoever knows which coin it is learns nothing more about one toss from the other.

::drills doors

:::recall guess
None has become more or less likely. Every red number would have brought the sum $7$ with the same chance $\frac16$. You wrote:
:::

:::write whole-proof proof | The four corners
Let $X$ and $Y$ be random variables on a countable probability space, and let $W(s,t) = P(X = s, Y = t)$. Show without looking back that $X$ and $Y$ are independent if and only if $W(s,t)\,W(s',t') = W(s,t')\,W(s',t)$ for all $s, s', t, t'$.
+++ hint
For one direction, keep $s$ and $t$ and add over $s'$ and $t'$.
+++
If $X$ and $Y$ are independent, both sides are $P(X = s)\,P(X = s')\,P(Y = t)\,P(Y = t')$.

Conversely let the equation hold. Only countably many values have a positive chance, and no term is negative, so one may add in any order. Add over all $s'$ and $t'$. The left side becomes $W(s,t) \cdot 1$. The right side becomes
$$\sum_{t'} W(s,t') \cdot \sum_{s'} W(s',t) = P(X = s)\,P(Y = t) .$$
This holds for all $s$ and $t$, and that is independence.
:::

Two observations can know nothing of each other. With three or more, a new question comes up. [Is it enough to look at pairs?](/read/dev.prob.independence.room.the-lamp)

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- $X$ says nothing about $Y$ if all columns of the rectangle that carry weight are divided alike. Then each weight is a product, and $Y$ says nothing about $X$ either.
- Independence is a property of the weights, and not of causes. An effect can be independent of its cause. If a fair die is added in secret, the remainder modulo $6$ betrays nothing about the other number.
- Events that exclude each other are independent only if one of them has the chance $0$.
- News can tie together what was independent. If either of two properties was enough to join a group, do not trust what they seem to say about each other inside it.
:::

## Problems

::problem x.prob.independence.prime-many

:::write free-table proof | How free is a table?
The random variables $X$ and $Y$ take the values $1, 2, 3$ only. Somebody tells you the law of $X$ and the law of $Y$, and all six chances are positive.

(a) If $X$ and $Y$ are independent, how many of the nine weights $W(s,t)$ do you still have to ask for?

(b) If you know nothing about independence, show that four of the nine weights, well chosen, are enough to calculate the others.

(c) You have asked for the four weights in the corner with $s, t \in \{1, 2\}$, and each is the product of the two chances that belong to it. Show that $X$ and $Y$ are independent.

(d) Find two dependent variables of this kind with $E(XY) = E(X)\,E(Y)$. Why does this not contradict the fourth form of the theorem? Name two functions $f$ and $g$ that show the dependence.
+++ hint
(d) Begin with the table with all weights $\frac19$. Add a small number $\varepsilon$ on two opposite corners of a small rectangle and $-\varepsilon$ on the two others. What happens to the sums of the rows and columns? Use two of these changes, and let their effects on $E(XY)$ cancel.
+++
(a) None. They are the products.

(b) If the four weights with $s, t \in \{1, 2\}$ are known, the sums of the columns $1$ and $2$ give the weights with $t = 3$ in these columns, and then the sums of the rows give the column $3$.

(c) The other five weights are calculated from the four and from the sums, as in (b). The table of the products has the same sums and the same four weights, so the same calculation gives the same five numbers.

(d) First use the values $-1, 0, 1$. Let $0 < \varepsilon \le \frac1{18}$, and take these weights:

| | $X = -1$ | $X = 0$ | $X = 1$ |
|---|---|---|---|
| $Y = 1$ | $\frac19$ | $\frac19 - \varepsilon$ | $\frac19 + \varepsilon$ |
| $Y = 0$ | $\frac19$ | $\frac19 + 2\varepsilon$ | $\frac19 - 2\varepsilon$ |
| $Y = -1$ | $\frac19$ | $\frac19 - \varepsilon$ | $\frac19 + \varepsilon$ |

All rows and columns have the sum $\frac13$, and $E(X) = E(Y) = 0$. In the average of $XY$ the two corners on the right cancel each other, and so do the two on the left. So $E(XY) = 0 = E(X)\,E(Y)$. But the columns are not divided alike.

Now add $2$ to both variables. Their values are $1, 2, 3$, and $E((X+2)(Y+2)) = E(XY) + 2E(X) + 2E(Y) + 4 = 4$ is still the product of the averages. The dependence shows if one takes for $f$ the function that is $1$ at $3$ and $0$ elsewhere, and for $g$ the one that is $1$ at $2$ and $0$ elsewhere. *The fourth form asks for all functions. One pair for which it fails proves dependence, but one pair for which it holds does not prove independence.*
:::
