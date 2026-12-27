---
id: dev.logic.sentences.quantifiers.always-awake
title: What changes if "every" and "some" change places?
status: draft
commission: the reading "quantifiers" of the inquiry "sentences" in docs/proposals/levels, lane logic of docs/commissions/first-readings/README.md (issue 1288)
checks: dev.logic.sentences.quantifiers.always-awake/checks/
mathematics: dev.logic.sentences.quantifiers.always-awake/mathematics.yaml
raised: 2026-12-27
mathematics-changed: no
assumes: []
---

*At every moment somebody is awake.*

*Somebody is awake at every moment.*

The same six words. The first is how people have kept a fire burning through the night for as long as there have been fires. The second, if it speaks of one and the same person, is more than anybody can do.

:::write guess line
What exactly is different? Try to say it without the words "every" and "some".
:::

In a story nobody confuses the two. In mathematics it happens all the time. The reason is that both sentences speak of all moments and of some person, and one hears so little of the order. We shall see what the order does, and at the end the two sentences will be two rules of one game.

## A table

Four people, Ada, Ben, Cleo and Dan, keep watch over a fire for six hours. For each person and each hour we note whether the person is awake. [This is a table][^table] with four rows and six columns.

[^table]: ![table]
  Rows: Ada, Ben, Cleo, Dan. Columns: the six hours. A full circle means "awake", an empty one "asleep".

A statement $W(x, y)$ about two things is always such a table. Let $x$ stand for a person and $y$ for an hour, and let $W(x, y)$ say that $x$ is awake in the hour $y$. Then the two sentences are

$$\forall y \, \exists x \; W(x, y) \qquad \text{and} \qquad \exists x \, \forall y \; W(x, y) .$$

The first says: *in each column there is a full circle.* The second: *there is a row in which all circles are full.* Now look at the table. The first is true and the second is false.

:::aloud
$\forall y\,\exists x\;W(x,y)$ | for every y there is an x with W of x y
$\exists x\,\forall y\;W(x,y)$ | there is an x such that for every y, W of x y
:::

:::pause
Exchange the letters: what do $\forall x \, \exists y \; W(x, y)$ and $\exists y \, \forall x \; W(x, y)$ say about the table, and are they true for our four?
+++
The first says that in each row there is a full circle: everybody is awake at some time. This is true. The second says that there is a column in which all circles are full: at some hour all four are awake. This is false.
:::

And two quantifiers of the same kind? $\forall x \, \forall y$ and $\forall y \, \forall x$ both say that the whole table is full, and $\exists x \, \exists y$ and $\exists y \, \exists x$ that there is at least one full circle. There the order does not matter. All that is interesting happens where "every" and "some" meet.

::drills tables

::live log-sentences/watch

## One direction

If somebody is awake all the time, then at every hour somebody is awake: this very person. So from the second sentence one may go to the first.

*Proof.* Let $\exists x \, \forall y \; W(x, y)$ be true. Then there is an $x_0$ with $W(x_0, y)$ for every $y$. Now let $y$ be given. We need an $x$ with $W(x, y)$, and $x_0$ is one. $\blacksquare$

The other way is not allowed.

:::atom logic.sentences.false-swap | Each has one, so one is for all?
If $\forall y \, \exists x \, \varphi$ is true in a structure, then $\exists x \, \forall y \, \varphi$ is true in it.
:::

Our four watchers show what goes wrong, and it needs even less. Take two hours and two people, one awake only in the first and the other only in the second. And if both letters are to run through one set, as in a structure: in every set with at least two elements $\forall y \, \exists x \; x = y$ is true and $\exists x \, \forall y \; x = y$ is false.

But it is not enough to see *that* a proof must fail. Let us try to prove it, and see where it breaks. Let $y$ be given. Then there is an $x$ with $W(x, y)$. Call it $x_0$. Now $x_0$ is awake in the hour $y$, and $y$ was *any* hour. So $x_0$ is awake in every hour …

:::pause
Which name in this proof hides something?
+++
$x_0$. When we said "call it $x_0$", the hour $y$ had already been given. In another hour we might have got another person. An honest name would have been $x_y$, or $g(y)$, and then the last sentence reads: "$g(y)$ is awake in the hour $y$, for every $y$". This is true, and it is not what was claimed.
:::

## The rota

So let us use the honest name. What does somebody have in hand who knows that $\forall y \, \exists x \; W(x, y)$ is true? For each hour a person. That is [a rota][^rota]: a *map* $g$ from the hours to the people, with $W(g(y), y)$ for every hour $y$. And who knows that $\exists x \, \forall y \; W(x, y)$ is true has a rota on which there is always the same name.

[^rota]: ![rota]
  Light: one full circle has been chosen in each column. This is a map from the columns to the rows. For the second sentence the chosen circles would have to lie in one row.

:::atom logic.sentences.quantifiers | Two quantifiers and a map
Let $M$ be a structure (it has at least one element), $\varphi$ a formula, and $x$ and $y$ two different variables. Let all other variables have fixed values.

1. $\forall y \, \exists x \, \varphi$ is true in $M$ exactly if there is a map $g: M \to M$ such that $\varphi$ is true for every $m$ in $M$ when $y$ is given $m$ and $x$ is given $g(m)$.
2. $\exists x \, \forall y \, \varphi$ is true in $M$ exactly if there is such a map that is *constant*.
:::

*Proof.* If there is such a map $g$, then for each $m$ there is an $x$, namely $g(m)$. Conversely let $\forall y \, \exists x \, \varphi$ be true. Then for each $m$ the set of the suitable $x$ is not empty. [Choose one of them for each $m$][^choice], and call it $g(m)$.

A constant map with the value $n$ satisfies the condition exactly if the one $n$ serves for every $m$. This is what $\exists x \, \forall y \, \varphi$ says. $\blacksquare$

[^choice]: For finitely many hours one makes up the rota hour by hour. For infinitely many, and without a rule, this is [the axiom of choice](/read/dev.set.maps.choice.hats-in-a-line). It says just this: from "for each there is one" you may go over to a map.

In the theorem $x$ and $y$ run through the same set, because a structure has only one. For people and hours one takes a set for each, and the proof stays the same if there is at least one hour.

Now the false step has a face. It says: where there is a rota, there is also one with always the same name. And the letter $x$ in $\forall y \, \exists x$ has a hidden dependence, which the signs do not show. *If the quantifiers stand in a row, whatever is chosen may depend on all that was named before it.*

::drills rota

## How to say no

Somebody claims: "At every moment somebody is awake." You do not believe it. What do you have to show?

*Not* that nobody is ever awake. One hour is enough in which everybody sleeps. The denial of "for every $y$ there is an $x$" is "there is a $y$ such that for no $x$ …". The rule behind it is short:

$$\begin{aligned} \neg \, \forall x \, \varphi \; & \text{ says the same as } \; \exists x \, \neg \, \varphi , \\ \neg \, \exists x \, \varphi \; & \text{ says the same as } \; \forall x \, \neg \, \varphi . \end{aligned}$$

For the first: that $\varphi$ is *not* true for all elements means that there is one for which it is not true. The second goes the same way. If the quantifiers stand in a row at the beginning, apply the rule several times, and the "not" wanders past them from left to right. Each quantifier that it passes turns over:

$$\begin{aligned} & \neg \, \forall y \, \exists x \; W(x, y) \\ & \exists y \, \neg \, \exists x \; W(x, y) \\ & \exists y \, \forall x \; \neg \, W(x, y) . \end{aligned}$$

This can be done without thinking about the meaning, and that is its great use. Take "$f$ is bounded", for a map $f$ from the real numbers to themselves: $\exists b \, \forall x \; |f(x)| \le b$. So "$f$ is not bounded" says $\forall b \, \exists x \; |f(x)| > b$.

Often a quantifier has a condition: "for every $\varepsilon > 0$ …". This is short for $\forall \varepsilon \, (\varepsilon > 0 \to \dots)$. And "there is a $\delta > 0$ with …" is short for $\exists \delta \, (\delta > 0 \land \dots)$. [The condition is not denied][^condition]: *not for every* $\varepsilon > 0$ means *there is an* $\varepsilon > 0$ *for which not*.

[^condition]: The denial of [an "if … then"](/read/dev.logic.sentences.values.four-cards) is "the first and not the second". So $\neg (\varepsilon > 0 \to \psi)$ says $\varepsilon > 0 \land \neg \, \psi$. And $\neg (\delta > 0 \land \psi)$ says $\delta > 0 \to \neg \, \psi$.

:::pause
A map $f$ from the real numbers to themselves is *continuous at $a$* if
$$\forall \varepsilon > 0 \; \exists \delta > 0 \; \forall x \; (|x - a| < \delta \to |f(x) - f(a)| < \varepsilon) .$$
What does it say that $f$ is *not* continuous at $a$?
+++
$$\exists \varepsilon > 0 \; \forall \delta > 0 \; \exists x \; (|x - a| < \delta \land |f(x) - f(a)| \ge \varepsilon) .$$
There is an error $\varepsilon$, and however near to $a$ one stays, there is an $x$ as near as that at which $f$ is wrong by at least $\varepsilon$.
:::

::drills deny

## One for all

Consider the numbers $x^n$ for $0 \le x < 1$. For each $x$ they become as small as one likes. How long does one have to wait until $x^n < \frac{1}{2}$?

| $x$ | 0.5 | 0.9 | 0.99 | 0.999 |
|:-:|:-:|:-:|:-:|:-:|
| first $n$ with $x^n < \frac{1}{2}$ | 2 | 7 | 69 | 693 |

*For every $x$ there is an $n$.* This is true. *There is an $n$ for every $x$*, one that serves for all, is false: whatever $n$ is, there are $x$ so near to $1$ that $x^n \ge \frac{1}{2}$. The rota $x \mapsto n$ exists, and it cannot be replaced by a constant one.

If one can serve for all, one says that something happens *uniformly*. Cauchy, who taught us much about how to speak carefully about limits, [wrote in 1821](https://archive.org/details/coursdanalysedel00cauc) that the sum of a convergent series of continuous functions is continuous. Such a sum is a limit, the limit of its partial sums. Read as we read it today, Cauchy's sentence is false. Take our $x^n$, the partial sums of $x + (x^2 - x) + (x^3 - x^2) + \dots$, and admit $x = 1$ too: each $x^n$ is continuous, and the limit jumps from $0$ to $1$. His sentence becomes true if the convergence is uniform, and [here is why](/read/dev.ana.exchange.limits.syrup-and-water). It took decades until this was clear to everybody, and in the end it hangs on the order of two small words.

But suppose that only the four numbers in the table are of interest. Then $n = 693$ serves for all of them. For once the swap was allowed! Why?

:::pause
Two properties of the situation were used. Which?
+++
There were *finitely many* $x$, so among the four waiting times there is a largest. And *if $n$ serves for $x$, every larger number serves too*, since the powers go down.

Both are needed. The fire has only six hours too, but there is nobody who is awake whenever Ada *or* Ben is.
:::

So this holds: if there are only finitely many $y$, at least one, and if for any two $x$ there is one that serves wherever at least one of them does, then from "for every $y$ there is an $x$" follows "there is one $x$ that serves for every $y$". (Take the chosen $x$, and put them together two at a time.) Much of analysis and topology is the art of getting back to finitely many cases where there are infinitely many. In a [*compact*](/read/dev.top.separation.compact.enough-opens) space this succeeds whenever what serves for a point also serves for all points near it.

## A game

Now we can answer the question of the beginning, without the words "every" and "some".

Take a sentence with all its quantifiers in front, and a set with at least one element. Two players sit before it. One of them, the *believer*, claims that a sentence is true. The other, the *doubter*, does not think so. They read the sentence from left to right. At each $\exists$ the believer chooses an element, and at each $\forall$ the doubter does. When all letters have been given values, one looks whether the formula at the end is true. If so, the believer has won.

For $\forall y \, \exists x \; W(x, y)$ the doubter names an hour, and *after that* the believer names a person. For $\exists x \, \forall y \; W(x, y)$ the believer has to name the person first, and the doubter then looks for an hour in which this person sleeps. **This is the difference: who has to move first.** To move second is to know more.

Such a sentence is true exactly if the believer can make sure to win. For $\forall y \, \exists x$ a safe way to win is an answer to each move of the doubter, that is, a map $g$: the rota. For $\exists x \, \forall y$ the answer has to be given before the question. This is the constant map.

And now read the page once more, with the game in mind.

:::pause
What does the allowed step, from $\exists x \, \forall y$ to $\forall y \, \exists x$, say in the game? And what happens to the game if the sentence is denied?
+++
If the believer can win by naming $x$ first, they can win by naming it second: they name the same $x$ and pay no attention to what they have heard.

If the sentence is denied, each $\forall$ becomes $\exists$ and each $\exists$ becomes $\forall$, and at the end "true" and "false" change places. So *the two players change their seats*. That is why one can deny a sentence without thinking about its meaning.
:::

::drills play

::live log-sentences/watch show=game

So the laws of denial say something about these games, which end after finitely many moves: *either the believer can make sure to win, or the doubter can.* For if the sentence is false, its denial is true, and there the doubter sits in the believer's seat. It is the same when two players take turns to remove one, two or three of [twenty-one matches](/read/dev.set.numbers.least.nobody-in-the-middle), and the last match wins. One of the two can make sure to win, whatever the other one does, and this is a statement with many quantifiers: *there is* a move of mine, such that *for every* move of yours *there is* a move of mine …

At every moment somebody is awake: tell me the hour, and I tell you who. Somebody is awake at every moment: I have to tell you who, before I know the hour.

:::recall guess
In one word: the difference is what one may *know* when one chooses.
:::

:::write whole-proof proof | The rota, with nothing in front of you
Let $X$ and $Y$ be sets, $Y$ not empty, and let $W(x, y)$ be a statement about the elements $x$ of $X$ and $y$ of $Y$.

1. Show that $\exists x \, \forall y \; W(x, y)$ implies $\forall y \, \exists x \; W(x, y)$.
2. Show that $\forall y \, \exists x \; W(x, y)$ is true exactly if there is a map $g: Y \to X$ with $W(g(y), y)$ for every $y$, and that $\exists x \, \forall y \; W(x, y)$ is true exactly if there is a constant one.
3. Suppose that $X$ and $Y$ consist of natural numbers, that $Y$ is finite, and that $W(x, y)$ implies $W(x', y)$ for every $x' > x$ in $X$. Show that then the two sentences say the same.
+++ hint
For the third part take the rota from the second. It has only finitely many values.
+++
1. Let $x_0$ be an element with $W(x_0, y)$ for every $y$. For a given $y$ the element $x_0$ is one with $W(x_0, y)$. So for every $y$ there is one.

2. If there is such a map $g$, then for each $y$ there is a suitable $x$, namely $g(y)$. Conversely, if there is a suitable $x$ for each $y$, choose one for each $y$ and call it $g(y)$. (If $Y$ is infinite, this may need the axiom of choice.) If $g$ is constant with the value $x_0$, then $W(x_0, y)$ for every $y$. ($Y$ is not empty, so there is such a value.) Conversely, if $x_0$ serves for every $y$, the constant map with the value $x_0$ is one with $W(g(y), y)$ for every $y$.

3. One direction is the first part. For the other let $g$ be a map as in the second part. Since $Y$ is finite and not empty, there is a largest among the values $g(y)$. Call it $n$. For each $y$ we have $W(g(y), y)$ and $n \ge g(y)$, so $W(n, y)$. So $n$ serves for every $y$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- What is chosen may depend on everything that was named before it. "For every $y$ there is an $x$" gives a map. "There is one $x$ that serves for every $y$" gives a constant map.
- From "one for all" follows "one for each". The other way is a mistake, unless there is a special reason. A good one: there are only finitely many cases, and whatever is larger serves too.
- To deny a sentence with its quantifiers in front, turn over each of them from left to right, leave the conditions as they are, and deny what stands at the end.
- If you write "call it $x_0$", ask what $x_0$ depends on, and let the name show it.
- If a sentence has too many quantifiers, play it.
:::

## Problems

::problem x.logic.sentences.orders

:::write games proof | Play it
The believer and the doubter choose natural numbers $0, 1, 2, \dots$ Who can make sure to win, and how?

1. $\forall x \, \exists y \; x < y$
2. $\exists y \, \forall x \; x < y$
3. $\exists x \, \forall y \; x \le y$
4. $\forall x \, \exists y \, \forall z \; (x < y \land (z < y \to z \le x))$
5. $\forall x \, \exists y \, \forall z \; (x + y) \cdot z \ne 7$
+++ hint
The doubter chooses at $\forall$, the believer at $\exists$. Whoever chooses later knows what was chosen before.
+++ hint
In the fifth the believer would like $x + y$ to be a number that does not divide $7$. Can they reach one from each $x$?
+++
1. The believer. The answer to $x$ is $y = x + 1$.

2. The doubter. The believer has to name $y$ first, and the doubter answers $x = y$.

3. The believer, with $x = 0$. It is smaller than or equal to whatever the doubter names.

4. The believer, with $y = x + 1$. Then $x < y$, and each $z$ with $z < x + 1$ satisfies $z \le x$. The sentence says that every number has a next one.

5. The believer. A product with the factor $x + y$ is $7$ only if $x + y$ is $1$ or $7$. So answer $x$ with $y = 8$. Then $x + y \ge 8$, and no multiple of it is $7$. Here even a constant answer serves, so $\exists y \, \forall x \, \forall z \; (x + y) \cdot z \ne 7$ is true as well.
:::

:::write come-home proof | Everybody comes home
Let $f$ be a map from a set $X$ to itself, and write $f^n$ for $f$ applied $n$ times. Compare
$$\forall x \; \exists n \ge 1 \; f^n(x) = x \qquad \text{and} \qquad \exists n \ge 1 \; \forall x \; f^n(x) = x .$$

1. Show that they say the same if $X$ is finite. How can one find the $n$ of the second from the numbers of the first?
2. Find an infinite $X$ and an $f$ for which the first is true and the second is false.
3. (If you know groups.) A group is finite. For every element $g$ there is $n \ge 1$ with $g^n = e$. Is there one $n$ for all?
+++ hint
If $f^n(x) = x$, for which other numbers $m$ is $f^m(x) = x$ certain?
+++ hint
For the second part let there be a circle of each length: $k$ elements, each sent to the next one, and the last to the first.
+++
1. The second implies the first. Conversely let there be a number $n_x \ge 1$ with $f^{n_x}(x) = x$ for each $x$. Then $f^m(x) = x$ for each multiple $m$ of $n_x$, since each further $n_x$ steps lead back to $x$. Since $X$ is finite, the product $n$ of all $n_x$ is a number, and it is a multiple of each of them. So $f^n(x) = x$ for every $x$. The least common multiple serves too. This is the argument for the powers $x^n$ once more, with "is a multiple of" in place of "is larger than".

2. Let $X$ consist of circles, one with $k$ elements for each $k \ge 1$, and let $f$ go one step further on each circle. An element of the circle with $k$ elements comes home after $k$ steps. But no $n \ge 1$ serves for all: on the circle with $n + 1$ elements nobody is at home after $n$ steps.

3. Yes, for the same reason: take the product of the numbers that belong to the finitely many elements. If $g^n = e$, then $g^m = e$ for each multiple $m$ of $n$. (In fact the number of the elements of the group serves as well, which is [another story](/read/dev.grp.foundations.order-divides-group-order.circles).)
:::
