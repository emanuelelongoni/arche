---
id: dev.prob.independence.room.the-lamp
title: Is it enough to look at pairs?
status: draft
commission: the reading "are-pairs-enough" of the inquiry "independence" in docs/proposals/levels (issue 3774)
mathematics: dev.prob.independence.room.the-lamp/mathematics.yaml
raised: 2027-01-01
mathematics-changed: yes
assumes: [dev.prob.independence.product.sum-seven, dev.prob.independence.only-sums.ten-million-hats]
---

Two friends each hold a sheet of small squares, some dark and some light. Each sheet looks like a screen without a signal, for its squares are like tosses of a fair coin. Whoever studies a single sheet for a year learns nothing.

Now they compare the sheets, square by square, and mark the places where the two agree. A picture appears.

*How can two observations that say nothing say something together?*

Here is the whole secret. Toss two fair coins that do not influence each other. A lamp lights if they show the same side. Each coin alone tells you nothing about the lamp, for the other one still agrees with it with the chance $\frac12$. And the coins tell you nothing about each other.

How far does this go? Toss ten fair coins, independently of each other. You may ask questions about the result that are answered by yes or no. Each question should have the chance one half for yes. And no answer should say anything about any other single answer.

:::write guess line | Your guess
How many such questions can you find? Ten are easy: "Does coin $1$ show heads?", "Does coin $2$ show heads?", and so on. Are there more?
:::

## The lamp

No two of the three, coin, coin and lamp, say anything about each other. So one would like to call the three independent.

:::pause
What do *both* coins together tell you about the lamp?
+++
Everything. Any two of the three even determine the third one. If the lamp is lit and the first coin shows heads, the second shows heads.
:::

So we need a stronger word.

*On a countable probability space random variables $X_1, \dots, X_n$ are independent if $P(X_1 = x_1, \dots, X_n = x_n) = P(X_1 = x_1) \cdots P(X_n = x_n)$ for all values $x_1, \dots, x_n$.* If this is known only for any two of them, we say that they are *independent in pairs*.

For the lamp, "heads, heads, dark" has the chance $0$, and not $\frac18$. In the [cube of all eight combinations][^cube] the four that can happen are corners of which no two are joined by an edge.

[^cube]: ![cube]
  First coin, second coin, lamp. Three independent variables would need all eight corners. Four are enough for the pairs: seen from the front, from the side or from above, each of the four places is taken once.

:::atom prob.finite.false-pairwise | Pairs do not see everything
*It is false* that three random variables are independent if any two of them are.
:::

Now the two sheets are easy to make. The first friend tosses a fair coin for each square, all independent of each other and of the picture. The second sheet copies the first one where the picture is to be light, and shows the opposite where it is to be dark. Draw something, and watch the second sheet.

::live prob-independence/own-sheets

Fix a picture. All first sheets are equally likely, and to turn over the coins at the dark squares only exchanges these sheets among themselves. So all second sheets are equally likely, too, whatever the picture is. The second sheet stays noise, as long as you do not look at either sheet to decide what to draw. (The sheets on this page are patterns that a fixed rule makes to look like tosses. They only illustrate this.) *Each friend alone knows nothing at all about the picture, and together they know it.* This way of hiding a message is called the [*one-time pad*][^pad].

[^pad]: The first sheet is the key, and the second one is the message in cipher. No computer can read the cipher alone, since every picture gives this sheet with the same chance. But use the key only once! Two ciphers with the same key agree exactly where the two pictures agree.

## A thousand questions

How does one find many questions? The lamp asks whether the number of heads among two coins is even. So let us ask such questions of any set of coins: *is the number of heads among the coins $2$, $3$ and $7$ odd?*

:::pause
Take any two different sets of coins, neither of them empty. Why does the answer for one set say nothing about the answer for the other? Turn over a coin that lies in only one of the two sets.
+++
Turning over this coin changes one of the two answers and leaves the other as it is. It changes no chance. So whatever the other answer is, yes and no are equally likely here.
:::

Of course there is such a coin, since the sets are different. In the same way, a coin in the set shows that each single question has the chance $\frac12$ for yes.

Ten coins have $2^{10} - 1 = 1023$ sets that are not empty. *So there are $1023$ questions, and no answer says anything about another one.*

Try it with three coins. There are seven sets.

::live prob-independence/own-questions

Ten tosses contain very little. Whoever knows the answers to the ten simple questions knows all the others. *But pairs do not see this.*

## How much room independence needs

Real independence is expensive.

:::atom prob.independence.room | How much room independence needs
Let $X_1, \dots, X_n$ be random variables on a finite probability space, $n \ge 1$, none of which takes one value with the chance $1$. Let $m$ be the number of outcomes of positive weight.

(a) If $X_1, \dots, X_n$ are independent, then $m \ge 2^n$.

(b) If every two of them are independent, then $m \ge n + 1$.

(c) For $n = 2^k - 1$ with $k \ge 1$, the $n + 1$ outcomes of $k$ tosses of a fair coin are enough for $n$ variables that are $0$ or $1$ with the chance $\frac12$ each, and of which any two are independent.
:::

Part (c) is our list of questions, and part (b) says that it cannot be made longer. For ten coins the answer is exactly $1023$.

:::pause
Prove part (a). Each variable has at least two values of positive chance. How many combinations are there, and why must each have an outcome of its own?
+++
Choose two values of positive chance for each variable. There are $2^n$ combinations. By independence the chance of each is a product of $n$ positive numbers, so some outcome of positive weight belongs to it. And one outcome can't belong to two combinations.
:::

The full independence of $1023$ such questions would need $2^{1023}$ outcomes, a number with $308$ digits.

Why does (b) hold? *Independence in pairs becomes a right angle.*

Take questions with the answers yes and no, and write numbers for the answers. Then each question is a list of numbers, one for each of the $m$ outcomes. For two such lists $Z$ and $Z'$ we use the average of the product, $E(ZZ')$, as a product of vectors. If it is $0$, the lists are at right angles. Here are the four lists for two coins, with $+1$ and $-1$ as answers.

| | $HH$ | $HT$ | $TH$ | $TT$ |
|---|---|---|---|---|
| always one | $+$ | $+$ | $+$ | $+$ |
| first coin | $+$ | $+$ | $-$ | $-$ |
| second coin | $+$ | $-$ | $+$ | $-$ |
| lamp | $+$ | $-$ | $-$ | $+$ |

:::pause
Check that any two rows are at right angles. How many lists of four numbers can there be, none of them zero, of which any two are at right angles?
+++
Multiply two rows place by place. There are always two $+$ and two $-$, and the average is $0$. In a space of four dimensions there are at most four directions at right angles to each other. So with four outcomes there is no room for a fourth question.
:::

In general, for each $X_i$ choose a value that it takes with a chance $p_i$ strictly between $0$ and $1$. Let $Z_i$ be $1 - p_i$ if $X_i$ takes this value and $-p_i$ if not. Then $E(Z_i) = 0$, so $Z_i$ is at right angles to the constant list $1$. [Independence makes the average of a product the product of the averages](/read/dev.prob.independence.product.sum-seven), so $E(Z_iZ_j) = 0$ for $i \ne j$. And $E(Z_i^2) = p_i(1 - p_i)$ is not zero. Together with the constant list these are $n + 1$ lists of $m$ numbers, any two at right angles and none of length zero. [Such lists are linearly independent][^right], and in $m$ dimensions there is [no room for more than $m$](/read/dev.lin.dimension.size.changing-places) of them. So $n + 1 \le m$.

[^right]: If $c_0Z_0 + c_1Z_1 + \dots + c_nZ_n = 0$, multiply by $Z_j$ and take the average. Only $c_jE(Z_j^2) = 0$ is left, so $c_j = 0$. This is the other meaning of *independent*: it speaks of sums of lists, and not of products of chances.

Nothing in this speaks of coins. Draw one of twelve cards, all alike. Are there eleven questions with the chance $\frac12$, any two of them independent? [There are.][^twelve] With six cards there are not even two, for two such questions divide the cards into four equal parts. So let the number of cards be a multiple of four. Is there always a full list, with only one question less than there are cards? Its table of signs, together with the row "always one", is called a *Hadamard matrix*, as does every square table of signs of which [any two rows are at right angles][^signs]. *The question is old, and nobody knows the answer.*

[^signs]: From every such table one gets a full list of questions. Change all signs in each column that begins with a minus. This changes no product of two rows, and now the first row is "always one". Every other row is at right angles to it, so it has as many $+$ as $-$. And if two such rows are at right angles, they agree in half of the places. So each of the four pairs of signs comes equally often, and the two questions are independent.

[^twelve]: Number the cards $0, 1, \dots, 10$, and let the last one be a joker. Question $j$, for $j = 0, \dots, 10$: is the card the joker, or does its number plus $j$ have one of the remainders $1, 3, 4, 5, 9$ for division by $11$? These are the remainders of the squares of $1, 2, \dots, 10$. Each question gets yes from six cards. And any two of them get yes from three in common: the joker and two numbers. To see this, count the members of $\{1, 3, 4, 5, 9\}$ that are still in this set after adding $1$, $2$, $3$, $4$ or $5$ modulo $11$. They go to $4, 5$, to $3, 5$, to $1, 4$, to $5, 9$ and to $3, 9$, always two. A larger shift is one of these backwards.

## The safe way

How does one make sure that many variables are independent, all together? One adds them one by one.

:::atom prob.independence.blocks | Independence one step at a time
Let $X_1, \dots, X_n$ be random variables on a countable probability space, $n \ge 2$.

(a) They are independent if and only if for each $k$ with $1 \le k < n$ the list $(X_1, \dots, X_k)$ and the variable $X_{k+1}$ are independent.

(b) If they are independent, $1 \le k < n$, and $f$ and $g$ are functions, then $f(X_1, \dots, X_k)$ and $g(X_{k+1}, \dots, X_n)$ are independent. The same holds for any two groups of the variables without a common member.
:::

*Each new variable must be independent of all earlier ones together*, and not only of each.

:::pause
Ask whether the number of heads is odd among the first coin, then among the first two, the first three, and so on up to ten. Are these ten answers independent?
+++
Yes. Question $k + 1$ contains a coin that none of the earlier ones contains. Turning it over changes this answer and no earlier one. So given all earlier answers, yes and no are equally likely, and part (a) applies.
:::

Part (b) is used every day: what is made from some tosses is independent of what is made from others. [The proof][^blocks] only adds the weights that belong together.

[^blocks]: Let $U$ be the first list and $V$ the second one. They are independent: in the product for all $n$ variables, the first $k$ factors give $P(U = u)$ and the others $P(V = v)$. Now add $P(U = u)P(V = v)$ over all $u$ with $f(u) = a$ and all $v$ with $g(v) = b$.

::drills sets

## What pairs are good for

Pairs are cheap, and for some purposes they do all the work.

*Variances.* [For the variance of a sum one needs only products of two variables.](/read/dev.prob.independence.only-sums.ten-million-hats) So the number of yes-answers to our $1023$ questions has the variance $1023 \cdot \frac14$, as for $1023$ tosses.

*Parties.* There are $1023$ guests, and some of them are friends. Can one always send them into two rooms so that the wall separates at least half of all friendships?

:::pause
Send the guests into the rooms at random. What is the average number of separated friendships if any two guests are in different rooms with the chance $\frac12$? What follows from this?
+++
On average half of all friendships are separated, whatever the list of friends looks like. [An average is never larger than all the values that are averaged.](/read/dev.prob.independence.only-sums.ten-million-hats) So some way of sending them separates at least half.
:::

This proves that there is a good way, but it does not find one, and there are $2^{1023}$ ways to try. Now use that only pairs of guests were needed! Give each guest a different one of the $1023$ sets of coins, toss ten coins, and let the answer choose the room. Any two guests are in different rooms with the chance $\frac12$, and the average is the same. But ten coins have only $1024$ results.

*So go through these $1024$ ways. For every list of friendships, one of them is good enough.* The chance is gone, and a short list is left. This is called *derandomisation*.

:::recall guess
There are $1023$ questions, and not one more. You wrote:
:::

:::write whole-proof proof | One thousand and twenty-three
Let $k \ge 1$ fair coins be tossed, and let the tosses be independent. For a set $I$ of coins that is not empty, let $X_I$ be $1$ if the number of heads among the coins in $I$ is odd, and $0$ if it is even. Show without looking back:

(a) $X_I$ takes the values $0$ and $1$ with the chance $\frac12$ each.

(b) For $I \ne J$ the variables $X_I$ and $X_J$ are independent.

(c) For $k \ge 2$ the variables $X_I$, for all $I$, are not independent.
+++ hint
All $2^k$ results are equally likely. Pair them by turning over one coin.
+++
(a) Choose a coin in $I$. Turning it over pairs the $2^k$ equally likely results, and in each pair $X_I$ is once $0$ and once $1$.

(b) One of the sets contains a coin that is not in the other one, say a coin of $I$ that is not in $J$. Look only at the results with $X_J = y$. Turning over this coin leaves $X_J$ alone, so it pairs these results among themselves, and in each pair $X_I$ is once $0$ and once $1$. So $P(X_I = x, X_J = y) = \frac12P(X_J = y) = \frac14$ for all $x$ and $y$.

(c) Take two coins, and the sets $\{1\}$, $\{2\}$ and $\{1, 2\}$. If the first two answers are $1$, then there are two heads, and the third answer is $0$. So all three are $1$ with the chance $0$, and not $\frac18$. If all variables were independent, [so would be any three of them][^fewer].
:::

[^fewer]: Add the equation for all $n$ variables over all values of those that are to be left out. On the right their factors become $1$.

Ten coins have room for ten independent questions. [Is there a draw with room for infinitely many?](/read/dev.prob.independence.zeta.small-numbers-first)

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Two observations can each say nothing and say everything together. So variables can be independent in pairs, and still two of them may determine a third.
- Take $n$ variables, none of them constant with the chance $1$. Independence needs at least $2^n$ outcomes of positive chance. Independence in pairs needs at least $n + 1$, because it gives right angles.
- To prove full independence, add the variables one by one. Each new one must say nothing about all earlier ones together.
- Look first whether your argument uses only pairs. For finitely many variables with finite averages, the average of the sum needs no independence at all. For the variance of the sum, if the averages of the squares are finite, pairs are enough.
:::

## Problems

::problem x.prob.independence.shared-birthdays

:::write share-a-secret proof | Any two may open the safe
The number of a safe is $s$, one of $0, 1, 2, 3, 4$. Three people should be able to open it whenever *two* of them are together. But one alone should know nothing about $s$.

Draw $a$ from $0, 1, 2, 3, 4$, all with the same chance and without regard to $s$. Calculate modulo $5$, so that only the remainder after division by $5$ counts. Give the first person the number $s + a$, the second one $s + 2a$, and the third one $s + 3a$.

(a) Show that any two of them can find $s$.

(b) Suppose that $s$ is drawn at random, by any law, and that $a$ is independent of $s$. Show that the number of a single person is independent of $s$.

(c) What goes wrong if one calculates modulo $4$, with $s$ and $a$ from $0, 1, 2, 3$?

(d) For how many people does this way work modulo $5$? How would you do it for $100$ people?
+++ hint
(a) Subtract the two numbers.
+++ hint
(b) Keep $s$ fixed, and let $a$ run through its five values.
+++
(a) The difference of the numbers of two people is $a$ or $2a$ modulo $5$, up to the sign. This determines $a$. For $2a$ multiply by $3$, since $2 \cdot 3 = 6$ has the remainder $1$. Then subtract $a$, $2a$ or $3a$ from a number, and $s$ is left.

(b) Fix $s$, and let $j$ be $1$, $2$ or $3$. If $a$ runs through $0, \dots, 4$, then $ja$ runs through all five remainders, because $5$ divides $j(a - a')$ only if it divides $a - a'$. So $s + ja$ takes each remainder exactly once. Given each $s$ of positive chance, the number of the person is uniform on the five remainders. All columns are divided alike, and this is independence.

(c) Then $2a$ is $0$ or $2$. The second person gets $s$ or $s + 2$, and knows whether $s$ is even. Also, the first and the third one only learn $2a$ from their difference, and this is not enough to find $a$.

(d) The numbers $s + ja$ with $j = 1, 2, 3, 4$ work, so this way serves up to four people. With $j = 5$ one would give away $s$ itself. For $100$ people take a prime number larger than $100$, for example $101$, in place of $5$. Adi Shamir published this way of sharing a secret in 1979, also for the case that any three or any ten are needed.
:::
