---
id: dev.logic.sentences.values.four-cards
title: What do "and", "or", "if" and "not" mean?
status: draft
commission: the reading "true-or-false" of the inquiry "sentences" in docs/proposals/levels, lane logic of docs/commissions/first-readings/README.md (issue 1288)
checks: dev.logic.sentences.values.four-cards/checks/
mathematics: dev.logic.sentences.values.four-cards/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

[Four cards][^cards] lie on the table. Each has a letter on one side and a number on the other. You see E, K, 4 and 7. Somebody says:

> *If a card has a vowel on one side, it has an even number on the other.*

[^cards]: ![cards]
  E is a vowel and K is not. Each card has a letter on one side and a number on the other.

Which cards must you turn over to find out whether this is true of all four? Choose them all before you turn the first, and choose none without need.

:::write guess line
Write down the cards, and one line on why.
:::

The psychologist Peter Wason first put this question to people in the 1960s. [Most of them got it wrong](https://doi.org/10.1080/14640746808400161), and many chose the same wrong cards. We shall see what is so tempting about them, and what sentence they would be right for.

## Four tables

"It is raining and it is cold." To know whether this is true, you need not know what rain is. It is enough to know, for each of the two parts, whether it is true. Let us study the little words that have this property. We write $1$ for *true* and $0$ for *false*, and letters $p, q, r$ for statements that are true or false.

:::atom logic.sentences.values | Formulas and their values
A *formula* is built from letters $p, q, r, \dots$, called *variables*, with the signs $\neg$ (not), $\land$ (and), $\lor$ (or) and $\to$ (if … then). A single variable is a formula too. Brackets show what belongs together, and $\neg$ belongs only to what follows it directly.

Below, $A$ and $B$ stand for any formulas.

If every variable has one of the values $1$ and $0$, every formula has a value too, by these rules. The value of $\neg A$ is $1$ if $A$ has the value $0$, and $0$ if $A$ has the value $1$. For the other signs:

| $A$ | $B$ | $A \land B$ | $A \lor B$ | $A \to B$ |
|:-:|:-:|:-:|:-:|:-:|
| 1 | 1 | 1 | 1 | 1 |
| 1 | 0 | 0 | 1 | 0 |
| 0 | 1 | 0 | 1 | 1 |
| 0 | 0 | 0 | 0 | 1 |

In $A \land B \land C$ and in $A \lor B \lor C$ the brackets may be left out, because both ways to put them give the same values.

Two formulas are *equivalent*, written $A \equiv B$, if they have the same value whatever the values of the variables are.
:::

The column of "and" is no surprise. In the column of "or" somebody has decided something: $A \lor B$ is true also if both parts are true. In everyday speech "or" sometimes excludes this case. In mathematics it never does, unless one adds "but not both".

The last column is strange. [If the first part is false, "if … then" is true][^moon], whatever the second part says. Why?

[^moon]: "If $3$ is even, then $5$ is even" is true, and so is "if $3$ is even, then $5$ is odd". The sign $\to$ does not claim that one thing is the *reason* for the other.

:::pause
Nobody doubts this sentence: *for every whole number $n$, if $n$ is divisible by $4$, then $n$ is even.* Try it with $n = 8$, with $n = 6$ and with $n = 5$. Which lines of the table do you meet, and what does the table have to say there?
+++
For $n = 8$ both parts are true. For $n = 6$ the first is false and the second is true. For $n = 5$ both are false. The sentence is true for *every* $n$, so it is true for these three. So the table must have $1$ in the first, the third and the last line.

Only the second line is left. If it had a $1$ too, "if … then" would be true always and say nothing. It is the line of the numbers that are divisible by $4$ and not even, and there are none.
:::

So "if $A$, then $B$" is a promise about the cases in which $A$ is true. In all others it is kept, because nothing was promised.

::drills values

## Only one way to break a promise

One line decides everything: $A \to B$ is false exactly if $A$ is true and $B$ is false. So we know how to deny it, and how to say it without "if":

$$\neg (A \to B) \equiv A \land \neg B , \qquad A \to B \equiv \neg A \lor B .$$

The denial of "if $A$, then $B$" is not "if $A$, then not $B$". It is a plain report: this was the case, and that was not. If the sentence was said of every $n$, its denial says that there *is* an $n$ with $A$ and without $B$.

Now to the cards. For one card let $p$ mean "the letter is a vowel" and $q$ "the number is even". There are four kinds of cards, and we can lay them out [in a square][^square]. The claim $p \to q$ forbids one kind, the vowel with an odd number. If you see one side of a card, you know its row or its column.

[^square]: ![square]
  Shaded: the kinds that the claim $p \to q$ allows. E lies in the upper row, K in the lower one, 4 in the left column and 7 in the right one.

- E lies in the row of the vowels. One kind there is allowed and one is forbidden, so *you must look*.
- K lies in the other row. Both kinds are allowed. Whatever is on the back, nothing can go wrong.
- 4 lies in the column of the even numbers. Again both kinds are allowed.
- 7 lies in the column of the odd numbers. There may be a vowel on the back, and this is forbidden. *You must look.*

So one turns E and 7. The value of one variable was known, and we asked **what is left of the formula**. For E what is left is $q$, for K and 4 nothing is left to ask, and for 7 what is left is $\neg p$. Remember this question. It will do more for us at the end than sort cards.

:::pause
The commonest choice is E and 4. Find a sentence about vowels and even numbers for which one must turn exactly these two.
+++
*No card has both a vowel and an even number.* This is $\neg (p \land q)$, and it forbids the corner where the row of E meets the column of 4. What is left for E is $\neg q$, and for 4 it is $\neg p$. For K and 7 there is nothing left to ask.

Many seem to turn the cards that the sentence *mentions*. Those that matter are the cards on which it can be *broken*.
:::

::drills cards

::live log-sentences/own-claim

## Turned round, and turned inside out

There is a tempting claim about "if". It is behind many mistakes in proofs, so let us write it down in order to refute it.

:::atom logic.sentences.false-converse | Does it hold the other way round?
If $A \to B$ is true, then $B \to A$ is true.
:::

This is wrong. For $n = 6$, "if $n$ is divisible by $4$, then $n$ is even" is true, and "if $n$ is even, then $n$ is divisible by $4$" is false. The sentence $B \to A$ is called the *converse* of $A \to B$. It forbids another corner of the square, and one tests it with other cards, 4 and K.

Everyday speech has a part in it. "You get dessert if you finish your soup" is understood to mean also that there will be no dessert otherwise. In mathematics one must say so. (Only definitions are an exception. There "if" is customarily written for "exactly if".) The words are *if and only if*, or *exactly if*, and the sign is $A \leftrightarrow B$, short for $(A \to B) \land (B \to A)$.

But one can turn an "if" *inside out*. If the promise was kept and $B$ did not happen, then $A$ cannot have been the case:

$$A \to B \equiv \neg B \to \neg A .$$

Both sides are false in the same single case, when $A$ is true and $B$ is false. The right side is called the *contrapositive*. It is what makes one turn the 7.

:::pause
Prove for whole numbers $n$: if $n^2$ is even, then $n$ is even.
+++
Prove the contrapositive: if $n$ is odd, then $n^2$ is odd. Here one has something to calculate with. Write $n = 2k + 1$. Then $n^2 = 4k^2 + 4k + 1 = 2(2k^2 + 2k) + 1$, and this is odd.

In the first form one is given a square and has to say something about its root, and it is harder to see where to begin.
:::

There is a second way to see all this. Now let $A$ and $B$ be statements about whole numbers. A statement about whole numbers, such as "$n$ is even", picks out [a set of numbers][^inside]. Let $P$ be the set of all $n$ for which $A$ is true, and $Q$ the set of all $n$ for which $B$ is true. Then "if $A$, then $B$", said of every $n$, means $P \subseteq Q$. The converse means $Q \subseteq P$. And the contrapositive says that whatever lies outside $Q$ lies outside $P$. In the picture one *sees* that this is the same as $P \subseteq Q$.

[^inside]: ![inside]
  The numbers from $1$ to $12$. The inner set is $P$: divisible by $4$. The outer one is $Q$: even.

"And", "or" and "not" become [intersection, union and complement][^sets]. So each law for the signs is also a law for sets, with $=$ in place of $\equiv$.

[^sets]: A subset is a map to two answers, yes and no. [So a subset of $X$ is a question that is put to every element of $X$](/read/dev.set.maps.there-and-back.questions-at-a-distance), and the tables tell how to combine the answers.

:::pause
How does one deny an "and", and how an "or"? Find a formula for $\neg (p \land q)$ and one for $\neg (p \lor q)$ in which $\neg$ stands only in front of single letters.
+++
$$\begin{aligned} \neg (p \land q) &\equiv \neg p \lor \neg q , \\ \neg (p \lor q) &\equiv \neg p \land \neg q . \end{aligned}$$

"Not both" means that at least one is missing. "Neither of them" means that this one is missing and that one is missing too. Whoever doubts it fills in four lines of a table. These are the *laws of De Morgan*. If "not" passes a bracket, "and" and "or" change places.
:::

::drills turned

## Can every table be said?

So far we began with a formula and found its table. Now somebody gives us a table, filled with zeros and ones as they please. Is there a formula for it? For two variables there are $2^4 = 16$ tables, and one could [try them all][^sixteen]. For five variables a table has $2^5 = 32$ lines, and there are $2^{32}$ of them, more than four thousand million.

[^sixteen]: ![sixteen]
  All tables for two variables, drawn like the square of the cards: $p$ is true above, and $q$ is true on the left. A shaded cell means $1$.

:::atom logic.sentences.normal-form | Every table is the table of a formula
Let $n \ge 1$. For every way to give a value $0$ or $1$ to each of the $2^n$ lines there is a formula in the variables $p_1, \dots, p_n$ that has these values. It can be built with $\neg$, $\land$ and $\lor$ alone.
:::

Try it first with a small one. Which formula says "one of the two, but not both"? The table has $1$ in two lines.

:::pause
Write a formula that is true *only* in the line where $p$ is true and $q$ is false. Do the same for the line where $p$ is false and $q$ is true. How do you put them together?
+++
The first is $p \land \neg q$, and the second is $\neg p \land q$. We want to be in the one line or in the other:

$$(p \land \neg q) \lor (\neg p \land q) .$$
:::

*First proof, line by line.* The same works for every table. A line prescribes a value for each variable. Join with $\land$ the variables that are to be true and the negations of those that are to be false. The result is true in this line and in no other. Do this for each line in which the table has a $1$, and join the results with $\lor$. The formula is true exactly in these lines. If the table has no $1$ at all, take $p_1 \land \neg p_1$.

*Second proof, by halves.* Do as with the cards, and look at one side only. Suppose we are told that $p_n$ is true. Then something is left of the table: a table $F_1$ for the other variables. If $p_n$ is false, another one is left, $F_0$. They have one variable less. This is a proof by induction on $n$, so we may suppose that we have formulas $A_1$ and $A_0$ for them. Then

$$(p_n \land A_1) \lor (\neg p_n \land A_0)$$

is a formula for the whole table. It says: look at $p_n$, and then ask what is left. The induction begins with a single variable $p$. There are four tables, and they belong to $p$, $\neg p$, $p \lor \neg p$ and $p \land \neg p$.

Are these two different proofs?

::proofs lines-halves

:::pause
Take the table of "one of the two, but not both" and go through the second proof. What are $A_1$ and $A_0$, if one asks for $q$ first?
+++
If $q$ is true, $\neg p$ is left. If $q$ is false, $p$ is left. So the formula is $(q \land \neg p) \lor (\neg q \land p)$. These are the two lines of the first proof, in another order.
:::

In general the second proof asks one question after another. Each course of answers ends in one line of the table, and the answers on the way are just what the first proof writes down for this line. The first proof lists the ends, and [the second keeps the tree][^elsewhere]. The list is easier to understand. The tree can often be cut short, because where nothing is left to ask, one may stop. That is why nobody had to turn the K.

[^elsewhere]: Calculate modulo $2$, where $1 + 1 = 0$. Then "and" is a product, "not" is $1 - p$, and the second proof gives $pA_1 + (1 - p)A_0$. So every table is a polynomial. [In any finite field](/read/dev.ring.free.values.do-values-decide) every function is one, in a similar way. If the field has $q$ elements, make one smaller table for each element $a$, multiply its polynomial by $1 - (p - a)^{q-1}$, which is $1$ for $p = a$ and $0$ for all other $p$, and add.

::drills tables

::live log-sentences/ask-first

## How few signs are enough?

We can say everything with $\neg$, $\land$ and $\lor$. The sign $\to$ is a convenience. But $\lor$ is one too. By De Morgan

$$p \lor q \equiv \neg (\neg p \land \neg q) .$$

So $\neg$ and $\land$ are enough. Can one go on, and do with a single sign?

:::pause no
Suppose that a formula is built from $p$ and $q$ with $\land$, $\lor$ and $\to$ in any number, but without $\neg$. Can it be equivalent to $\neg p$?
+++
Let $p$ and $q$ both be true. Then every formula built with these three signs is true, because each of them makes truth out of truth. But $\neg p$ is false. So no such formula, however long, can say "not".

Here it is not enough to try formulas one after another, for there are infinitely many. What helps is something that *all of them have in common*.
:::

So none of these three can do it alone. But remember the wrong cards. They were the right ones for the sentence "not both". Write $p \mid q$ for it, so that $p \mid q$ is false only if $p$ and $q$ are both true. What does $p \mid p$ say? *Not both $p$ and $p$*, and this is simply $\neg p$. The sign has "not" in it, and it has a trace of "and" in it. The problem "One sign is enough" at the end finishes the thought: **every table, with one variable or more, is the table of a formula with this one sign.** All that can be said with "and", "or", "if" and "not" can be said with "not both".

:::aloud
$p\mid q$ | p stroke q
:::

So the answer to our question is short. In mathematics, definitions aside, each of the little words means a table, and nothing else. And a single table is enough, though it belongs to none of the four words. It is the table of "not both", the sentence for which the wrong cards would have been the right ones.

:::recall guess
These are the cards that you chose. The right ones are E and 7. If you chose E and 4, you were in good company, and it would have been right for another sentence.
:::

:::write whole-proof proof | Every table, with nothing in front of you
Let $n \ge 1$, and let a table be given that assigns $0$ or $1$ to each choice of values for $p_1, \dots, p_n$. Prove that some formula with $\neg$, $\land$ and $\lor$ has this table.
+++ hint
Either find a formula that is true in one line only, or suppose that the value of $p_n$ is known.
+++
*Line by line.* For a line $e = (e_1, \dots, e_n)$ let $L_i$ be $p_i$ if $e_i = 1$, and $\neg p_i$ if $e_i = 0$. Let $B_e$ be $L_1 \land \dots \land L_n$. It is true exactly if every $p_i$ has the value $e_i$, so only in the line $e$. If the table has a $1$ somewhere, join the $B_e$ of all lines $e$ with the value $1$ by $\lor$. This is true exactly in these lines. If the table has only zeros, $p_1 \land \neg p_1$ will do.

*By halves.* We use induction on $n$. For $n = 1$ the four tables belong to $p_1$, $\neg p_1$, $p_1 \lor \neg p_1$ and $p_1 \land \neg p_1$. Let $n > 1$. The lines with $p_n = 1$ form a table for $p_1, \dots, p_{n-1}$, and so do the lines with $p_n = 0$. By induction they have formulas $A_1$ and $A_0$. Then $(p_n \land A_1) \lor (\neg p_n \land A_0)$ has the value of $A_1$ if $p_n = 1$, and the value of $A_0$ if $p_n = 0$. This is the given table.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- "If $A$, then $B$" is false in one case only: $A$ is true and $B$ is false. To test it, look where it can be broken.
- To deny it, say "$A$, and not $B$". If it was said of every $n$, show one $n$ for which this is so.
- The contrapositive is equivalent to it. The converse need not be.
- The denial of "both" is "at least one not", and the denial of "at least one" is "neither".
- If one value is known, ask what is left.
- To show that something *cannot* be said, find what everything that can be said has in common, and show that this thing lacks it.
:::

## Problems

::problem x.logic.sentences.one-sign

:::write which-signs proof | Which signs can do it alone?
A sign that joins two statements is given by its table, so there are sixteen of them. We know one that is enough by itself, "not both". Find all that are.
+++ hint
What must the sign make of two true statements, so that "not" can be said? And of two false ones?
+++ hint
Four signs remain. For two of them the value depends on one of the two statements only.
+++
There are exactly two: "not both", and "neither of the two".

Write $p * q$ for the sign. If $*$ makes truth out of two truths, every formula with this sign is true when all variables are true. Then $\neg p$ cannot be said. So $*$ gives $0$ for two true statements. In the same way it gives $1$ for two false ones, for otherwise every formula would be false when all variables are false.

Two lines of the table are left, so there are four signs. One of them gives $0$ in both lines, and it is "neither of the two". One gives $1$ in both, and it is "not both". The other two are $\neg p$ and $\neg q$: the value depends on one side only. With such a sign every formula is equivalent to one variable or to its negation. So $p \land q$ cannot be said.

"Not both" is enough by the first problem. For "neither of the two", written $p * q$, we have $\neg p \equiv p * p$ and $p \lor q \equiv \neg (p * q)$. From $\neg$ and $\lor$ one gets $\land$ by De Morgan, and then everything.
:::

:::write polynomials proof | Logic as arithmetic
Calculate with $0$ and $1$ as with remainders on division by $2$, so that $1 + 1 = 0$.

1. Then $p \land q$ has the value $pq$, and $\neg p$ has the value $1 + p$. Find polynomials for $p \lor q$, for $p \to q$ and for "one of the two, but not both".
2. Since $0^2 = 0$ and $1^2 = 1$, squares are never needed. So take only sums of different products of different variables, with $1$ as the empty product and $0$ as the empty sum. For two variables these are the sums of some of $1, p, q, pq$. Show that for $n$ variables there are as many of them as there are tables.
3. Show that every table belongs to exactly one of them.
+++ hint
For the third part show first that a sum which is not the empty one has the value $1$ somewhere. Look at a product in it with as few variables as possible.
+++
1. $p \lor q$ is $p + q + pq$, by De Morgan: $1 + (1 + p)(1 + q)$. Next, $p \to q$ is $1 + p + pq$, for it is $\neg (p \land \neg q)$, and $1 + p(1 + q) = 1 + p + pq$. "One of the two, but not both" is simply $p + q$.

2. A product of different variables is given by the set of its variables, so there are $2^n$ products. A sum is given by the set of its products, so there are $2^{2^n}$ sums. A table chooses a value for each of $2^n$ lines, so there are $2^{2^n}$ tables too.

3. Take a sum that is not empty, and in it a product with as few variables as possible. Give the value $1$ to its variables and $0$ to all others. This product becomes $1$. Every other product in the sum contains a variable that is not in the first one, because it is different and does not have fewer variables. So it becomes $0$. The sum has the value $1$ here.

   Now let two sums have the same table. Add them, and strike out the products that occur twice, since $1 + 1 = 0$. The result is again such a sum, and its value is $0$ everywhere. So it is the empty sum, and the two were equal. Different sums have different tables, and there are as many sums as tables. So each table occurs exactly once.

   In logic a table has many formulas. In this arithmetic it has just one sum of this kind.
:::
