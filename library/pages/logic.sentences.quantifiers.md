---
id: logic.sentences.quantifiers
status: draft
reading:
  - id: dev.logic.sentences.quantifiers.always-awake
    says: The same six words in two orders, the map behind the first, and a game for two players.
  - id: dev.logic.sentences.rules.every-number-is-zero
    says: The rules for proving with “every” and “some”, and what goes wrong without their conditions.
  - id: dev.logic.objects.dependent.each-its-own
    says: What becomes of “every” and “some” when proofs are themselves objects.
says: |-
  Let $W(x, y)$ be a statement about the elements $x$ of a set $X$ and $y$ of a set $Y$. Write $\forall$ for “for every” and
  $\exists$ for “there is”.

  1. *To deny, turn over.* That $\forall x \, A(x)$ is false says $\exists x \; \text{not } A(x)$. That $\exists x \, A(x)$ is
     false says $\forall x \; \text{not } A(x)$.
  2. *One for all is also one for each.* From $\exists x \, \forall y \; W(x, y)$ follows $\forall y \, \exists x \; W(x, y)$. The
     converse is false in general.
  3. *The difference is a map.* $\forall y \, \exists x \; W(x, y)$ is true exactly when there is a map $g : Y \to X$ with
     $W(g(y), y)$ for every $y$. If $Y$ is not empty, $\exists x \, \forall y \; W(x, y)$ is true exactly when there is such a map
     that is *constant*.
needs: 'What a set and a map are. The full statement below speaks of a formula in a structure. There $X$ and $Y$ are the same set,
  and it is not empty.'
techniques:
  - name: Write down what the choice depends on
    says: 'After “for every $y$ there is an $x$” do not write $x_0$ but $g(y)$. Reach for it whenever a proof seems too short.'
  - name: Turn over from left to right
    says: 'To deny a sentence with several quantifiers in front, exchange $\forall$ and $\exists$ one after the other, leave the
      conditions as they are, and deny what stands at the end.'
  - name: Reduce to finitely many cases
    says: 'If what serves for $y$ can be made larger without harm, finitely many choices can be put together into one.'
neighbours:
  same:
    items:
      - name: Multiplying out
        says: 'For finite sets $\forall$ is a long “and”, and $\exists$ a long “or”. The third statement is the distributive law, as
          shown below.'
      - atom: grp.order.axiom-of-choice
        name: The axiom of choice
        says: 'That there is a map $g$, for all sets and all $W$, is one way to state the axiom. For finite $Y$ no axiom is needed.'
  stronger:
    items:
      - atom: comb.games.zermelo
        name: Somebody can force a win
        says: 'More quantifiers in a row are the moves of two players. That a sentence or its denial is true says that one of the
          two can force a win.'
  elsewhere:
    items:
      - atom: logic.typed.quantifiers
        name: Dependent functions and pairs
        how: carried over by reading statements as types
        says: 'There a proof of $\forall y \, \exists x$ *is* a function that gives an $x$ and a reason for each $y$. The map comes
          without an axiom, because the proof has to bring it along.'
  confused:
    items:
      - atom: logic.sentences.false-swap
        name: Exchanging the two
        says: 'False in general. For every number there is a larger one. No number is larger than every number.'
      - name: “There is an $x$ for every $y$”
        says: 'In ordinary language this can mean either. In mathematics put what is named first at the front.'
  next:
    items:
      - atom: ana.exchange.uniform
        name: Pointwise and uniform convergence
        says: 'The same signs in two orders: a waiting time for each point, or one for all points.'
      - atom: ana.cont.uniform
        name: Continuity on a closed interval is uniform
        says: 'A case in which the exchange is allowed, and the reason is that finitely many choices are enough.'
      - atom: logic.sentences.rules
        name: Rules of proof
        says: How to prove a sentence with $\forall$ and $\exists$, and how to use one.
---

## A hotel and its keys

:::note
![keys]
*Three keys and four doors.* A full dot: the key in this row opens the door in this column.
:::

“There is a key for every door,” says the porter. That sounds good. But will you be given one key, or a whole bunch?

The words do not tell. Write $W(x, y)$ for “the key $x$ opens the door $y$”. Then there are two sentences.

- $\forall y \, \exists x \; W(x, y)$. *Name a door, and I name a key.* No door is without a key.
- $\exists x \, \forall y \; W(x, y)$. *I name a key, and now you may name any door.* There is a master key.

What the porter carries when only the first is true is a bunch of keys *with labels*: for each door the key that opens it. That is a map $g$ from the doors to the keys. A master key is a bunch on which every label hangs on the same key, a constant map.

| $y$ | $x$ | For every $y$ there is an $x$ | One $x$ serves for every $y$ |
| --- | --- | --- | --- |
| a whole number | a larger whole number | true | false |
| a whole number from $2$ on | a prime number that divides it | true | false |
| an element of a finite group | $n \ge 1$ with $y^n = e$ | true | true: the number of elements of the group |
| an element of a group | $x$ with $yx = e$ | true | only if $e$ is the only element |
| a real number $y$ with $0 < y < 1$ | $n \ge 1$ with $y^n < \tfrac12$ | true | false |
| a real number $y$ with $0 \le y \le \tfrac{9}{10}$ | $n \ge 1$ with $y^n < \tfrac12$ | true | true: $n = 7$ |

The last two lines differ only in how far $y$ may go. Where one $x$ serves for all, one often says that something holds *uniformly*.

::drills read

## What one can do with it

:::note
*Say how many keys.* “One for each” and “one for all” are the two ends of a scale. In between one asks how large the bunch must be.
:::

**One way is always open.** If there is a master key, then every door has a key, namely that one. The other way needs a reason. The commonest reason has two parts.

:::claim bunch | When a bunch can be replaced by one key
Suppose that finitely many keys are enough: there is a finite set $K$ of keys, not empty, such that each door is opened by one of them. Suppose also that for any two keys there is a third that opens every door which at least one of the two opens. Then there is a master key.
+++
Take two keys of $K$ and replace them by a key that opens all doors that either of them opens. Each door is still opened by some key of the new set, which has one key less. After finitely many such steps one key is left, and it opens every door.
:::

In the last line of the table the “keys” are numbers $n$, and a larger number opens more, since the powers of $y$ go down. So any two can be replaced by the larger one. And here a single $n$ is enough because the worst case $y = \tfrac{9}{10}$ is among the $y$. In the line above it there is no worst case, and no finite bunch is enough.

In analysis the first condition is the hard one. That a space is *compact* says that certain infinite bunches can always be replaced by finite ones.

:::pause
In the picture above, how many keys must the porter carry to open all four doors?
+++
Two: the first and the third. No single key opens all four, so one is not enough. The map with the labels may still have three values, if for the second or the third door one takes the key in the middle.
:::

::drills swap

## Why there is a map in it

:::write why-map line
Two doors and two keys: “(the first or the second key opens door $1$) and (the first or the second key opens door $2$).” Multiply this out, as you would multiply out $(a + b)(c + d)$.
:::

If there are only finitely many doors and keys, $\forall$ is a long “and” and $\exists$ is a long “or”. For keys $p, q$ and doors $1, 2$, and with $p_1$ for “$p$ opens door $1$”:

$$\begin{aligned} \forall y \, \exists x \; W \quad & (p_1 \text{ or } q_1) \text{ and } (p_2 \text{ or } q_2) \\ \exists x \, \forall y \; W \quad & (p_1 \text{ and } p_2) \text{ or } (q_1 \text{ and } q_2) \end{aligned}$$

Now multiply out the first line. For “and” and “or” the distributive law holds as it does for products and sums. One takes from each bracket one of the two, in all possible ways:

$$\begin{aligned} & (p_1 \text{ and } p_2) \text{ or } (p_1 \text{ and } q_2) \\ & \text{or } (q_1 \text{ and } p_2) \text{ or } (q_1 \text{ and } q_2) . \end{aligned}$$

:::note
![four-maps]
*Four terms, four maps.* Each picture takes one key for each door. In the first and the last it is the same key twice.
:::

A term of this long “or” takes from each bracket, that is, for each door, one key. So *the terms are the maps $g$ from the doors to the keys*. And the second line consists of those terms in which the same key is taken each time. This is why the second sentence implies the first, and what is missing in the other direction: the mixed terms.

:::claim multiply-out | The third statement is the distributive law
Let $X$ and $Y$ be sets and $W(x, y)$ a statement about their elements. Then “for every $y$ there is an $x$ with $W(x, y)$” is true exactly when there is a map $g : Y \to X$ such that $W(g(y), y)$ is true for every $y$. If $X$ has $k$ elements and $Y$ has $n$, there are $k^n$ such terms $g$, and if $n \ge 1$, exactly $k$ of them are constant.
+++
If there is such a map $g$, then for each $y$ there is an $x$, namely $g(y)$. Conversely, suppose that for each $y$ the set of the suitable $x$ is not empty. Choose one element from each of these sets and call it $g(y)$. (For finite $Y$ one does this one after the other. In general it is the axiom of choice.)

A map $g$ is given by one of $k$ values for each of $n$ elements, so there are $k^n$. A constant map is given by its one value. If there is at least one $y$, different values give different maps.
:::

Change the words, and see what happens.

| What if … | What one gets |
| --- | --- |
| both quantifiers are $\forall$, or both are $\exists$ | The order does not matter. Both say something about all pairs, or about some pair. |
| there are no doors | “Every door has a key” is true, for there is none without. “There is a master key” is true if there is any key at all. |
| there are neither doors nor keys | The first is true and the second is false. |
| the key may not depend on *some* of what was named before | Then the order in a row no longer says it. One has to name the map: “there are $g$ and $h$, such that for all $y$ and $z$ …”. |

## How to say no

:::note
*Leave the condition alone.* “Not for every $\varepsilon > 0$” means “there is an $\varepsilon > 0$ for which not”. Nobody is speaking of negative $\varepsilon$.
:::

That it is false that every door has a key does not say that no door has one. It says: *there is a door that no key opens.* The “not” moves from the left to the right, and each quantifier that it passes turns over:

$$\begin{aligned} & \text{not } \forall y \, \exists x \; W(x, y) \\ & \exists y \; \text{not } \exists x \; W(x, y) \\ & \exists y \, \forall x \; \text{not } W(x, y) . \end{aligned}$$

For finite sets this is again a known law. “Not ($a$ and $b$)” is “not $a$, or not $b$”, and “not ($a$ or $b$)” is “not $a$, and not $b$”.

To see the use, deny “the sequence $a_1, a_2, \dots$ tends to $0$”. The sentence is: $\forall \varepsilon > 0 \; \exists N \; \forall n \ge N \; |a_n| < \varepsilon$. Turned over: there is an $\varepsilon > 0$ such that for every $N$ there is an $n \ge N$ with $|a_n| \ge \varepsilon$. In words: *again and again* the sequence is at least $\varepsilon$ away from $0$. It need not stay away.

::drills deny

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

:::write half-the-doors proof | A key for any two doors
A hotel has $n \ge 2$ doors. For any two doors there is one key that opens both. Show that some $m$ keys with $m \le \tfrac{n + 1}{2}$ are enough to open all doors. Must there be a master key?
+++ hint
Put the doors into pairs.
+++ hint
For the question try three doors, and one key for each pair.
+++
Put the doors into pairs. If $n$ is even, there are $\tfrac n2$ pairs, and one key for each pair is enough. If $n$ is odd, one door is left over. Pair it with any other door. So $\tfrac{n + 1}{2}$ pairs contain all doors.

There need not be a master key if $n \ge 3$. Let there be exactly one key for each pair of doors, which opens these two and no other. Then no key opens three doors.
:::

::problem x.logic.sentences.orders
