---
id: dev.alg.structures.quotient.what-one-may-forget
title: Which equivalence relations let the classes calculate?
status: draft
commission: the reading "classes-that-calculate" of the inquiry "structures" in docs/proposals/levels (lane algebra of docs/commissions/first-readings)
checks: dev.alg.structures.quotient.what-one-may-forget/checks/
mathematics: dev.alg.structures.quotient.what-one-may-forget/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

What is the last digit of $735\,914 \cdot 208\,653$? It is $2$, for $4 \cdot 3 = 12$. The other ten digits did not matter.

And what is its *first* digit? The first digits are $7$ and $2$. But they are also the first digits of $70 \cdot 20 = 1400$ and of $79 \cdot 29 = 2291$. So whoever has kept only the first digits cannot say how the product begins.

Now keep only the *number* of digits. For sums this does not help: $1 + 1$ has one digit, and $5 + 5$ has two. But let somebody ask for the larger of two numbers. If one has three digits and the other has five, the larger one has five.

So one may forget nearly everything about a number and still calculate, if one forgets the right things. What the right things are depends [on the keys that will be pressed][^keys].

[^keys]: We call the operations of an algebra its *keys*. Each has a number of places, takes that many elements in order and gives one element. A map that respects all of them is a *homomorphism*. [More about keys](/read/dev.alg.structures.homomorphisms.which-keys).

:::write guess line
The last digit sorts the numbers $0, 1, 2, \dots$ into ten heaps. The number of digits sorts them into infinitely many. Compare the sizes of the heaps in the two cases. Is the difference an accident, or has it to do with $+$ and "the larger one"? Guess.
:::

## Another name, the same answer

Forgetting is an *equivalence relation*. Write $a \sim b$ if $a$ and $b$ are no longer told apart. Every $a$ then lies in one heap, its *class* $[a]$, which consists of all $b$ with $a \sim b$.

:::aloud
$a\sim b$ | a tilde b
$[a]$ | the class of a
$A/{\sim}$ | A modulo tilde
:::

To calculate with heaps, one would like to say

$$[a] + [b] = [a + b] .$$

The rule takes a member from each heap, adds the two, and looks where the result lies. But a heap has many members, and each of them can speak for it. The rule makes sense only if [all of them give the same answer][^names].

[^names]: ![names]
  Two heaps. Each line picks a member from both of them. The two sums must lie in one heap.

You may have been here before, when [the blocks of a group were multiplied](/read/dev.grp.cosets.normal-subgroups.blocks-that-multiply). There was one operation with two places. Now let there be any number of keys, with any number of places.

:::atom alg.universal.variety | Congruences
A *congruence* on an algebra $A$ is an equivalence relation $\sim$ on $A$ such that for every key $s$:

$$\begin{aligned} &\text{if } a_1 \sim b_1, \dots, a_n \sim b_n, \\ &\text{then } s(a_1, \dots, a_n) \sim s(b_1, \dots, b_n) . \end{aligned}$$
:::

Related inputs give related outputs. This is what the wish demands, and it is also all that is needed.

:::atom alg.structures.quotient | When the classes calculate
Let $\sim$ be an equivalence relation on an algebra $A$. The set $A/{\sim}$ of its classes can be made into an algebra such that $a \mapsto [a]$ is a homomorphism exactly when $\sim$ is a congruence. The operations are then

$$s([a_1], \dots, [a_n]) = [s(a_1, \dots, a_n)] ,$$

and no others are possible.
:::

:::pause
Why are no others possible, and why must $\sim$ be a congruence?
+++
The equation *says* that $a \mapsto [a]$ is a homomorphism. And every class has the form $[a]$. So the equation fixes the operations. If now $a_i \sim b_i$ for all $i$, then $[a_i] = [b_i]$, and the left side is the same for both. So the right side is the same too: $s(a_1, \dots, a_n) \sim s(b_1, \dots, b_n)$.

Conversely, if $\sim$ is a congruence, the right side does not depend on the members that speak for the classes. So the equation can be used to define the operations.
:::

One calls $A/{\sim}$ a *quotient* of $A$. For the last digit it consists of ten classes, in which one adds and multiplies "without the carry".

::drills forget

### What a map does not tell apart

Where do congruences come from? The easiest source is a homomorphism $f : A \to B$. Say that $a \sim b$ if $f(a) = f(b)$. This is called the *kernel* of $f$. It is a congruence, because

$$f(s(a_1, \dots, a_n)) = s(f(a_1), \dots, f(a_n)) ,$$

so equal values at the arguments give equal values at the result. And there is no other source. Every congruence is the kernel of its own map $a \mapsto [a]$.

So a congruence is what a homomorphism forgets. If you believe that some relation is a congruence, look for a map that respects the keys and forgets just this. "The number of digits" is a map from the numbers $0, 1, 2, \dots$ to the numbers $1, 2, 3, \dots$, and larger numbers never have fewer digits. Therefore it sends the larger of two numbers to the larger of the two values. We are done, without a single class.

## One place at a time

Must one really change all arguments at once to test a relation? Take the twelve hours of a clock, with addition modulo $12$, and put two hours into one heap if their difference is a multiple of $4$. There are [four heaps of three][^clock].

[^clock]: ![clock]
  The twelve hours. Each triangle is one heap.

Let $a \sim a'$ and $b \sim b'$. Go from $a + b$ to $a' + b'$ in two steps:

$$a + b \ \sim\ a' + b \ \sim\ a' + b' .$$

In each step only one place changes, and there one adds the same hour to two related ones. This leaves their difference as it was. So each step stays in a heap, and [so does the whole way][^steps].

[^steps]: ![steps]
  Rows are the names of the first heap, columns those of the second, and each dot is a sum. From any dot one gets to any other by steps along a column or a row.

:::atom alg.structures.quotient | The test
An equivalence relation is a congruence exactly when it passes this test for every key and each of its places: exchange the element in this place for a related one, and leave the others as they are. Then the result is exchanged for a related one.
:::

The way goes through the places one after the other, and then one uses that $\sim$ is transitive. In the other direction there is nothing to do, since each of the unchanged elements is related to itself.

:::pause no
Now put the hours $0, \dots, 5$ into one heap and $6, \dots, 11$ into another, "early" and "late". Do these heaps calculate?
+++
$1$ and $4$ are in one heap. Add $4$ to both. This gives $5$ and $8$, and they are in different heaps. So "early plus early" has no answer.
:::

Two heaps of six divide twelve as evenly as four heaps of three. So equal sizes are not enough.

::drills places

::live alg-structures/own-heaps

## One heap that knows all the others

The heaps of the clock have a remarkable property. Someone tells us only the heap of $0$, which is $\{0, 4, 8\}$. Then we can find all the others. The heap of $1$ is $\{1, 5, 9\}$, for we may add $1$ to related hours, and we may add $-1$ to come back.

Which keys did we use? Those of a group, and no matter what other keys there may be.

:::atom alg.structures.one-class | With a group underneath, one class is enough
Let $A$ be an algebra whose keys include the product, the inverse and the neutral element $e$ of a group. Let $\sim$ be a congruence and $N$ the class of $e$. Then

$$a \sim b \quad\text{exactly when}\quad a^{-1}b \in N ,$$

and the class of $a$ is $aN = \{an : n \in N\}$. So $N$ determines the congruence, and $n \mapsto an$ matches the elements of $N$ with those of the class of $a$, one to one.
:::

:::pause
Show it: go from $a \sim b$ to $a^{-1}b \in N$, and back.
+++
Multiply $a \sim b$ on the left by $a^{-1}$, which is related to itself. This gives $e \sim a^{-1}b$. Now multiply $e \sim a^{-1}b$ on the left by $a$. This gives $a \sim b$. So $b$ lies in the class of $a$ exactly when $b = an$ for some $n$ in $N$, namely for $n = a^{-1}b$.
:::

This answers a question that one may have asked in many courses. Why does one divide a group by a *subset*, when one should divide by a relation? Because the subset knows the relation. And which subsets can occur? One has only to ask what the keys do with the class of the neutral element.

- **Groups.** $N$ is a normal subgroup, and every normal subgroup occurs.
- **Rings with $1$.** Here the group is the additive one, and $N$ is the class of $0$. If $x \sim 0$, then $rx \sim r0 = 0$ and $xr \sim 0$ for *every* $r$ in the ring. So $N$ is a [two-sided ideal][^ideal], and every two-sided ideal occurs.
- **Vector spaces.** $N$ is a subspace, and [every subspace occurs](/read/dev.lin.spaces.quotient.make-it-zero).

[^ideal]: A subset that contains $0$, is closed under $+$ and change of sign, and contains $rx$ and $xr$ whenever it contains $x$, for every $r$ in the ring. [How ideals arise when one sets something equal to zero](/read/dev.ring.quotient.kill.what-else-is-zero).

So "ideal" and "normal subgroup" are not two inventions. They are one answer, given in two places. And $N$ contains $1$ only if it is the whole ring: if $1 \sim 0$, then $r = r1 \sim r0 = 0$ for all $r$, and there is only one heap.

::drills one-class

## Where the heap of zero knows too little

:::recall guess
This was your guess about the sizes of the heaps.
:::

The last digit gives ten heaps, and each is the heap $\{0, 10, 20, \dots\}$ moved along. On the numbers $0, 1, 2, \dots$ one cannot always subtract, but on the integers one can. There put two numbers into one heap if their difference is a multiple of $10$. This is a congruence on a group, and our ten heaps are what its classes contain of the numbers $0, 1, 2, \dots$.

The key $+$ alone would not be enough. On $0, 1, 2, \dots$ the two heaps $\{0\}$ and $\{1, 2, 3, \dots\}$ calculate with $+$ as well. What counts is that one can go back.

For the number of digits the heaps contain $10$, $90$, $900$ and so on. The key was "the larger one". And from the heap $\{0, \dots, 9\}$ nobody can guess the others. Put all other numbers into a single heap, and one can again say in which heap the larger of two numbers lies.

When one takes the larger of two different numbers, the smaller one is lost, and nothing carries it back. In a group one heap can be carried onto any other, and back again. The smallest example has [three elements][^chain].

[^chain]: ![chain]
  Two congruences on the chain $0 < 1 < 2$. In both, $0$ is alone.

:::atom alg.structures.false-one-class | Too much to hope for
*"If two congruences on a [lattice][^lattice] with a least element $0$ have the same class of $0$, they are equal. And all classes of a congruence on a finite lattice have the same size."*

Take the chain $0 < 1 < 2$. Equality is a congruence. So is the relation with the classes $\{0\}$ and $\{1, 2\}$, for it is the kernel of a map onto a chain of two elements that keeps the order, and between chains such a map respects the smaller and the larger. Both have the class $\{0\}$, and they are different. And the second has classes with one and with two elements.
:::

[^lattice]: In a lattice any two elements have a greatest lower bound $x \wedge y$ and a least upper bound $x \vee y$. These are the two keys, also called *meet* and *join*. In a chain they are the smaller and the larger element.

Where does the proof for groups break? To compare $1$ with $2$ it would move the question to $0$, by an operation that takes $1$ to $0$ and can be undone. The keys of a lattice do not offer one. If $x \le y$, then $x \wedge c \le y \wedge c$ and $x \vee c \le y \vee c$. So whatever one builds with these two keys from $x$ and fixed elements keeps the order. If it takes $1$ to $0$, it takes $0$ to something that is not larger than $0$, and that is $0$ again. Then $0$ and $1$ have come to the same place, and nobody can undo it.

So for lattices in general one has to divide by a relation. The short cut through a subset is open only in special ones, such as [the lattice of all subsets of a set][^sets]. In return, congruences on lattices can do something that congruences on groups cannot. They can glue here and leave everything as it was there. Yet they cannot always glue where they like, for one identification may pull others after it. Whoever glues $0$ and $2$ in the chain must glue $1$ as well.

[^sets]: Write $X \setminus Y$ for what lies in $X$ and not in $Y$. If $X \sim Y$, intersect both with the complement of $Y$: this gives $X \setminus Y \sim \varnothing$, and in the same way $Y \setminus X \sim \varnothing$. Conversely, these two give $X \sim X \cup Y \sim Y$.

::drills spread

::live alg-structures/own-heaps show=later

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- To forget is to divide by an equivalence relation. One can still calculate if related inputs give related outputs.
- Change one input at a time.
- The quickest proof that a relation is a congruence: name a homomorphism that forgets just this.
- With a group among the keys, the class of the neutral element knows all, and all classes are equally large. Normal subgroups, ideals and subspaces are such classes.
- Without a group one class may tell too little. Then divide by the relation itself.
:::

:::write whole-proof proof | One class is enough, from memory
Let $\sim$ and $\approx$ be two congruences on the same ring, and suppose that they have the same class of $0$. Show that they are equal. Then say which operations of the ring occur in your proof.
+++ hint
Take $a \sim b$. Which element, added to both, leads to a statement about $0$?
+++
Let $a \sim b$. As $-a \sim -a$, we may add, and get $0 = -a + a \sim -a + b$. So $b - a$ lies in the class of $0$ for $\sim$, which is also the class of $0$ for $\approx$. Hence $0 \approx b - a$. Add $a \approx a$: this gives $a \approx b$. In the same way $a \approx b$ gives $a \sim b$. So the two relations are equal.

Only $+$, the change of sign and $0$ occur. The product has a say in which classes of $0$ are possible, but not in this: that the class of $0$ knows the others.
:::

## Problems

::problem x.alg.structures.cycle

::problem x.alg.structures.diamond

:::write corners proof | Corner, edge, inside
Let $A, B, C$ be the corners of a triangle. Each point of the triangle has exactly one form $aA + bB + cC$ with $a, b, c \ge 0$ and $a + b + c = 1$. For each number $t$ with $0 < t < 1$ let there be a key $m_t(P, Q) = (1 - t)P + tQ$, which gives a point between $P$ and $Q$. Call two points related if the same ones of their three numbers $a, b, c$ are positive.

1. Which classes are there, and how many points do they have?
2. Show that this is a congruence by naming a homomorphism whose kernel it is.
3. In the quotient, what is $m_t$ of the classes of $A$ and $B$? Does it depend on $t$?
+++ hint
Send a point to the set of those corners that have a positive number. What happens to this set when two points are mixed?
+++
1. There are seven: each corner alone, each side without its ends, and the inside. The first three have one point each, and the others infinitely many.
2. Let $S(P)$ be the set of the corners with a positive number in $P$, a non-empty subset of $\{A, B, C\}$. The numbers of $m_t(P, Q)$ are $(1 - t)a + ta'$ and so on, if $a$ belongs to $P$ and $a'$ to $Q$. Since $1 - t$ and $t$ are positive, this is positive exactly when $a$ or $a'$ is. So $S(m_t(P, Q)) = S(P) \cup S(Q)$. Let every key $m_t$ act on the non-empty subsets of $\{A, B, C\}$ by taking the union. Then $S$ is a homomorphism, and its kernel is our relation.
3. It is the class with $S = \{A, B\}$, the side between $A$ and $B$ without its ends, for every $t$.

There is no group among these keys, and the classes are as unequal as can be. If one forgets where a point lies and remembers only whether it is a corner, on a side or inside, and which corners belong to it, mixing becomes taking the union.
:::
