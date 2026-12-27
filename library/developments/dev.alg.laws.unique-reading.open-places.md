---
id: dev.alg.laws.unique-reading.open-places
title: What does a formula need besides its symbols?
status: draft
commission: the reading "words-with-values" of the inquiry "laws" in docs/proposals/levels (lane algebra of docs/commissions/first-readings)
checks: dev.alg.laws.unique-reading.open-places/checks/
mathematics: dev.alg.laws.unique-reading.open-places/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

A calculator has no brackets and no key "$=$". Each number is a key of its own. Somebody types

$$\cdot \quad + \quad 2 \quad 3 \quad 4 ,$$

and in the very moment in which the $4$ goes down, the display shows $20$. Somebody else types

$$+ \quad 2 \quad \cdot \quad 3 \quad 4 ,$$

and gets $14$, again with the last key.

The machine has done two strange things. It knew what belongs together, although nobody set a bracket. And it knew that the input was over, although nobody said so. After "$\cdot\ {+}\ 2\ 3$" it was silent.

:::write guess line
How does the machine know that the formula is over? It sees one key after the other and cannot look ahead. Guess what it keeps in mind.
:::

## Places that are still open

Both write each operation *before* the things it is applied to. "$+\ 2\ 3$" is $2 + 3$. The [number of places][^places] of each symbol is known: $+$ and $\cdot$ have two, and a number has none.

[^places]: We call the operations of an algebra its *keys*, and each has a number of places. A list of symbols with their numbers of places is a *signature*. [More about keys](/read/dev.alg.structures.homomorphisms.which-keys).

Keep one number in mind: how many things are still missing. At the beginning one thing is missing, the result. A key with two places fills an open place, and it opens two new ones. So there is now one more than before. A number fills one place and opens none. So there is one less.

Go through $\cdot + 2\ 3\ 4$ in this way. The number of open places is $1$ at first, and then [$2, 3, 2, 1, 0$][^stairs]. When it is $0$, nothing is missing. The formula is over.

[^stairs]: ![stairs]
  Open places at the beginning and after each symbol. Above $\cdot + 2\ 3\ 4$, below $+\ 2 \cdot 3\ 4$. The formula ends where the stairs reach the ground.

:::pause
Somebody types $+ \cdot 2 + 3\ 4 \cdot 5\ 6$. When is it over, and what is on the display?
+++
The open places are $1$, then $2, 3, 2, 3, 2, 1, 2, 1, 0$. So it is over with the last symbol and not before. It is $2 \cdot (3 + 4)$ plus $5 \cdot 6$, which is $44$.
:::

Not only numbers may be put in. Let $X$ be a set of letters, which we call *variables*. And let the keys be the symbols of any signature, none of them a letter of $X$.

:::atom alg.universal.variety | Terms
*Terms* over $X$ are formed step by step. Every variable is a term. If $t_1, \dots, t_n$ are terms and $s$ is a symbol with $n$ places, then $s(t_1, \dots, t_n)$ is a term. A symbol without places is a term by itself. Nothing else is a term.
:::

We write a term as a word, first $s$ and then $t_1, \dots, t_n$ one after the other, without brackets and commas. Could it happen that one word comes from two different terms?

:::atom alg.laws.unique-reading | Terms can be read in only one way
Begin with one open place. Each symbol with $n$ places closes one and opens $n$, and each variable closes one.

A word is a term exactly when no place is open at its end, and at least one is open before each of its symbols. And every term is either a variable or of the form $s t_1 \cdots t_n$ for exactly one symbol $s$ and exactly one list of terms $t_1, \dots, t_n$.
:::

The proof is what the machine does. A term fills exactly one place: it may open new ones on the way, but at its end they are all closed, and one more besides. So look at $s t_1 \cdots t_n$. After $s$ there are $n$ open places. Where they are $n - 1$ for the first time, $t_1$ is over. Where they are $n - 2$ for the first time, $t_2$ is over. In the picture one goes down one step below the level at which one began. So one can see where to cut.

The same cuts show the converse. Let a word have the numbers that the theorem demands. If it begins with a variable, it is over at once. If it begins with $s$, cut it where $n - 1, n - 2, \dots, 0$ places are open for the first time. Each of the $n$ pieces has the right numbers for itself, and it is shorter. So we may suppose that we know already that it is a term.

::drills open

::live alg-laws/calculator

A small consequence: *no term is the beginning of another one.* For at the end of the first no place is open, and in a longer term there would still be an open place before the next symbol. This is why the machine needs no key "$=$". Telephone numbers need the same rule if a call is to begin at the last digit. Where they do not obey it, the exchange has to wait a little, to see whether another digit comes. In $2 + 3$ it does not hold. Already $2$ is a formula, and one never knows whether more will come.

## One value

A term is a word. How does it get a value? Draw it as a [tree][^trees], with the first symbol at the top and its arguments below. Write values at the leaves, and work upwards.

[^trees]: ![trees]
  The terms $\cdot + 2\ 3\ 4$ and $+\ 2 \cdot 3\ 4$ as trees, with the values that rise in them.

This works because each term can be read in only one way. The value of $s t_1 \cdots t_n$ is $s$ applied to the values of $t_1, \dots, t_n$, and there is only one choice of $s$ and of the $t_i$. So we have said for every term what its value is, and never twice. One calls this *recursion*.

Now notice something simple. The terms themselves form an algebra $T(X)$. Its keys do nothing but write: the key $s$, applied to the terms $t_1, \dots, t_n$, writes the term $s t_1 \cdots t_n$. Then the rule for the value says

:::aloud
$T(X)$ | T of X
$t(a)$ | t at a
:::

$$\begin{aligned} &\text{value of } s(t_1, \dots, t_n) \\ &= s(\text{value of } t_1, \dots, \text{value of } t_n) . \end{aligned}$$

*To evaluate is a homomorphism.* On the left $s$ writes, and on the right it calculates.

:::atom alg.universal.variety | Evaluation
Let $A$ be an algebra. Each map $a : X \to A$, which gives a value to each variable, extends to exactly one homomorphism $T(X) \to A$. It is written $t \mapsto t(a)$.
:::

:::pause
Why is there only *one* such homomorphism?
+++
A homomorphism $h$ with $h(x) = a(x)$ for all variables must satisfy $h(s t_1 \cdots t_n) = s(h(t_1), \dots, h(t_n))$. So the values at the longer terms are fixed by those at the shorter ones, and at the variables they are given.
:::

You need not evaluate in numbers. The algebra $A$ is yours to choose, and this is a good trick. Suppose all keys have two places, and you want to know how long a term is as a word. Let $A$ be the numbers $1, 2, 3, \dots$, let each key be $(a, b) \mapsto a + b + 1$, and give every variable the value $1$. Then the value of a term is its length. With $\max(a, b) + 1$ instead, the value is the number of levels of the tree. *Whatever can be found out about a term from the first symbol and the results for its arguments is a value in some algebra.*

::drills value

::live alg-laws/calculator show=values

## What given elements can reach

Give yourself some elements $S$ of an algebra $A$. Which elements can be made from them with the keys? There are two answers.

*From inside.* Press keys on elements of $S$, then on the results, and so on. An element is reached if it is the value of some term at elements of $S$.

*From outside.* Take the smallest subalgebra that contains $S$. It is what all subalgebras that contain $S$ have in common.

:::aloud
$\langle S\rangle$ | S in angle brackets
:::

The first answer builds, and the second one cuts away. The second is short, but it does not show a single element. For groups and for [vector spaces](/read/dev.lin.spaces.span.what-is-reached) you may know both.

:::atom alg.laws.values | What a set of elements generates
Let $S$ be a set of elements of an algebra $A$, and let $\langle S \rangle$ be the intersection of all subalgebras that contain $S$. It is the smallest subalgebra that contains $S$, and it is the set of all values of terms at elements of $S$.

Each of its elements can be reached from finitely many elements of $S$. And if $S$ and the set of keys are countable, so is $\langle S \rangle$.
:::

:::pause
Show that the two answers agree.
+++
The values of terms at elements of $S$ form the image of a homomorphism $T(S) \to A$. So they form a subalgebra, and it contains $S$, since variables are terms. Hence it contains the smallest one. Conversely, a subalgebra that contains $S$ contains the value of every term at elements of $S$: go up the tree, and never leave it.
:::

The last sentence of this statement has an amusing consequence. A term is a finite word. With countably many symbols there are [only countably many words][^words]. So take a calculator for real numbers that begins with $0$ and $1$, and add as many keys as you like, $\sqrt{\phantom{x}}$, $\sin$, $\log$ and thousands more. (Where a key gives nothing, let it give $0$.) As long as you can number the keys, nearly all real numbers remain out of reach. For the real numbers are [not countable](/atom/top.trace.interval-uncountable).

[^words]: For each length there are countably many words, and there are countably many lengths. A countable union of countable sets is countable.

::drills reach

:::recall guess
This was your guess.
:::

The machine keeps one number in mind to know when the formula is over. To find the value it must also remember the keys that are not finished and the numbers that wait for their partner. But it never needs a bracket.

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- If each symbol stands before its arguments, one needs only its number of places. Count the open places: a term is over when none is left.
- So a term can be read in only one way. That is why one may define something on terms by recursion.
- Terms form an algebra whose keys write. To evaluate is a homomorphism, and it is fixed by the values of the variables.
- What a set generates can be described from outside, as the smallest subalgebra, and from inside, as the values of all terms.
- A term is finite. So each generated element needs only finitely many generators, and from countably many elements countably many keys reach only countably many.
:::

:::write whole-proof proof | No term begins another, from memory
Prove by induction on the length: if $t$ is a term with keys of any numbers of places, then the number of open places is at least $1$ before each symbol of $t$ and $0$ after the last one. Conclude that no term is a proper beginning of another term.
+++ hint
Let $t = s t_1 \cdots t_n$. How many places are open when the machine begins to read $t_1$? And $t_2$?
+++ hint
If a term that is read with $1$ open place ends with $0$, what happens if it is read with $k$ open places?
+++
A variable or a symbol without places closes the one open place, and the claim is true. Let $t = s t_1 \cdots t_n$ with $n \ge 1$, and let the claim hold for the shorter terms $t_i$. If a term is read while $k$ places are open instead of $1$, all numbers are larger by $k - 1$. So during $t_i$ there are at least $k$ open places before each symbol, and $k - 1$ at the end.

Before $s$ there is $1$ open place, and after it there are $n$. Before $t_1$ there are $n$, before $t_2$ there are $n - 1$, and so on, and before $t_n$ there is $1$. So there is always at least one before each symbol of $t$, and after $t_n$ there is none.

If a term $t$ were a proper beginning of a term $u$, then no place would be open after $t$. But before the next symbol of $u$ at least one must be open.
:::

## Problems

:::write turning proof | Begin somewhere else
Let $+$ have two places, and let $x$ be a variable. Write a word with these two letters round a circle, and let there be one $x$ more than there are $+$. You may choose the place at which you begin to read.

1. Take the word $x\,x{+}{+}\,x$. Find a beginning from which one reads a term.
2. Show that for every such word there is exactly one such beginning.
3. How many terms are there with $n$ letters $+$ and $n + 1$ letters $x$?
+++ hint
Draw the stairs of the word as it stands, below the ground too. From which point would you have to begin so that you never go below your start before the end?
+++ hint
For the last part, count all words, and put those together that arise from each other by turning.
+++
1. Beginning with the first $+$ one reads ${+}{+}\,x\,x\,x$, and this is a term.
2. Let the height rise by one at each $+$ and fall by one at each $x$. It begins at $0$ and ends at $-1$. Let $m$ be the lowest height, and cut the word $uv$ where this height is reached for the first time. Read $vu$. During $v$ one is never below the height of the cut. After $v$ one is at $-1 - m$ above it. During $u$, but before its end, the height of the old word was greater than $m$, so now one is at least at $-1 - m + m + 1 = 0$. At the end one is at $-1$. The number of open places is the height plus one. So there is always an open place before each symbol and none at the end, and $vu$ is a term.

   If two different beginnings gave terms, these would be $uv$ and $vu$ with $u$ and $v$ not empty. The height of $u$ would be at least $0$, for $u$ is a proper beginning of the first term. So would that of $v$. But together they give $-1$.
3. There are $\binom{2n+1}{n}$ words. By the second part the $2n + 1$ beginnings of a circle give different words, for otherwise the term would be read from two of them. So each circle belongs to $2n + 1$ words, and exactly one of them is a term. This gives $\frac{1}{2n+1}\binom{2n+1}{n}$ terms: $1, 1, 2, 5, 14, \dots$ These are the numbers of [ways to set brackets](/read/dev.comb.paths.objects.same-cut).
:::

:::write derivative proof | A calculator with pairs
Let $A$ be the set of all pairs $(a, a')$ of real numbers. Here $a'$ is just a second number. The keys are

$$\begin{aligned} (a, a') + (b, b') &= (a + b, a' + b') , \\ (a, a') \cdot (b, b') &= (ab, a'b + ab') . \end{aligned}$$

A real number $c$, as a symbol without places, is the pair $(c, 0)$. Let $t$ be a term in one variable $x$ with the symbols $+$, $\cdot$ and real numbers. It describes a function $f(x)$.

1. Evaluate $t = \cdot\, x + x\ 3$ at the pair $(2, 1)$.
2. What do you get from any $t$ if you put in the pair $(r, 1)$ for $x$? Prove it.
3. Which key with one place must one add for the sine?
+++ hint
In the first part compare the second number with the derivative of $x(x + 3)$ at $2$.
+++
1. $(2, 1) + (3, 0) = (5, 1)$, and $(2, 1) \cdot (5, 1) = (10, 5 + 2) = (10, 7)$. The function is $x^2 + 3x$, with the value $10$ and the derivative $7$ at $2$.
2. One gets $(f(r), f'(r))$. Send each term, with its function $f$, to $(f(r), f'(r))$. This is a homomorphism from the terms to $A$, for the rules for the derivative of a sum and of a product are just the two keys. It sends $x$ to $(r, 1)$ and each number $c$ to $(c, 0)$. As there is only one homomorphism with these values, it is the evaluation.
3. $(a, a') \mapsto (\sin a, a' \cos a)$, by the chain rule. Many programs find derivatives in this way. They never form a formula for the derivative. They only calculate with pairs.
:::
