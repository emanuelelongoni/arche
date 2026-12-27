---
id: dev.lin.spaces.span.what-is-reached
title: What can be reached from a few vectors?
status: draft
commission: the reading "what-is-reached" of the inquiry "adding-scaling" in docs/proposals/levels (issue 1297)
checks: dev.lin.spaces.span.what-is-reached/checks/
mathematics: dev.lin.spaces.span.what-is-reached/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

Three lamps stand in a triangle, and [between any two of them there is a switch][^lamps]. A switch changes both lamps at its ends: what was dark lights up, and what was lit goes out. At first all lamps are dark. Can you light exactly one?

[^lamps]: ![lamps]
  Three lamps and three switches.

Try it for a minute. You will get no lamp or two, however long you press.

::live lin-spaces/lamps

Now replace each switch by a dial, and let the brightness of each lamp be a number, at first $0$. A dial raises both of its lamps by the same amount, or lowers them by the same amount. A lamp may even go below zero for a while. Can you now bring one lamp to $1$ and leave the others at $0$?

:::pause yes
Is it possible with dials?
+++
Raise the two dials beside your lamp by $\tfrac12$ each. Your lamp stands at $1$ and the others at $\tfrac12$. Now lower the third dial, the one between the others, by $\tfrac12$.
:::

::live lin-spaces/lamps show=dials

The same three lamps, and the same three connections. What makes the difference?

:::write guess line
Why should it matter whether one has switches or dials? Guess in one line.
:::

## Everything that can be reached

Let us write a state of the lamps as a column with three entries, and to save space we write it as a row. The three switches add the vectors

$$\begin{aligned} a &= (1, 1, 0) , \\ b &= (0, 1, 1) , \\ c &= (1, 0, 1) . \end{aligned}$$

For the dials the entries are real numbers. For the switches they lie in the field with two elements, in which $1 + 1 = 0$: to change a lamp twice is to leave it alone. In both cases one adds multiples of $a$, $b$ and $c$, in a [vector space][^space]. Only the field is another.

[^space]: Things that can be added, and multiplied by the elements of a field, with the usual rules. A field is a set of numbers with which one can calculate as with fractions. A *subspace* is a part that contains $0$ and is not left by adding or scaling. [More about both](/read/dev.lin.spaces.laws.adding-and-scaling).

:::atom grp.linear.linear-span | Combinations and span
Let $S$ be a set of vectors in a vector space over $K$. A *combination* of vectors of $S$ is a finite sum $r_1s_1 + \cdots + r_ks_k$ with scalars $r_i$ in $K$ and vectors $s_i$ in $S$. The set of all combinations is the *span* of $S$, written $\langle S \rangle$.
:::

The sum with no terms counts too, and it is $0$. So the empty set has the span $\{0\}$.

:::aloud
$\langle S \rangle$ | the span of S
:::

With dials, $\tfrac12(a + c - b) = (1, 0, 0)$. By symmetry one can light each lamp alone, and from these three one can make any state. The span is everything. With switches $a + b = (1, 2, 1) = (1, 0, 1) = c$. The third switch does only what the other two do together. The combinations are $0, a, b, c$, which are [four of the eight states][^cube].

[^cube]: ![cube]
  The eight states of the lamps as corners of a cube. The four filled ones can be reached with switches.

So the dials can *halve*, and among the switches there is no half. In every field in which $1 + 1$ is not $0$ the three vectors reach everything.

## How to show that something is out of reach

To show that a state can be reached, one names the switches to press. But how does one convince somebody that it can *not* be reached? With switches one could try all combinations. With dials there are infinitely many.

Count the lamps that are lit. Each switch changes this number by $2$, by $0$ or by $-2$. So it stays even. In other words: the map $T(x, y, z) = x + y + z$, with values in the field with two elements, is [linear][^linear], and it is zero on $a$, $b$ and $c$. Then it is zero on every combination. And $T(1, 0, 0) = 1$.

[^linear]: It respects sums and multiples: $T(v + w) = T(v) + T(w)$ and $T(rv) = rT(v)$.

> If a linear map is zero on all vectors of $S$ and not zero on $v$, then $v$ is not in the span of $S$.

Such a map is a *witness*. It proves in one line what would otherwise need a trial of all combinations. Is there a witness for every vector that is out of reach? This is a good question, and the answer is yes, but we do not have the means yet to prove it.

::live lin-spaces/lamps show=network

::drills lamps

## The smallest subspace

We described the span from the inside, by what one can build. There is a description from the outside.

The span is a subspace: a combination plus a multiple of a combination is again a combination. It contains every $s$ in $S$, since $s = 1s$. And if any subspace $U$ contains $S$, it contains all multiples and all sums of these, and so the whole span.

:::atom lin.spaces.span-closure | The span from outside
The span $\langle S \rangle$ is a subspace that contains $S$, and every subspace that contains $S$ contains $\langle S \rangle$. So it is the smallest subspace that contains $S$, and it is the common part of all of them.
:::

Building from inside shows what is there. Being the smallest is what one uses in proofs. Suppose $v$ can be reached from $S$. Does one reach more if $v$ is added to $S$? The subspace $\langle S \rangle$ contains $S$ and $v$. So it contains the span of both. Nothing new, and there was no sum to write down.

In the same way one sees three facts, and none needs a calculation.

- $S$ is contained in $\langle S \rangle$.
- If $S \subseteq T$, then $\langle S \rangle \subseteq \langle T \rangle$.
- $\langle\langle S \rangle\rangle = \langle S \rangle$. Whoever has reached everything that can be reached cannot go further.

Any way of enlarging sets that obeys these three rules is called a *closure*. [Other subjects have closures of their own][^generated], and wherever you find one, the short proofs come with it.

[^generated]: If you know groups: [the smallest subgroup that contains a set](/atom/grp.foundations.generated-subgroup) obeys the same rules. Its elements are products of any length, made of elements of the set and their inverses. Sums are easier. Each vector is needed only once, since $rs + r's = (r + r')s$, while in a group $ghgh$ can in general not be shortened.

:::pause no
The vectors $e_0 = (1, 0, 0, \dots)$, $e_1 = (0, 1, 0, \dots)$, $e_2 = (0, 0, 1, \dots)$ and so on lie in the space of all endless lists of numbers. Is the list $(1, 1, 1, \dots)$ in their span?
+++
It would be the sum of all of them. But a combination is a *finite* sum. In a finite sum of multiples of the $e_n$ only finitely many places are not $0$. Conversely, every list with this property is a finite sum of multiples of the $e_n$. So the span consists of these lists, and $(1, 1, 1, \dots)$ is not one of them. To add infinitely many vectors one must first say what this means, for instance with limits, and the rules of a vector space say nothing about it.
:::

::drills smallest

## Two subspaces together

Let $U$ and $W$ be subspaces of $V$, for instance two different lines through $0$ in the plane. What do they reach together? Certainly the vectors of $U$ and those of $W$. But [their union is only a cross][^cross]. Add two vectors that are not $0$, one from each line, and you have left it.

[^cross]: ![cross]
  $u$ and $w$ lie in the union of the two lines, and $u + w$ does not.

:::atom lin.spaces.union | The union of two subspaces
The union of two subspaces is a subspace only if one of them contains the other.
:::

:::pause
Prove it. *Hint:* if neither contains the other, there is a $u$ that lies only in $U$, and a $w$ that lies only in $W$. Where is $u + w$?
+++
If $u + w$ were in $U$, then $w = (u + w) - u$ would be in $U$ too. If it were in $W$, then $u = (u + w) - w$ would be in $W$. Both are false. So $u + w$ lies in neither, and the union is not closed under adding.
:::

The span of the union is easy to describe. In a combination one can collect the terms from $U$ into one vector $u$, and those from $W$ into one vector $w$.

:::atom lin.spaces.sum | The sum of two subspaces
Let $U$ and $W$ be subspaces of $V$. The set $U + W$ of all vectors $u + w$ with $u$ in $U$ and $w$ in $W$ is the smallest subspace that contains both.
:::

Suppose that somebody shows you only the vector $u + w$. Can you tell which $u$ and which $w$ it was made of? In the plane with two different lines you can. In space with two different planes through $0$ you cannot. Take a vector $x \neq 0$ from the line in which they meet and move it across: $u + w = (u + x) + (w - x)$. This is the only way in which it can go wrong. If $u + w = u' + w'$, then

$$u - u' = w' - w .$$

The left side lies in $U$ and the right side in $W$. So this vector lies in both.

:::aloud
$U \cap W$ | U intersected with W
$U \oplus W$ | the direct sum of U and W
$u'$ | u prime
:::

:::atom lin.spaces.sum | When the parts can be told
Every vector of $U + W$ is $u + w$ in only one way, with $u$ in $U$ and $w$ in $W$, if and only if $U \cap W = \{0\}$. Then the sum is called *direct*, and one writes $U \oplus W$.
:::

If moreover $U \oplus W$ is the whole space $V$, then $U$ and $W$ are called *complements* of each other: every vector has one part in $U$ and one in $W$. A line through $0$ in the plane has many complements. Every other line through $0$ is one.

:::note
*If you know groups.* For subgroups $H$ and $K$, every element of $HK$ is $hk$ in exactly as many ways as $H \cap K$ has elements. It is [the same argument](/atom/grp.cosets.product-fibres), written with a dot instead of a plus.
:::

::drills parts

## A tempting mistake

For sets, what $U$ has in common with $W \cup X$ is made of what it has in common with $W$ and with $X$. For subspaces the sum has taken the place of the union. So one is tempted to calculate in the same way.

:::atom lin.spaces.false-distributive | Meeting a sum
For all subspaces $U$, $W$, $X$ of a vector space, $U \cap (W + X) = (U \cap W) + (U \cap X)$.
:::

:::pause
Look for a counterexample. The plane is large enough.
+++
Take [three different lines through $0$][^trap]. $W + X$ is the whole plane, so the left side is $U$. But $U$ meets each of the others only in $0$, and the right side is $\{0\}$.
:::

[^trap]: ![trap]
  $W + X$ is the whole plane. A vector on the line $U$, with its two parts.

Where does the argument for sets break? A point of $W \cup X$ lies in $W$ or in $X$. A vector of $W + X$ is $w + x$, and it may lie in neither.

The right side always lies in the left side. And one useful case is safe. If $W$ is contained in $U$, the two sides are equal: if $u = w + x$ is in $U$, then so is $x = u - w$. [The same rule holds for subgroups][^dedekind].

[^dedekind]: There it is called [Dedekind's law](/atom/grp.cosets.dedekind-law).

::drills trap

:::write whole-proof proof | One way or many, with nothing in front of you
Let $U$ and $W$ be subspaces of a vector space. Prove that every vector of $U + W$ can be written as $u + w$, with $u$ in $U$ and $w$ in $W$, in only one way, if and only if $U \cap W = \{0\}$.
+++ hint
For one direction, bring everything from $U$ to one side. For the other, write $0$ in two ways.
+++
Let $U \cap W = \{0\}$ and $u + w = u' + w'$. Then $u - u' = w' - w$. This vector lies in $U$ and in $W$, so it is $0$. Hence $u = u'$ and $w = w'$.

Conversely let the writing be unique, and let $x$ be in $U \cap W$. Then $0 = 0 + 0 = x + (-x)$, where $x$ is in $U$ and $-x$ is in $W$. By uniqueness $x = 0$.
:::

:::recall guess
At the beginning you guessed what the dials can do and the switches cannot:
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- The same vectors may reach everything over one field and less over another. Look at the numbers by which you divide, for in the field they must not be $0$.
- To show that something can be reached, build it. To show that it cannot, find a linear map that is zero on all you may use and not on it.
- In a proof, use that the span is the *smallest* subspace, and leave the sums alone.
- A union of subspaces is almost never what you want. Take the sum.
- If $u + w = u' + w'$, bring what comes from $U$ to one side. The vector $u - u' = w' - w$ lies in both subspaces.
:::

## Problems

::problem x.lin.spaces.even-odd

:::write network proof | A network of lamps
Finitely many lamps are given, and some switches. Each switch joins two of the lamps and changes both. Suppose that one can walk from any lamp to any other along switches. All lamps are dark. Show that exactly those states can be reached in which the number of lit lamps is even. What changes if one cannot walk from every lamp to every other?
+++ hint
You need a witness for one half. For the other half, light just two given lamps.
+++ hint
Press all switches along a walk that visits no lamp twice. What happens to the lamps on the way?
+++
The states are the functions on the set of lamps with values in the field with two elements. To add up all values is a linear map. It is zero on every switch, since $1 + 1 = 0$, and so on every state that can be reached. So the number of lit lamps is even.

Conversely let $p$ and $q$ be two lamps. Take a walk from $p$ to $q$ that visits no lamp twice. (If a walk comes back to a lamp, leave out the round trip.) Press each switch on it once. Every lamp strictly between is changed twice, and $p$ and $q$ once. So the state in which only $p$ and $q$ are lit can be reached. If an even number of lamps is lit, put them in pairs. The state is the sum of the states of the pairs, so it can be reached too.

If one cannot walk everywhere, the lamps fall into pieces, in each of which one can. A switch belongs to one piece. So a state can be reached exactly when the number of lit lamps is even in every piece. For each piece there is a witness of its own.
:::
