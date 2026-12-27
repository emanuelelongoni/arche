---
id: dev.alg.closure.from-relation.who-speaks-what
title: What happens if one asks for everything that fits, and then asks back?
status: draft
commission: the reading "fits-all-of-these" of the inquiry "two-orders" in docs/proposals/levels (lane algebra of docs/commissions/first-readings)
checks: dev.alg.closure.from-relation.who-speaks-what/checks/
mathematics: dev.alg.closure.from-relation.who-speaks-what/mathematics.yaml
raised: 2026-12-27
mathematics-changed: no
assumes: []
---

Five people are at a table, and [this is who speaks what][^table]:

| | English | French | German | Italian | Spanish |
|---|---|---|---|---|---|
| Ada | yes | yes | yes | | |
| Ben | yes | yes | | yes | |
| Cem | yes | | yes | | |
| Dora | | yes | | yes | yes |
| Eva | yes | yes | yes | | yes |

Ada and Ben want to talk. Which languages do *both* speak? English and French. And who speaks *both* of these languages? Ada, Ben, and also Eva. So Eva can join them.

Now ask again. Which languages do Ada, Ben and Eva all speak? English and French. The question has gone there, back, and there again, and it stands still.

::live alg-closure/languages

[^table]: ![table]
  The same table as a picture. Rows: Ada, Ben, Cem, Dora, Eva. Columns: English, French, German, Italian, Spanish.

:::write guess line
Is this always so? Begin with any group of people and any table, ask for the languages, then for the people, then for the languages again. Can the third answer differ from the first? Guess, and give a reason if you see one.
:::

## There and back

Let $X$ and $Y$ be two sets, and let a table say which $x$ in $X$ *fits* which $y$ in $Y$. For $A \subseteq X$ let $\rho(A)$ be the set of all $y$ such that *every* $x$ in $A$ fits $y$. For $B \subseteq Y$ let $\lambda(B)$ be the set of all $x$ that fit *every* $y$ in $B$. ($\rho$ leads to the right, $\lambda$ to the left.)

:::aloud
$\rho(A)$ | rho of A
$\lambda(B)$ | lambda of B
$\lambda\rho$ | lambda rho
:::

When more people join a group, it never gains a common language. So both maps turn inclusion round: from $A \subseteq A'$ follows $\rho(A) \supseteq \rho(A')$.

And there is one simple observation from which everything follows. Look at the two statements

- all of $B$ is spoken by everybody in $A$, that is, $B \subseteq \rho(A)$,
- everybody in $A$ speaks all of $B$, that is, $A \subseteq \lambda(B)$.

They say the same thing. *Each says that everything in $A$ fits everything in $B$.*

:::atom grp.order.galois-connection | Galois connections
Let $P$ and $Q$ be ordered sets. A *Galois connection* is a pair of maps $f : P \to Q$ and $g : Q \to P$ such that for all $x$ in $P$ and $y$ in $Q$

$$y \le f(x) \quad \text{exactly when} \quad x \le g(y) .$$

For every table the maps $\rho$ and $\lambda$ are a Galois connection between the subsets of $X$ and the subsets of $Y$, ordered by inclusion.
:::

:::pause
Show with this rule alone that $A \subseteq \lambda(\rho(A))$. What does it say about the people at the table?
+++
Take $B = \rho(A)$. Then $B \subseteq \rho(A)$ is true, and so $A \subseteq \lambda(B) = \lambda(\rho(A))$. It says that whoever began the conversation is still at the table after one has asked back. In the same way $B \subseteq \rho(\lambda(B))$.
:::

::drills table

## The third question

Now we can say what the third question brings.

:::pause
Show that $\rho(\lambda(\rho(A))) = \rho(A)$. Use only that both maps turn inclusion round, and the two inclusions from before.
+++
From $A \subseteq \lambda(\rho(A))$ follows $\rho(A) \supseteq \rho(\lambda(\rho(A)))$, since $\rho$ turns inclusion round.

For the other direction take $B = \rho(A)$ in $B \subseteq \rho(\lambda(B))$. This is $\rho(A) \subseteq \rho(\lambda(\rho(A)))$.
:::

:::recall guess
Compare with your guess. You need no table for the proof, and you need not know what $X$ and $Y$ are.
:::

So going there and back is a [closure][^closure] on $X$: it never loses an element, it respects inclusion, and the second time it does nothing. We write $\lambda\rho$ for it. The same holds for $\rho\lambda$ on $Y$.

[^closure]: A *closure operator* $c$ satisfies $A \subseteq c(A)$ and $c(c(A)) = c(A)$, and $A \subseteq B$ gives $c(A) \subseteq c(B)$. The sets with $c(A) = A$ are called *closed*. [More about closing](/read/dev.grp.order.closure-operator.rubber-band).

:::atom grp.order.galois-closure | What one gets for nothing
Let $f : P \to Q$ and $g : Q \to P$ be a Galois connection. Then

- $fgf = f$ and $gfg = g$;
- $gf$ is a closure operator on $P$, and $fg$ is one on $Q$;
- the closed elements of $P$ are the values of $g$, and those of $Q$ are the values of $f$. The maps $f$ and $g$ are inverse bijections between them, and they turn the order round.
:::

The last point is quickly seen. If $x = g(y)$, then $g(f(x)) = g(f(g(y))) = g(y) = x$. So the values of $g$ are closed, and $g$ undoes $f$ on them. In the same way $f$ undoes $g$.

In a table a closed set of people and its languages belong together. If neither is empty, and one writes these people in neighbouring rows, and their common languages in neighbouring columns, one sees [a rectangle that is full][^rectangle], and that cannot be made larger without a gap: one more row or one more column would bring one in.

[^rectangle]: ![rectangle]
  Eva has moved up. The rows are now Ada, Ben, Eva, Cem, Dora. Ada, Ben and Eva fill a rectangle together with English and French.

::drills third

## The same with other tables

It costs nothing to get a Galois connection. Take any two sets and any table.

*Divisors.* Let $a$ fit $b$ if $a$ divides $b$, for positive integers. Begin with $\{4, 6\}$. What do both divide? The multiples of $12$. And which numbers divide all these? $1, 2, 3, 4, 6, 12$. So $\{4, 6\}$ has become the set of all divisors of $12$. Ask again, and you get the multiples of $12$ once more.

*Perpendicular vectors.* Let two vectors of space fit if they are perpendicular. What is perpendicular to a given vector $v \neq 0$? A plane. And what is perpendicular to all of this plane? The line through $v$. Here the closed sets are [the subspaces](/read/dev.lin.dual.annihilator.equations-of-a-subspace), and a line answers a plane.

*Elements that commute.* Let two elements of a group fit if $xy = yx$. Then $\rho(S)$ consists of all elements that commute with all of $S$. It is always a subgroup, even if $S$ is not one.

:::pause
Why? Show that the elements that commute with everything in $S$ form a subgroup.
+++
The neutral element commutes with everything. If $x s = s x$ and $y s = s y$, then $x y s = x s y = s x y$. And from $x s = s x$ follows $s x^{-1} = x^{-1} s$, if one multiplies by $x^{-1}$ on both sides. This is done for each $s$ in $S$.
:::

So a table is easily made, and the theorem is there. *But which sets are closed?* This the theorem does not say. In each case it is a question of its own, and often the answer is a famous theorem.

## Numbers out of a table

The most beautiful table may be the simplest. Take the fractions on both sides, $X = Y = \mathbb{Q}$, and let $x$ fit $y$ if $x \le y$. Then $\rho(A)$ is the set of all upper bounds of $A$, and $\lambda(B)$ is the set of all lower bounds of $B$.

Begin with all fractions $x$ with $x < 0$ or $x^2 < 2$. The upper bounds are the fractions $y > 0$ with $y^2 > 2$. And the lower bounds of these are again the fractions with which we began, for below each fraction above $\sqrt2$ there is a smaller one that is still above $\sqrt2$. So [this set is closed][^cut], and it has no largest element. Its counterpart has no smallest one. There is a gap between them, and this closed pair *is* the gap.

[^cut]: ![cut]
  Fractions on both sides of a gap. Each side consists of all that fits the other side.

Which closed sets are there? One can show: besides the empty set and all of $\mathbb{Q}$, there is exactly one for each real number $r$: the fractions $x \le r$. So out of the fractions, with nothing but the question "what fits all of these?", come, besides two sets at the ends, [the real numbers](/read/dev.ana.line.supremum.the-missing-border).

:::pause
Which closed set belongs to the number $r = \frac12$? And why is the set of all $x < \frac12$ not closed?
+++
It is the set of all fractions $x \le \frac12$. The upper bounds of the set of all $x < \frac12$ are the fractions $y \ge \frac12$, and $\frac12$ is a lower bound of these. So going there and back adds $\frac12$.
:::

One can do this with every ordered set. The closed sets always form a complete lattice, and the old ordered set sits inside: the element $a$ becomes the set of all $x \le a$.

## Behind every such pair stands a table

:::atom alg.closure.from-relation | Every connection comes from a table
Let $f$ and $g$ be a Galois connection between the subsets of $X$ and the subsets of $Y$. Then there is exactly one table on $X$ and $Y$ for which $f = \rho$ and $g = \lambda$.

Also every closure operator on a set $X$ is of the form $\lambda\rho$. Take for $Y$ the family of all closed sets, and let $x$ fit $C$ if $x$ is in $C$.
:::

The second part is easy to see: $\lambda(\rho(A))$ then is the intersection of all closed sets that contain $A$.

:::pause
How does one find the table if only $f$ is given? When should $x$ fit $y$?
+++
Ask for one person. In a table $\rho(\{x\})$ consists of all $y$ that fit $x$. So let $x$ fit $y$ if $y$ is in $f(\{x\})$. There is no other choice.

It remains to see that $f(A)$ is what all the $f(\{a\})$ with $a$ in $A$ have in common. The statement $\{y\} \subseteq f(A)$ means $A \subseteq g(\{y\})$. This means $\{a\} \subseteq g(\{y\})$ for each $a$ in $A$, and so $y$ is in $f(\{a\})$ for each $a$. And $x$ is in $g(B)$ exactly when $B \subseteq f(\{x\})$, that is, when $x$ fits all of $B$. So also $g = \lambda$.
:::

So a table for $X$ and $Y$ and a Galois connection between their subsets are the same thing, told in two ways. And every closure is the way there and back for some table.

::drills behind

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- From a table of what fits what one gets two maps: all that fits everything in $A$, and all that fits everything in $B$.
- "$B \subseteq \rho(A)$" and "$A \subseteq \lambda(B)$" say the same thing. This is the whole reason.
- There and back is a closure. The third answer is the first one.
- The closed sets on both sides correspond, and larger on one side means smaller on the other.
- The connection is free. To say which sets are closed is work. For the fractions with $\le$ the answer is the real numbers, with one more element below and one above.
:::

:::write whole-proof proof | The third answer, from memory
Let $f : P \to Q$ and $g : Q \to P$ be maps between ordered sets such that $y \le f(x)$ holds exactly when $x \le g(y)$. Prove, in this order: $x \le g(f(x))$; if $x \le x'$, then $f(x') \le f(x)$; and $f(g(f(x))) = f(x)$.
+++ hint
For the second one, begin with $x \le x' \le g(f(x'))$.
+++
From $f(x) \le f(x)$ follows $x \le g(f(x))$. In the same way $y \le f(g(y))$.

Let $x \le x'$. Then $x \le x' \le g(f(x'))$. By the rule, with $y = f(x')$, this gives $f(x') \le f(x)$.

From $x \le g(f(x))$ we now get $f(g(f(x))) \le f(x)$. And from $y \le f(g(y))$ with $y = f(x)$ we get $f(x) \le f(g(f(x)))$. So the two are equal.
:::

## Problems

:::write all-rectangles proof | All the closed sets
Take the table from the beginning.

1. Which sets of people are closed? Find all of them, with their common languages.
2. Draw them, the larger ones above the smaller ones. What is the supremum of $\{$Eva$\}$ and $\{$Ben$\}$?
3. A new person comes and speaks exactly French and Spanish. Which sets are closed now and were not before? Can a new person make a closed set disappear?
+++ hint
A set is closed exactly when it is $\lambda(B)$ for some set $B$ of languages. So begin with the five columns, and take intersections.
+++
1. Write A, B, C, D, E for the people. The columns are English $\{A, B, C, E\}$, French $\{A, B, D, E\}$, German $\{A, C, E\}$, Italian $\{B, D\}$ and Spanish $\{D, E\}$. All closed sets are intersections of these, and everybody is the intersection of none. The intersections that are not columns are $\{A, B, E\}$ (English and French), $\{A, E\}$ (English, French, German), $\{B\}$ (English, French, Italian), $\{E\}$ (all but Italian), $\{D\}$ (French, Italian, Spanish) and $\varnothing$ (all five languages). Together with the whole table and the five columns these are $12$ closed sets. The languages that belong to the columns: English alone, French alone, English and German for $\{A, C, E\}$, French and Italian for $\{B, D\}$, French and Spanish for $\{D, E\}$. The whole table has no language in common.
2. The supremum of $\{E\}$ and $\{B\}$ is the smallest closed set that contains both. The languages common to Ben and Eva are English and French, and so it is $\{A, B, E\}$.
3. Call the new person $N$. The columns for French and Spanish now contain $N$. New are $\{D, E, N\}$ (the speakers of Spanish), $\{A, B, D, E, N\}$ (those of French) and everybody with $N$. But the old $\{D, E\}$, $\{A, B, D, E\}$ and $\{A, B, C, D, E\}$ are no longer closed: they had to take in the new person. If one leaves out $N$ from each new closed set, one gets back exactly the old ones, for they are the intersections of the old columns.
:::

:::write galois-fields proof | Numbers and symmetries
Let $K$ be the set of all complex numbers $a + b\sqrt2 + ci + di\sqrt2$ with fractions $a, b, c, d$. Look at four maps $K \to K$ that respect sum and product: the identity $e$, the map $s$ that changes the sign of $\sqrt2$ and keeps $i$, the map $t$ that changes the sign of $i$ and keeps $\sqrt2$, and $st$. Let a number fit a map if the map keeps the number.

1. Find $\rho(\{\sqrt2\})$, $\rho(\{i\sqrt2\})$ and $\rho(\{\sqrt2 + i\})$.
2. Find $\lambda(\rho(\{\sqrt2\}))$. What has been added?
3. Which sets of maps are closed? And which sets of numbers?
+++ hint
What does $st$ do with $i\sqrt2$?
+++
1. $\sqrt2$ is kept by $e$ and $t$. The number $i\sqrt2$ is kept by $e$ and by $st$, which changes both signs. And $\sqrt2 + i$ is kept only by $e$.
2. The numbers that are kept by $t$ are all $a + b\sqrt2$. So all that can be calculated from $\sqrt2$ and fractions has been added.
3. The maps that keep all numbers of a set contain $e$, and with two maps also their composite. So a closed set of maps is a subgroup, and each subgroup occurs: it is $\rho(\{z\})$ for $z = \sqrt2 + i$, $i$, $\sqrt2$, $i\sqrt2$ and $1$, in the order of the following list. So the closed sets of maps are $\{e\}$, $\{e, s\}$, $\{e, t\}$, $\{e, st\}$ and all four. The closed sets of numbers are $K$, the numbers $a + ci$, the numbers $a + b\sqrt2$, the numbers $a + d i\sqrt2$, and the fractions. This is a small example of Galois theory, from which these connections have their name. There the closed sets are [found by a theorem](/atom/fld.galois.correspondence).
:::
