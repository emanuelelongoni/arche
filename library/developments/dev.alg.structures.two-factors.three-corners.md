---
id: dev.alg.structures.two-factors.three-corners
title: When do two quotients of a thing make up the whole?
status: draft
commission: the reading "two-quotients" of the inquiry "structures" in docs/proposals/levels (lane algebra of docs/commissions/first-readings)
checks: dev.alg.structures.two-factors.three-corners/checks/
mathematics: dev.alg.structures.two-factors.three-corners/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

Think of an hour, one of $0, 1, \dots, 11$. Divide it by $4$ and tell me only the remainder. Divide it by $3$ and tell me that remainder too. You say "three" and "one". Then your hour is $7$.

I did not go through all twelve. I took $9$ times your first number and $4$ times your second, $27 + 4 = 31$, and turned the clock back to $7$. This works for every hour.

Now let us play it with $6$ and $2$. There are six remainders by $6$ and two by $2$, so again [twelve pairs][^tables] for twelve hours. You say "one" and "one". It could be $1$, and it could be $7$. And if you say "one" and "zero", you have made a mistake.

[^tables]: ![tables]
  Left the remainders by $4$ (rows) and by $3$ (columns). Right those by $6$ and by $2$. Each hour stands in the place of its two remainders.

:::write guess line
In the second table some places hold two hours and others none. When would you expect *every* place to hold exactly one? Think of any two ways of cutting a set into classes, and guess a condition.
:::

## A table for two relations

Let $\alpha$ and $\beta$ be two [congruences][^congruence] on an algebra $A$. Draw a table. Its rows are the classes of $\alpha$, and its columns are the classes of $\beta$. Each element $a$ lies in one row and in one column, so it has one place, $([a]_\alpha, [a]_\beta)$.

[^congruence]: A *congruence* is an equivalence relation that respects the operations of $A$, which we call its *keys*: related inputs give related results. So one can calculate with the classes, and they form an algebra $A/\alpha$. [Which relations do this](/read/dev.alg.structures.quotient.what-one-may-forget).

The places themselves can calculate. Two places are added by adding their rows and adding their columns, and so for every other key. This algebra is the product $A/\alpha \times A/\beta$. And if you apply a key to elements, the place of the result is the result of their places. So $a \mapsto ([a]_\alpha, [a]_\beta)$ is a homomorphism.

Nothing here depends on there being only two relations, or on where the maps come from.

:::aloud
$A/\alpha\times A/\beta$ | A modulo alpha, times A modulo beta
:::

:::atom alg.structures.product | Maps into a product
Let $A_i$ be algebras with the same keys, one for each $i$ in some set, and let $C$ be another one. For any homomorphisms $f_i : C \to A_i$ there is exactly one homomorphism $f$ from $C$ to the product of the $A_i$ whose components are the $f_i$.

It is injective exactly when for any two different elements of $C$ at least one $f_i$ takes different values.
:::

An element of the product is a list with one entry from each $A_i$, and $f(c)$ is the list of all $f_i(c)$. So a map into a product is nothing but its components. If one takes this sentence as the definition of a product, [one never has to speak of pairs](/read/dev.cat.products.comparison.known-by-arrows).

Back to the table. We want two things of it.

- **No place holds two elements.** Two elements stand in the same place exactly when they are related by $\alpha$ and also by $\beta$. So this says that $\alpha \cap \beta$ is equality.
- **No place is empty.** Take any row and any column. The row is the row of some $a$, and the column is the column of some $c$. We need an element $b$ in the row of $a$ and in the column of $c$. So one goes from $a$ along its row to $b$, and from there along a column to $c$.

Write $\alpha \circ \beta$ for the relation "first [one step][^order] of $\alpha$, then one step of $\beta$".

:::aloud
$\alpha\cap\beta$ | alpha intersected with beta
$\alpha\circ\beta$ | alpha and then beta
:::

[^order]: We read from left to right: $a$ is related to $c$ by $\alpha \circ \beta$ if there is a $b$ with $a \mathrel\alpha b \mathrel\beta c$. For maps one usually reads $g \circ f$ from right to left.

:::atom alg.structures.two-factors | When two quotients make up the whole
Let $\alpha$ and $\beta$ be congruences on $A$. The homomorphism

$$A \to A/\alpha \times A/\beta, \qquad a \mapsto ([a]_\alpha, [a]_\beta)$$

is injective exactly when $\alpha \cap \beta$ is equality. It is surjective exactly when $\alpha \circ \beta$ relates any two elements.

So it is an isomorphism exactly when for all $a$ and $c$ there is exactly one $b$ with $a \mathrel\alpha b \mathrel\beta c$.
:::

:::pause
With $6$ and $2$ there were as many places as hours. Can it happen, with as many places as elements and finitely many of both, that only one of the two conditions fails?
+++
No. Let there be $n$ elements and $n$ places. If no place holds two elements, they fill $n$ places, and these are all. If no place is empty, each of the $n$ places needs an element of its own, and none is left over. So then the two conditions fail together or hold together.
:::

::drills table

::live alg-structures/two-remainders

## What stands at a given place?

Where did the $9$ and the $4$ come from? Look into [the first table][^corner]. The hour $9$ stands in row $1$ and column $0$. The hour $4$ stands in row $0$ and column $1$. So $9a$ stands in row $a$ and column $0$, and $4c$ in row $0$ and column $c$. The sum of both stands in row $a$ and column $c$.

[^corner]: ![corner]
  Whoever knows the two dark hours, $9$ and $4$, can fill the whole table.

Two places were enough for the whole table, because one can add and multiply in it. In a ring with $1$ it is always like this: as soon as the places $(1, 0)$ and $(0, 1)$ are taken, [all of them are](/read/dev.ring.crt.pair.which-remainders-occur).

You also know a table that has nothing to do with remainders. In the plane let two points be related by $\alpha$ if they have the same height, and by $\beta$ if one lies above the other or they are equal. The rows are the horizontal lines, the columns are the vertical ones, and a place is a crossing. That each place holds exactly one point is what one means by coordinates. For a vector space with subspaces $U$ and $W$ take the relations "the difference lies in $U$" and "the difference lies in $W$". They are congruences.

:::pause
Let $\alpha$ be the relation of $U$ and $\beta$ that of $W$. Show that no place is empty exactly when every vector is a sum $u + w$ with $u$ in $U$ and $w$ in $W$.
+++
A way $a \mathrel\alpha b \mathrel\beta c$ gives $c - a = (b - a) + (c - b)$, with $b - a$ in $U$ and $c - b$ in $W$. Conversely, if $c - a = u + w$, then $b = a + u$ is such a point between. So there is a way from $a$ to $c$ exactly when $c - a$ is a sum of this kind, and $c - a$ can be any vector.

No place holds two exactly when $U$ and $W$ have only $0$ in common. Both together say that every vector is a sum $u + w$ in exactly one way.
:::

And a table need not come from subtraction. Take the divisors $1, 2, 3, 4, 6, 12$ of twelve, with the greatest common divisor and the least common multiple as keys. Each divisor is $2^i 3^j$ with $i = 0, 1, 2$ and $j = 0, 1$. For both keys one looks at the exponents of $2$ and of $3$ separately. So "the same power of $2$" and "the same power of $3$" are congruences, and the table has three rows and two columns. [Every place holds one divisor.](/read/dev.nt.division.exponents.one-factorisation)

::drills find

## Is it enough that one can get everywhere?

Go back to the condition that no place is empty. It asks for a way with only one corner: along a row, then along a column. This looks strict. Is it not enough that one can go from any element to any other by *some* zigzag, along rows and columns, as long as one likes?

:::pause no
Think about it before you go on. If a zigzag leads from any element to any other, is every place taken?
+++
For the hours it is true. But this needs a reason, and the reason uses keys that not every algebra has.
:::

:::atom alg.structures.false-join-suffices | Too good to be true
*"If $\alpha \cap \beta$ is equality, and if from any element one can reach any other by steps of $\alpha$ and $\beta$, then the elements fill the table, one in each place."*

Take the chain $0 < 1 < 2$ with "the smaller" and "the larger" as keys. Let $\alpha$ have the classes $\{0, 1\}, \{2\}$, and let $\beta$ have the classes $\{0\}, \{1, 2\}$. Both are congruences, and only equal elements are related by both. From $0$ one gets to $1$ and from there to $2$. But the table [has four places][^chain], and three elements cannot fill them.
:::

[^chain]: ![chain]
  Rows are the classes of $\alpha$, columns those of $\beta$. Three corners are taken, and the fourth is empty.

From $0$ to $2$ one goes along a row and then along a column. From $2$ to $0$ one would have to go first along the row of $2$. But there $2$ is alone, and its column holds only $1$ and $2$.

Look at the picture once more. *Three corners of a rectangle are taken, and the fourth is empty.* On the clock with $6$ and $2$ there were empty places too. Yet you will not find such a rectangle there. Why not?

:::pause
Let $a$, $b$, $c$ be elements of a group with $a$ and $b$ in one row, and $b$ and $c$ in one column. Find a product of $a$, $b$, $c$ and their inverses that stands in the fourth corner, in the column of $a$ and in the row of $c$?
+++
Take $d = a b^{-1} c$. To find its row, exchange $a$ for $b$, which stands in the same row. This gives $b b^{-1} c = c$. So $d$ is in the row of $c$. To find its column, exchange $c$ for $b$, which stands in the same column. This gives $a b^{-1} b = a$. So $d$ is in the column of $a$. In the same way $c b^{-1} a$ stands there, and if the group is not abelian, it can be a different element of the same place.
:::

[In a group three corners give the fourth.][^fourth] The laws of a group are used only to leave out $b b^{-1}$ and $b^{-1} b$. So a step along a row followed by one along a column can be replaced by a step along a column followed by one along a row. Read both ways backwards, and you have the exchange in the other direction. For the relations this says $\alpha \circ \beta = \beta \circ \alpha$. One says that the two *permute*.

::live alg-structures/two-remainders show=corner

[^fourth]: ![fourth]
  The way from $a$ over $b$ to $c$, and in red the way over the fourth corner.

And now every zigzag can be made short. Steps along rows and steps along columns alternate. Exchange neighbours until all steps along rows come first. Several steps along rows are one step along a row, and the same for columns. So one step of each is left, with one corner between them.

**So for groups the claim is true.** If a zigzag leads from everywhere to everywhere, no place is empty. A congruence on a ring or a vector space is also one on its additive group, so it is true for them too.

For a group $G$ let the classes of $\alpha$ be the cosets of a normal subgroup $N$, and those of $\beta$ the cosets of a normal subgroup $M$. No double places means $N \cap M = \{e\}$, and no empty places means that every element is a product $nm$. Then $G \cong G/N \times G/M$. You may know this as the way to [recognise a direct product from inside](/read/dev.grp.products.direct.normal-complement).

:::recall guess
Compare with your guess. Did you ask for both conditions? And did you ask for one corner, or for a zigzag?
:::

What if a zigzag does *not* lead everywhere? Then the taken places of a group form [blocks][^blocks]. A block holds all that one can reach from one element, and inside it no place is empty. On the clock with $6$ and $2$ there are two blocks: the even hours and the odd ones. That is why "one" and "zero" could not both be true. The blocks form a group too, $G/NM$. It holds what the row and the column of an element *both* tell. [More on this](/read/dev.grp.products.goursat.matching-quotients).

[^blocks]: ![blocks]
  The table for $6$ and $2$, with the rows in another order. Even hours above, odd hours below.

::drills corner

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Two congruences make a table. An element stands where its two classes cross.
- No doubles: only equal elements are related by both. No gaps: one step of the first and one of the second lead from anywhere to anywhere.
- If there are finitely many elements and just as many places, each of the two conditions gives the other.
- It is not enough that long zigzags lead everywhere. The chain with three elements has an empty corner.
- In a group three corners $a$, $b$, $c$ of a rectangle give the fourth, $a b^{-1} c$. Then every zigzag has a short cut.
:::

:::write whole-proof proof | A short cut for every zigzag, from memory
Let $\alpha$ and $\beta$ be congruences on a group. Suppose that $a \mathrel\beta b \mathrel\alpha c$. Show that there is a $d$ with $a \mathrel\alpha d \mathrel\beta c$. Then explain: if $x \mathrel\beta y \mathrel\alpha z \mathrel\beta w$, there is a $u$ with $x \mathrel\alpha u \mathrel\beta w$.
+++ hint
Draw the rectangle with three corners. Which product of $a$, $b^{-1}$ and $c$ becomes $a$ if $c$ is exchanged for $b$, and becomes $c$ if $a$ is exchanged for $b$?
+++
Let $d = a b^{-1} c$. From $c \mathrel\alpha b$ we get $d \mathrel\alpha a b^{-1} b = a$. From $a \mathrel\beta b$ we get $d \mathrel\beta b b^{-1} c = c$. So $a \mathrel\alpha d \mathrel\beta c$.

Now let $x \mathrel\beta y \mathrel\alpha z \mathrel\beta w$. The first two steps can be exchanged: there is a $u$ with $x \mathrel\alpha u \mathrel\beta z$. And $u \mathrel\beta z \mathrel\beta w$ gives $u \mathrel\beta w$, since $\beta$ is transitive.
:::

## Problems

:::write even-odd proof | A table of functions
Consider all functions $f : \mathbb{R} \to \mathbb{R}$, with addition. Let $f \mathrel\alpha g$ if $f - g$ is even, that is, if it has the same value at $x$ and $-x$ for all $x$. Let $f \mathrel\beta g$ if $f - g$ is odd, that is, if its value at $-x$ is minus its value at $x$.

1. Show that every place of the table holds exactly one function.
2. Which function stands in the row of $0$ and in the column of the function $e^x$? And which in the row of $e^x$ and in the column of $0$?
+++ hint
Which functions are even and odd at the same time? To write $h$ as a sum of an even and an odd function, look at $h(x) + h(-x)$.
+++
1. If $f - g$ is even and odd, its value $v$ at $x$ satisfies $v = -v$, so it is $0$ everywhere, and $f = g$. So no place holds two. Now let $f$ and $g$ be given, and put $h = g - f$. The function $p(x) = \frac{h(x) + h(-x)}{2}$ is even, $q(x) = \frac{h(x) - h(-x)}{2}$ is odd, and $h = p + q$. So $f + p$ is in the row of $f$. And $g - (f + p) = q$ is odd, so it is in the column of $g$. No place is empty.
2. In the row of $0$ stand the even functions. The one whose difference from $e^x$ is odd is the even part $\frac{e^x + e^{-x}}{2}$, which is called $\cosh x$. In the column of $0$ stand the odd functions. The one whose difference from $e^x$ is even is $\frac{e^x - e^{-x}}{2} = \sinh x$. And $e^x$ is the sum of both, as $9a + 4c$ was the sum of two hours.
:::

:::write three-ways proof | Three divisions of four
Let $V$ consist of the pairs $(x, y)$ of remainders modulo $2$, added entry by entry. Consider three relations between pairs: they have the same $x$; they have the same $y$; they have the same sum $x + y$. These are three congruences.

1. Show that any two of them make up the whole.
2. Do all three together make up the whole, that is, is the map to the product of the three quotients an isomorphism?
3. Three elements of $V$ are given, one for each division: "the same $x$ as this one, the same $y$ as that one, the same sum as the third." When is there an element with all three properties?
+++ hint
For the first, two of the three numbers $x$, $y$, $x + y$ determine the third. For the second, count.
+++
1. Given two of the three numbers $x$, $y$, $x + y$, in any combination of values, there is exactly one pair with these: the third number is the sum of the other two. So each of the three tables has two rows and two columns, with one pair in each place.
2. No. The product of the quotients has $2 \cdot 2 \cdot 2 = 8$ elements, and $V$ has $4$. The map is injective, since $x$ and $y$ already determine the pair, but half of the places are empty.
3. Let $r$ be the $x$ of the first element, $s$ the $y$ of the second and $t$ the sum of the third. The first two fix the pair $(r, s)$. So it exists exactly when $t = r + s$. For more than two divisions it is not enough that any two of them fit together.
:::

:::write no-keys short | Without any keys
Let $A$ be a set without keys, so that every equivalence relation is a congruence. Let $A$ have six elements. In how many rows and columns can $A$ be arranged so that every place holds exactly one element? A set with six elements can be cut into two rows of three in many ways. Why can a group with six elements not have two different normal subgroups with three elements? Say in a sentence what the keys do.
+++ hint
The product of the numbers of rows and columns is six. For the second question, what must a class of a congruence on a group look like?
+++
The numbers of rows and columns multiply to six: $1 \cdot 6$, $2 \cdot 3$, $3 \cdot 2$, $6 \cdot 1$. For a set all of these occur, and one may put the elements where one likes. In a group the classes of a congruence are the cosets of a normal subgroup. If $N$ and $N'$ were two different normal subgroups with three elements, they would share only $e$, since the number of common elements divides $3$. Then the products $nn'$ would be nine different elements, more than there are. The keys allow only those divisions with which one can calculate.
:::
