---
id: dev.grp.extensions.group-from-cocycle.one-equation-is-enough
title: Which tables of errors come from a group?
status: draft
commission: the reading "which-errors-build-group" of the inquiry "cocycle" in docs/proposals/levels, asked for in issue 1582
checks: dev.grp.extensions.group-from-cocycle.one-equation-is-enough/checks/
mathematics: dev.grp.extensions.group-from-cocycle.one-equation-is-enough/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes:
  - {atom: grp.sections.cocycle, capability: apply}
  - {atom: grp.sections.change, capability: apply}
---

Let us make a group with six elements. Its elements are pairs $(a, x)$. Here $a$ is a remainder modulo $3$, and $x$ is $e$ or $t$, with $tt = e$. We want two things. An element with $t$ is to turn the sign of whatever it passes, as in the symmetries of a triangle. And two $t$ together are to leave something behind, as when one carries:
$$\begin{aligned} (a, e)(b, y) &= (a + b,\ y) , \\ (a, t)(b, e) &= (a - b,\ t) , \\ (a, t)(b, t) &= (a - b + 1,\ e) . \end{aligned}$$

There is a neutral element, $(0, e)$. In [the table of products][^table] each element occurs exactly once in each row and once in each column, [as it must in a group](/read/dev.grp.foundations.cayley-table-latin.each-once). So one can solve every equation $gz = h$ and $zg = h$. What more could one want?

[^table]: ![table]
  All products. The row gives the left factor and the column the right one, and $a$ stands for $(a, e)$ and $a^\prime$ for $(a, t)$. The entries with $t$ are shaded.

:::pause
Let $u = (0, t)$. Compute $(uu)u$ and $u(uu)$.
+++
We have $uu = (0 - 0 + 1,\; e) = (1, e)$. So $(uu)u = (1, e)(0, t) = (1, t)$. But $u(uu) = (0, t)(1, e) = (0 - 1,\; t) = (2, t)$.
:::

So it is not a group. Everything looks right in each row and in each column, and still the whole does not hold together.

:::write guess line
Each of the two wishes alone can be fulfilled. Why do they not go together? Which other number could one put in place of the $1$?
:::

## What the last page tells us

[A section and its errors][^errors] gave us an equation that each table of errors must satisfy. Here the pairs $(0, x)$ would be the representatives, and the table $f$ has a single entry that is not $0$, namely $f(t, t) = 1$.

[^errors]: *Recall.* Let $A$ be an abelian normal subgroup of $G$ and $Q = G/A$. Choose a representative $s(x)$ in each coset, with $s(e) = e$. Then $s(x)\,s(y) = f(x, y)\,s(xy)$ with $f(x, y)$ in $A$. And $x \cdot a = s(x)\,a\,s(x)^{-1}$ is an action of $Q$ on $A$. [What does a section fail by?](/read/dev.grp.sections.cocycle.square-roots)

For all $x$, $y$, $z$ one needs
$$x \cdot f(y, z) + f(x, yz) = f(x, y) + f(xy, z) .$$

:::aloud
$x \cdot f(y, z)$ | x acting on f of y, z
$f(xy, z)$ | f of the product x y, and z
:::

:::pause
Write $m$ for $f(t, t)$, and take $x = y = z = t$. What does the equation say if $t$ turns the sign? For which $m$ does it hold modulo $3$, and for which modulo $4$?
+++
On the left stands $-m + f(t, e) = -m$, and on the right $m + f(e, t) = m$. So $-m = m$, that is, $2m = 0$. Modulo $3$ this holds only for $m = 0$. Modulo $4$ it holds for $m = 0$ and for $m = 2$.
:::

So the two wishes quarrel over $u(uu)$. What is left behind by two $t$ must pass the third one, and there it turns its sign. It has to be equal to its own negative.

::drills which-numbers

::live grp-extensions/own-table

## The equation is enough

We know that the errors of a section satisfy the equation. Now we go the other way. Somebody gives us a group $Q$, an abelian group $A$ on which $Q$ acts by automorphisms, and a table $f$ with entries in $A$ and with $f(e, y) = f(x, e) = 0$. There is no group $G$ yet. We make one out of what we have. In any such group each element would be $a\,s(x)$ for exactly one pair, and
$$a\,s(x) \cdot b\,s(y) = \big(a + x \cdot b + f(x, y)\big)\,s(xy) .$$
So there is only one way to multiply the pairs.

:::atom grp.extensions.group-from-cocycle | One equation is enough
Let $Q$ act on the abelian group $A$ by automorphisms, and let $f$ be a table with $f(e, y) = f(x, e) = 0$. Multiply pairs by
$$(a, x)(b, y) = \big(a + x \cdot b + f(x, y),\ xy\big) .$$
This is associative if and only if $x \cdot f(y, z) + f(x, yz) = f(x, y) + f(xy, z)$ for all $x$, $y$, $z$. In this case the pairs form a group. The pairs $(a, e)$ form a normal subgroup that is a copy of $A$, the quotient is $Q$, and the representatives $(0, x)$ have the errors $f$ and the given action.
:::

:::write associativity proof | Two bracketings
Prove the first statement: compute $\big((a, x)(b, y)\big)(c, z)$ and $(a, x)\big((b, y)(c, z)\big)$, and compare.
+++ hint
In the second one $x$ acts on the whole first entry of $(b, y)(c, z)$, and so also on $f(y, z)$.
+++
The first entry of $\big((a, x)(b, y)\big)(c, z)$ is
$$a + x \cdot b + f(x, y) + xy \cdot c + f(xy, z) .$$
The first entry of $(a, x)\big((b, y)(c, z)\big)$ is
$$\begin{aligned} & a + x \cdot \big(b + y \cdot c + f(y, z)\big) \\ & \quad {} + f(x, yz) \\ {}={} & a + x \cdot b + xy \cdot c \\ & \quad {} + x \cdot f(y, z) + f(x, yz) . \end{aligned}$$
The second entry is $xyz$ both times. The terms with $a$, $b$ and $c$ are the same. So the two are equal exactly if $f(x, y) + f(xy, z) = x \cdot f(y, z) + f(x, yz)$. If the product is associative, this holds for all $x$, $y$, $z$. If the equation holds for all $x$, $y$, $z$, the product is associative.
:::

That $(0, e)$ is neutral follows from $f(e, y) = f(x, e) = 0$.

:::pause
Find a pair $(b, y)$ with $(a, x)(b, y) = (0, e)$. Why is this enough for a group?
+++
We need $y = x^{-1}$ and $a + x \cdot b + f(x, x^{-1}) = 0$. So $b = -x^{-1} \cdot \big(a + f(x, x^{-1})\big)$.

An associative product with a neutral element in which each element has an inverse on the right is a group: [the inverse on one side is then one on both sides](/read/dev.grp.foundations.one-sided-axioms.how-little).
:::

The rest is seen by looking. We have $(a, e)(b, e) = (a + b, e)$, so these pairs are a copy of $A$. The map $(a, x) \mapsto x$ is a homomorphism to $Q$, and it sends exactly these pairs to $e$. And
$$\begin{aligned} (0, x)(0, y) &= \big(f(x, y),\ xy\big) \\ &= \big(f(x, y),\ e\big)(0, xy) , \\ (0, x)(a, e) &= (x \cdot a,\ x) \\ &= (x \cdot a,\ e)(0, x) . \end{aligned}$$
So the errors are $f$, and the action is the given one.

A table with $f = 0$ always satisfies the equation. It gives [the group put together from $A$ and a complement](/read/dev.grp.products.semidirect.conjugation-twist). For remainders modulo $3$ with the sign this is the group of symmetries of a triangle. *With the sign and without the $1$ one gets a group, and with the $1$ and without the sign too.* The second one is cyclic with six elements.

:::pause
Now take the remainders modulo $4$, let $t$ turn the sign, and let $f(t, t) = 2$. Compute the square of $(a, t)$ for each $a$. Which group with eight elements is it?
+++
We get $(a, t)(a, t) = (a - a + 2,\ e) = (2, e)$ for every $a$. This is the only element of order two, so all four elements $(a, t)$ have order four. It is [the quaternion group](/atom/grp.extensions.pair-d4-and-q8-over-c4), with $-1 = (2, e)$, $i = (1, e)$ and $j = (0, t)$. With $f(t, t) = 0$ all four would have order two, and one would get the symmetries of a square.
:::

And the school rule of carrying is a theorem too. Take the digits $0, \dots, 9$ with addition modulo $10$ for $A$ and for $Q$, with the trivial action, and let $f(x, y)$ be $1$ if $x + y \ge 10$, and $0$ otherwise. Then the pairs form the remainders modulo $100$, written with two digits. That one carries correctly in long sums is the equation of the errors. If one goes on like this [without end](/read/dev.nt.digits.expansion.digits-to-the-left), one gets numbers with infinitely many digits.

::live grp-extensions/own-table show=choice

## When are two of them the same?

A group $G$ with a normal subgroup that is a copy of $A$, and with a quotient that is a copy of $Q$, is called an *extension* of $A$ by $Q$. To it belong the two maps: the one that puts $A$ into $G$, and the one from $G$ onto $Q$ that sends exactly this copy of $A$ to $e$. Two extensions $G$ and $G'$ are *equivalent* if there is a homomorphism $\theta \colon G \to G'$ that [is the identity on both ends][^ends]: it sends the copy of each $a$ in $G$ to the copy of $a$ in $G'$, and it does not change the image in $Q$.

[^ends]: ![ends]
  In both triangles one gets the same, whichever way one goes.

:::pause
Why is such a $\theta$ always bijective?
+++
If $\theta(g) = e$, then the image of $g$ in $Q$ is $e$. So $g$ is the copy of some $a$. But $\theta$ sends it to the copy of $a$ in $G'$, and this is $e$ only for $a = 0$. So $\theta$ is one-to-one.

Let $g'$ be in $G'$. Take $g$ in $G$ with the same image in $Q$. Then $g'\,\theta(g)^{-1}$ is the copy of some $a$ in $G'$. So $g'$ is the image of $a\,g$.
:::

:::atom grp.extensions.factor-set | Extensions are tables, up to the choice
Fix the action of $Q$ on the abelian group $A$. Two extensions with this action are equivalent if and only if their tables of errors differ by a change of representatives, that is, by a table of the form
$$c(x) + x \cdot c(y) - c(xy) \quad \text{with } c(e) = 0 .$$
Each table that satisfies the equation belongs to an extension.
:::

In one direction, let $\theta$ be as above, and let $s$ be a section for $G$. Then $x \mapsto \theta(s(x))$ is a section for $G'$, and it has the same errors, since $\theta$ is the identity on $A$. All other sections of $G'$ differ from this one by a change of representatives. Conversely, if the tables differ in this way, one can choose the representatives in $G'$ anew, such that both tables become *the same*. Then send $a\,s(x)$ to $a\,s'(x)$. This is a homomorphism, because in both groups the product is computed from the table and the action alone.

:::note
*Its name.* Tables can be added, entry by entry. So the tables that satisfy the equation form an abelian group, and those that come from a change of representatives form a subgroup. The quotient is written $H^2(Q, A)$ and called the *second cohomology group*. Its elements are *classes* of tables. The class of the zero table is $0$. If one also allows tables that are not $0$ at $e$, one gets no new classes.
:::

We have seen the same story with [strips of paper](/read/dev.top.choices.classes.paper-rings). There one was given the differences between solutions, and built the problem out of the names that the solutions get. Here one is given the errors, and builds the group out of the names $(a, x)$ of its elements. Both times one equation for three things is all that is needed.

:::aloud
$H^2(Q, A)$ | H two of Q, with coefficients in A
:::

## Same group, different extension

How many groups with nine elements have a normal subgroup with three elements? One is tempted to count the classes of tables for $A = Q = C_3$ with the trivial action.

Let $t$ generate $Q$. Take any element $u$ of $G$ over $t$. Then $u^3$ lies in $A$. Another element over $t$ is $a\,u$, and as $A$ commutes with $u$, its cube is $3a + u^3 = u^3$. So the cube does not depend on the choice. *It belongs to the extension.* If $\theta$ is the identity on both ends, it sends $u$ to an element over $t$ and $u^3$ to itself. So equivalent extensions have the same cube.

:::pause
The cube can be $0$, $1$ or $2$ in $A$. Find an extension for each of the three.
+++
For $0$ take pairs with addition in both places, $C_3 \times C_3$.

For $1$ take the table with the entry $1$ where $x + y \ge 3$, for $x$ and $y$ in $\lbrace 0, 1, 2 \rbrace$, and $0$ elsewhere, as when one carries. This gives the remainders modulo $9$. Here $a$ is put in as $3a$, the element $t$ is the remainder $1$ modulo $3$, and $u = 1$ has the triple $3$, the copy of $1$.

For $2$ write $2$ in place of $1$ into the table. The equation remains true if one multiplies the whole table by $2$.
:::

So there are at least three classes. But they give only two groups, for the third one is cyclic of order nine as well: $u$ has the cube $2 \ne 0$, so its order is nine. It is the same group, and [it is another extension][^nine].

[^nine]: ![nine]
  The remainders modulo $9$, twice. In both, the full dots are the copy of $A$, with $3$ as the copy of $1$. The hollow dots lie over $t$. The triple of a hollow dot is $3$ on the left and $6$ on the right.

:::pause
Take the remainders modulo $9$ twice, put in $A$ by $a \mapsto 3a$ both times, but send $n$ to $n$ modulo $3$ the first time and to $-n$ modulo $3$ the second time. Show directly that no isomorphism $n \mapsto kn$ is the identity on both ends.
+++
On the copy of $A$ one needs $3k = 3$ modulo $9$, that is, $k = 1$ modulo $3$. On the quotient one needs $-kn = n$ modulo $3$ for all $n$, that is, $k = -1$ modulo $3$. Both together are impossible.
:::

The mistake was in the word *same*. The classes count groups together with the two maps. Whoever wants to count only groups must still see which of the extensions become the same if one renames the elements of $A$ and of $Q$.

::drills carry

:::recall guess
Why did the two wishes not go together? What would you put in place of the $1$ if the first entry were a remainder modulo $6$?
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- That each row and each column of a table contains everything once does not make a group. It is the bracket of three factors that has to be checked.
- If a table was found with a group in mind, forget the group and ask which rule alone lets you rebuild it. Here one equation is enough.
- For an abelian normal subgroup, an extension is an action together with a class of tables.
- Say what *the same* means before you count. Isomorphic groups can be different extensions.
:::

:::write whole-proof proof | From the table to the group
Let $Q$ act on the abelian group $A$ by automorphisms, and let $f$ satisfy the equation, with $f(e, y) = f(x, e) = 0$. Let $f'(x, y) = f(x, y) + c(x) + x \cdot c(y) - c(xy)$ with $c(e) = 0$. Let $G$ and $G'$ be the groups of pairs for $f$ and for $f'$. Give an isomorphism $G' \to G$ that is the identity on both ends, and check that it respects products.
+++ hint
In $G$ choose the representatives $(c(x), x)$. Which errors do they have?
+++
Let $\theta(a, x) = \big(a + c(x),\ x\big)$. It is a map from $G'$ to $G$. In $G$ we have
$$\theta(a, x)\,\theta(b, y) = (d,\ xy)$$
with $d = a + c(x) + x \cdot b + x \cdot c(y) + f(x, y)$.
In $G'$ the product $(a, x)(b, y)$ has the first entry $a + x \cdot b + f'(x, y)$, and $\theta$ adds $c(xy)$. This gives $a + x \cdot b + f(x, y) + c(x) + x \cdot c(y)$, the same. So $\theta$ respects products.

Since $c(e) = 0$, we have $\theta(a, e) = (a, e)$, and $\theta$ does not change the second entry. So it is the identity on both ends. It is bijective, with the inverse $(a, x) \mapsto (a - c(x),\ x)$.
:::

## Problems

:::write other-carry proof | Carrying something else
Add pairs of digits as at school, but carry $k$ in place of $1$, where $k$ is one of the digits: $(a, x) + (b, y)$ has the second entry $x + y$ modulo $10$, and the first entry $a + b$ modulo $10$, with $k$ added if $x + y \ge 10$. Show that this is a group with $100$ elements for each $k$. For which $k$ is it cyclic?
+++ hint
The table for $k$ is $k$ times the table for $1$.
+++ hint
What is the sum of ten equal pairs $(a, x)$?
+++
For $k = 1$ the pairs are the remainders modulo $100$. So this table $f$ satisfies the equation, with the trivial action. If one multiplies all entries by $k$, both sides of the equation are multiplied by $k$. So $kf$ satisfies it too, and one gets a group with $100$ elements.

Add the pair $(a, x)$ ten times. The second entries have the sum $10x$ in the usual sense. So in the course of the addition one carries $x$ times. The first entry is $10a + xk$ modulo $10$, that is, $xk$. So the tenfold of $(a, x)$ is $(xk, 0)$.

If $k$ and $10$ are coprime, take $(0, 1)$. Its tenfold is $(k, 0)$, which has the order $10$. The multiples of $(0, 1)$ up to the ninth have a second entry other than $0$. So a multiple that is $0$ is a multiple of the tenfold, and the order is $100$. The group is cyclic.

If $k$ and $10$ have a common prime factor $p$, then the $\frac{10}p$-fold of each $(xk, 0)$ is $0$. So the $\frac{100}p$-fold of each element is $0$. No element has the order $100$, and the group is not cyclic. So the group is cyclic exactly for $k = 1, 3, 7, 9$.
:::

:::write shifted-triangle proof | Count the classes
Let $t$ turn the sign of the remainders modulo $n$, and let $f(t, t) = m$ with $2m = 0$ modulo $n$. How many classes of tables are there, for odd $n$ and for even $n$?
+++ hint
How does another choice of the representative of $t$ change $m$?
+++
By the equation $m = -m$. There are no other conditions: if one of $x$, $y$, $z$ is $e$, both sides are equal, since $f$ is $0$ at $e$. Another representative of $t$ is given by $c(t) = c$. It adds $c(t) + t \cdot c(t) - c(e) = c - c = 0$ to $m$. So $m$ does not change, and there are as many classes as numbers $m$ modulo $n$ with $2m = 0$. For odd $n$ this is only $m = 0$, one class. For even $n$ these are $m = 0$ and $m = \frac n2$, two classes.
:::
