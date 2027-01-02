---
id: dev.alg.corners.fourth.missing-corner
title: If three corners always force the fourth, must one formula compute it?
status: draft
commission: the reading "must-there-be-one-formula" of the inquiry "varieties" in docs/proposals/levels/designs/varieties.yaml
mathematics: dev.alg.corners.fourth.missing-corner/mathematics.yaml
assumes: []
raised: 2026-12-29
mathematics-changed: yes
---

Take the pairs $(m, n)$ of integers with $m \le n$. If you add two of them, you get another one. The pairs $(0, 0)$, $(0, 1)$ and $(1, 1)$ are [three corners of a square][^stair]. The fourth corner is $(1, 0)$, and it is missing.

[^stair]: ![stair]
  Some of the pairs with $m \le n$. The hollow corner is missing.

Now take a set of pairs of integers that is closed under addition *and* under subtraction. Then the fourth corner is never missing. For

$$(a, c) - (b, c) + (b, d) = (a, d) .$$

One formula, $x - y + z$, fills every corner.

:::write guess line
Think of any kind of algebra that is described by laws. Suppose that in it three corners always force the fourth, for whatever reason. Must there be a formula that does it? Guess, and say what speaks against it.
:::

We must say what we mean. Let $A$ and $B$ be two algebras with the same operations. An *algebra of pairs* is a part of $A \times B$, that is, a set $R$ of pairs that is closed under all operations, in both places at once. *Three corners force the fourth* means: if $(a, c)$, $(b, c)$ and $(b, d)$ belong to $R$, so does $(a, d)$.

::live alg-corners/fill

## A formula fills the corner

In a group take $p(x, y, z) = x y^{-1} z$. Then $p(x, y, y) = x$ and $p(x, x, y) = y$. If two neighbours are equal, they cancel, and the third one is left.

:::pause
Let $p$ be any term with $p(x, y, y) = x$ and $p(x, x, y) = y$ in $A$ and in $B$. Apply it to the three corners $(a, c)$, $(b, c)$, $(b, d)$.
+++
In the first place one gets $p(a, b, b) = a$, and in the second $p(c, c, d) = d$. So the result is $(a, d)$. An algebra of pairs is closed under all operations, so it is closed under every term. Hence $(a, d)$ belongs to it.
:::

So *whoever has such a term has all fourth corners*. In rings and modules it is $x - y + z$. It has already served to [exchange a step along a row for one along a column](/read/dev.alg.structures.two-factors.three-corners). There the corners were elements. Here they are pairs.

## Without inverses

Is there such a term in something that is less than a group? Take a *Latin square*: a set with a multiplication such that in the table [each element stands exactly once in each row and once in each column][^latin]. There need not be a neutral element, and the brackets may matter.

[^latin]: ![latin]
  The table of $x \cdot y = -x - y$ modulo $3$. There is no neutral element, and $(0 \cdot 0) \cdot 1 = 2$, but $0 \cdot (0 \cdot 1) = 1$.

So $u x = b$ has exactly one solution $x$, and we name it $u \backslash b$. And $y u = b$ has exactly one solution $y$, and we name it $b / u$. [Two names and four laws](/read/dev.alg.corners.names.zero-inverse) describe these algebras:

$$\begin{aligned} x (x \backslash y) &= y , & x \backslash (x y) &= y , \\ (y / x) x &= y , & (y x) / x &= y . \end{aligned}$$

In a group $x / y = x y^{-1}$. So one will try $(x / y) z$.

:::pause
Test it. Which of the two rules does $(x / y) z$ satisfy in every Latin square? For the other one take $x \cdot y = -x - y$ modulo $3$. There $u \backslash b = b / u = -u - b$.
+++
$(x / y) y = x$ is one of the laws. So $p(x, y, y) = x$ holds.

In the example $(x / y) z = -(-x - y) - z = x + y - z$. So $p(x, x, y) = 2x - y$. For $x = 0$ and $y = 1$ this is $2$, and not $1$. The second rule fails.
:::

In a group one can also begin with $x (y^{-1} z)$, and this is $x (y \backslash z)$. Here it is the other way round. The rule $p(x, x, y) = y$ is the first law. But in the example $0 \cdot (1 \backslash 1) = 0 \cdot 1 = 2$ and not $0$, so $p(x, y, y) = x$ fails. Each of the two is half right.

*Repair it.* Take $x (y \backslash z)$, which does the second rule. For the first rule it gives $x (y \backslash y)$, and this need not be $x$. So put something in the place of $x$ that becomes $x$ after multiplying by $y \backslash y$:

$$p(x, y, z) = \bigl( x / (y \backslash y) \bigr) \cdot (y \backslash z) .$$

:::pause
Check both rules with the four laws.
+++
$p(x, y, y) = \bigl( x / (y \backslash y) \bigr) (y \backslash y) = x$ by the third law.

For $p(x, x, y)$ note that $x (x \backslash x) = x$ by the first law. So $x / (x \backslash x) = x$ by the fourth law. Hence $p(x, x, y) = x (x \backslash y) = y$.
:::

So [in Latin squares with the multiplication and both divisions as operations three corners force the fourth](/atom/alg.corners.eg-latin), without a neutral element and without a law about brackets. But we had to be clever. Must one always be so lucky?

::drills terms

## Ask the free algebra

Now let a class be described by laws, and suppose only that in it three corners always force the fourth. We look for a term, and we have no idea what it looks like.

The trick is to choose the corners so that they know nothing. Take [the free algebra $F$ on two letters $x$ and $y$](/read/dev.alg.laws.free-unique.nothing-equal-without-reason). Its elements are the terms in $x$ and $y$, where two terms count as the same element exactly if their equality is a law of the class. Take the three pairs

$$(x, x), \quad (x, y), \quad (y, y),$$

and let $R$ be [the algebra of pairs that they generate][^values].

[^values]: That is, the smallest one that contains them. It consists of all values of terms at these three pairs. [What terms can reach](/atom/alg.laws.values).

:::pause
Is $(y, x)$ in $R$? And if yes, *why*? What does it mean for an element to lie in $R$?
+++
The three pairs are three corners, and $(y, x)$ is the fourth. So by assumption it lies in $R$.

Everything in $R$ is the value of a term at the three pairs. So there is a term $p$ with
$$\begin{aligned} (y, x) &= p\bigl( (x, x), (x, y), (y, y) \bigr) \\ &= \bigl( p(x, x, y),\ p(x, y, y) \bigr) . \end{aligned}$$
:::

Read the two places separately: $p(x, x, y) = y$ and $p(x, y, y) = x$ in $F$. An equation between the letters of the free algebra is a law of the whole class. So $p$ is the formula. $\blacksquare$

*The corner is there only because a term puts it there. And this term is what we were looking for.*

:::atom alg.corners.rectangles | Three corners force the fourth
For a class of algebras that is described by laws the following are equivalent.

(a) There is a term $p$ with $p(x, y, y) = x$ and $p(x, x, y) = y$ in all members.

(b) In every algebra of pairs with entries from two members three corners force the fourth.

(c) For every member $A$ each algebra of pairs in $A \times A$ that contains all pairs $(a, a)$ is a congruence.

(d) For any two congruences $\alpha$ and $\beta$ on a member $\alpha \circ \beta = \beta \circ \alpha$.
:::

A [*congruence*](/read/dev.alg.structures.quotient.what-one-may-forget) is an equivalence relation that is an algebra of pairs. For the relations $\alpha$ and $\beta$, $\alpha \circ \beta$ means a step of $\alpha$ and then one of $\beta$. That (a) and (d) are equivalent is known as [Mal'cev's condition](/atom/alg.universal.malcev), and a term as in (a) is called a Mal'cev term.

:::pause
[Two congruences make a table](/read/dev.alg.structures.two-factors.three-corners) with rows and columns, and in a group $a b^{-1} c$ stands in the fourth corner. Let now $p$ be a term as in (a). Let $a$ be related to $b$ by $\alpha$, and $b$ to $c$ by $\beta$. Where does $p(a, b, c)$ stand?
+++
Exchange $a$ for the related $b$: by $\alpha$ the element $p(a, b, c)$ is related to $p(b, b, c) = c$. Exchange $c$ for the related $b$: by $\beta$ it is related to $p(a, b, b) = a$. So one gets from $a$ to $c$ by a step of $\beta$ and then one of $\alpha$. This is $\alpha \circ \beta \subseteq \beta \circ \alpha$. The other inclusion is the same with the roles exchanged.
:::

One also says that the congruences *permute*. So this is not special to groups. In a class that is described by laws, all congruences permute exactly if there is such a term.[^back] In the chain $0 < 1 < 2$ with "the smaller" and "the larger" one corner stays empty: one gets from $0$ to $2$ over the classes $\{0, 1\}, \{2\}$ and then $\{0\}, \{1, 2\}$, but not in the other order.

:::pause
Show that (b) implies (c). Let $R$ contain all pairs $(a, a)$. Find rectangles that show that $R$ is symmetric and transitive.
+++
*Symmetric.* Let $(a, b)$ be in $R$. The pairs $(b, b)$, $(a, b)$, $(a, a)$ are three corners: the first two share the second entry, and the last two the first. The fourth is $(b, a)$.

*Transitive.* Let $(a, b)$ and $(b, c)$ be in $R$. The corners $(a, b)$, $(b, b)$, $(b, c)$ give $(a, c)$.
:::

This is useful for a "no". *One single relation shows that there is no formula.* On the lattice $\{0, 1\}$ with the operations "the smaller" and "the larger" the pairs with $a \le b$ are closed under both. They contain $(0, 0)$ and $(1, 1)$, and they are not symmetric. So [lattices have no such term](/atom/alg.universal.malcev), and nobody needs to go through all the terms.

::drills relations

[^back]: *The way back to (a).* Let (c) hold. For congruences $\alpha$ and $\beta$ the pairs of $\alpha \circ \beta$ contain all pairs $(a, a)$. They are closed under the operations: apply the operation also to the elements in the middle. So it is a congruence, and therefore symmetric. Read backwards it is $\beta \circ \alpha$. That is (d). Now let (d) hold, and take the free algebra on $x, y, z$. Let $G$ be the free algebra on $u, v$. Let $\alpha$ relate the elements that have the same image under the homomorphism to $G$ with $x \mapsto u$, $y \mapsto u$, $z \mapsto v$, and $\beta$ those with the same image under $x \mapsto u$, $y \mapsto v$, $z \mapsto v$. By $\alpha$ and then $\beta$ one gets from $x$ over $y$ to $z$. So one gets there by $\beta$ and then $\alpha$ too, over some $p(x, y, z)$. Now $\beta$ relates $x$ and $p(x, y, z)$, so $u = p(u, v, v)$ in $G$. And $\alpha$ relates $p(x, y, z)$ and $z$, so $p(u, u, v) = v$ in $G$. Equations between the letters of $G$ are laws of the class.

## Did we use the laws?

Where did the proof use that the class is described by laws? For every class one can take the terms and count two as one if they agree in all members of the class. If laws describe the class, this algebra of terms belongs to the class, and it is the free algebra. If it lies outside the class, the assumption about corners says nothing about it.

Here is a class where this fails. Take the *finite* Latin squares, with the multiplication as the only operation. A set $R$ of pairs that is closed under multiplication is then closed under both divisions as well, because [in a finite set one gets back by going on][^finite]. So three corners force the fourth.

[^finite]: Let $r$ be in $R$. The map $s \mapsto rs$ sends $R$ to $R$ and never identifies two elements. As $R$ is finite, every element of $R$ is hit. So $r \backslash s$ lies in $R$.

:::pause
But no formula does it. Take the remainders modulo $n$ with addition, for all $n$ at once. What does a term $p(x, y, z)$ look like that uses only $+$? Can it satisfy both rules for all $n$?
+++
It is $\alpha x + \beta y + \gamma z$ with whole numbers $\alpha, \beta, \gamma \ge 0$ that do not depend on $n$. From $p(x, y, y) = x$ with $x = 0$ and $y = 1$ follows that $\beta + \gamma$ is divisible by every $n$. So $\beta + \gamma = 0$, and as neither is negative, $\beta = \gamma = 0$. Then $p(x, x, y)$ does not depend on $y$ at all, and it cannot be $y$.
:::

For each single $n$ there is a formula: $x + (n - 1) y + z$. *But no formula is the right one for all of them.* The finite Latin squares are not described by laws, for a product of infinitely many need not be finite.

## Blocks

So far we have looked at one rectangle at a time. What does a whole algebra of pairs look like if no corner is ever missing?

Take the pairs ($n$ modulo $4$, $n$ modulo $6$) for all integers $n$. There are $12$ of them among $24$ places. If one sorts the rows and the columns, [two full blocks appear][^blocks].

[^blocks]: ![blocks]
  The pairs of $n$ modulo $4$ and $n$ modulo $6$. Above in the usual order, below first the even numbers and then the odd ones.

:::pause
Let $R$ be a set of pairs in which three corners force the fourth. The *row* of $a$ consists of all $b$ with $(a, b)$ in $R$. Show that two rows with a common element are equal.
+++
Let $c$ be in the row of $a$ and in the row of $b$. Let $d$ be in the row of $b$. Then $(a, c)$, $(b, c)$, $(b, d)$ are in $R$, so $(a, d)$ is. So the row of $b$ is contained in that of $a$, and in the same way the other way round.
:::

So the rows fall into classes, the columns too, and one sees blocks. Now let $R$ be an algebra of pairs, and look only at the rows and columns that are not empty. Then one can even calculate with the classes.

:::atom alg.corners.fibre-product | Blocks along a common quotient
Let a class of algebras be described by laws and have the properties above. Let $A$ and $B$ be members, and let $R$ be an algebra of pairs in $A \times B$ such that each element of $A$ and each element of $B$ occurs. Then there are an algebra $C$ and homomorphisms $f : A \to C$ and $g : B \to C$, both onto, such that
$$R = \{ (a, b) : f(a) = g(b) \} .$$
:::

*Why.* Call $b$ and $b'$ in $B$ related if they lie in a common row. This relation is closed under the operations, since $R$ is. It contains all $(b, b)$, since each $b$ occurs. So by (c) it is a congruence $\beta$. Let $C = B/\beta$, and let $g$ send $b$ to its class.

:::pause
What should $f(a)$ be? Show that $f$ makes sense, and that $f(a) = g(b)$ implies that $(a, b)$ is in $R$.
+++
Let $f(a)$ be the class of any $b$ with $(a, b)$ in $R$. There is one, and any two of them lie in the row of $a$, so they are related. As $R$ is closed under the operations, $f$ is a homomorphism. It is onto, since each $b$ occurs.

Let $f(a) = g(b)$. Then there is a $b'$ in the row of $a$ that is related to $b$. So $b'$ and $b$ lie in the row of some $a'$. The rows of $a$ and $a'$ have $b'$ in common, so they are equal. So $b$ is in the row of $a$.
:::

For the clocks $C$ is the clock with two hours: a number modulo $4$ and one modulo $6$ belong together if both are even or both are odd. For groups this is [Goursat's description of the subgroups of a product](/atom/grp.products.goursat). For a subgroup in which not every element of the two groups occurs, one takes for $A$ and $B$ the elements that do.

::drills blocks

:::write whole-proof proof | The formula, with nothing in front of you
Let a class of algebras be described by laws. Suppose that in every algebra of pairs with entries from two members three corners force the fourth. Prove that there is a term $p$ with $p(x, x, y) = y$ and $p(x, y, y) = x$ in all members.
+++ hint
Which three corners know nothing about each other?
+++
Let $F$ be the free algebra of the class on the letters $x$ and $y$. As the class is described by laws, $F$ belongs to it. Let $R$ be the part of $F \times F$ that is generated by $(x, x)$, $(x, y)$ and $(y, y)$. The first two share the first entry, and the last two the second. So they are three corners of a rectangle, and the fourth is $(y, x)$. By assumption $(y, x)$ lies in $R$.

Each element of $R$ is the value of a term at the three generators. So there is a term $p$ with $p\bigl( (x, x), (x, y), (y, y) \bigr) = (y, x)$. In the first place this says $p(x, x, y) = y$, and in the second $p(x, y, y) = x$. These are equations in $F$ between terms in the letters. So they hold as laws in every member.
:::

:::recall guess
This was your guess about the formula:
:::

For a class that is described by laws there must be one, and the free algebra hands it over. If you had doubts, keep the finite Latin squares in mind. There no corner is ever missing, and no formula with the multiplication alone fits all of them.

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- A term with $p(x, y, y) = x$ and $p(x, x, y) = y$ computes the fourth corner. In groups it is $x y^{-1} z$.
- In a class that is described by laws there is such a term as soon as three corners always force the fourth.
- To find a term, ask the free algebra whether a generated part must contain an element.
- To show that there is no term, it is enough to find one relation on a member that contains all pairs $(a, a)$, is closed under the operations and is not symmetric.
- If no corner is missing, an algebra of pairs consists of blocks along a common quotient, provided every element of both sides occurs.
:::

## Problems

::problem x.alg.corners.fourth

:::write only-formula proof | How many formulas are there?
1. Show that for commutative groups, written with addition, $x - y + z$ is the only formula up to its form: every term $p$ with $p(x, y, y) = x$ and $p(x, x, y) = y$ in all commutative groups has the same values as $x - y + z$.
2. Find two such terms for groups that do not always have the same value.
3. Find a formula for the algebras of subsets of a set, with the operations $\cap$, $\cup$ and complement.
+++ hint
For the first part put integers into $\alpha x + \beta y + \gamma z$.
+++ hint
For the third part think of adding modulo $2$ in each place.
+++
1. In a commutative group each term has the form $\alpha x + \beta y + \gamma z$ with integers $\alpha, \beta, \gamma$. In $\mathbb{Z}$ the first rule with $x = 1$, $y = 0$ gives $\alpha = 1$, and with $x = 0$, $y = 1$ it gives $\beta + \gamma = 0$. The second rule with $x = 0$, $y = 1$ gives $\gamma = 1$. So $\beta = -1$.
2. $x y^{-1} z$ and $z y^{-1} x$. For $y = e$ they are $xz$ and $zx$, and these can differ.
3. Let $x + y$ be the set of the elements that lie in exactly one of the two sets, $(x \cap y') \cup (x' \cap y)$, where $'$ is the complement. Take $p(x, y, z) = (x + y) + z$. It consists of the elements that lie in an odd number of the three sets. In $p(x, y, y)$ and in $p(x, x, y)$ the two equal sets do not matter for this. So one gets $x$ and $y$.
:::

:::write ordered-latin proof | An order that everything respects
Let $A$ be a Latin square with its multiplication and its two divisions. Let $\le$ be an order on $A$ such that $a \le b$ and $c \le d$ always imply $ac \le bd$, $a / c \le b / d$ and $a \backslash c \le b \backslash d$.

1. Show that $a \le b$ only holds if $a = b$.
2. The integers with addition have a well-known order. Which of the three conditions fail there?
3. Let $A$ now be finite, and suppose only that $a \le b$ and $c \le d$ imply $ac \le bd$. Show that $a \le b$ still only holds if $a = b$.
+++ hint
The pairs $(a, b)$ with $a \le b$ are an algebra of pairs. Which pairs does it certainly contain?
+++
1. The pairs $(a, b)$ with $a \le b$ form a part $R$ of $A \times A$, and $R$ contains all pairs $(a, a)$. In Latin squares there is a term $p$ as above. So $R$ is a congruence, and in particular it is symmetric. If $a \le b$, then $b \le a$, and so $a = b$.
2. Both divisions fail. Here $a / c = a - c$. From $0 \le 0$ and $0 \le 1$ would follow $0 - 0 \le 0 - 1$, which is false. And $a \backslash c = c - a$: from $0 \le 1$ and $0 \le 0$ would follow $0 - 0 \le 0 - 1$.
3. Now $R$ is finite and closed under multiplication. For $r$ in $R$ the map $s \mapsto rs$ from $R$ to $R$ is injective, because one can cancel in both places. As $R$ is finite, it is onto, so $r \backslash s$ lies in $R$ for all $s$ in $R$. In the same way $s / r$ does. So $R$ is closed under the divisions, and the first part applies.
:::
