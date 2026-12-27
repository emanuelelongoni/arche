---
id: dev.grp.sections.cocycle.square-roots
title: What does a section fail by?
status: draft
commission: the reading "what-section-fail-by" of the inquiry "cocycle" in docs/proposals/levels, asked for in issue 1582
checks: dev.grp.sections.cocycle.square-roots/checks/
mathematics: dev.grp.sections.cocycle.square-roots/mathematics.yaml
raised: 2026-12-27
assumes:
  - {atom: grp.extensions.section, capability: apply}
  - {atom: grp.cosets.quotient-group, capability: apply}
  - {atom: grp.homs.conjugation-automorphism, capability: apply}
---

Every complex number of absolute value $1$ has two square roots, and they are opposite to each other. Let us choose one of them for each number. [Halve the angle][^halve]: the number $x$ with the angle $\theta$, measured in degrees with $-180 < \theta \le 180$, gets the root with the angle $\theta/2$. Call this root $s(x)$.

[^halve]: ![halve]
  The outer dots are $1$ and three other numbers. The inner circle is the same circle, drawn smaller, with the chosen roots of the three. All chosen roots lie in the right half, or at $i$ on its edge.

Is the root of a product the product of the roots? Take the angles $40$ and $60$. The product has the angle $100$ and the root $50$, and $20 + 30 = 50$. It works for all numbers that lie less than $90$ degrees away from $1$, since their angles add up to more than $-180$ and less than $180$. Now take $-1$ twice. Its root is $i$, and $i \cdot i = -1$. But $(-1)(-1) = 1$, and the root of $1$ is $1$.

:::write guess line
The two results differ by a sign. Is it our choice? Which roots would you choose instead?
:::

## Moving the mistake

The root of a product comes out wrong exactly when the two angles add up to [more than $180$, or to $-180$ or less][^square]. Then one has to subtract or add $360$ to get the angle of the product. Half of $360$ is $180$, and so the sign is wrong. The jump at $-1$ seems to be the culprit. So let us have it somewhere else.

[^square]: ![square]
  Across, the angle of $x$, and upwards the angle of $y$. In the two shaded corners $s(x)\,s(y) = -s(xy)$. The dashed edge does not belong to its corner, the other slanted edge does. The full dot is the pair $40$, $60$, and the hollow one is $(-1, -1)$.

:::pause
Measure the angles from $0$ up to $360$, without $360$ itself, and halve again. Now the jump is at $1$. Does $(-1)(-1)$ come out right? And what happens to numbers near $1$?
+++
The root of $-1$ is still $i$, and $i \cdot i = -1$ is still not the root of $1$. In addition there is a new mistake near $1$: the number with the angle $350$ now has the root with the angle $175$. The square of this number has the angle $340$, for which the root $170$ is chosen. But $175 + 175 = 350$, which is the opposite point.
:::

This was no improvement. In fact no choice will do. Whatever you choose, the root of $-1$ is $i$ or $-i$. Both have the square $-1$. Suppose that $s$ respected products. From $1 \cdot 1 = 1$ we would get $s(1)\,s(1) = s(1)$, so $s(1) = 1$. From $(-1)(-1) = 1$ we would get $s(-1)\,s(-1) = s(1) = 1$. But it is $-1$.

::drills fourth-roots

With the first choice all is well near $1$, and yet the whole cannot be repaired. Is every wrong product such a bad sign? Look at [a dial][^dial] with ten positions, $0$ to $9$, where one adds modulo $10$. Forget everything about a position except whether it is even or odd. For *even* we choose the position $0$, and for *odd* the position $3$. Two odd positions add up to an even one. But $3 + 3 = 6$, and not $0$. So this choice is wrong as well. Here, however, we simply chose badly. With $5$ for *odd* we get $5 + 5 = 0$, and all is right.

[^dial]: ![dial]
  The even positions are full, the odd ones hollow. The arrows lead from $3$ and from $5$ to their doubles.

So it is not enough to know that something is wrong. We have to know by how much, and what another choice would do to it.

## The size of the error

In both examples there is a group $G$, a normal subgroup $A$ and the quotient $Q = G/A$, and we choose an element in each coset.

:::note
*A section* $s$ of the projection $G \to Q$ chooses from each coset $x$ an element $s(x)$. It respects products exactly if the chosen elements [form a subgroup](/read/dev.grp.products.complement.homomorphic-section). On the circle, $x$ is a number, and the coset over $x$ consists of its two roots. So $A = \lbrace 1, -1 \rbrace$. On the dial $A = \lbrace 0, 2, 4, 6, 8 \rbrace$, and $Q$ has the two elements *even* and *odd*.
:::

Both $s(x)\,s(y)$ and $s(xy)$ lie in the coset $xy$. So they differ by an element of $A$. This element is the error:

$$f(x, y) = s(x)\,s(y)\,s(xy)^{-1} .$$

In other words, $s(x)\,s(y) = f(x, y)\,s(xy)$.

:::aloud
$s(x)\,s(y)\,s(xy)^{-1}$ | s of x times s of y times the inverse of s of x y
$f(x, y)$ | f of x, y, the error at x and y
$Q = G/A$ | Q is G modulo A
:::

We always choose $s(e) = e$. Then $f(e, y) = f(x, e) = e$. All errors together form a table with a row and a column for each element of $Q$. From now on let $A$ be *abelian*, and let us write $+$ in $A$ and $0$ for its neutral element. In $G$ we go on writing products.

::drills tables

Now choose anew. Any other section is $s'(x) = c(x)\,s(x)$ with elements $c(x)$ of $A$, and $c(e) = 0$ if we want $s'(e) = e$. (The coset over $x$ is [a set without a marked point](/read/dev.grp.actions.torsor.points-without-origin), on which $A$ acts.) The new error comes from

$$s'(x)\,s'(y) = c(x)\,s(x)\,c(y)\,s(y) .$$

We would like to have $c(x)$ and $c(y)$ together on the left. But $s(x)$ stands between them. If we move $c(y)$ past it, we get $s(x)\,c(y)\,s(x)^{-1}$ in its place.

What is this element? It lies in $A$, because $A$ is normal. Does it depend on which element of the coset $x$ was chosen?

::drills abelian

In our case $A$ is abelian. Another element of the coset $x$ is $b\,s(x)$ with $b$ in $A$, and in $b\,\big(s(x)\,a\,s(x)^{-1}\big)\,b^{-1}$ the outer factors cancel. So the choice does not matter, and we may write $x \cdot a$ for $s(x)\,a\,s(x)^{-1}$, whatever the section. In this way $Q$ acts on $A$ by automorphisms: $x \cdot (a + b) = x \cdot a + x \cdot b$ and $x \cdot (y \cdot a) = (xy) \cdot a$, and $e \cdot a = a$. The second holds because $s(x)\,s(y)$ is as good an element of the coset $xy$ as $s(xy)$.

:::note
*Without "abelian".* If $G$ is [put together from $A$ and a complement](/read/dev.grp.products.semidirect.conjugation-twist), then $s(x)$ can be taken in the complement, and one gets an action for any $A$. Here there may be no complement, and if $A$ is not abelian, another $s(x)$ can act in another way.
:::

With this we can finish. In front of $s(x)\,s(y) = f(x, y)\,s(xy)$ we have collected $c(x)$ and $x \cdot c(y)$. So $s'(x)\,s'(y)$ is $s(xy)$ with $c(x) + x \cdot c(y) + f(x, y)$ in front. Now compare with $s'(xy)$, which is $s(xy)$ with $c(xy)$ in front.

:::atom grp.sections.change | What another choice does
Let $A$ be an abelian normal subgroup of $G$ and $Q = G/A$. Let $s$ be a section with $s(e) = e$ and the errors $f$. If $s'(x) = c(x)\,s(x)$ with $c(e) = 0$, then $s'$ has the errors
$$\begin{aligned} f'(x, y) = {}& f(x, y) \\ & + c(x) + x \cdot c(y) - c(xy) . \end{aligned}$$
Every section $s'$ with $s'(e) = e$ arises from exactly one such $c$.
:::

:::pause
Use this for the two examples. Why can the error at $(-1, -1)$ on the circle not be changed, while on the dial the one error can be made $0$?
+++
In both groups the products do not depend on the order, so $x \cdot a = a$. For $x = y$ with $x^2 = e$ the change is $c(x) + c(x) - c(e)$, that is, twice $c(x)$. On the circle $c(-1)$ is $1$ or $-1$, and the square of both is $1$. So nothing changes. On the dial $c$ can be any even position. To the error $6$ one adds twice $c$, and $6 + 2 + 2 = 10$, which is $0$. This is the step from $3$ to $5$.
:::

::live grp-cosets/errors show=table

::drills change

:::recall guess
Did you blame the choice? On the dial you would have been right.
:::

## A table that has to fit

We know how a table of errors changes. Which tables can occur at all? May one write any elements of $A$ into the cells?

Here is one with an action that is not trivial. Take the maps $z \mapsto az + b$ of the remainders modulo $7$, where $a$ is $1$, $2$ or $4$. A product means: first the right map, then the left one. The shifts $z \mapsto z + b$ form the subgroup $A$, and the quotient is $\lbrace 1, 2, 4 \rbrace$ with multiplication modulo $7$, because one only looks at $a$. Choose
$$\begin{aligned} s(1)&\colon z \mapsto z \\ s(2)&\colon z \mapsto 2z + 1 \\ s(4)&\colon z \mapsto 4z \end{aligned}$$

::drills mod-seven

One finds $f(2, 2) = 3$, $f(2, 4) = 1$, $f(4, 2) = 4$ and $f(4, 4) = 6$. The action is multiplication: moving the shift by $b$ past $s(x)$ turns it into the shift by $xb$.

Could the number $3$ be another one, if the rest stays as it is? Change it, and nothing seems to stop you. But there is a rule that the table has to obey, and it comes from the group. In a group $\big(s(x)\,s(y)\big)\,s(z) = s(x)\,\big(s(y)\,s(z)\big)$. Bring both sides to the form *element of $A$* times $s(xyz)$.

:::write brackets short
What do the two sides give? Compare them.
+++
On the left, $s(x)\,s(y)\,s(z) = f(x, y)\,s(xy)\,s(z)$, and this is $f(x, y) + f(xy, z)$, times $s(xyz)$.

On the right, $s(x)\,f(y, z)\,s(yz)$. The error $f(y, z)$ has to pass $s(x)$ and becomes $x \cdot f(y, z)$. Then $s(x)\,s(yz)$ leaves $f(x, yz)$. Together this is $x \cdot f(y, z) + f(x, yz)$, times $s(xyz)$.
:::

:::atom grp.sections.cocycle | The equation of the errors
Let $A$ be an abelian normal subgroup of $G$ and $Q = G/A$, and let $s$ be a section with $s(e) = e$. For all $x, y, z$ in $Q$ its errors satisfy
$$\begin{aligned} & x \cdot f(y, z) + f(x, yz) \\ {}={} & f(x, y) + f(xy, z) . \end{aligned}$$
:::

A table with $f(e, y) = f(x, e) = 0$ that satisfies [this equation][^brackets] is called a *cocycle*, or more exactly a *normalised $2$-cocycle*. We have shown that the errors form one. Whether every cocycle comes from a group is the next question. In the table modulo $7$ take $x = y = z = 2$. The left side is $2 \cdot f(2, 2) + f(2, 4) = 2 \cdot 3 + 1 = 0$, and the right side is $f(2, 2) + f(4, 2) = 3 + 4 = 0$. If somebody writes $k$ for the $3$, then $2k + 1 = k + 4$ is needed, and only $k = 3$ satisfies this.

[^brackets]: ![brackets]
  Two ways from three representatives to one. Each step leaves an error, and one of the errors has to pass $s(x)$.

::live grp-cosets/errors show=equation groups=maps,z10,z4

::drills equation

You have known one such table since your first years at school. Write each remainder modulo $100$ with two digits, and forget the first one. For the last digit $x$ choose the number $x$ itself. Then $7 + 8 = 15$, and the choice for the last digit $5$ is $5$. So the error is $10$. This is the ten that one carries. In a sum of three digits one carries the same amount in all, whichever two one adds first, and this is our equation. (Whoever carries [without end](/read/dev.nt.digits.expansion.digits-to-the-left) gets new numbers.)

## Without a jump

This part needs continuous functions; one can also pass over it. So far our choices jumped. Is there at least a choice without jumps, even if it does not respect products?

There is none, and the reason is the product again. Suppose that $r$ is a continuous choice, with $r(1) = 1$; otherwise take $-r$. Follow the error of a number with itself: for the number $x_\theta$ with the angle $\theta$ let $g(\theta) = r(x_\theta)^2 / r(x_\theta^2)$, for $\theta$ from $0$ to $180$. It is always $1$ or $-1$, and it is continuous. By the intermediate value theorem it cannot go from one to the other without passing $0$. So it is always the same. At the beginning it is $1$. At the end it is $r(-1)^2 / r(1) = -1$. This is a contradiction.

So this time it matters that the only possible errors are $1$ and $-1$. An error cannot creep in little by little. A choice that begins without an error and never jumps would have to remain without one.

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- When a choice fails to respect a structure, do not throw it away. Write down by how much it fails, for each pair.
- Before you mend an error, ask what other choices can do to it. An error that every choice shares belongs to the group and not to you.
- If a table was made from products, bracket three factors in two ways. This gives an equation that the table has to satisfy.
- To move something past a factor, conjugate it. This is where the action of $Q$ on $A$ comes from.
:::

:::write whole-proof proof | The equation, from memory
Let $A$ be an abelian normal subgroup of $G$, and choose an element $s(x)$ in each coset $x$ of $A$, with $s(e) = e$. Define the error $f(x, y)$ and the action of $Q = G/A$ on $A$, show that the action does not depend on the choice, and derive the equation that $f$ satisfies.
+++ hint
Write $s(x)\,s(y) = f(x, y)\,s(xy)$, and work with this form.
+++ hint
Which factor has to pass which one, if the bracket is on the right?
+++
Since $s(x)\,s(y)$ and $s(xy)$ lie in the same coset, there is exactly one $f(x, y)$ in $A$ with $s(x)\,s(y) = f(x, y)\,s(xy)$. Let $x \cdot a = s(x)\,a\,s(x)^{-1}$. This lies in $A$, because $A$ is normal. Any other element of the coset $x$ is $b\,s(x)$ with $b \in A$, and it gives $b\,(x \cdot a)\,b^{-1} = x \cdot a$, because $A$ is abelian. In particular $s(x)\,s(y)$ and $s(xy)$ give the same, so $x \cdot (y \cdot a) = (xy) \cdot a$. Since $s(e) = e$, also $e \cdot a = a$. And conjugation respects products in $A$, so $x \cdot (a + b) = x \cdot a + x \cdot b$.

Now $\big(s(x)\,s(y)\big)\,s(z) = f(x, y)\,s(xy)\,s(z) = f(x, y)\,f(xy, z)\,s(xyz)$. On the other hand $s(x)\,\big(s(y)\,s(z)\big) = s(x)\,f(y, z)\,s(yz) = (x \cdot f(y, z))\,s(x)\,s(yz) = (x \cdot f(y, z))\,f(x, yz)\,s(xyz)$. The two are equal. Cancel $s(xyz)$ on the right, and write $+$ in $A$:
$$f(x, y) + f(xy, z) = x \cdot f(y, z) + f(x, yz) .$$
:::

## Problems

A *$Q$-module* is an abelian group $A$ on which $Q$ acts by automorphisms. The table of errors is often called the *factor set* of the section. In the first problem $C^1(Q, A)$ stands for all functions $c$ from $Q$ to $A$ with $c(e) = 0$, and $dc$ for the table $c(x) + x \cdot c(y) - c(xy)$; the errors of $s$ are called $f_s$, and $t^2$ is the element $\bar 2$. Its solution says at the end what the sum in (d) will mean later; here the numbers are enough.

::problem x.grp.extensions.factor-sets.01

::problem x.grp.extensions.factor-sets.11
