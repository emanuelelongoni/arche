---
id: dev.grp.cosets.index-two.one-other-coset
title: Why is a subgroup of index two normal?
status: draft
commission: index-two in docs/proposals/levels/designs/index.yaml
purpose: >-
  For a reader who knows left and right cosets: why two cosets leave no choice, how a subgroup of index two sorts the
  elements into even and odd ones, and what follows for squares, for other subgroups and for a second such subgroup.
raised: 2026-12-27
mathematics-changed: no
assumes:
  - {atom: grp.cosets.left-cosets-partition, capability: apply}
  - {atom: grp.cosets.coset-equality, capability: apply}
  - {atom: grp.cosets.lagrange, capability: apply}
mathematics: dev.grp.cosets.index-two.one-other-coset/mathematics.yaml
---

Take a square card, white on one side and dark on the other. It can be put back into its place in eight ways. In four of them the white side is up, as it was, and in the other four the card has been [turned over][^card].

[^card]: ![card]
  Four ways with the same side up as before, four with the card turned over, shown shaded. The dot marks one corner of the card.

Turn it over twice, in whatever way, and the white side is up again. Turn it over once and rotate it as you like, before or after, and the dark side is up. So "up" and "down" combine like even and odd numbers under addition.

The same happens for the permutations of finitely many things, if there are at least two, where half are even and half are odd, and for real numbers other than $0$ under multiplication, where one half is positive. Is this an accident, or does every subgroup with just two cosets behave like this?

:::write guess short | A guess
In each of the three examples the elements of one kind form a subgroup, and those of the other kind are the rest. Let $H$ be any subgroup with exactly two left cosets. Which rules for products do you expect? And what do you expect for a subgroup with three cosets?
:::

## No choice

Let $H$ be a subgroup of $G$ with only two left cosets, $[G : H] = 2$. The group $G$ may be infinite.

One of the cosets is $H$. Together they fill $G$ and do not overlap. So the other one is everything else, the set $G \setminus H$.

:::pause
How many right cosets are there, and what are they?
+++
Taking inverses turns the left coset $gH$ into the right coset $Hg^{-1}$, so there are two of them as well. One is $H$, and the other is everything else.
:::

So for an element $a$ outside $H$ both $aH$ and $Ha$ are $G \setminus H$, and for $a$ in $H$ both are $H$. Always $aH = Ha$.

:::atom grp.cosets.index-two-normal | Index two
Let $H$ be a subgroup of index $2$ in $G$. Then $aH = Ha$ for every $a$ in $G$, so $gHg^{-1} = H$ for every $g$. The two cosets are $H$ and $G \setminus H$.
:::

A subgroup with $gHg^{-1} = H$ for all $g$ is called *normal*. Here it is normal because there is nothing to choose: only one place is left for the other coset.

:::pause
Try the same with three cosets. Where does the argument stop?
+++
If $a$ is outside $H$, then $aH$ and $Ha$ both lie in $G \setminus H$. But $G \setminus H$ now consists of two left cosets, and also of two right cosets. Nothing says that it is [cut in the same way][^cuts] both times.
:::

[^cuts]: ![cuts]
  On the left index two. On the right index three, for $H = \lbrace e, (1\,2) \rbrace$ in $S_3$. The full line divides the rest into left cosets, the broken line into right cosets.

So we cannot expect normality for three cosets.

*A subgroup of prime index is normal.* This is false, and the first case after $2$ shows it.

:::atom grp.actions.false-prime-index-is-normal.witness | Index three
In $S_3$ the subgroup $H = \lbrace e, (1\,2) \rbrace$ has index $3$. But $(1\,3)H(1\,3)^{-1} = \lbrace e, (2\,3) \rbrace$, which is not $H$.
:::

::drills left-is-right

## Even and odd

Call an element *even* if it lies in $H$ and *odd* if it does not. We have seen that all odd elements together are one coset.

:::atom grp.cosets.index-two-parity | The rule of signs
Let $H$ have index $2$ in $G$. Then $ab$ lies in $H$ exactly when $a$ and $b$ are both in $H$ or both outside.

So a product of any number of factors lies in $H$ exactly when an even number of the factors lie outside $H$.
:::

:::pause
The case of two odd elements is the only one that does not follow at once from $H$ being a subgroup. Prove it.
+++
Let $a$ and $b$ lie outside $H$. Then $a^{-1}$ lies outside $H$ too. So $a^{-1}$ and $b$ lie in the same left coset, $G \setminus H$, and this says that $(a^{-1})^{-1}b = ab$ lies in $H$.
:::

In other words, the map that sends $H$ to $1$ and all the rest to $-1$ respects products. And any map from $G$ onto $\lbrace 1, -1 \rbrace$ that respects products arises like this. The elements that it sends to $1$ form a subgroup $H$. The others form one coset of it: if $a$ and $b$ both go to $-1$, then $a^{-1}b$ goes to $1$. And if $h$ goes to $1$, then $ah$ goes to $-1$ with $a$.

:::atom grp.cosets.eg-standard-index-two | Signs in many groups
Each of these subgroups consists of the elements that a map onto $\lbrace 1, -1 \rbrace$ sends to $1$, and the map respects products. So it has index $2$, and it is normal.

- $A_n$ in $S_n$ for $n \ge 2$, by the [sign of a permutation](/read/dev.grp.permutations.sign.twenty-five-exchanges).
- The rotations among the $2n$ symmetries of a regular $n$-gon with $n \ge 3$, by whether the polygon is turned over.
- The matrices with positive determinant among all invertible real $n \times n$ matrices, for $n \ge 1$, by the sign of the determinant.
- The even integers in $\mathbb{Z}$, by $k \mapsto (-1)^k$.
:::

We can also go the other way. Of the $2n$ symmetries of a polygon $n$ are rotations, so the rotations have index $2$. Hence two reflections, one after the other, always give a rotation. To know this, it was enough to count and to use the rule of signs.

:::recall guess
Compare this with the rule of signs. For three cosets we have seen only that left and right may differ. More will follow.
:::

::drills signs

## Squares

Multiply an element with itself. Both factors are even or both are odd, so the result is even. With elements of odd order there is a similar argument, and with products $aba^{-1}b^{-1}$ as well, because $a$ and $a^{-1}$ are both even or both odd.

:::atom grp.cosets.index-two-contains-squares | What must lie in $H$
Let $H$ have index $2$ in $G$. Then $H$ contains

- every square $g^2$,
- every element of finite odd order,
- every product $aba^{-1}b^{-1}$.
:::

:::pause
Why every element of odd order?
+++
Let $g^k = e$ with $k$ odd. Then $g = g \cdot g^k = g^{k+1}$, and $k + 1$ is even. So $g$ is the square of $g^{(k+1)/2}$.

One can also count signs. If $g$ were odd, then $g^k$ would be a product of an odd number of odd factors, and so odd. But $e$ is even.
:::

(So an element of odd order is always even in our sense.)

::proofs square-and-signs

If more than half of the elements of a finite group are squares, there is no room for a subgroup of index $2$.

:::pause no
Has the group of all rotations of the plane about one point a subgroup of index $2$?
+++
Each rotation is the square of the rotation by half the angle. So a subgroup of index $2$ would contain everything.
:::

Can we turn this round? *A proper subgroup that contains all squares has index $2$.* This is false.

:::atom grp.cosets.false-contains-squares-means-index-two.witness | All squares, and index four
In $V = \lbrace e, a, b, ab \rbrace$ with $a^2 = b^2 = e$ and $ab = ba$ every square is $e$. So $\lbrace e \rbrace$ contains all squares. Its index is $4$.
:::

::drills squares

## Half or all

What does a subgroup $K$ of $G$ see of the division into even and odd? In $S_5$ take [the six powers][^half] of $(1\,2\,3)(4\,5)$. Three are even and three are odd. Among the powers of $(1\,2\,3\,4\,5)$ all five are even. It never happens that a third are odd.

[^half]: ![half]
  The powers of $(1\,2\,3)(4\,5)$ and of $(1\,2\,3\,4\,5)$. Each step is one more factor. A dark dot is an even permutation, a hollow dot an odd one.

:::atom grp.cosets.index-two-meets-subgroup | Half of $K$, or all of it
Let $H$ have index $2$ in $G$, and let $K$ be any subgroup of $G$. Then either $K$ lies in $H$, or $K \cap H$ has index $2$ in $K$.
:::

:::pause
Prove it with the map to $\lbrace 1, -1 \rbrace$.
+++
Apply the map only to elements of $K$. It still respects products. The elements that go to $1$ are those of $K \cap H$.

Either all of $K$ goes to $1$, and then $K$ lies in $H$. Or $-1$ occurs too, and then we have a map from $K$ onto $\lbrace 1, -1 \rbrace$. So $K \cap H$ has index $2$ in $K$.
:::

If $K$ is finite, exactly half of its elements lie in $H$, or all of them. So a subgroup of $S_n$ that contains one odd permutation has as many odd ones as even ones.

This too is special to the index two. *If $H$ has index $3$, then $K$ lies in $H$ or $K \cap H$ has index $3$ in $K$.* This is false.

:::atom grp.cosets.false-index-three-meets-subgroup.witness | A half where a third was expected
In $S_3$ let $H = \lbrace e, (1\,2) \rbrace$ and $K = \lbrace e, (1\,3) \rbrace$. Then $H$ has index $3$ in $S_3$, but $K \cap H = \lbrace e \rbrace$ has index $2$ in $K$.
:::

::drills half-or-all

::live grp-cosets/half

## Two such subgroups give a third

Suppose that there are two different ways to call elements even or odd, by $H$ and by $K$. Multiply the two signs. The product of the signs again respects products. So there is a third way.

:::atom grp.cosets.two-subgroups-of-index-two | A third subgroup
Let $H \neq K$ have index $2$ in $G$. Then $H \cap K$ has index $4$. The elements that lie [in both or in neither][^third] form a subgroup $L$ of index $2$, different from $H$ and from $K$.
:::

[^third]: ![third]
  The rows are $H$ and the rest, the columns $K$ and the rest. The filled part is $L$.

:::pause
Why does the product of the two signs take the value $-1$, why has $H \cap K$ index $4$, and why is $L$ neither $H$ nor $K$?
+++
If the product were always $1$, the two signs would agree everywhere, and $H = K$.

For the index of $H \cap K$, first see that $K$ does not lie in $H$. If it did, $H$ would contain an element $h$ outside $K$, and so both cosets $K$ and $hK$. Then $H$ would be all of $G$. In the same way $H$ does not lie in $K$. So there are an element $x$ of $H$ outside $K$ and an element $y$ of $K$ outside $H$. Their product $xy$ lies outside both, and $e$ lies in both. So all four pairs of signs occur. Two elements $u$ and $v$ have the same pair of signs exactly when $u^{-1}v$ lies in $H$ and in $K$. So there are four cosets of $H \cap K$.

If $L$ were $H$, then the sign of $K$ would be the product of the sign of $L$ and that of $H$, which is $1$ everywhere. But the elements outside $K$ have the sign $-1$ for $K$. In the same way $L$ is not $K$.
:::

::drills two-signs

We see that [no group has exactly two][^elsewhere] subgroups of index $2$. Among the symmetries of the square there are three.

[^elsewhere]: More is true. If the number is finite, it is $0, 1, 3, 7, 15, \dots$, always $2^d - 1$. Divide by the subgroup that all squares generate. What is left is a vector space over the field with two elements, and [one equation cuts out each such subgroup](/read/dev.lin.dual.annihilator.equations-of-a-subspace).

:::atom grp.cosets.eg-index-two-in-v4-d4-q8 | Three questions about a square
Let $r$ be the quarter turn of a square, and let $s$ be the reflection in a diagonal. Among the eight symmetries these are subgroups of index $2$, and there are no others:

$$\begin{aligned} &\lbrace e, r, r^2, r^3 \rbrace, \\ &\lbrace e, r^2, s, r^2s \rbrace, \\ &\lbrace e, r^2, rs, r^3s \rbrace . \end{aligned}$$

Any two of them meet in $\lbrace e, r^2 \rbrace$.
:::

That there are no others is part of a problem below.

:::pause
The first subgroup asks whether the card has been turned over. What do the other two ask? The two diagonals of the square may help, and the two lines through the middles of its sides.
+++
The second consists of the symmetries that send each diagonal to itself, and the others exchange [the two diagonals][^questions]. The third does the same for the two middle lines.
:::

[^questions]: ![questions]
  What each subgroup looks at: the side that is up, the two diagonals, the two middle lines.

## What to take with you

- If there are only two parts and one is known, so is the other. Look for this when something is divided in two.
- A subgroup of index two is the same as a map onto $\lbrace 1, -1 \rbrace$ that respects products. Signs can be restricted to a subgroup, and multiplied.
- To show that there is no subgroup of index two, look for squares and for elements of odd order.
- For each of these facts ask what happens at three. That shows what was special about two.

:::write whole-proof proof | Two proofs from memory
Let $H$ be a subgroup of index $2$ in a group $G$, which may be infinite.

(a) Prove that $aH = Ha$ for every $a$ in $G$.

(b) Prove that $g^2$ lies in $H$ for every $g$ in $G$.
+++ hint
In (a) say what the other coset is, on the left and on the right. In (b) suppose that $g$ lies outside $H$, and ask in which left coset $g^{-1}$ lies.
+++
(a) If $a$ lies in $H$, then $aH = H = Ha$. Let $a$ lie outside $H$. There are two left cosets. One is $H$, the other is $aH$, and together they fill $G$ without overlap. So $aH = G \setminus H$. Taking inverses turns left cosets into right cosets, so there are two right cosets as well, namely $H$ and $Ha$. So $Ha = G \setminus H = aH$.

(b) If $g$ lies in $H$, then so does $g^2$. Let $g$ lie outside $H$. Then $g^{-1}$ lies outside $H$ too, for $H$ contains the inverses of its elements. So $g$ and $g^{-1}$ both lie in the left coset $G \setminus H$. Two elements $x$ and $y$ of one left coset satisfy $x^{-1}y \in H$. With $x = g^{-1}$ and $y = g$ this says $g^2 \in H$.
:::

## Problems

::problem x.grp.cosets.index-two.01

::problem x.grp.cosets.index-two.03

::problem x.grp.cosets.index-two.05

For the last problem you may use that every even permutation is a product of cycles of length $3$.

::problem x.grp.cosets.index-two.12
