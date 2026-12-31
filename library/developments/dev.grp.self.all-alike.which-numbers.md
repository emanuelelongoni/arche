---
id: dev.grp.self.all-alike.which-numbers
title: What if all elements except the identity are alike?
status: draft
commission: the reading "when-no-two-elements-differ" of the inquiry "aut" in docs/proposals/levels
mathematics: dev.grp.self.all-alike.which-numbers/mathematics.yaml
assumes: []
raised: 2026-12-29
mathematics-changed: yes
---

Call two elements of a group *alike* if some symmetry of the group, that is, some automorphism, carries the one to the other.

In $V_4$ the three elements $a$, $b$, $c$ are alike. In $C_5$ the elements $1, 2, 3, 4$ are alike as well, because $x \mapsto 2x$ is a symmetry, and it leads from $1$ to $2$ to $4$ to $3$.

Among the groups with eight elements there is one in which all elements except the identity are alike. Among those with nine there is one, too.

:::write guess line
Try to find such a group with $6$ elements, or with $10$, or with $12$. Which numbers are possible?
:::

## Beads

Being alike divides a group into parts. For each group [draw one bead for each part][^beads], with the number of its elements.

[^beads]: ![beads]
  Five groups and the elements that are alike in them. The identity is always alone.

| group | beads |
|---|---|
| $V_4$ | $1 + 3$ |
| $C_5$ | $1 + 4$ |
| $C_6$ | $1 + 1 + 2 + 2$ |
| $S_3$ | $1 + 2 + 3$ |
| $C_2 \times C_2 \times C_2$ | $1 + 7$ |
| [the quaternion group](/read/dev.grp.zoo.q8-automorphisms.names-on-a-cube) | $1 + 1 + 6$ |
| $A_5$ | $1 + 15 + 20 + 24$ |

The identity is alike only to itself, because every symmetry leaves it alone. So there are at least two beads if the group is not trivial. *For which finite groups are there exactly two?*

How does one find such rows? In $C_6$ the symmetry $x \mapsto -x$ exchanges the two elements of order six, and also the two of order three. In $S_3$ conjugations lead from each exchange to each other one, and from one turn to the other. In $A_5$ conjugation by *any* element of $S_5$ is a symmetry, for it carries even permutations to even ones. Two permutations with cycles of the same lengths can be carried to each other in this way. So the $15$ products of two disjoint exchanges, the $20$ three-cycles and the $24$ five-cycles are one bead each. They are three different beads, because the orders are $2$, $3$ and $5$.

::live grp-aut/beads

:::write own short | Beads for a group of your own
Take a finite group with more than two beads that is not among these, for example $C_4$. Name two elements *other than the identity* that are certainly not alike, and say what tells them apart.
:::

:::pause
Why are there more than two beads for every group with six elements?
+++
Two divides $6$ and three divides $6$. By [Cauchy's theorem](/read/dev.grp.actions.cauchy.rotating-tuples) there is an element of order two and one of order three. A symmetry keeps orders, so they are not alike.
:::

The same works for $10$ and for $12$, and for every number that two different primes divide. So if a finite group has exactly two beads, its number of elements is a power $p^n$ of a prime number $p$, with $n \ge 1$. By Cauchy's theorem it has an element of order $p$. All elements other than $e$ are alike, so all of them have the order $p$.

::drills count-beads

## Is the order enough?

Now it seems that we are finished. All elements except $e$ have the order $p$. Is the group then not $C_p \times \dots \times C_p$?

For $p = 2$ this is right. If $x^2 = e$ for all $x$, [the group is commutative](/read/dev.grp.foundations.exponent-two-abelian.which-rules). But for $p = 3$ there is a group with $27$ elements in which $x^3 = e$ for all $x$, and *it is not commutative*. Its elements are the matrices
$$\begin{pmatrix} 1 & x & z \\ 0 & 1 & y \\ 0 & 0 & 1 \end{pmatrix}$$
with entries modulo $3$. Call this matrix $U(x, y, z)$. Multiplying gives
$$U(x, y, z)\,U(u, v, w) = U(x + u,\ y + v,\ z + w + xv) .$$
So $U(x, y, z)^3 = U(3x,\ 3y,\ 3z + 3xy)$, and this is the identity. And two of the matrices commute exactly if $xv = uy$.

So equal orders do not make the elements alike. Here, too, some elements can be told from the others. How?

:::pause
Find a property that some of the $26$ elements other than $e$ have and others do not, and that is kept by every symmetry.
+++
To commute with everything. If $U(x, y, z)$ commutes with $U(0, 1, 0)$, then $x = 0$, and if it commutes with $U(1, 0, 0)$, then $y = 0$. The matrices with $x = y = 0$ commute with all. There are three of them, with $e$. The others do not.
:::

And this turns our wrong step into the proof. *No symmetry leads [out of the centre](/read/dev.grp.homs.characteristic-in-normal.without-pointing).* In a group with $p^n$ elements, $n \ge 1$, [the centre is never trivial](/read/dev.grp.actions.class-equation.conjugating-itself). So it contains some $z \ne e$. If all elements other than $e$ are alike, then each of them is the image of $z$, and each lies in the centre. So the group is commutative.

:::atom grp.self.all-alike | All alike
Let $G$ be a finite group with more than one element. Any two elements other than $e$ are alike exactly if $G$ is a product of copies of $C_p$ for one prime number $p$.
:::

What is left of the proof? The group is commutative, and with a plus sign we have $px = 0$ for all $x$. So one can multiply elements by the numbers modulo $p$, and the group is a vector space over the field with $p$ elements. It has a basis, and so it is $C_p^n$.

And in $C_p^n$ all elements other than $0$ are indeed alike. Let $x$ and $y$ be two of them. Each vector other than $0$ [is part of a basis](/atom/grp.order.basis-exists). So take a basis that begins with $x$ and another that begins with $y$. The linear map that carries the first to the second is a symmetry, and it carries $x$ to $y$.

:::recall own
These were your two elements. The theorem says that such a pair, with both elements different from the identity, exists in every finite group with more than one element that is not a product of copies of one $C_p$. Did the order tell them apart, or the centre, or something else?
:::

So a finite group with exactly two beads has $p^n$ elements, with $p$ prime and $n \ge 1$, and each of these numbers occurs: $2, 3, 4, 5, 7, 8, 9, 11, 13, 16, \dots$ The question at the beginning also allows $1$, for in the trivial group there is nothing to compare.

:::write whole-proof proof | The proof in order
Let $G$ be a finite group with more than one element, in which any two elements other than $e$ are alike. Show that $G$ is isomorphic to $C_p^n$ for a prime $p$ and an $n \ge 1$.
+++ hint
First the number of elements, then the centre, then the vector space.
+++
*The number.* Let $p$ be a prime that divides the number of elements. By Cauchy's theorem there is an element of order $p$. Symmetries keep orders, so every element other than $e$ has order $p$. If another prime $q$ divided the number of elements, there would be an element of order $q$, which is impossible. So $G$ has $p^n$ elements with $n \ge 1$.

*The centre.* It contains an element $z \ne e$, because $G$ has $p^n$ elements, $n \ge 1$. Let $g \ne e$. There is a symmetry $f$ with $f(z) = g$. For each $y$ in $G$ write $y = f(x)$. Then $gy = f(z)f(x) = f(zx) = f(xz) = yg$. So $g$ lies in the centre. So $G$ is commutative.

*The vector space.* Write $G$ with a plus sign. Since $px = 0$ for all $x$, the product of $x$ with a number modulo $p$ is defined as a repeated sum, and the rules for a vector space hold. $G$ is finite, so it has a finite basis. If this has $m$ elements, $G \cong C_p^m$, and counting gives $m = n$.
:::

## Finite fields

Now a surprise. So far we have asked about the symmetries of a group. Now the multiplication of a ring will give us symmetries of its group with addition. Take a finite field, or a finite ring with $1 \ne 0$ in which every element other than $0$ has an inverse from both sides. That the multiplication is commutative is not used in what follows.

Take two elements $a, b$ other than $0$. Consider the map
$$x \mapsto (ba^{-1})\,x .$$

:::pause
What does it do with $a$? Does it respect sums? Can it be undone?
+++
It carries $a$ to $b$. It respects sums, because $c(x + y) = cx + cy$. It is undone by multiplication with $ab^{-1}$. So it is a symmetry of the group with addition.
:::

So in the group with addition all elements other than $0$ are alike. *So it is a product of copies of one $C_p$, and the number of elements determines it.*

:::atom grp.self.division-sizes | How many elements
Let $R$ be a finite ring with $1 \ne 0$ in which every element other than $0$ has an inverse. Then $R$ with addition is isomorphic to $C_p^n$, and $R$ has $p^n$ elements, for a prime $p$ and an $n \ge 1$.
:::

So there is no field with $6$, $10$ or $12$ elements. Two mathematicians who would search for one with a computer would search in vain, and one line of group theory saves them the work.

The usual proof is different. It looks at the elements $0$, $1$, $1 + 1$, and so on. In a finite field two of these sums are equal, and their difference is a sum of ones that is $0$. Let $p$ be the *smallest* positive number of ones with the sum $0$. As $1 \ne 0$, it is larger than $1$. And $p$ is a prime. For if $p = ab$ with smaller $a$ and $b$, then the sum of $a$ ones times the sum of $b$ ones would be $0$, but neither of them is $0$, because $p$ is the smallest. So these elements form a small field with $p$ elements, and the whole field is a vector space over it. That proof uses the $1$ and the multiplication. Ours uses the multiplication only to see that all elements other than $0$ are alike.

::drills numbers

:::recall guess
Exactly the powers of prime numbers, and $1$. There is nothing with $6$, $10$ or $12$ elements.
:::

## What to take with you

- In one bead choose the most convenient element.
- If a property is kept by every symmetry and one element of a bead has it, then all elements of this bead have it.
- Equal orders do not make elements alike. The centre can tell them apart.
- The number of elements of a finite field is a power of a prime, because multiplication makes all elements other than $0$ alike.

## Problems

:::write endless proof | Infinite groups
Which of the following infinite groups have the property that all elements other than the identity are alike? And what does it force if the group is commutative? In (a) and (d) groups are written with a plus sign.

(a) Show that it is so for the rational numbers and for the real numbers, with addition.

(b) Show that it is not so for the group $\mathbb Z$ of all integers with addition, and not for the positive rational numbers with multiplication.

(c) Is it so for the positive *real* numbers with multiplication?

(d) Let $G$ be a commutative group with this property, and not trivial. Show that $G$ is a vector space over the rational numbers or over a field with $p$ elements. Show also that every vector space over one of these fields has the property.
+++ hint
For (b): which elements are the double, or the square, of another element?
+++ hint
For (d): distinguish whether some element other than $0$ has finite order.
+++
(a) For $a, b \ne 0$ the map $x \mapsto \frac bax$ respects sums, can be undone, and carries $a$ to $b$.

(b) In $\mathbb Z$ the number $2 = 1 + 1$ is a double and $1$ is not. A symmetry carries doubles to doubles. In the positive rational numbers $4 = 2 \cdot 2$ is a square and $2$ is not.

(c) Yes. The logarithm is an isomorphism to the real numbers with addition.

(d) *Some $x \ne 0$ has finite order.* Then a multiple of $x$ has prime order $p$. All elements other than $0$ are alike, so all have order $p$. So $px = 0$ for all $x$, and $G$ is a vector space over the field with $p$ elements.

*No $x \ne 0$ has finite order.* Let $n \ge 1$ and $x \ne 0$. Then $nx \ne 0$, so there is a symmetry $f$ with $f(nx) = x$. So $x = n f(x)$, and $x$ can be divided by $n$. The result is unique: if $ny = ny'$, then $n(y - y') = 0$, so $y = y'$. So one can define $\frac mnx$ as $m$ times the $y$ with $ny = x$. The value depends only on the fraction, since for $k \ge 1$ the element $y'$ with $kn\,y' = x$ satisfies $n(ky') = x$, so $ky' = y$ and $km\,y' = my$. The rules of a vector space follow by multiplying with the denominators. So $G$ is a vector space over the rational numbers.

*Conversely* let $x$ and $y$ be two vectors other than $0$ in a vector space. If $y = cx$ for a number $c$ of the field, then $c \ne 0$, and multiplication by $c$ is a symmetry that carries $x$ to $y$. If not, $x$ and $y$ are independent. Take a basis that contains both, and exchange them in it.
:::

::problem x.grp.self.pairs
