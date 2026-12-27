---
id: dev.grp.small-simple.brauer-fowler.one-involution
title: What does one involution know about a simple group?
status: draft
commission: involution in docs/proposals/levels/designs/no-simple-order.yaml
purpose: >-
  For a reader who knows class sizes and actions on cosets: why the order of a finite simple group is bounded as soon
  as one knows how many elements commute with one involution, and why this suggested a way to find all of them.
raised: 2026-12-27
mathematics-changed: no
assumes:
  - {atom: grp.actions.class-size-is-centraliser-index, capability: apply}
  - {atom: grp.actions.coset-action, capability: apply}
  - {atom: grp.homs.simple-group, capability: apply}
---

An *involution* is an element of order $2$. In $A_5$ take $t = (1\,2)(3\,4)$. Which elements commute with it? Only four: $e$, $t$, $(1\,3)(2\,4)$ and $(1\,4)(2\,3)$.

Now forget $A_5$. Suppose that someone has a finite simple group $G$ and tells us only this: some involution in it commutes with exactly four elements.

:::write guess short | A guess
How large can $G$ be? Is there any limit at all? What could one element know about the size of the whole group?
:::

## Few that commute, many that are conjugate

Let $t$ be an involution in a finite group $G$, and let $m$ be the number of elements that commute with $t$. They form the centraliser $C_G(t)$.

The conjugates $xtx^{-1}$ are involutions too. There are $\frac{|G|}{m}$ of them, for this is the index of the centraliser. So if $m$ is small, a considerable part of $G$ consists of involutions. In $A_5$ it is [a quarter][^quarter]: $\frac{60}{4} = 15$.

:::aloud
$C_G(t)$ | the centraliser of t in G
$xtx^{-1}$ | x t x inverse
:::

[^quarter]: ![quarter]
  The $60$ elements of $A_5$. The $15$ dark ones are the conjugates of $t$.

::drills conjugates

What can one do with many involutions? One can multiply them.

:::pause
Let $x$ and $y$ be involutions and $g = xy$. What is $xgx^{-1}$?
+++
As $x^{-1} = x$ and $y^{-1} = y$, we have $xgx^{-1} = x(xy)x = yx = (xy)^{-1} = g^{-1}$.
:::

So the involution $x$ [turns $g$ into its inverse][^mirror]. In $D_n$, the group of the symmetries of a regular polygon with $n$ corners, one sees it with the eyes. The product of two reflections is a rotation, and each of the reflections turns the rotation into the opposite one.

[^mirror]: ![mirror]
  Two mirrors $x$ and $y$. First $y$ and then $x$ makes a rotation by twice the angle between them: the dark point goes to the open one, and this to the light one.

::drills inverse

## Counting pairs

Now let $g$ be given. In [how many ways][^pentagon] can it be a product of two involutions?

[^pentagon]: ![pentagon]
  A regular pentagon and its five mirrors. The product of the two dark ones is a rotation. The same rotation is also the product of other pairs of mirrors that meet at the same angle, if they are taken in the right order.

:::pause
Let $g = xy = x'y'$ with involutions $x$, $y$, $x'$, $y'$. Show that $x'x^{-1}$ commutes with $g$.
+++
Both $x$ and $x'$ turn $g$ into $g^{-1}$ by conjugation. So $x^{-1}$ turns $g^{-1}$ back into $g$, and also $g$ into $g^{-1}$. Then $x'$ turns $g^{-1}$ into $g$. So conjugation by $x'x^{-1}$ sends $g$ first to $g^{-1}$ and then to $g$.
:::

So all possible $x$ lie in one coset of the centraliser of $g$. And $y = x^{-1}g$ is known if $x$ is known. So $g$ is a product of two involutions in at most $|C_G(g)|$ ways.

::drills pairs

::live grp-small-simple/own-pairs show=ways

Here are the two sides of the count. If there are many involutions, there are very many pairs. If all centralisers $C_G(g)$ with $g \neq e$ are small, each $g$ takes only [few of the pairs][^pairs]. If the pairs are more than the products can take, one of the two is wrong.

[^pairs]: ![pairs]
  Each pair of different involutions $(x, y)$ is assigned to its product $g \neq e$. If there are more pairs than elements, some element takes several, here the light one. At least as many elements commute with it.

:::pause
In $A_5$ there are $15$ involutions, so $15 \cdot 14 = 210$ pairs of different ones. Conclude from this number alone, without looking at $t$, that some element $g \neq e$ commutes with at least four elements.
+++
The product of two different involutions is not $e$. There are $59$ elements different from $e$, and $210 > 3 \cdot 59$. So some $g$ is the product of at least four pairs. So at least four elements commute with $g$.
:::

:::atom grp.small-simple.brauer-fowler | A theorem of Brauer and Fowler
Let $G$ be a finite group with an involution $t$ that is not in the centre of $G$, and let $m$ be the number of elements that commute with $t$.

1. There is an element $g \neq e$ whose centraliser has an index smaller than $2m^2$ in $G$.
2. If $G$ is simple, then $|G| \le (2m^2 - 1)!$.

So for each finite group $C$ there are, up to isomorphism, only finitely many finite simple groups with an involution whose centraliser is isomorphic to $C$.
:::

Both bounds depend only on $m$. However large the group is, one of its elements $g \neq e$ commutes with more than $\frac{|G|}{2m^2}$ elements.

:::atom grp.small-simple.brauer-fowler.proof | Many pairs, few products
Let $n = \frac{|G|}{m}$ be the number of conjugates of $t$. As $t$ is not in the centre, $n \ge 2$.

*Part 1.* There are $n(n - 1)$ pairs $(x, y)$ of different conjugates of $t$. Their products are not $e$. Let $c$ be the largest of the numbers $|C_G(g)|$ with $g \neq e$. Then each $g \neq e$ is the product of at most $c$ of the pairs. So $n(n - 1) \le (|G| - 1)c < |G|c$, and with $|G| = nm$

$$\frac{|G|}{c} < \frac{|G|^2}{n(n - 1)} = \frac{n^2m^2}{n(n - 1)} = m^2 \cdot \frac{n}{n - 1} \le 2m^2 .$$

And $\frac{|G|}{c}$ is the index of the centraliser of the $g$ for which $c$ is reached.

*Part 2.* Let $G$ be simple. It is not abelian, since $t$ is not in the centre. So the centre is $\lbrace e \rbrace$, and the centraliser of $g$ is not all of $G$. Let $k$ be its index. Then $k \le 2m^2 - 1$. The group $G$ moves the $k$ cosets of the centraliser. The elements that move none of them form a normal subgroup, and it is not $G$, since $k > 1$ and any coset can be carried to any other. So it is $\lbrace e \rbrace$. So $G$ is isomorphic to a group of permutations of $k$ things, and $|G| \le k! \le (2m^2 - 1)!$.

*The last sentence.* If $t$ is in the centre of a simple group, the group is abelian and has two elements. Otherwise the order is bounded by a number that depends only on $m = |C|$. And there are only finitely many groups of each order.
:::

For $m = 4$ the bound is $31!$. This is a number with $34$ digits. So one cannot search through all groups up to there. It is not the value of the bound that matters. What matters is that there is one. We asked whether there is any limit. There is, and it depends only on $m$.

:::aloud
$(2m^2 - 1)!$ | the factorial of two m squared minus one
:::

::drills bound

::live grp-small-simple/own-pairs show=bound

:::recall guess
Did you expect a limit? What did the one element know after all: something about its own size, or about how many others there are like it?
:::

:::pause
Can an involution $t$ in a finite simple group that is not abelian commute with only two elements, $e$ and itself?
+++
No. Here an argument helps that does not count pairs. It uses Sylow's theorem ([[grp.sylow.conjugacy]]) and the fact that a group whose order is a power of a prime and greater than $1$ has a centre that is not $\lbrace e \rbrace$. Suppose that only $e$ and $t$ commute with $t$. Take a Sylow $2$-subgroup $S$ that contains $t$. The centre of $S$ has an element $z \neq e$. If $z \neq t$, then $e$, $t$, $z$ commute with $t$, against the assumption. If $z = t$, all of $S$ commutes with $t$. So $S$ has only two elements, and $|G|$ is twice an odd number. Such a group has a normal subgroup of index $2$ ([[grp.sylow.twice-odd-order]]). If this is $\lbrace e \rbrace$, then $G$ has two elements and is abelian. Otherwise $G$ is not simple.
:::

## Why one began with involutions

The theorem is from 1955. It suggested a plan. Suppose that one wants to find all finite simple groups. Take a possible centraliser $C$. There are only finitely many simple groups in which it occurs. Try to find them all.

The plan needs an involution in the group. By Cauchy's theorem there is one if the order is even. Can the order of a finite simple group that is not abelian be odd? Burnside had asked this. In 1963 Feit and Thompson proved that it cannot. Their proof has more than $250$ pages. So the plan reaches every finite simple group that is not abelian.

And it has worked in many cases. For instance it is known that $A_5$ is the only finite simple group with an involution whose centraliser has exactly four elements. Several of the simple groups that belong to no infinite family, the *sporadic* ones, were found in this way: one took a possible group $C$ and asked what a simple group with this centraliser would look like.

Why just involutions? The main point where the proof used it is this. If $x$ and $y$ are their own inverses, $x$ turns the product $xy$ into its inverse. If $x$ and $y$ have order $3$, this happens only when $xy = e$.

## What to take with you

- If a finite simple group that is not abelian has an involution that commutes with exactly $m$ elements, its order is at most $(2m^2 - 1)!$.
- In a finite group, if few elements commute with $t$, there are many conjugates of $t$, and conversely. The product of the number of conjugates and the number of elements that commute with $t$ is the order of the group.
- To show that some element has a large centraliser, count pairs, and ask how often the same product can occur.
- A subgroup of index $k > 1$ in a finite simple group bounds its order by $k!$.
- A bound can be useful even if it is much too large to calculate with. It tells you that a list is finite.

:::write whole-proof proof | How often is it a product? From memory
Let $x$, $y$, $x'$, $y'$ be involutions in a group with $xy = x'y' = g$.

(a) Prove that $x'x$ commutes with $g$.

(b) Conclude for a finite group $G$: the number of pairs $(x, y)$ of involutions with $xy = g$ is at most the number of elements that commute with $g$.
+++ hint
What does conjugation by $x$ do to $xy$?
+++
(a) We have $x^{-1} = x$ and $y^{-1} = y$. So $xgx^{-1} = x(xy)x = yx = (xy)^{-1} = g^{-1}$, and in the same way $x'gx'^{-1} = g^{-1}$. So conjugation by $x$ sends $g$ to $g^{-1}$, and conjugation by $x'$ sends $g^{-1}$ to $g$. Together, conjugation by $x'x$ sends $g$ to $g$.

(b) If there is no such pair, there is nothing to show. Otherwise fix one, $(x, y)$. For every pair $(x', y')$, this one included, the element $x'x$ lies in the centraliser of $g$, by (a). It determines $x'$, and $x'$ determines $y' = x'g$. So different pairs give different elements of the centraliser.
:::

## Problems

Here $|a|$ is the order of $a$. The last problem needs Sylow's theorems. In it $D_m$ is the group of the symmetries of a regular polygon with $m$ corners, and $C_{2m}$ is the cyclic group with $2m$ elements.

::problem x.grp.foundations.order-of-element.11

::problem x.grp.foundations.order-of-power.19

::problem x.grp.classification.order-30.14
