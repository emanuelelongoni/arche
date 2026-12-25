---
id: dev.grp.homs.maps-from-cyclic.one-choice
title: What are all the homomorphisms out of a cyclic group?
status: draft
commission: out-of-cyclic in docs/proposals/levels/designs/homs.yaml
purpose: >-
  For a reader who knows when a homomorphism passes to a quotient: why a homomorphism out of a cyclic group is one choice
  under one condition, how this counts homomorphisms, and what changes with a second generator.
assumes:
  - {atom: grp.homs.homomorphism, capability: apply}
  - {atom: grp.homs.quotient-universal-property, capability: apply}
  - {atom: grp.foundations.order-of-element, capability: apply}
---

One dial has $12$ marks, another has $18$. Both stand at $0$. We want to couple them, so that whenever the first moves on by one mark, the second moves on by a fixed number $s$ of marks. Which $s$ can we take?

After $12$ steps the first dial is back where it was. The two dials should always show [matching positions][^dials], so the second must be back too. It has moved by $12s$ marks. So $12s$ has to be a multiple of $18$, and this means that $s$ is a multiple of $3$. A full turn more or less in each step makes no difference, so $s$ counts modulo $18$. There are six possibilities, $s = 0, 3, 6, 9, 12, 15$.

[^dials]: ![dials]
  The coupling with $s = 3$. The numbers inside the second dial are the marks of the first one that lead there. Each dark mark is reached from two of them.

:::pause
Now let the dial with $18$ marks drive the one with $12$. How many couplings are there?
+++
Now $18s$ has to be a multiple of $12$. This is so exactly when $s$ is even. Among $0, 1, \dots, 11$ there are again six such numbers.
:::

Such a coupling is a homomorphism from $\mathbb{Z}/12$ to $\mathbb{Z}/18$, or the other way. We have found all of them by looking at one step and one full turn. What was it that made this so easy? And is it an accident that both numbers are six?

## One value decides

In a *cyclic* group every element is a power of one element $a$, a *generator*. Let $f$ be a homomorphism from it to any group $H$, and let $h = f(a)$. Then $f(a^k) = h^k$ for every integer $k$. So if we know $h$, we know $f$.

The same is true for more generators.

:::atom grp.homs.determined-on-generators | Generators decide
Let $f$ and $g$ be homomorphisms from $G$ to $H$. The elements $x$ with $f(x) = g(x)$ form a subgroup of $G$. So if $f$ and $g$ agree on a set that generates $G$, then $f = g$.
:::

:::pause
Prove the first sentence. Why does the second follow?
+++
Both send $e$ to $e$. If they agree at $x$ and at $y$, then $f(xy) = f(x)f(y) = g(x)g(y) = g(xy)$, and $f(x^{-1}) = f(x)^{-1} = g(x)^{-1} = g(x^{-1})$.

A subgroup that contains a generating set is all of $G$.
:::

This says that there is at most one homomorphism with given values on the generators. It does not say that there is one. The dials have shown this: with $s = 1$ there is none.

## One condition

For which $h$ is there a homomorphism that sends $a$ to $h$? Begin with the integers under addition, where the generator is $1$.

The rule $k \mapsto h^k$ is a homomorphism for every $h$, since $h^{k+l} = h^kh^l$. The integers never come back to $0$, and so no condition arises.

If the cyclic group is finite, with $n$ elements, then $a^n = e$. So we need $h^n = f(a^n) = e$. That is one condition, and we can see that it is necessary. Is it enough?

:::atom grp.homs.homs-from-cyclic | One choice, one condition
Let $A$ be a cyclic group with generator $a$, and let $h$ be an element of a group $H$.

- If $a$ has infinite order, there is exactly one homomorphism from $A$ to $H$ that sends $a$ to $h$.
- If $a$ has order $n$, there is one exactly when $h^n = e$, and then only one.

It sends $a^k$ to $h^k$.
:::

:::pause
Let $a$ have order $n$ and let $h^n = e$. The danger is that one element of $A$ has several names $a^k$. Show that the rule $a^k \mapsto h^k$ gives the same value for all of them.
+++
Let $a^k = a^l$. Then $a^{k-l} = e$, so $k - l$ is a multiple of $n$, say $nq$. Hence $h^k = h^l (h^n)^q = h^l$.

The rule respects products, because $a^ka^l = a^{k+l}$ goes to $h^{k+l} = h^kh^l$.
:::

There is a second way to see it, without names. The group $\mathbb{Z}/n$ is $\mathbb{Z}$ [wound up][^wind], with $n\mathbb{Z}$ laid on one point. We already have the homomorphism $k \mapsto h^k$ on all of $\mathbb{Z}$. It passes to the quotient exactly when it sends $n\mathbb{Z}$ to $e$. And for this it is enough that it sends $n$ to $e$, so that $h^n = e$.

[^wind]: ![wind]
  Above, the integers, for $n = 4$. Below, the four elements of $\mathbb{Z}/4$. The dark points fall together. A homomorphism on the line gives one on the circle if it does not tell them apart.

The first proof checks that the rule is a map. The second starts from a map that nobody doubts, and asks which elements it must send to $e$. The second way works also where a group is given by several generators and equations between them.

## Counting

So the homomorphisms from a cyclic group with $n$ elements to $H$ can be counted inside $H$.

:::atom grp.homs.counting-homs-from-cyclic | As many as solutions
Let $A$ be cyclic of order $n$ with generator $a$. Then $f \mapsto f(a)$ is a bijection from the homomorphisms $A \to H$ to the elements $x$ of $H$ with $x^n = e$. The injective homomorphisms belong to the elements of order exactly $n$.
:::

:::atom grp.homs.homs-between-cyclic | Between two dials
There are exactly $\gcd(m, n)$ homomorphisms from $\mathbb{Z}/m$ to $\mathbb{Z}/n$. If $d$ is the gcd, they send $1$ to the multiples of $\frac{n}{d}$.
:::

:::pause
Prove this. For which $s$ is $ms$ a multiple of $n$?
+++
Write $m = dm'$ and $n = dn'$. Then $n$ divides $ms$ exactly when $n'$ divides $m's$. As $m'$ and $n'$ have no common factor, this is so exactly when $n'$ divides $s$. Among $0, 1, \dots, n - 1$ there are $d$ multiples of $n' = \frac{n}{d}$.
:::

The gcd does not care which number comes first. This is why we found six in both directions. Apart from $\lbrace 0 \rbrace$ for $s = 0$, the [images][^images] have six, three or two elements.

[^images]: ![images]
  The images in $\mathbb{Z}/18$ of the couplings with $s = 3$, $s = 6$ and $s = 9$. For $s = 12$ and $s = 15$ one gets the same images as for $s = 6$ and $s = 3$.

The target need not be abelian. The quaternion group $Q_8$ has the eight elements $\pm 1, \pm i, \pm j, \pm k$, with $i^2 = j^2 = k^2 = -1$ and $ij = k = -ji$.

:::atom grp.homs.eg-c4-into-q8 | Eight maps into $Q_8$
There are eight homomorphisms from a cyclic group of order $4$ to $Q_8$. Six are injective, and their images are the three cyclic subgroups of order $4$ of $Q_8$.
:::

:::pause
Where do the numbers eight, six and three come from?
+++
We need the elements with $x^4 = 1$. These are all eight. The elements of order $4$ are $\pm i$, $\pm j$ and $\pm k$, so six homomorphisms are injective.

The elements $i$ and $-i = i^3$ generate the same subgroup. So there are three images.
:::

## When there is only one

One homomorphism always exists, the one that sends everything to $e$. Sometimes there is no other.

:::atom grp.homs.order-of-image-element | The order of an image
Let $f$ be a homomorphism, and let $a$ have finite order $n$. Then the order of $f(a)$ divides $n$. If $f$ is injective, it is $n$.
:::

For $f(a)^n = f(a^n) = e$. The group need not be cyclic.

:::pause
Let $G$ be a group with $25$ elements and $H$ a group with $24$. How many homomorphisms are there from $G$ to $H$? Use Lagrange's theorem: the order of an element divides the size of the group.
+++
Only one. Let $x$ be in $G$. The order of $x$ divides $25$, and so does the order of $f(x)$. The order of $f(x)$ also divides $24$. So it is $1$, and $f(x) = e$.
:::

We did not have to know anything about the two groups except their sizes.

## A second generator

Let $V = \lbrace e, a, b, ab \rbrace$ with $a^2 = b^2 = e$ and $ab = ba$. It is generated by $a$ and $b$, both of order $2$. A homomorphism is known if we know $x = f(a)$ and $y = f(b)$, and we need $x^2 = y^2 = e$. Is this enough now?

*If $x^2 = e$ and $y^2 = e$ in $H$, there is a homomorphism from $V$ to $H$ that sends $a$ to $x$ and $b$ to $y$.* This is false.

:::atom grp.homs.false-two-generators-free-choice.witness | Each fits, but not both
In $S_3$ take $x = (1\,2)$ and $y = (1\,3)$. Then $x^2 = y^2 = e$. But $ab$ has order $2$, while $xy = (1\,3\,2)$, read from right to left, has order $3$. So there is no homomorphism that sends $a$ to $x$ and $b$ to $y$.
:::

In $V$ [two ways lead to the same element][^square], $ab$ and $ba$. A homomorphism has to respect this too.

[^square]: ![square]
  On the left, the two ways from $e$ to $ab$ in $V$. On the right, the same steps in $S_3$ with $x$ and $y$. They end at different elements.

:::pause
Show that $x^2 = y^2 = e$ and $xy = yx$ together are enough.
+++
Each element of $V$ is $a^mb^n$, where $m$ and $n$ only matter modulo $2$. Send it to $x^my^n$. This makes sense, because $x^2 = y^2 = e$. And

$$x^my^n \cdot x^py^q = x^{m+p}y^{n+q},$$

because $x$ and $y$ commute. The same rule holds in $V$. So products go to products.
:::

:::atom grp.homs.eg-v4-into-q8 | From $V$ to $Q_8$
There are exactly four homomorphisms from $V$ to $Q_8$. Each sends $a$ and $b$ to $1$ or $-1$. None of them is injective.
:::

For $1$ and $-1$ are the only elements of $Q_8$ with $x^2 = 1$, and they commute. So each of the $2 \cdot 2$ choices is allowed.

For a finite cyclic group there is one generator, and one equation $a^n = e$ from which all others follow. Here three equations are needed, $a^2 = e$, $b^2 = e$ and $ab = ba$. In general each equation between the generators is a condition on their images.

## What to take with you

- A homomorphism is known by its values on generators. Whether it exists is another question. Do not mix the two up.
- To define a map on names, check that two names of the same thing give the same value. Or start from a group where names are unique, and see what is sent to $e$.
- To count homomorphisms out of $\mathbb{Z}/n$, count the solutions of $x^n = e$ in the target.
- To show that there is only the trivial homomorphism, compare orders. The order of $f(x)$ divides the order of $x$ and the size of the target.

## Problems

$C_n$ stands for a cyclic group with $n$ elements.

::problem x.grp.homs.maps-from-cyclic.04

::problem x.grp.homs.maps-from-cyclic.06

::problem x.grp.homs.maps-from-cyclic.10

::problem x.grp.homs.maps-from-cyclic.12
