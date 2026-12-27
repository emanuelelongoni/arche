---
id: dev.grp.foundations.exponent-two-abelian.which-rules
title: Which rules for powers make a group abelian?
status: draft
commission: small-exponents in docs/proposals/levels/designs/order-of-element.yaml
purpose: >-
  For a reader who knows orders and subgroups: how a rule about the powers of all elements can force them to commute,
  why this works for squares and not for cubes, and how large a finite group is in which every element is its own
  inverse.
raised: 2026-12-27
mathematics-changed: no
assumes:
  - {atom: grp.foundations.laws-of-exponents, capability: apply}
  - {atom: grp.foundations.order-of-element, capability: apply}
  - {atom: grp.foundations.inverse-of-product, capability: apply}
  - {atom: grp.foundations.finite-subgroup-test, capability: apply}
---

In some groups every element is its own inverse. The four symmetries of a rectangle that is not a square form such a group. So $xx = e$ for every $x$.

:::pause yes
Must then $ab$ be equal to $ba$ for all $a$ and $b$? You know $xx = e$ for every element $x$ of the group, also for $x = ab$.
+++
We have $abab = e$. Multiply by $a$ on the left and by $b$ on the right. As $aa = e$ and $bb = e$, this gives $ba = ab$.
:::

:::atom grp.foundations.exponent-two-abelian | Every element its own inverse
If $x^2 = e$ for every $x$ in a group $G$, then $G$ is abelian.
:::

So a rule that speaks of one element at a time says something about two. This is surprising. Which other rules can do it? Suppose that $xxx = e$ for every $x$. Is the group abelian then?

:::write guess short | A guess
What do you expect for $xxx = e$? And what about the rule $(ab)^n = a^nb^n$: for which $n$ will it make a group abelian, if it holds for all $a$ and $b$?
:::

## The rule for squares

In an abelian group $(ab)^2 = a^2b^2$. In general one must not write this. How wrong is it?

[Write both sides out][^cancel]: $abab$ and $aabb$. They begin with the same letter and end with the same letter. Cancel these two.

[^cancel]: ![cancel]
  The first and the last letters are the same. What remains is $ba$ and $ab$.

:::atom grp.foundations.square-law-abelian | The rule for squares
For two elements $a$ and $b$ of a group, $(ab)^2 = a^2b^2$ holds exactly when $ab = ba$. So a group is abelian exactly when this rule holds for all $a$ and $b$.
:::

:::atom grp.foundations.square-law-abelian.proof-cancel-outer-factors | Cancel on both sides
If $abab = aabb$, cancel $a$ on the left and $b$ on the right. Then $ba = ab$. Conversely, if $ba = ab$, replace $ba$ by $ab$ in the middle of $a(ba)b$. This gives $aabb$.
:::

::drills one-pair-or-all

:::atom grp.foundations.exponent-two-abelian.proof-expand-the-square | The first theorem again
If all squares are $e$, then $(ab)^2 = e$ and $a^2b^2 = e$. So the rule for squares holds for all $a$ and $b$, and the group is abelian.
:::

::proofs twice

## The third power

Now let $x^3 = e$ for every $x$. This says $x^{-1} = x^2$. From $(ab)^{-1} = b^{-1}a^{-1}$ it follows that $(ab)^2 = b^2a^2$. Here the letters stand in the wrong order for our rule. So this argument does not give $ab = ba$. Is there a better one? No.

:::atom grp.foundations.false-exponent-three-abelian | Twenty-seven triples
*"A group in which $x^3 = e$ for every $x$ is abelian."*

Take the triples $(x, y, z)$ of residues modulo $3$, and multiply them by

$$(x, y, z)(x', y', z') = (x + x',\ y + y',\ z + z' + xy') .$$

They form a group with $27$ elements and the neutral element $(0, 0, 0)$. Every element $g$ satisfies $g^3 = e$. But the group is not abelian.
:::

:::pause
Check this. What is $(x, y, z)^3$? Find two triples that do not commute.
+++
$(x, y, z)^2 = (2x, 2y, 2z + xy)$. Multiply by $(x, y, z)$ once more. The third entry becomes $2z + xy + z + 2x \cdot y = 3z + 3xy$. So all entries are multiples of $3$, and $(x, y, z)^3 = (0, 0, 0)$. This is $e$. And $(1, 0, 0)(0, 1, 0) = (1, 1, 1)$, but $(0, 1, 0)(1, 0, 0) = (1, 1, 0)$.
:::

It is a group. For the law of brackets, both ways to multiply three triples give the third entry $z + z' + z'' + xy' + xy'' + x'y''$. The inverse of $(x, y, z)$ is $(-x, -y, -z + xy)$.

The first two entries are only added, so they commute. All the disorder is in the third entry. There the first coordinate of the left factor meets the second one of the right factor.

::live grp-foundations/own-triples

::drills where-it-breaks

## Which rules for powers hold?

Let us look at the rules $(ab)^n = a^nb^n$ for other integers $n$. For $n = 0$ and $n = 1$ they hold in every group. If the rule holds for $n = 2$, the group is abelian. What about larger $n$?

:::atom grp.foundations.shifted-power-law | Cancel the outer letters
For all $a$ and $b$ and every integer $n$ we have $(ab)^n = a(ba)^{n-1}b$. So $(ab)^n = a^nb^n$ holds exactly when $(ba)^{n-1} = a^{n-1}b^{n-1}$.
:::

For $n \ge 1$ one sees it if one writes $abab \cdots ab$ and [moves the brackets][^shift] by one letter. For all $n$ one uses $ab = a(ba)a^{-1}$. In a power of $a(ba)a^{-1}$ the inner $a^{-1}a$ cancel, and for negative $n$ one takes inverses. So

$$(ab)^n = a(ba)^na^{-1} = a(ba)^{n-1}(ba)a^{-1} = a(ba)^{n-1}b .$$

And $a^nb^n = a \cdot a^{n-1}b^{n-1} \cdot b$. Cancel $a$ on the left and $b$ on the right.

[^shift]: ![shift]
  The same six letters twice. Above they are read as $(ab)^3$, below as $a(ba)^2b$.

:::atom grp.foundations.eg-power-laws-in-s3 | Six permutations
In $S_3$, the group of the permutations of $1, 2, 3$, the rule $(ab)^n = a^nb^n$ holds for all $a$ and $b$ [exactly when][^sixes] $n$ leaves the remainder $0$ or $1$ on division by $6$.
:::

[^sixes]: ![sixes]
  The exponents $n$ from $-6$ to $13$. The dark dots are those for which the rule holds in $S_3$.

:::pause
Why does the rule hold for $n = 6$ and for $n = 7$ in $S_3$?
+++
The elements of $S_3$ have the orders $1$, $2$ and $3$. So $x^6 = e$ and $x^7 = x$ for every $x$. For $n = 6$ both sides of the rule are $e$. For $n = 7$ both sides are $ab$.
:::

::live grp-foundations/power-of-product n=6

::drills safe-exponents

In the same way the rule holds in $S_3$ for all $n = 6q$ and $n = 6q + 1$. For the other remainders let $t = (1\,2)$ exchange $1$ and $2$, and let $u = (1\,3)$ exchange $1$ and $3$. Do first $u$ and then $t$. Then $1$ goes to $3$, $3$ to $2$ and $2$ to $1$. So $tu$ has order $3$. If $n$ is even, $t^nu^n = e$. But $(tu)^n = e$ only if $3$ divides $n$. If $n$ is odd, $t^nu^n = tu$. But $(tu)^n = tu$ only if $3$ divides $n - 1$. So if the rule holds for $t$ and $u$, then $n$ is even and divisible by $3$, or $n$ is odd and $n - 1$ is divisible by $3$. These are the remainders $0$ and $1$ modulo $6$.

So one rule with $n \ge 3$ need not make a group abelian. The exponent $n = 6$ is an example. What about $n = -1$? The rule $(ab)^{-1} = a^{-1}b^{-1}$ says that $b^{-1}a^{-1} = a^{-1}b^{-1}$, so all inverses commute, and every element is an inverse. This rule does make a group abelian.

So $2$ and $-1$ are two such exponents. There are no others. The triples show it, if one takes residues modulo another odd number. Let $n$ be an integer other than $2$ and $-1$. If $n$ is $0$ or $1$, the rule holds in every group. If not, one of $n$ and $n - 1$ is odd. Let $q$ be its absolute value. It is not $1$, so $q \ge 3$. Take the triples of residues modulo $q$, with the same rule for the product. As before, one finds

$$(x, y, z)^q = \left(qx,\ qy,\ qz + \tfrac{q(q-1)}{2}\,xy\right) .$$

Since $q$ is odd, $\frac{q-1}{2}$ is an integer, and all entries are multiples of $q$. So $g^q = e$ for every triple $g$. If $q$ divides $n$, both sides of the rule for $n$ are $e$. If $q$ divides $n - 1$, both sides are $ab$. So the rule holds, but the group is not abelian.

:::recall guess
Which of your exponents make a group abelian, and which do not? Did you think of $n = -1$?
:::

:::atom grp.foundations.false-one-exponent-law-forces-abelian | One exponent
*"If the rule $(ab)^n = a^nb^n$ holds for all $a$ and $b$ and some $n$ other than $0$ and $1$, the group is abelian."*

It holds in $S_3$ for $n = 6$, and $S_3$ is not abelian.
:::

And two exponents, one after the other, do not do it either.

:::atom grp.foundations.false-two-consecutive-powers | Two exponents
*"If the rules for $n$ and $n + 1$ hold for all $a$ and $b$ and some $n$, the group is abelian."*

They hold in $S_3$ for $6$ and $7$. In the group of the $27$ triples they hold for $3$ and $4$, since $x^3 = e$ and $x^4 = x$.
:::

:::atom grp.foundations.three-consecutive-powers | Three exponents
Let $a$ and $b$ be elements of a group. If $(ab)^k = a^kb^k$ for three consecutive integers $k = n$, $n + 1$ and $n + 2$, then $ab = ba$.
:::

:::pause
Use the rules for $n$ and $n + 1$ to write $(ab)^{n+1}$ in two ways. What can you cancel?
+++
$(ab)^{n+1} = (ab)^nab = a^nb^nab$, and $(ab)^{n+1} = a^{n+1}b^{n+1} = a^nab^nb$. Cancel $a^n$ on the left and $b$ on the right. This gives $b^na = ab^n$. So $a$ commutes with $b^n$.
:::

:::atom grp.foundations.three-consecutive-powers.proof-compare-consecutive-identities | From two powers to one
As we have just seen, the rules for $n$ and $n + 1$ give $b^na = ab^n$. In the same way the rules for $n + 1$ and $n + 2$ give $b^{n+1}a = ab^{n+1}$. So $a$ commutes with $b^n$ and with $b^{n+1}$. Then it also commutes with $b^{n+1}(b^n)^{-1} = b$.
:::

So each pair of neighbours says that $a$ commutes with one power of $b$. Two powers whose exponents differ by $1$ are enough to reach $b$ itself.

::drills two-powers-of-b

## The rule for cubes

What does the rule $(ab)^3 = a^3b^3$ say, if it holds for all $a$ and $b$?

:::atom grp.foundations.cube-law | Nearly abelian
Suppose that $(ab)^3 = a^3b^3$ for all $a$ and $b$ in $G$. Then $(ab)^2 = b^2a^2$ and $(ab)^4 = a^4b^4$ for all $a$ and $b$, and every cube $x^3$ commutes with every element of $G$. If no element of $G$ has order $3$, then $G$ is abelian.
:::

By the statement on the outer letters $(ba)^2 = a^2b^2$, and with the letters exchanged this is $(ab)^2 = b^2a^2$. Use it twice: $(ab)^4 = (b^2a^2)^2 = (a^2)^2(b^2)^2 = a^4b^4$. So the rules for $3$ and $4$ hold, and $b^3$ commutes with every $a$.

:::pause
Now let $G$ have no element of order $3$. Why is $ab = ba$? Compare the cubes of $ab$ and $ba$.
+++
$(ab)^3 = a^3b^3 = b^3a^3 = (ba)^3$, since cubes commute with everything. And if $x^3 = y^3$, then $(xy^{-1})^3 = x^3y^{-3} = e$. As there is no element of order $3$, we get $xy^{-1} = e$, so $x = y$. So $ab = ba$.
:::

If the rule for cubes holds in a group that is not abelian, this group has an element of order $3$. The $27$ triples have $26$ of them.

## How large is a group in which every square is $e$?

Back to the groups in which $x^2 = e$ for all $x$. The group of the rectangle has four elements. Is there one with six?

:::atom grp.foundations.exponent-two-order | Powers of two
Let $G$ be a finite group with $x^2 = e$ for all $x$. Then there are $k \ge 0$ and elements $a_1, \ldots, a_k$ such that each element of $G$ is in exactly one way a product of some of them, each used at most once, if one does not count the order of the factors. So $|G| = 2^k$. The product of no elements is $e$. Two such groups are isomorphic exactly when they have equally many elements.
:::

Two groups are *isomorphic* if there is a bijection between them that respects products.

:::atom grp.foundations.exponent-two-order.proof-each-new-generator-doubles | Each new element doubles
We know that $G$ is abelian. Let $H$ be a subgroup, and let $a$ be an element outside $H$. Let $aH$ be the set of all $ah$ with $h$ in $H$.

It has as many elements as $H$, since $ah = ah'$ gives $h = h'$. It has no element in common with $H$, for if $ah = h'$, then $a = h'h^{-1}$ would lie in $H$. And $H$ and $aH$ together are closed under products, since $h \cdot ah' = a \cdot hh'$ and $ah \cdot ah' = a^2hh' = hh'$. So they form a subgroup with [twice as many elements][^doubling].

[^doubling]: ![doubling]
  From one element to two, four and eight. In each step the new half (hollow dots) is the old one (dark dots), multiplied by a new element.

Begin with $\lbrace e \rbrace$, and take new elements $a_1, a_2, \ldots$ as long as something is left outside. As $G$ is finite, this comes to an end, and then $|G| = 2^k$. In each step the elements of the new half are the old products with one new factor. So each element is in exactly one way a product of some of the $a_i$.

If $|G| = |G'| = 2^k$, choose such elements $a_1, \ldots, a_k$ in $G$ and $a'_1, \ldots, a'_k$ in $G'$. Send each product of some $a_i$ to the product of the corresponding $a'_i$. This is a bijection. It respects products, since in both groups the factors commute and a factor that occurs twice disappears.
:::

So there is no such group with six elements, and for each $k$ there is essentially one with $2^k$. It consists of the sequences of $k$ zeros and ones, added place by place modulo $2$.

::live grp-foundations/doubling

::drills sizes

:::pause
Why can the step from $H$ to a larger subgroup fail for the $27$ triples, with tripling in place of doubling?
+++
We used that $G$ is abelian, to write $ah \cdot ah'$ as $a^2hh'$. If $a$ and $h$ do not commute, the parts $H$, $aH$ and $a^2H$ together need not be closed under products. For example let $H$ consist of the triples $(0, y, 0)$, and let $a = (1, 0, 0)$. Then $(0, 1, 0) \cdot a = (1, 1, 0)$. But the elements of $aH$ are the triples $(1, y, y)$. So $(1, 1, 0)$ lies in none of the three parts. With other choices of $H$ and $a$ it works.
:::

## What to take with you

- Write powers out as words, and cancel equal letters at the beginning and at the end.
- A rule that holds for *all* elements may be used for products, for inverses and for powers. Choose the elements well.
- If a proof works for $2$, try it for $3$ and look for the first step that fails. This step often leads to a counterexample.
- If an element commutes with $b^n$ and with $b^{n+1}$, it commutes with $b$.
- To find the size of a group, build it up from a small subgroup, and see by which factor it grows.

:::write whole-proof proof | A proof from memory
Let $G$ be a finite group with $x^2 = e$ for every $x$. Prove that $G$ is abelian and that the number of its elements is a power of $2$.
+++ hint
For the first part look at $(ab)^2$. For the second part take a subgroup $H$ and an element $a$ outside it, and look at $H$ and $aH$ together.
+++
From $abab = e$ we get $ba = ab$: multiply by $a$ on the left and by $b$ on the right, and use $aa = bb = e$. So $G$ is abelian.

Let $H$ be a subgroup and $a$ an element of $G$ outside $H$. The set $aH$ of all $ah$ with $h$ in $H$ has $|H|$ elements, since $ah = ah'$ gives $h = h'$. It has no element in common with $H$, since $ah = h'$ would give $a = h'h^{-1}$ in $H$. And $H$ and $aH$ together are closed under products, for $h \cdot ah' = ah \cdot h' = a(hh')$ and $ah \cdot ah' = a^2hh' = hh'$. As every element is its own inverse, they form a subgroup, and it has $2|H|$ elements.

Begin with $\lbrace e \rbrace$ and repeat this as long as some element of $G$ is left outside. As $G$ is finite, this ends, and it ends with all of $G$. So $|G| = 2^k$, where $k$ is the number of steps.
:::

## Problems

In the first problem $S_4$ is the group of the permutations of $1, 2, 3, 4$. In the third one $D_4$ is the group of the eight symmetries of a square, and $Q_8$ is the group of the quaternions $\pm 1, \pm i, \pm j, \pm k$, with $i^2 = j^2 = k^2 = -1$ and $ij = k = -ji$. Some of the first two parts of that problem you know already, and the result for $S_3$ too. In the fourth one $A_4$ is the group of the even permutations of $1, 2, 3, 4$.

::problem x.grp.foundations.exponents.15

::problem x.grp.foundations.mixed-sheet.05

::problem x.grp.foundations.exponents.16

::problem x.grp.foundations.exponents.18
