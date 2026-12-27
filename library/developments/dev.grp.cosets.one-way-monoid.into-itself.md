---
id: dev.grp.cosets.one-way-monoid.into-itself
title: Can a subgroup be conjugated into itself without filling itself?
status: draft
commission: one-way in docs/proposals/levels/designs/quotient-group.yaml
purpose: >-
  For a reader who knows how normality is tested on generators: a subgroup that is conjugated properly into itself,
  what the elements that do this have in common, and why it can only happen when everything in sight is infinite.
raised: 2026-12-27
assumes:
  - {atom: grp.cosets.normal-subgroup, capability: apply}
  - {atom: grp.cosets.normality-on-generators, capability: apply}
  - {atom: grp.foundations.order-of-element, capability: apply}
---

Take the maps $t \mapsto 2^kt + b$ of the real line, where $k$ is an integer and $b$ is an integer or a fraction whose denominator is a power of two. One may do one of them after another, and one may undo each of them, and the result is again such a map. So they form a group $G$.

In $G$ there are the shifts by integers, $h_m(t) = t + m$. They form a subgroup $H$. And there is the doubling $d(t) = 2t$. What becomes of $H$ if one conjugates it by $d$?

First halve, then shift by $m$, then double: $t$ goes to $\frac t2$, to $\frac t2 + m$, and to $t + 2m$. So

$$d\,h_m\,d^{-1} = h_{2m} .$$

Every shift by an integer becomes a shift by an even integer. So $dHd^{-1}$ [lies in $H$, but it does not fill $H$][^ruler].

[^ruler]: ![ruler]
  The shifts by integers as marks on a ruler, and the same shifts conjugated by $d$. The ruler goes on at both ends.

:::pause
And what becomes of $H$ if one conjugates it by halving instead, that is, by $d^{-1}$?
+++
$d^{-1}h_md$ is the shift by $\frac m2$. So $H$ becomes the group of the shifts by all integer multiples of $\frac12$. It contains $H$, and it is larger.
:::

This looks strange. Conjugation by $d$ matches the elements of $H$ one to one with those of $dHd^{-1}$, and it respects products. So the part is a perfect copy of the whole.

:::write guess short | A guess
What makes this possible? Could it happen in a finite group? Suppose that you have an example, with a subgroup $H$ and an element $x$ for which $xHx^{-1}$ lies in $H$ and does not fill it. What do you expect of $H$, and of $x$?
:::

## A test that is not fair to inverses

:::atom grp.cosets.one-way-test | Passing the test
Let $H$ be a subgroup of a group $G$, and let $x$ be in $G$. We say that $x$ *passes* for $H$ if $xHx^{-1} \subseteq H$. The set of all $x$ that pass is $M(H)$.
:::

:::aloud
$xHx^{-1} \subseteq H$ | x H x inverse is contained in H
$M(H)$ | M of H
:::

So $d$ passes, and $d^{-1}$ does not.

:::pause
Which of the maps $x(t) = 2^kt + b$ pass for the shifts by integers?
+++
We have $x^{-1}(t) = 2^{-k}(t - b)$. So $x h_m x^{-1}$ sends $t$ to $2^k\left(2^{-k}(t - b) + m\right) + b = t + 2^km$. It is the shift by $2^km$, and the number $b$ does not matter. If $k \ge 0$, all these shifts lie in $H$. If $k < 0$, the shift by $2^k$ does not. So $x$ [passes exactly when][^exponents] $k \ge 0$.
:::

[^exponents]: ![exponents]
  The exponents $k$. The maps with a filled dot pass, those with a hollow one do not. For the dark dot the inverse passes as well.

::live grp-cosets/stretch

If $x$ and $y$ pass, then $xy$ passes. In our example this is clear, since the exponents $k$ are added. It is so in every group. A set with an associative multiplication and an identity is called a *monoid*. Inverses are not required.

:::atom grp.cosets.one-way-monoid | Closed under products
$M(H)$ contains $e$, and with $x$ and $y$ it contains $xy$. So it is a monoid inside the group $G$.
:::

:::atom grp.cosets.one-way-monoid.proof | First one, then the other
$eHe^{-1} = H$, so $e$ passes. Let $x$ and $y$ pass, and let $h$ be in $H$. Then $yhy^{-1}$ lies in $H$. So $x(yhy^{-1})x^{-1}$ lies in $H$ too. And this is $(xy)h(xy)^{-1}$.
:::

:::atom grp.order.eg-conjugating-into-is-a-monoid | Not a subgroup
$M(H)$ need not contain the inverse of each of its elements. In the example above it contains $d$ and not $d^{-1}$. So "conjugating $H$ into $H$" does not in general define a subgroup.
:::

This is why one must be careful with generators. If generators of $G$ pass, all their products pass. But an element of $G$ may need inverses of the generators too.

::drills who-passes

## If both ways are open

:::atom grp.cosets.one-way-inverse | There and back
Let $H \le G$. The elements $x$ and $x^{-1}$ both pass exactly when $xHx^{-1} = H$.
:::

If $x^{-1}$ passes, then $x^{-1}Hx \subseteq H$. Conjugate by $x$, and get $H \subseteq xHx^{-1}$. If $x$ passes too, we have both inclusions. The other direction is clear.

:::atom grp.cosets.normaliser | The normaliser
Let $H \le G$. The *normaliser* of $H$ in $G$ is the set
$$N_G(H) = \lbrace x \in G : xHx^{-1} = H \rbrace .$$
:::

It consists of the $x$ that pass together with their inverse. The identity does so. If $x$ and $y$ do so, then $x^{-1}$ does so too, and so does $xy$, since $(xy)^{-1} = y^{-1}x^{-1}$ is a product of elements that pass. So the normaliser is a subgroup of $G$.

In any monoid, the elements that have an inverse in the monoid are called *units*.

:::atom grp.cosets.one-way-units | The units
The units of the monoid $M(H)$ form the group $N_G(H)$.
:::

For an inverse of $x$ in $M(H)$ is also its inverse in $G$. So $x$ is a unit exactly when $x$ and $x^{-1}$ both pass.

:::pause
What is the normaliser of the shifts by integers in our group?
+++
$x(t) = 2^kt + b$ and its inverse both pass exactly when $k \ge 0$ and $-k \ge 0$. So $k = 0$. The normaliser consists of the shifts $t \mapsto t + b$, where $b$ is any fraction whose denominator is a power of two.
:::

::drills there-and-back

## The same thing in cosets

Normality can be said with cosets: $xH = Hx$ for all $x$. How does one say that $x$ passes?

:::atom grp.cosets.one-way-sides | One coset in the other
Let $H \le G$ and $x \in G$. Then $xH \subseteq Hx$ exactly when $xHx^{-1} \subseteq H$. And $xH = Hx$ exactly when $xHx^{-1} = H$.
:::

For one only has to multiply by $x^{-1}$ or by $x$ on the right.

:::pause
Write down the maps in $dH$ and in $Hd$. Which coset is the smaller one?
+++
$dH$ consists of the maps $t \mapsto 2(t + m) = 2t + 2m$, and $Hd$ of the maps $t \mapsto 2t + m$. So $dH$ is the smaller one. For example $h_1d$, that is $t \mapsto 2t + 1$, lies in $Hd$ and not in $dH$.
:::

So a left coset [can lie properly inside][^sides] a right coset of the same subgroup. If $H$ is finite, that is impossible, since both have $|H|$ elements.

[^sides]: ![sides]
  The maps $t \mapsto 2t + c$ in the two cosets, one dot for each $c$. The rows go on at both ends.

::live grp-cosets/stretch show=sides

::drills sides

## When it cannot happen

When does $xHx^{-1} \subseteq H$ force the two to be equal?

:::atom grp.order.conjugates-form-antichain | Three ways to be safe
Let $H \le G$ and $x \in G$ with $xHx^{-1} \subseteq H$. If $H$ is finite, or if $H$ has finite index in $G$, or if $x$ has finite order, then $xHx^{-1} = H$.
:::

*If $H$ is finite*, then $xHx^{-1}$ has as many elements as $H$. A part of a finite set with equally many elements is the whole set.

*If $H$ has finite index*, then $xHx^{-1}$ has the same index, for conjugation by $x$ carries the left cosets of $H$ to those of $xHx^{-1}$. As $xHx^{-1}$ lies in $H$, the indices multiply: its index in $G$ is $[G : H]$ times its index in $H$. As $[G : H]$ is finite, one may divide by it. So the index in $H$ is $1$.

*If $x$ has finite order $n$*, use that products pass. $x$ and $e$ pass, so $x^{n-1}$ passes. And $x^{n-1} = x^{-1}$. So both $x$ and its inverse pass.

The first two proofs count, once elements and once cosets. The third counts nothing. It finds the inverse among the products.

:::recall guess
Three ways to be safe. So in an example $H$ is infinite and has infinite index, and $x$ has infinite order.
:::

::drills safe

:::atom grp.order.false-conjugate-inside-is-equal | Without an assumption
*"If $xHx^{-1} \subseteq H$, then $xHx^{-1} = H$."*

Our example refutes this: $dHd^{-1}$ consists of the shifts by even integers, and $H$ of the shifts by all integers.
:::

In our example one can go on for ever. If one conjugates again and again by $d$, one gets the shifts by the integer multiples of $2$, of $4$, of $8$, and so on, [one inside the other][^nested]. If one conjugates by $d^{-1}$, the groups grow.

[^nested]: ![nested]
  The groups $H$, $dHd^{-1}$, $d^2Hd^{-2}$ and $d^3Hd^{-3}$, as marks on a ruler. The rows go on at both ends.

:::pause
Which shifts lie in all of the groups $d^nHd^{-n}$ with $n \ge 0$? Which shifts lie in at least one of the groups $d^{-n}Hd^n$?
+++
A shift by $b$ that lies in all of the first groups has an integer $b$ that is divisible by every power of $2$. So $b = 0$, since an integer other than $0$ is divisible by only finitely many powers of $2$. The second groups consist of the shifts by the integer multiples of $\frac{1}{2^n}$. Together they contain exactly the shifts by fractions whose denominator is a power of two.
:::

## A test that is safe

:::atom grp.cosets.one-way-generators | Generators with their inverses
Let $H \le G$, and let $T$ be a subset of $G$ that contains with each element its inverse. If every $t$ in $T$ passes for $H$, then $xHx^{-1} = H$ for all $x$ in the subgroup generated by $T$. If $T$ generates $G$, then $H$ is normal in $G$.
:::

:::atom grp.cosets.one-way-generators.proof | Use the normaliser
Let $t$ be in $T$. Then $t$ and $t^{-1}$ pass, so $tHt^{-1} = H$, and $t$ lies in $N_G(H)$. This is a subgroup. So it contains the subgroup generated by $T$.
:::

::drills repair

If someone has tested only the generators and not their inverses, look for one of the three assumptions: $H$ finite, or of finite index, or each generator of finite order. If one of them holds, nothing is missing.

## What to take with you

- From $xHx^{-1} \subseteq H$ one may not conclude that the two are equal. One may if $H$ is finite, or has finite index, or if $x$ has finite order.
- The elements that pass a test may contain $e$ and be closed under products, and still not contain their inverses. Then they form only a monoid. Its units form a group.
- To repair a test on generators, add the inverses of the generators.

:::write whole-proof proof | A proof from memory
Let $H$ be a subgroup of a group $G$. Say that $x$ in $G$ passes if $xHx^{-1} \subseteq H$.

(a) Prove that $xy$ passes if $x$ and $y$ do.

(b) Prove that $xHx^{-1} = H$ holds exactly when $x$ and $x^{-1}$ both pass.

(c) Let $T$ generate $G$, let it contain the inverse of each of its elements, and let every $t$ in $T$ pass. Prove that $H$ is normal in $G$.
+++ hint
For (b) conjugate the inclusion for $x^{-1}$ by $x$. For (c) every element of $G$ other than $e$ is a product of elements of $T$.
+++
(a) We have $(xy)H(xy)^{-1} = x(yHy^{-1})x^{-1} \subseteq xHx^{-1} \subseteq H$.

(b) Let both pass. Then $x^{-1}Hx \subseteq H$. Conjugate by $x$, and get $H \subseteq xHx^{-1}$. With $xHx^{-1} \subseteq H$ this gives equality. Conversely let $xHx^{-1} = H$. Then $x$ passes. Conjugate the equation by $x^{-1}$, and get $H = x^{-1}Hx$. So $x^{-1}$ passes too.

(c) Every element of $G$ is a product of elements of $T$ and their inverses. These inverses lie in $T$ as well. So every element of $G$ is $e$ or a product of elements that pass, and by (a) it passes. So $xHx^{-1} \subseteq H$ for all $x$ in $G$, and $H$ is normal.
:::

## Problems

In the first problem $gHg^{-1} \subsetneq H$ means that $gHg^{-1}$ lies in $H$ and is not equal to it. In the second one $\langle S \rangle$ is the subgroup generated by $S$, and $N \trianglelefteq G$ means that $N$ is normal in $G$. Its step (5) calls this *condition 2*: $gNg^{-1} \subseteq N$ for every $g$ in $G$. In the third one $A_3$ is the subgroup with three elements of the group $S_3$ of the permutations of three things, and a *preorder* is a relation with $H \preccurlyeq H$, and with $H \preccurlyeq L$ whenever $H \preccurlyeq K$ and $K \preccurlyeq L$. Put $H$ and $K$ into one class if $H \preccurlyeq K$ and $K \preccurlyeq H$. The theorem on preorders says that then $\preccurlyeq$ also compares the classes, whichever members one takes, and that it is a partial order on them. A set with a partial order is a *poset*: two classes that are each $\preccurlyeq$ the other are equal. A *Hasse diagram* is a picture of a poset in which each member is joined to the next larger ones above it.

::problem x.grp.cosets.normal-subgroups.14

::problem x.grp.cosets.normal-subgroups.15

::problem x.grp.order.poset.17
