---
id: dev.grp.cosets.one-way-monoid.into-itself
title: Can a subgroup be conjugated into itself without filling itself?
status: draft
commission: one-way in docs/proposals/levels/designs/quotient-group.yaml
purpose: >-
  For a reader who knows how normality is tested on generators: a subgroup that is conjugated properly into itself,
  what the elements that do this have in common, and why it can only happen when everything in sight is infinite.
assumes:
  - {atom: grp.cosets.normal-subgroup, capability: apply}
  - {atom: grp.cosets.normality-on-generators, capability: apply}
  - {atom: grp.foundations.order-of-element, capability: apply}
---

Take the maps $t \mapsto 2^kt + b$ of the real line, where $k$ is an integer and $b$ is a fraction whose denominator is a power of two. One may do one of them after another, and one may undo each of them, and the result is again such a map. So they form a group $G$.

In $G$ there are the shifts by integers, $h_m(t) = t + m$. They form a subgroup $H$. And there is the doubling $d(t) = 2t$. What becomes of $H$ if one conjugates it by $d$?

First halve, then shift by $m$, then double: $t$ goes to $\frac t2$, to $\frac t2 + m$, and to $t + 2m$. So

$$d\,h_m\,d^{-1} = h_{2m} .$$

Every shift by an integer becomes a shift by an even integer. So $dHd^{-1}$ [lies in $H$, but it does not fill $H$][^ruler].

[^ruler]: ![ruler]
  The shifts by integers as marks on a ruler, and the same shifts conjugated by $d$.

:::pause
And what becomes of $H$ if one conjugates it by halving instead, that is, by $d^{-1}$?
+++
$d^{-1}h_md$ is the shift by $\frac m2$. So $H$ becomes the group of the shifts by all multiples of $\frac12$. It contains $H$, and it is larger.
:::

This looks strange. Conjugation by $d$ is an isomorphism from $H$ to $dHd^{-1}$. So the part is a perfect copy of the whole.

## A test that is not fair to inverses

:::atom grp.cosets.one-way-test | Passing the test
Let $H$ be a subgroup of a group $G$, and let $x$ be in $G$. We say that $x$ *passes* for $H$ if $xHx^{-1} \subseteq H$. The set of all $x$ that pass is $M(H)$.
:::

So $d$ passes, and $d^{-1}$ does not.

:::pause
Which of the maps $x(t) = 2^kt + b$ pass for the shifts by integers?
+++
$x h_m x^{-1}$ is the shift by $2^km$. The number $b$ does not matter. If $k \ge 0$, all these shifts lie in $H$. If $k < 0$, the shift by $2^k$ does not. So $x$ passes exactly when $k \ge 0$.
:::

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

## If both ways are open

:::atom grp.cosets.one-way-inverse | There and back
Let $H \le G$. The elements $x$ and $x^{-1}$ both pass exactly when $xHx^{-1} = H$.
:::

If $x^{-1}$ passes, then $x^{-1}Hx \subseteq H$. Conjugate by $x$, and get $H \subseteq xHx^{-1}$. If $x$ passes too, we have both inclusions. The other direction is clear.

:::atom grp.cosets.normaliser | The normaliser
Let $H \le G$. The *normaliser* of $H$ in $G$ is the set
$$N_G(H) = \lbrace x \in G : xHx^{-1} = H \rbrace .$$
:::

It is a subgroup of $G$. It consists of the elements of the monoid $M(H)$ whose inverse also lies in $M(H)$. In any monoid such elements are called *units*.

:::atom grp.cosets.one-way-units | The units
The units of the monoid $M(H)$ form the group $N_G(H)$.
:::

:::pause
What is the normaliser of the shifts by integers in our group?
+++
$x(t) = 2^kt + b$ and its inverse both pass exactly when $k \ge 0$ and $-k \ge 0$. So $k = 0$. The normaliser consists of the shifts $t \mapsto t + b$, where $b$ is any fraction whose denominator is a power of two.
:::

## The same thing in cosets

Normality can be said with cosets: $xH = Hx$. How does one say that $x$ passes?

:::atom grp.cosets.one-way-sides | One coset in the other
Let $H \le G$ and $x \in G$. Then $xH \subseteq Hx$ exactly when $xHx^{-1} \subseteq H$. And $xH = Hx$ exactly when $xHx^{-1} = H$.
:::

For one only has to multiply by $x^{-1}$ or by $x$ on the right.

:::pause
Write down the maps in $dH$ and in $Hd$. Which coset [is the smaller one][^sides]?
+++
$dH$ consists of the maps $t \mapsto 2(t + m) = 2t + 2m$, and $Hd$ of the maps $t \mapsto 2t + m$. So $dH$ is the smaller one. For example $h_1d$, that is $t \mapsto 2t + 1$, lies in $Hd$ and not in $dH$.
:::

[^sides]: ![sides]
  The maps $t \mapsto 2t + c$, one dot for each integer $c$. The two cosets $dH$ and $Hd$ consist of such maps.

So a left coset can lie properly inside a right coset of the same subgroup. If $H$ is finite, that is impossible, since both have $|H|$ elements.

## When it cannot happen

Take all this together: which assumption makes $xHx^{-1} \subseteq H$ an equality?

:::atom grp.order.conjugates-form-antichain | Three ways to be safe
Let $H \le G$ and $x \in G$ with $xHx^{-1} \subseteq H$. If $H$ is finite, or if $H$ has finite index in $G$, or if $x$ has finite order, then $xHx^{-1} = H$.
:::

*If $H$ is finite*, then $xHx^{-1}$ has as many elements as $H$. A part of a finite set with equally many elements is the whole set.

*If $H$ has finite index*, then $xHx^{-1}$ has the same index, for conjugation by $x$ carries the left cosets of $H$ to those of $xHx^{-1}$. As $xHx^{-1}$ lies in $H$, its index is $[G : H]$ times its index in $H$. So the index in $H$ is $1$.

*If $x$ has finite order $n$*, use that products pass. $x$ passes, so $x^{n-1}$ passes. And $x^{n-1} = x^{-1}$. So both $x$ and its inverse pass.

:::atom grp.order.false-conjugate-inside-is-equal | Without an assumption
*"If $xHx^{-1} \subseteq H$, then $xHx^{-1} = H$."*

Our example refutes this: $dHd^{-1}$ consists of the shifts by even integers, and $H$ of the shifts by all integers.
:::

In this example $H$ must be infinite, its index must be infinite, and $d$ must have infinite order. One can go on for ever. If one conjugates again and again by $d$, one gets the shifts by multiples of $2$, of $4$, of $8$, and so on, [one inside the other][^nested]. If one conjugates by $d^{-1}$, the groups grow.

[^nested]: ![nested]
  The groups $H$, $dHd^{-1}$, $d^2Hd^{-2}$ and $d^3Hd^{-3}$, as marks on a ruler.

:::pause
Which shifts lie in all of the groups $d^nHd^{-n}$ with $n \ge 0$? Which shifts lie in at least one of the groups $d^{-n}Hd^n$?
+++
A shift by $b$ that lies in all of the first groups has a $b$ that is divisible by every power of $2$. So $b = 0$. The second groups consist of the shifts by multiples of $\frac{1}{2^n}$. Together they contain exactly the shifts by fractions whose denominator is a power of two.
:::

## A test that is safe

:::atom grp.cosets.one-way-generators | Generators with their inverses
Let $H \le G$, and let $T$ be a subset of $G$ that contains with each element its inverse. If every $t$ in $T$ passes for $H$, then $xHx^{-1} = H$ for all $x$ in the subgroup generated by $T$. If $T$ generates $G$, then $H$ is normal in $G$.
:::

:::atom grp.cosets.one-way-generators.proof | Use the normaliser
Let $t$ be in $T$. Then $t$ and $t^{-1}$ pass, so $tHt^{-1} = H$, and $t$ lies in $N_G(H)$. This is a subgroup. So it contains the subgroup generated by $T$.
:::

If someone has tested only the generators and not their inverses, look for one of the three assumptions: $H$ finite, or of finite index, or each generator of finite order. If one of them holds, nothing is missing.

## What to take with you

- An inclusion between two things of the same kind is an equality only if something is finite. Look for what is finite.
- If a condition is not symmetric in $x$ and $x^{-1}$, the elements that satisfy it may form only a monoid. Its units form a group.
- To repair a test on generators, add the inverses of the generators.

## Problems

In the first problem $gHg^{-1} \subsetneq H$ means that $gHg^{-1}$ lies in $H$ and is not equal to it. In the second one $\langle S \rangle$ is the subgroup generated by $S$. In the third one a *preorder* is a relation with $H \preccurlyeq H$, and with $H \preccurlyeq L$ whenever $H \preccurlyeq K$ and $K \preccurlyeq L$. The theorem on preorders says that it gives an order on the classes of elements with $H \preccurlyeq K$ and $K \preccurlyeq H$. A *Hasse diagram* is a picture of an order in which each thing is joined to the next larger ones above it.

::problem x.grp.cosets.normal-subgroups.14

::problem x.grp.cosets.normal-subgroups.15

::problem x.grp.order.poset.17
