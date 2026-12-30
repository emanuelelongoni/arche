---
id: dev.grp.self.three-quarters.sixty-one-of-eighty
title: When does a symmetry turn every element into its inverse?
status: draft
commission: the reading "when-symmetry-invert-everything" of the inquiry "aut" in docs/proposals/levels
mathematics: dev.grp.self.three-quarters.sixty-one-of-eighty/mathematics.yaml
assumes: []
raised: 2026-12-29
mathematics-changed: yes
---

Somebody tells you about a group with $80$ elements and a symmetry of this group, that is, an automorphism. It turns $61$ of the elements into their inverses. About the other $19$ you hear nothing.

:::write guess line
What does the symmetry do with the other $19$? And what could you say if it had been $60$?
:::

## More than half?

If a symmetry $f$ turns *every* element into its inverse, the group is commutative. [We know this already](/read/dev.grp.self.no-three.exactly-three). But here some elements are missing.

Let $S$ be the set of all $x$ with $f(x) = x^{-1}$. A subgroup that has more than half of the elements [is the whole group](/read/dev.grp.cosets.lagrange.equal-cosets). So more than $40$ would be enough, if $S$ were a subgroup. *Is it?*

:::pause
Take $S_3$ and the symmetry that changes nothing. Which elements does it turn into their inverses?
+++
Those with $x = x^{-1}$: the identity and the three exchanges. These are four of six, more than half. But the other two do not follow, and $S_3$ is not commutative. And $4$ does not divide $6$, so $S$ is no subgroup.
:::

Where does it fail? Let $x$ and $y$ be in $S$. Is $xy$ in $S$? We have $f(xy) = f(x)f(y) = x^{-1}y^{-1}$. It ought to be $(xy)^{-1} = y^{-1}x^{-1}$. *This is right exactly if $x$ and $y$ commute.*

A failure, but an instructive one. It says: if $x$, $y$ and also $xy$ lie in $S$, then $x$ and $y$ commute.

## Two large sets

Now let $S$ have more than three quarters of the elements. Fix an $x$ in $S$. For how many $y$ do both $y$ and $xy$ lie in $S$?

The $y$ in $S$ are more than three quarters. The $y$ with $xy$ in $S$ form the set $x^{-1}S$, which has as many elements as $S$. So these, too, are more than three quarters. [Two such sets must overlap][^overlap] in more than half of the group.

[^overlap]: ![overlap]
  Two bars, each longer than three quarters. What they have in common is longer than one half.

:::pause
What follows for $x$?
+++
$x$ commutes with every $y$ in the common part, so with more than half of the group. The elements that commute with $x$ form a *subgroup*: $e$ is one of them, and if $u$ and $v$ commute with $x$, so does $u^{-1}v$. A subgroup with more than half of the elements is the whole group, and $x$ commutes with everything.
:::

So every $x$ in $S$ lies in the centre. So the centre has more than three quarters of the elements. It is a subgroup, by the same calculation for every $x$ at once. So it is everything, and the group is commutative. Now $S$ is a subgroup, by the calculation above. It has more than half of the elements, and so it is everything, too.

:::atom grp.self.three-quarters | More than three quarters
Let $f$ be a symmetry of a finite group $G$ with $f(x) = x^{-1}$ for more than $\frac34$ of all elements $x$. Then $G$ is commutative, and $f(x) = x^{-1}$ for *all* $x$.
:::

Note how often "more than half" was used: for the elements that commute with $x$, for the centre and for $S$. At the beginning we could not assume that $S$ is a subgroup. The step with the elements that commute with $x$ shows that the elements of $S$ commute with each other, and only then do we know that $S$ is a subgroup. The step with the centre gives the first conclusion, that the whole group is commutative.

*And $60$?* That is exactly three quarters. In the group of the square, six of the eight elements are their own inverses. So the symmetry that changes nothing turns three quarters into their inverses, and the group is not commutative. From this one gets a group with $80$ elements: pair the elements of the square's group with the numbers modulo $10$, and let $f(g, x) = (g, -x)$. This turns $6 \cdot 10 = 60$ elements into their inverses. So $60$ are not enough.

::live grp-aut/inverted

::drills overlap

## A symmetry that leaves only the identity alone

There is a second assumption that leads to the same end, and it does not count inverted elements at all.

Let $f$ be a symmetry of a finite group with $f(f(x)) = x$ for all $x$. And let it leave nobody alone except $e$. *Then it turns every element into its inverse.* Where does the inverse come from?

Try it with elements of a special form. Let $x = a^{-1}f(a)$.

:::pause
Calculate $f(x)$.
+++
$f(x) = f(a)^{-1}f(f(a)) = f(a)^{-1}a = \bigl(a^{-1}f(a)\bigr)^{-1} = x^{-1}$.
:::

So all elements of this form are turned over. It remains to see that *every* element has this form. Suppose that $a$ and $b$ give the same element, $a^{-1}f(a) = b^{-1}f(b)$. Then $ba^{-1} = f(b)f(a)^{-1} = f(ba^{-1})$. So $f$ leaves $ba^{-1}$ alone, so $ba^{-1} = e$ and $a = b$. So different $a$ give different elements. In a *finite* group one then reaches all elements.

:::atom grp.homs.fixed-point-free-automorphism | Only the identity stays
Let $f$ be a symmetry of a finite group $G$ that leaves only $e$ alone.

1. Every element of $G$ can be written as $a^{-1}f(a)$ in exactly one way.
2. If also $f(f(x)) = x$ for all $x$, then $f(x) = x^{-1}$ for all $x$. So $G$ is commutative, and it has an odd number of elements.
:::

Why odd? If the number were even, [there would be an element of order two](/read/dev.grp.foundations.even-order-has-involution.left-alone). It is its own inverse, so $f$ would leave it alone.

:::atom grp.homs.false-fixed-point-free-infinite | Without finite?
"The first part is also true for infinite groups."

No. In the group $\mathbb Z$ of all integers with addition $f(a) = -a$ is a symmetry that leaves only $0$ alone. But $-a + f(a) = -2a$ is always even. One never reaches $1$.
:::

The elements are still all different. But in an infinite set this does not mean that they are all there.

::drills nobody-stays

:::recall guess
With $61$ it turns *all* $80$ into their inverses, and the group is commutative. With $60$ one can say nothing of this kind.
:::

:::write whole-proof proof | More than three quarters
Let $f$ be a symmetry of a finite group $G$, and let $f(x) = x^{-1}$ for more than $\frac34$ of the elements. Show that $f(x) = x^{-1}$ for all $x$.
+++ hint
Fix $x$ in $S$ and look at $S$ and $x^{-1}S$.
+++
Let $G$ have $n$ elements and let $S$ be the set of all $x$ with $f(x) = x^{-1}$.

Let $x$ be in $S$. The map $y \mapsto x^{-1}y$ is injective, so $x^{-1}S$ has as many elements as $S$. Outside $S$ and outside $x^{-1}S$ there lie less than $\frac n4$ elements each. So less than $\frac n2$ elements lie outside one of them, and more than $\frac n2$ lie in both. Let $y$ be one of these. Then $x$, $y$ and $xy$ lie in $S$, so
$$y^{-1}x^{-1} = (xy)^{-1} = f(xy) = f(x)f(y) = x^{-1}y^{-1},$$
and $xy = yx$. The elements that commute with $x$ form a subgroup, for it contains $e$, and with $u$ and $v$ also $u^{-1}v$. It has more than $\frac n2$ elements. The number of elements of a subgroup divides $n$, so it is $G$. So $x$ lies in the centre.

So the centre contains $S$ and has more than $\frac n2$ elements. It is a subgroup, too, so it is $G$, and $G$ is commutative. For $x, y$ in $S$ we now have $f(xy) = x^{-1}y^{-1} = (xy)^{-1}$ and $f(x^{-1}) = x = (x^{-1})^{-1}$. So $S$ is a subgroup with more than $\frac n2$ elements, and $S = G$.
:::

## What to take with you

- A set can be used even if one does not know that it is a subgroup. Look at what the product of two of its elements says.
- Two sets with more than three quarters each have more than half in common.
- More than half of a finite group, if it is a subgroup, is everything.
- $a^{-1}f(a)$ measures how far $f$ moves $a$. If $G$ is finite and $f$ leaves only $e$ alone, these elements fill $G$.

## Problems

:::write noisy proof | A machine that is sometimes wrong
Let $G$ be a finite commutative group and $H$ another commutative group, both with a plus sign. Let $h$ be a homomorphism from $G$ to $H$ that you do not know. You have a machine that computes a function $g$ from $G$ to $H$. For more than three quarters of all $x$ it is right, $g(x) = h(x)$. You do not know for which.

(a) Show that two different homomorphisms from $G$ to $H$ agree on at most half of $G$. So $h$ is determined by $g$.

(b) Fix $x$. For each $r$ in $G$ ask the machine twice and calculate $g(x + r) - g(r)$. Show that for more than half of all $r$ the result is $h(x)$.

(c) So how does one find $h(x)$ without a mistake, even if $g(x)$ itself is wrong?

(d) Let $G$ be the group of all rows of $n$ zeros and ones, added modulo two, and $H$ the group with two elements. Fix $x$. In each of an odd number of rounds you choose a new $r$ from $G$ by chance, every element with the same probability and independently of the other rounds, and calculate $g(x + r) - g(r)$. At the end you take the majority. What does this guarantee for *every* $x$ that asking for $g(x)$ many times does not?
+++ hint
For (b): for how many $r$ is $g(r)$ wrong? For how many is $g(x + r)$ wrong?
+++
(a) Let $h$ and $h'$ be two homomorphisms. They agree at $0$. If they agree at $u$ and $v$, then $h(u - v) = h(u) - h(v) = h'(u) - h'(v) = h'(u - v)$. So the elements on which they agree form a subgroup. If it is not all of $G$, it has at most half of the elements. If $h$ and $h'$ both agree with $g$ on more than three quarters of $G$, they agree with each other on more than half, so $h = h'$.

(b) $g(r)$ is wrong for less than a quarter of all $r$. When $r$ runs through $G$, so does $x + r$. So $g(x + r)$ is wrong for less than a quarter as well. So for more than half of all $r$ both are right, and then $g(x + r) - g(r) = h(x + r) - h(r) = h(x)$.

(c) Calculate $g(x + r) - g(r)$ for all $r$ and take the value that occurs for more than half of them. There is only one such value, and it is $h(x)$.

(d) The machine computes a function. If $g(x)$ is wrong, it is wrong every time one asks. So for such an $x$ asking again does not help. With the differences it is otherwise. Let $g$ be right for the part $q > \frac34$ of all elements. By (b) each round is right with a probability $p \ge 1 - 2(1 - q) = 2q - 1 > \frac12$, and this holds for *every* $x$.

So for every fixed $x$ the probability that the majority of the rounds gives $h(x)$ tends to $1$ as the odd number of rounds grows. Let $K$ be the number of right rounds among $m$. The mean of $K$ is $mp$, and since the rounds are independent, the mean of $(K - mp)^2$ is $mp(1 - p) \le \frac m4$. If the majority is wrong, then $K < \frac m2$, so $(K - mp)^2 \ge m^2\bigl(p - \tfrac12\bigr)^2$. So this happens with a probability of at most
$$\frac{m/4}{m^2\bigl(p - \frac12\bigr)^2} \le \frac1{4m\bigl(2q - \frac32\bigr)^2},$$
and for large $m$ this is as small as one likes.
:::

::problem x.grp.self.order-three
