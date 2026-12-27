---
id: dev.lin.dimension.equal.two-for-one
title: What does equal dimension buy?
status: draft
commission: the reading "what-equal-dimension-buy" of the inquiry "dimension" in docs/proposals/levels (issue 1297)
checks: dev.lin.dimension.equal.two-for-one/checks/
mathematics: dev.lin.dimension.equal.two-for-one/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

Is there a polynomial of degree at most $4$ that has the values $3, 1, 4, 1, 5$ at the places $0, 1, 2, 3, 4$?

One thing is easy. There is *at most one*. For if $p$ and $q$ both had these values, then $p - q$ would have the five roots $0, 1, 2, 3, 4$. But a polynomial of degree at most $4$ that is not $0$ has at most four roots. So $p - q = 0$.

This says nothing about whether there is one. It only says that two are too many. Suppose that we found one by calculating. For five other values we would have to calculate again.

:::write guess line
Is there such a polynomial for *every* choice of five rational values? Guess, and say why in one line.
:::

## What the map loses, and what it reaches

Let $P$ be the space of the polynomials of degree at most $4$, with rational coefficients. The map

$$T(p) = (p(0),\ p(1),\ p(2),\ p(3),\ p(4))$$

from $P$ to $\mathbb{Q}^5$ is linear. We ask what $T$ *reaches*, that is, which lists are values. We know what $T$ *loses*, that is, which polynomials are sent to $0$: nothing but $0$ itself. For if $T(p) = 0$, then $p$ has five roots, and $p = 0$.

Now look at the basis $1, x, x^2, x^3, x^4$ of $P$. Since $T$ is injective, [the images of these five are independent](/read/dev.lin.bases.maps.any-values). So they are five independent vectors in a space of dimension $5$. But then [they are a basis](/read/dev.lin.dimension.size.changing-places), and $T$ reaches everything.

There is a polynomial for *every* choice of five rational values. [No formula was needed][^curve]. We used two facts: there are never two, and both spaces have dimension $5$.

[^curve]: ![curve]
  The only polynomial of degree at most $4$ through the five points. In this case it is $x^4 - \tfrac{47}{6}x^3 + 19x^2 - \tfrac{85}{6}x + 3$.

::live lin-dimension/own-points

:::atom lin.dimension.injective-iff-surjective | Between spaces of equal finite dimension, injective means surjective
Let $V$ and $W$ be vector spaces over a field with $\dim V = \dim W = n$ finite, and let $T : V \to W$ be linear. Then the following are equivalent.

- $T$ is injective.
- $T$ is surjective.
- $T$ is bijective.
:::

One direction we have just seen, with $5$ in the place of $n$. For the other let $T$ be surjective. Then the images of the $n$ vectors of a basis of $V$ span $W$. Now $n$ vectors that span a space of dimension $n$ are a basis. So they are independent. If $T(\sum c_i b_i) = 0$, then $\sum c_i T(b_i) = 0$, and all $c_i$ are $0$. So $T$ is injective.

*Two problems for the price of one.* There are two questions about the equations $T(v) = w$. Is there a solution for *every* $w$? And is there *never* more than one? Between spaces of the same finite dimension the answers agree, so you may answer the easier question. For the second one it is enough to look at $w = 0$.

:::pause
Let $q$ be any polynomial. Is there a polynomial $p$ with $p + p' = q$? Do not calculate it.
+++
Yes, and exactly one. Let $d$ be a number that is at least the degree of $q$. The map $T(p) = p + p'$ sends the space of the polynomials of degree at most $d$ to itself. If $p \neq 0$, then $p + p'$ has the same degree as $p$, since $p'$ has a smaller one or is $0$. So $T(p) \neq 0$. Hence $T$ is injective, and so it is surjective. So there is exactly one solution in this space. And there is none outside of it, because a solution has the same degree as $q$, or is $0$.
:::

::drills free

## What is lost, and what is left

What if a map does lose something? If it starts from a space of finite dimension, then the dimension of its image is smaller than that of the space, and one can say exactly by how much.

Take any linear map $T : V \to Y$, where $V$ has finite dimension. Take a basis of the kernel, and [complete it to a basis of $V$](/read/dev.lin.bases.existence.always-a-basis). The vectors of the first part go to $0$. What happens to the vectors that were added?

[^parts]: ![parts]
  A basis of $V$ in two parts. The shaded part is a basis of the kernel and goes to $0$. The other part goes to a basis of the image.

:::atom grp.linear.range-basis-from-kernel | A basis of the image from a basis of the kernel
Let $V$ and $Y$ be vector spaces over a field, of any dimension, and let $T : V \to Y$ be linear. Let $B_0$ be a basis of $\ker T$, let $B$ be a basis of $V$ that contains $B_0$, and let $A$ be the set of the added vectors. Then $T$ is injective on $A$, and the images of the vectors in $A$ are a basis of the image of $T$.
:::

*They span the image.* Each $v$ is a combination of $B$. Apply $T$: the part from $B_0$ becomes $0$, and a combination of the images of $A$ is left.

*They are independent.* Let $\sum c_i T(a_i) = 0$ with different $a_i$ in $A$. Then $T(\sum c_i a_i) = 0$, so $\sum c_i a_i$ lies in the kernel. So it is a combination of $B_0$ as well. But $B$ is independent, and so all $c_i$ are $0$. This also shows that no two vectors of $A$ have the same image.

Now count [the two parts][^parts].

:::atom grp.linear.rank-nullity | The dimensions of kernel and image
Let $T : V \to Y$ be linear, and let $V$ have finite dimension. Then the image of $T$ has finite dimension, and

$$\dim V = \dim \ker T + \dim \operatorname{im} T .$$
:::

The dimension of the image is called the *rank* of $T$.

:::aloud
$\ker T$ | the kernel of T
$\operatorname{im} T$ | the image of T
:::

::live lin-dimension/own-balance

So the dimension of $V$ is divided into two parts: what is lost, and what arrives. The space $Y$ does not occur in the formula: it may be as large as you like.

The first statement follows from this one. If $\dim V = \dim W$ is finite, then the kernel is $0$ exactly if the image has the full dimension, that is, if it is all of $W$.

:::pause
Let $V$ have dimension $n \ge 1$, and let $T : V \to K$ be a linear map to the scalars that is not $0$ everywhere. What is the dimension of the kernel? What does this say about *one* equation $a_1x_1 + \dots + a_nx_n = 0$ in which not all coefficients are $0$?
+++
The image is a subspace of $K$ and not $0$. Since $\dim K = 1$, it is all of $K$. So the kernel has dimension $n - 1$. One equation whose coefficients are not all $0$ takes away exactly one dimension.
:::

::drills balance

## The same space, up to names

When are two spaces *isomorphic*, that is, when is there a bijective linear map between them? Such a map sends a basis to a basis. And if two bases can be matched, let $T$ send each vector to its partner. There is such a linear map, and it is bijective, because it sends a basis to a basis. So only the size of a basis counts.

:::atom lin.exchange.isomorphic | One number decides whether two spaces are isomorphic
Let $V$ and $Y$ be vector spaces over the same field $K$, with bases $(b_i)$ and $(c_j)$. Then $V \cong Y$ if and only if the two bases can be matched one to one.

In particular two spaces of finite dimension over $K$ are isomorphic if and only if they have the same dimension. Every space of dimension $n$ is isomorphic to $K^n$. And if $K$ has $q$ elements and $\dim V = n$, then $V$ has $q^n$ elements.
:::

The last sentence counts the lists of $n$ coordinates. The one before is astonishing. There are very many vector spaces: polynomials, sequences, solutions of equations, magic squares. If the field is fixed and the dimension is finite, then one number says everything about a space that can be said with adding and scaling alone.

But be careful with "the same". The isomorphism from $V$ to $K^n$ comes from a basis of $V$, and in general there are many bases. So in general $V$ is like $K^n$ in many ways, and [nothing in $V$ singles one of them out][^choice].

[^choice]: There are isomorphisms that need no choice. One of them appears if one forms [the space of all linear maps from $V$ to the scalars](/inquiry/dual), and then does the same once more with that space.

::drills same

## Where it stops

That injective means surjective was shown for finite dimension. Is this necessary?

:::atom lin.exchange.false-shift | Does injective mean surjective in every space?
Let $V$ be a vector space over a field, and let $T : V \to V$ be linear and injective. Then $T$ is surjective.
:::

:::pause
This is false. Look for a map on a space of sequences. And does surjective imply injective?
+++
Take the sequences with [only finitely many entries different from $0$][^shift], and move every entry one place on:

$$T(a_0, a_1, a_2, \dots) = (0, a_0, a_1, \dots) .$$

Nothing is lost, but $(1, 0, 0, \dots)$ is not reached. The map $S(a_0, a_1, a_2, \dots) = (a_1, a_2, a_3, \dots)$ goes the other way. It reaches everything, and it loses the first entry. So it is surjective and not injective. Write $1$ for the map that changes nothing. Then $S \circ T = 1$, but $T \circ S \neq 1$.
:::

[^shift]: ![shift]
  Every entry moves one place on, and $0$ comes to the first place.

The proof used that $n$ independent vectors in a space of dimension $n$ leave no room. An infinite basis can lose a vector and still be matched with the whole. You know this from sets. A map from a *finite* set to itself that is injective is surjective. The map $n \mapsto n + 1$ on the numbers $0, 1, 2, \dots$ is injective and does not reach $0$.

::drills infinite

:::write whole-proof proof | Kernel and image
Let $T : V \to Y$ be linear, and let $V$ have finite dimension. Prove without looking back that $\dim V = \dim \ker T + \dim \operatorname{im} T$. Then conclude: if $\dim V = \dim Y$, then $T$ is injective if and only if it is surjective.
+++ hint
Begin with a basis of the kernel, and complete it to a basis of $V$.
+++
The kernel is a subspace of $V$, so it has a finite basis $b_1, \dots, b_k$. Complete it to a basis $b_1, \dots, b_k, a_1, \dots, a_m$ of $V$. So $\dim V = k + m$. We show that $T(a_1), \dots, T(a_m)$ is a basis of the image.

*They span.* Let $v = \sum r_i b_i + \sum c_j a_j$. Then $T(v) = \sum c_j T(a_j)$, since $T(b_i) = 0$.

*They are independent.* Let $\sum c_j T(a_j) = 0$. Then $\sum c_j a_j$ lies in the kernel, so $\sum c_j a_j = \sum r_i b_i$ for some $r_i$. The $b_i$ and $a_j$ together are independent, so all $c_j$ are $0$.

So $\dim \operatorname{im} T = m$, and the formula is proved.

Now let $\dim V = \dim Y = n$. The map $T$ is injective if and only if $\ker T = \{0\}$, that is, $\dim \ker T = 0$. By the formula this is the same as $\dim \operatorname{im} T = n$. And a subspace of $Y$ of dimension $n$ is all of $Y$. So this is the same as $T$ being surjective.
:::

:::recall guess
This was your guess about the five values:
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Let $T$ be linear between spaces of the same finite dimension. If $T(v) = 0$ only for $v = 0$, then every equation $T(v) = w$ has exactly one solution.
- What a map loses and what it reaches add up to the dimension of the space where it starts.
- Over a given field two spaces of finite dimension are isomorphic if and only if they have the same dimension. But in general the isomorphism has to be chosen.
- With infinite dimension a map may lose nothing and still not reach everything.
:::

## Problems

:::note
![plate]
A plate. The numbers on the border are given, the others are wanted.
:::

:::write temperatures proof | Temperatures
A plate consists of finitely many cells of a square grid. Two cells are neighbours if they share a side. Some of them are *border cells*, and there the temperature is given. Each of the other cells is an *inner cell*: all its four neighbours belong to the plate, and its temperature is to be the mean of the four temperatures of its neighbours. There is at least one inner cell.

(a) Show that there is at most one way to fill in the temperatures of the inner cells.

(b) Show that there is always a way.

(c) Let all temperatures on the border lie between $0$ and $100$. Show that then all the others do too.
+++ hint
For (a): take the difference of two solutions. It is $0$ on the border. Look at the inner cell where it is greatest. What about its neighbours?
+++ hint
For (b): the unknowns are the temperatures of the $n$ inner cells, and there is one condition for each. Which linear map from $\mathbb{R}^n$ to $\mathbb{R}^n$ belongs to it?
+++
*A remark first.* Let a filling satisfy the condition in all inner cells, and let $m$ be the greatest temperature on the whole plate. Then $m$ occurs on the border. For let an inner cell have the temperature $m$. It is the mean of four numbers that are at most $m$, so all four are $m$. So its right neighbour has the temperature $m$. Go on to the right. The plate is finite, so one comes at last to a cell that is not an inner one, and it lies on the border and has the temperature $m$. In the same way the least temperature occurs on the border.

(a) Let $f$ and $g$ be two solutions with the same border. The difference $f - g$ satisfies the condition too, and it is $0$ on the border. By the remark its greatest and its least value are $0$. So $f = g$.

(b) Let there be $n$ inner cells. For $f$ in $\mathbb{R}^n$ put $0$ on the border, and let $T(f)$ have in each inner cell the number $f(\text{cell})$ minus the mean of the four neighbours. This is a linear map from $\mathbb{R}^n$ to $\mathbb{R}^n$. If $T(f) = 0$, then $f = 0$ by (a). So $T$ is injective, and so it is surjective. Now let border temperatures be given. Let $h$ have in each inner cell a quarter of the sum of the temperatures of those neighbours that lie on the border. Then $f$, together with the given border, is a solution exactly if $T(f) = h$. So there is one.

(c) This is the remark.

Physicists ask the same question for a real plate, with infinitely many points. There too it is easy to see that there is at most one solution. But the space has infinite dimension, so this no longer gives a solution. For plates with a good border there is one for all border temperatures that vary continuously, and to prove it was a hard question of the nineteenth century. On some other plates there are border temperatures of this kind for which there is none. [Zaremba](https://zenodo.org/records/2273356) gave the simplest example in 1911: a round plate without its centre, with $1$ on the circle and $0$ at the centre.
:::

:::write division proof | Dividing without a formula
Let $r$ be the real number with $r^3 = 2$. Let $A$ be the set of all numbers $a + br + cr^2$ with rational $a$, $b$, $c$.

(a) Show that sums and products of numbers in $A$ lie in $A$ again.

(b) Let $s$ in $A$ be different from $0$. Show that $\frac1s$ lies in $A$. Do not look for a formula.

(c) Where did you use that the dimension is finite? Find a real number $t \neq 0$ such that $\frac1t$ is not of the form $a_0 + a_1t + \dots + a_nt^n$, for any $n$ and any rational $a_i$.
+++ hint
For (b): multiplying by $s$ is a map from $A$ to $A$. What does it lose?
+++
(a) For sums this is clear. For products it is enough that the products of $1, r, r^2$ lie in $A$, and $r^3 = 2$, $r^4 = 2r$.

(b) The set $A$ is a vector space over the rational numbers. It is spanned by $1, r, r^2$, so its dimension is finite. The map $T(x) = sx$ from $A$ to $A$ is linear. If $sx = 0$, then $x = 0$, since $s \neq 0$ and these are real numbers. So $T$ is injective. A space has the same dimension as itself, so $T$ is surjective. In particular it reaches $1$: there is an $x$ in $A$ with $sx = 1$.

(c) In the step from injective to surjective. Take a number $t$ that is not a root of any polynomial with rational coefficients except $0$, for example $\pi$. (That $\pi$ is such a number is [a deep theorem of Lindemann](https://zenodo.org/records/1428234), which we quote.) Let $\frac1t = a_0 + a_1t + \dots + a_nt^n$. Then $a_0t + a_1t^2 + \dots + a_nt^{n+1} - 1 = 0$, and $t$ would be a root of a polynomial that is not $0$. So $\frac1t$ does not lie in this set, although multiplying by $t$ loses nothing. It is the shift again: multiplying by $t$ moves every coefficient one place on.
:::
