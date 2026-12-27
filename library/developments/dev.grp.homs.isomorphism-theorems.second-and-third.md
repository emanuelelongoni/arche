---
id: dev.grp.homs.isomorphism-theorems.second-and-third
title: What does the diamond of subgroups say?
status: draft
commission: diamond in docs/proposals/levels/designs/homs.yaml
checks: dev.grp.homs.isomorphism-theorems.second-and-third/checks/
purpose: >-
  For a reader who knows the first isomorphism theorem and the subgroups of a quotient: the second and the third
  isomorphism theorem, each as the first one for a well chosen map, and what is left of the second when no subgroup is
  normal.
raised: 2026-12-27
assumes:
  - {atom: grp.homs.first-isomorphism, capability: apply}
  - {atom: grp.homs.correspondence, capability: apply}
  - {atom: grp.homs.canonical-projection, capability: apply}
  - {atom: grp.cosets.product-formula, capability: state}
---

Take the multiples of $4$ and the multiples of $6$. What they have in common are the multiples of $12$. And the sums of a multiple of $4$ and a multiple of $6$ are the multiples of $2$. [Put the four subgroups in a diamond][^diamond].

[^diamond]: ![diamond]
  On each side stands the index of the lower group in the upper one.

From $2\mathbb{Z}$ down to $6\mathbb{Z}$ is a step of three, since $6\mathbb{Z}$ has three cosets in $2\mathbb{Z}$. From $4\mathbb{Z}$ down to $12\mathbb{Z}$ is also a step of three. The other two sides agree too. Opposite sides of the diamond are equal.

Is there a reason, and does it only concern numbers? On each side we have not only an index but a quotient group.

:::write guess short | A guess
Take any group in place of $\mathbb{Z}$, and any two subgroups. What do you think is left of these equal sides? Which of the subgroups should be normal, and what for?
:::

## The projection, used on a subgroup

Let $N$ be a normal subgroup of any group $G$, and let $H$ be any subgroup. In the example, $N$ is $6\mathbb{Z}$ and $H$ is $4\mathbb{Z}$.

What does $H$ look like in $G/N$? Send each $h$ in $H$ to its coset $hN$. This is the projection of $G$ onto $G/N$, used on $H$ alone.

:::pause
This is a homomorphism from $H$ to $G/N$. What is its kernel, and what is its image?
+++
The coset $hN$ is the identity exactly when $h$ lies in $N$. So the kernel is $H \cap N$.

The image consists of the cosets $hN$ with $h$ in $H$. Together they fill the set $HN$ of all products $hn$ with $h$ in $H$ and $n$ in $N$. This is a subgroup, since it consists of all elements that the projection sends into the image, and the image is a subgroup of $G/N$. So the image is $HN/N$.
:::

By the first isomorphism theorem, dividing out the kernel leaves the image.

:::atom grp.homs.second-isomorphism | The second isomorphism theorem
Let $H$ be a subgroup of $G$ and $N$ a normal subgroup. Then $HN$ is a subgroup, $H \cap N$ is normal in $H$, and

$$H/(H \cap N) \;\cong\; HN/N, \qquad h(H \cap N) \mapsto hN .$$
:::

:::aloud
$H \cap N$ | H intersected with N
$HN/N$ | H N modulo N
:::

In the [diamond of $H$ and $N$][^general] these are two opposite sides.

[^general]: ![general]
  The two strong sides stand for isomorphic quotients.

::drills sides

In the integers the theorem gives us a fact about numbers alone. There $HN$ is written $H + N$.

:::atom grp.homs.eg-gcd-and-lcm | The greatest common divisor and the least common multiple
Let $a$ and $b$ be positive integers, with greatest common divisor $d$ and least common multiple $m$. Then $a\mathbb{Z} + b\mathbb{Z} = d\mathbb{Z}$ and $a\mathbb{Z} \cap b\mathbb{Z} = m\mathbb{Z}$. With $H = a\mathbb{Z}$ and $N = b\mathbb{Z}$ the theorem says that $a\mathbb{Z}/m\mathbb{Z}$ and $d\mathbb{Z}/b\mathbb{Z}$ are isomorphic. The first has $m/a$ elements and the second has $b/d$. So

$$d \cdot m = a \cdot b .$$
:::

The notation $HN/N$ looks like a fraction, and one would like to cancel $N$.

:::pause no
Is $HN/N$ always isomorphic to $H$?
+++
No. Take $H = N$. Then $HN = N$, and $HN/N$ has one element, however large $N$ is.
:::

:::atom grp.homs.false-hn-over-n-is-h | Do not cancel
*"$HN/N \cong H$."*

Let $C$ be cyclic of order four and $N$ its subgroup of order two. For $H = C$ we have $HN = C$, and $HN/N$ has two elements. But $H$ has four.
:::

What $H$ shares with $N$ is lost. If they share nothing but $e$, nothing is lost, and the cancelling is right.

:::atom grp.homs.complement-copies-quotient | When cancelling is allowed
Let $N$ be normal in $G$ and let $H$ be a subgroup with $H \cap N = \lbrace e \rbrace$. Then $HN/N \cong H$. If moreover $HN = G$, then $H$ is a copy of $G/N$ inside $G$.
:::

::drills cancel

:::atom grp.homs.eg-s4-modulo-v4 | Three subgroups, seen modulo $V$
In $S_4$ the four permutations $e$, $(1\,2)(3\,4)$, $(1\,3)(2\,4)$ and $(1\,4)(2\,3)$ form a normal subgroup $V$.

- The six permutations that leave $4$ in its place meet $V$ only in $e$. Their image in $S_4/V$ has six elements, and so it is the whole quotient.
- The four powers of $(1\,2\,3\,4)$ share two elements with $V$, for the square is $(1\,3)(2\,4)$. Their image has only two elements.
- $A_4$ contains $V$. Its image is $A_4/V$, with three elements.
:::

## The other two sides

The diamond has four sides, and we have compared two of them. In the example the other two agreed as well.

:::atom grp.homs.false-diamond-other-side | The other pair of sides
*"If $N$ is normal in $G$, then also $HN/H \cong N/(H \cap N)$."*

In $S_3$ let $H = \lbrace e, (1\,2) \rbrace$ and let $N$ be the subgroup of order three. Then $HN = S_3$ and $H \cap N = \lbrace e \rbrace$. The group $N/(H \cap N)$ has three elements, and $H$ has three cosets in $S_3$. But these cosets do not form a group, because $H$ is not normal.
:::

So the numbers still agree, even where there is no group on one of the sides. In fact, to match cosets one needs no normal subgroup at all. Let $K$ be any second subgroup. Two elements $h$ and $h'$ of $H$ give the same left coset of $K$ exactly when $h^{-1}h'$ lies in $K$, and so in $H \cap K$.

:::atom grp.homs.diamond-indices | What holds for any two subgroups
Let $H$ and $K$ be any subgroups of a group. The rule

$$h(H \cap K) \mapsto hK$$

is a bijection from the left cosets of $H \cap K$ in $H$ to the left cosets of $K$ that meet $H$, and these fill the set $HK$. If $HK$ is a subgroup, then $[HK : K] = [H : H \cap K]$.
:::

[^matching]: ![matching]
  The group $S_3$, with $H = \lbrace e, (1\,2) \rbrace$ and $K = \lbrace e, (1\,3) \rbrace$. The columns are the left cosets of $K$, with products read from right to left. The dark elements form $H$, and the shaded columns form $HK$, with four elements.

::drills any-two

So the equal numbers in the diamond come from this matching, and they need no normal subgroup, only that $HK$ is a subgroup. If it is not, one still counts [the left cosets of $K$ in the set $HK$][^matching]. If $K$ is normal, both sides are groups, and the matching respects their multiplication. That is what the theorem adds.

::live grp-foundations/two-subgroups show=diamond

:::recall guess
Two things were mixed in the opening example, a matching of cosets and an isomorphism of groups. Did you keep them apart?
:::

## Dividing twice

In a quotient one can form a quotient again. The group $\mathbb{Z}/12\mathbb{Z}$ has the subgroup $4\mathbb{Z}/12\mathbb{Z}$, which consists of the cosets of $0$, $4$ and $8$. Divide by it. First all multiples of $12$ have become zero, and now all multiples of $4$. [One could have done it at once][^rings].

[^rings]: ![rings]
  On the outer circle the twelve elements of $\mathbb{Z}/12\mathbb{Z}$, on the inner one the four of $\mathbb{Z}/4\mathbb{Z}$. Each outer element goes to the inner one with the same mark. The three dark ones on the outer circle are the cosets of $0$, $4$ and $8$.

:::pause
Let $N \le M$ be two normal subgroups of $G$. Find a homomorphism from $G/N$ onto $G/M$. What is its kernel?
+++
Send $aN$ to $aM$. This makes sense, because $N$ lies in $M$: if $n$ is in $N$, then $anM = aM$. It is a homomorphism, and it reaches every coset of $M$.

The coset $aN$ goes to the identity exactly when $a$ lies in $M$. So the kernel is $M/N$.
:::

Again the first isomorphism theorem does the rest.

:::atom grp.homs.third-isomorphism | The third isomorphism theorem
Let $N \le M$ be normal subgroups of $G$. Then $M/N$ is normal in $G/N$, and

$$(G/N)\big/(M/N) \;\cong\; G/M, \qquad (aN)(M/N) \mapsto aM .$$
:::

::drills twice

Here one may cancel, as with fractions. But only because $N$ is contained in $M$.

:::atom grp.homs.false-third-without-containment | Cancelling once too often
*"For normal subgroups $N$ and $M$ of $G$ always $(G/N)/(MN/N) \cong G/M$."*

In a cyclic group of order six let $N$ have order two and $M$ order three. Then $MN$ is the whole group, so the left side is trivial. But $G/M$ has two elements.
:::

:::pause
What is $(G/N)/(MN/N)$ really? The theorem tells you, if you use it for the right two subgroups. Try it in $\mathbb{Z}$, with $N = 4\mathbb{Z}$ and $M = 6\mathbb{Z}$.
+++
The subgroup $MN$ contains $N$. It is normal, since $g\,MN\,g^{-1} = (gMg^{-1})(gNg^{-1}) = MN$. So the quotient is $G/MN$: one has divided by both.

In the example $M + N = 2\mathbb{Z}$, and what is left is $\mathbb{Z}/2\mathbb{Z}$.
:::

## One theorem

We have used the first isomorphism theorem twice. Each time the work was to find the map. In fact both theorems follow from maps that are made from the projection onto $G/N$. For the third theorem let $N \le M$ again, with both normal in $G$. Then $M/N$ is normal in $G/N$ by the correspondence of subgroups, and one can project a second time.

::drills one-map

:::atom grp.homs.second-and-third-theorems-as-one-map-each | Two maps from one projection
Let $\pi \colon G \to G/N$ be the projection.

- Use $\pi$ on a subgroup $H$ only. The kernel is $H \cap N$, and the image is $HN/N$. This gives the second theorem.
- Follow $\pi$ by the projection of $G/N$ onto $(G/N)/(M/N)$. The kernel is $M$, and the image is everything. This gives the third theorem.
:::

The second map is not the one that we used before. That one went from $G/N$ to $G/M$ and had the kernel $M/N$. This one starts from $G$ itself. An element $a$ goes to the identity exactly when $aN$ lies in $M/N$, that is, when $a$ lies in $M$. So here no rule on cosets has to be tested on their members.

## What to take with you

- If $N$ is normal, the groups $H/(H \cap N)$ and $HN/N$, on opposite sides of the diamond, are isomorphic. The second is the image of $H$ in $G/N$, and the first is $H$ divided by what goes to the identity there.
- Do not learn such theorems as formulas. Learn the map, and ask for its kernel and its image.
- Before you cancel in a quotient, look at what you want to cancel. From $HN/N$ to $H$ it is safe if $H \cap N = \lbrace e \rbrace$. In $(G/N)/(M/N)$ the subgroup $N$ must lie in $M$.
- When a theorem about groups has a part that only counts, see whether that part holds where there is no quotient group.

:::write whole-proof proof | The second theorem from memory
Let $N$ be a normal subgroup of $G$ and $H$ a subgroup. Prove that $HN$ is a subgroup of $G$, that $H \cap N$ is normal in $H$, and that $H/(H \cap N) \cong HN/N$.
+++ hint
Use the projection from $G$ to $G/N$ on $H$ only. What are its kernel and its image?
+++
Let $\pi(a) = aN$, and let $\rho \colon H \to G/N$ be the same rule on $H$ only. It is a homomorphism.

Its kernel consists of the $h$ in $H$ with $hN = N$, that is, with $h$ in $N$. So it is $H \cap N$, and as a kernel it is normal in $H$.

Its image is a subgroup $S$ of $G/N$, the set of the cosets $hN$. The elements that lie in one of these cosets are the products $hn$. So $HN$ is the preimage of $S$ under $\pi$, and hence a subgroup of $G$. It contains $N$, and $S = HN/N$.

By the first isomorphism theorem $H/(H \cap N) \cong HN/N$.
:::

## Problems

::problem x.grp.homs.second-isomorphism.01

::problem x.grp.homs.second-isomorphism.07

::problem x.grp.homs.second-isomorphism.05

::problem x.grp.homs.second-isomorphism.12

::problem x.grp.homs.correspondence.08

::problem x.grp.homs.second-isomorphism.14
