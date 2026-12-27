---
id: dev.grp.products.complement.transversal-subgroup
title: What is a complement?
status: draft
commission: complement in docs/proposals/levels/designs/complements.yaml
checks: dev.grp.products.complement.transversal-subgroup/checks/
purpose: >-
  For a reader who knows quotient groups: when the quotient by a normal subgroup can be found again inside the group,
  how this wish leads to the two conditions that define a complement, how to test them, and what a complement gives.
raised: 2026-12-27
assumes:
  - {atom: grp.cosets.quotient-group, capability: apply}
  - {atom: grp.homs.canonical-projection, capability: apply}
  - {atom: grp.cosets.coset-equality, capability: apply}
  - {atom: grp.cosets.index-two-normal, capability: apply}
  - {atom: grp.cosets.product-formula, capability: apply}
  - {atom: grp.homs.isomorphism, capability: apply}
  - {atom: grp.permutations.alternating-group, capability: read}
  - {atom: grp.zoo.q8, capability: read}
---

In $S_3$ the even permutations form a normal subgroup $A_3$, and the quotient has two elements, "even" and "odd". The transposition $(1\,2)$ is odd and its square is $e$. So $e$ and $(1\,2)$ multiply exactly as "even" and "odd" do. The quotient has come back as a subgroup.

Now take the cyclic group $C_4 = \lbrace e, a, a^2, a^3 \rbrace$ and $N = \lbrace e, a^2 \rbrace$. Again the quotient has two elements, $N$ and $aN = \lbrace a, a^3 \rbrace$. Can you choose [one element from each][^choices], so that the two form a subgroup?

[^choices]: ![choices]
  The boxes are the cosets. Above, in $S_3$, those of $A_3$: the element $e$ (dark) forms a subgroup with each of the three green elements on the right. Below, in $C_4$, it does so with neither $a$ nor $a^3$.

:::pause
Try it. What goes wrong?
+++
A subgroup contains $e$, so from $N$ we must take $e$. From $aN$ we may take $a$ or $a^3$. But the square of either is $a^2$, which we have not taken.
:::

There is a subgroup of order two in $C_4$, namely $N$. It is isomorphic to the quotient. But it does not represent the quotient, for it has nothing in the coset $aN$.

::drills one-from-each

:::write guess short | A guess
Let $N$ be a normal subgroup of $G$, and let $H$ be a subgroup of $G$. What would you test, to find out whether $H$ takes exactly one element from each coset of $N$? Try to say it with $N$ and $H$ alone.
:::

## In search of a definition

Let $N$ be a normal subgroup of $G$, and let $\pi \colon G \to G/N$ send each element to its coset. Since $N$ is normal, $gN = Ng$, and we may write a coset either way. We wish for a subgroup $H$ of $G$ that $\pi$ carries isomorphically onto $G/N$.

One could make this the definition. But to test it one would have to work in the quotient. Can the same be said with $N$ and $H$ alone?

On $H$ the map $\pi$ is a homomorphism in any case. So we wish for two things: $H$ should have at least one element in each coset of $N$, and at most one.

:::pause
Let $h$ and $h'$ be different elements of $H$ in the same coset of $N$. Find an element that lies both in $N$ and in $H$ and is not $e$.
+++
The element $h'h^{-1}$. It lies in $N$, because the cosets are equal, and in $H$, because $H$ is a subgroup. It is not $e$, because $h' \ne h$.
:::

So if $H$ meets some coset twice, then it meets $N$ itself twice: in $e$ and in another element. To exclude this, one needs to look only at the coset $N$. And that $H$ meets each coset means that each $g$ is $nh$ for some $n$ in $N$ and some $h$ in $H$.

The other direction is short. If $x \ne e$ lies in $N$ and in $H$, then the coset $N$ contains two elements of $H$, namely $e$ and $x$.

:::atom grp.products.complement | A complement
Let $N$ be a normal subgroup of $G$. A *complement* of $N$ in $G$ is a subgroup $H$ of $G$ with

$$NH = G \qquad \text{and} \qquad N \cap H = \lbrace e \rbrace .$$

If there is one, one says that $G$ *splits* over $N$. For a complement $H$ one writes $G = N \rtimes H$, and one calls $G$ the *semidirect product* of $N$ and $H$.
:::

:::aloud
$G = N \rtimes H$ | G is the semidirect product of N and H
$\pi \colon G \to G/N$ | pi from G to G modulo N
:::

:::atom grp.products.complement-is-transversal-subgroup | What the two conditions say
Let $N$ be a normal subgroup and $H$ a subgroup of $G$.

- $NH = G$ exactly when every coset of $N$ contains at least one element of $H$.
- $N \cap H = \lbrace e \rbrace$ exactly when no coset of $N$ contains two elements of $H$.

So $H$ is a complement exactly when it contains one element from each coset of $N$ and no more.
:::

What we wanted is one element in each coset. What we test are the two conditions. Either of them [can hold without the other][^meets].

[^meets]: ![meets]
  Pairs $(x, y)$ of residues modulo $4$. The columns are the cosets of the subgroup $N$ of the pairs $(0, y)$. In each column $y$ runs from $0$ upwards. The dark dots form a subgroup $H$: on the left no column has two of them, in the middle each column has at least one, on the right both are true.

:::recall guess
Which of the two conditions was in your guess?
:::

::drills two-conditions

:::pause no
Suppose that $H$ is only a subset of $G$, not a subgroup, and that $N \cap H = \lbrace e \rbrace$. Can we still be sure that no coset of $N$ contains two elements of $H$?
+++
In $C_4$ take the subset $\lbrace e, a, a^3 \rbrace$. It has only $e$ in common with $N = \lbrace e, a^2 \rbrace$, but two elements in the coset $aN$. The quotient $a^3a^{-1} = a^2$ lies in $N$, but not in the subset. For a subgroup one coset was enough, because one can divide two of its elements by one another.
:::

## Is there always one?

One can always choose an element from each coset. (If there are infinitely many cosets and no rule to choose by, this is the axiom of choice.) So one might believe:

:::atom grp.products.false-quotient-lifts-to-subgroup | Does every quotient come back?
*"Every normal subgroup has a complement."*

The group $C_4$ refutes this, with $N = \lbrace e, a^2 \rbrace$. The chosen elements need not form a subgroup, and here they never do.
:::

If $N$ has index two, it is easy to find all complements.

:::atom grp.products.eg-which-transversals-are-subgroups | Index two
Let $N$ be a subgroup of index two in $G$. Then $N$ is normal, for its left cosets and its right cosets are $N$ and the rest of $G$. Its complements are the sets $\lbrace e, x \rbrace$ with $x \notin N$ and $x^2 = e$.
:::

For a complement consists of $e$ and one element $x$ outside $N$. Its square $x^2$ can be only $e$ or $x$, and $x^2 = x$ would give $x = e$. Conversely, if $x \notin N$ and $x^2 = e$, then $\lbrace e, x \rbrace$ is a subgroup, and it has one element in each of the two cosets.

::live grp-cosets/own-points show=carry groups=a3,z4,z6,z8,z12,v4

::drills index-two

The groups $\mathbb{Z}/8$ and $\mathbb{Z}/2 \times \mathbb{Z}/4$ both have eight elements, and in both $N$ is cyclic of order four. But only in the second has it a complement. So in general the orders do not tell us whether there is a complement.

## One condition less

In a finite group one can count. The product set $NH$ has $|N| \cdot |H| / |N \cap H|$ elements.

:::atom grp.products.finite-product-set-two-of-three | Two of three
Let $N$ and $H$ be subgroups of a finite group $G$. If two of these conditions hold, then so does the third:

$$N \cap H = \lbrace e \rbrace, \qquad NH = G, \qquad |N| \cdot |H| = |G| .$$
:::

For $NH = G$ means that $NH$ has $|G|$ elements, and the formula connects this number with the other two.

So to test a subgroup of the right order, it is enough to look at the intersection.

:::pause
Why does the group have to be finite? In an infinite group read the third condition so: there are as many pairs in $N \times H$ as elements in $G$. Look at the integers with $N = 2\mathbb{Z}$ and $H = 3\mathbb{Z}$, and then at $N = 2\mathbb{Z}$ and $H = \lbrace 0 \rbrace$. Which conditions hold?
+++
For $H = 3\mathbb{Z}$ we have $N + H = \mathbb{Z}$, since $1 = 3 - 2$. But the intersection is $6\mathbb{Z}$. For $H = \lbrace 0 \rbrace$ the intersection is trivial, but the sum is only $2\mathbb{Z}$. In both cases there are as many pairs in $N \times H$ as there are integers. So in an infinite group the third condition and one of the others need not give the remaining one.
:::

::drills two-of-three

## What a complement gives

Let $H$ be a complement of $N$. Each $g$ lies in one coset $Nh$ with $h$ in $H$, and there is only one such $h$. So $g = nh$, and $g$ determines first $h$ and then $n$. They are something like coordinates of $g$.

:::atom grp.products.semidirect-unique-factorisation | Two coordinates
Let $H$ be a complement of $N$ in $G$. Every element of $G$ is $nh$ for exactly one $n$ in $N$ and exactly one $h$ in $H$.
:::

::drills coordinates

In [the table of all six products][^table] compare $(1\,3) = ct$ and $(2\,3) = c^2t$ with their product $(1\,3)(2\,3) = c^2$. The exponents of $t$ add modulo $2$. But those of $c$ do not add modulo $3$, for $1 + 2$ would give $0$. To see why, move $h$ past $n'$:

$$(nh)(n'h') = n\,(hn'h^{-1}) \cdot hh' .$$

[^table]: ![table]
  The element $c^i t^j$ stands in the row of $c^i$ and in the column of $t^j$. Here $c = (1\,2\,3)$ and $t = (1\,2)$, and the right factor acts first. The columns are the cosets of $A_3$.

The element $hn'h^{-1}$ lies in $N$, since $N$ is normal. So the second coordinate of a product is the product of the second coordinates. But in the first coordinate $n'$ is replaced by $hn'h^{-1}$.

:::atom grp.products.semidirect-projection-and-quotient | The complement is a copy of the quotient
Let $H$ be a complement of $N$ in $G$. The map $nh \mapsto h$ is a homomorphism from $G$ onto $H$ with kernel $N$. The map $h \mapsto hN$ is an isomorphism from $H$ to $G/N$.
:::

So our wish has been fulfilled. And all complements of $N$ are isomorphic to one another, because each is isomorphic to $G/N$.

::live grp-products/coords

::drills another-complement

One says that $H$ *acts* on $N$, where $h$ sends $n'$ to $hn'h^{-1}$. Whoever knows how to multiply in $N$ and in $H$, and knows this action, can multiply in $G$.

## What to take with you

- A definition often begins as a wish. Say what you want an object to do, and then look for conditions that you can test. Here the wish was "$\pi$ carries $H$ isomorphically onto $G/N$", and the test uses only $N$ and $H$.
- "Exactly one" is two conditions, "at least one" and "at most one". Treat them separately.
- A subgroup that is isomorphic to $G/N$ need not be a complement. It must also lie in the right place.

:::write whole-proof proof | One proof from memory
Let $N$ be a normal subgroup and $H$ a subgroup of $G$. Prove that the projection $\pi \colon G \to G/N$ carries $H$ isomorphically onto $G/N$ if and only if $NH = G$ and $N \cap H = \lbrace e \rbrace$.
+++ hint
The restriction of $\pi$ to $H$ is a homomorphism in any case. What is its image, and what is its kernel?
+++
Let $f \colon H \to G/N$ be the restriction of $\pi$, $f(h) = Nh$. It is a homomorphism, because $\pi$ is one. So it is an isomorphism if and only if it is surjective and injective.

It is surjective if and only if for every $g$ in $G$ there is an $h$ in $H$ with $Ng = Nh$. This says that $g = nh$ for some $n$ in $N$. So $f$ is surjective if and only if $NH = G$.

A homomorphism is injective if and only if its kernel is trivial. The kernel of $f$ consists of the $h$ in $H$ with $Nh = N$, that is, of the elements of $N \cap H$. So $f$ is injective if and only if $N \cap H = \lbrace e \rbrace$.
:::

## Problems

::problem x.grp.products.complements-and-splitting.18

::problem x.grp.products.internal-semidirect-product.14

::problem x.grp.products.complements-and-splitting.01

::problem x.grp.products.internal-semidirect-product.05
