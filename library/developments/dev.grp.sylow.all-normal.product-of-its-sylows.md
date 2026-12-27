---
id: dev.grp.sylow.all-normal.product-of-its-sylows
title: When is a group the product of its Sylow subgroups?
status: draft
commission: the entry "product" in docs/vision/maps/one-prime.md (inquiry "one prime at a time", the spine)
checks: dev.grp.sylow.all-normal.product-of-its-sylows/checks/
purpose: >-
  The Sylow subgroups are the parts of a group at its primes. A finite group is their direct product exactly
  when each is normal. The reader proves this, and then learns the one move that decides it in practice:
  conjugate a Sylow subgroup away, and bring it back from inside. The same move gives subgroups that are
  their own normalisers, the description of finite nilpotent groups, and the Frattini argument.
raised: 2026-12-27
mathematics-changed: no
assumes:
  - {atom: grp.sylow.conjugacy, capability: apply}
  - {atom: grp.sylow.normal-iff-unique, capability: apply}
  - {atom: grp.cosets.product-formula, capability: apply}
  - {atom: grp.cosets.normaliser, capability: apply}
  - {atom: grp.products.direct-product, capability: read}
  - {atom: grp.pgroups.normalisers-grow, capability: state}
---

The cyclic group $C_6$ and the group $S_3$ of all permutations of three things have the same Sylow subgroups, up to isomorphism: one kind with two elements, one kind with three. They are made of the same parts, and they are different groups. What did the parts not tell us?

:::write guess short | A guess
What would you have to know besides the two parts, to tell $C_6$ from $S_3$? And what would make sure that a group is simply the product of its parts?
:::

Let us put a group together from its parts as far as that goes. Suppose only two primes divide the order of $G$, and let $P$ and $Q$ be Sylow subgroups for the two. An element of both has an order that divides $|P|$ and $|Q|$, so it is $e$. Hence the products $xy$, with $x$ in $P$ and $y$ in $Q$, are all different: if $xy = x'y'$, then $x'^{-1}x = y'y^{-1}$ lies in both, and it is $e$. There are $|P| \cdot |Q| = |G|$ of them, and that is everybody.

So in both groups every element is [$xy$ in exactly one way][^grid]. As a set, $G$ is always the product of the two. The trouble comes when we multiply:

$$(xy)(x'y') \quad \text{and} \quad (xx')(yy')$$

are the same only if $y$ and $x'$ may change places. In $C_6$ they may. In $S_3$ a transposition and a $3$-cycle may not.

[^grid]: ![grid]
  Two elements times three elements give six. The picture is right for both groups, and it does not say what $yx$ is.

## Read it from both sides

When do all elements of $P$ commute with all elements of $Q$? One case can be settled at a glance. Suppose that $P$ and $Q$ are both normal, and look at $xyx^{-1}y^{-1}$. It is $e$ exactly when $x$ and $y$ commute. [Now put the brackets in two ways][^brackets]:

$$(xyx^{-1})\,y^{-1} \qquad\text{and}\qquad x\,(yx^{-1}y^{-1}) .$$

On the left, $xyx^{-1}$ is a conjugate of $y$, and $Q$ is normal, so both factors lie in $Q$. On the right, both lie in $P$. It is one element, so it lies in both subgroups. Only $e$ does.

[^brackets]: ![brackets]
  The same four letters. One reading puts them in $Q$, the other in $P$.

Nothing here needs just two primes. Take a Sylow subgroup $P_i$ for each prime that divides $|G|$, and suppose they are all normal. Then any two of them commute, element by element, so the map

$$P_1 \times \dots \times P_k \to G, \qquad (x_1, \dots, x_k) \mapsto x_1 \cdots x_k$$

is a homomorphism. Its image contains each $P_i$, so every $|P_i|$ divides the order of the image, and the image is all of $G$. The two groups have the same number of elements, so the map is an isomorphism.

Conversely, take a product of finite groups whose orders are powers of different primes. Each factor is normal in it, and its order is the full power of its prime in the order of the product. So the factors are the Sylow subgroups, and there are no others.

:::atom grp.sylow.all-sylow-normal | The product of the parts
Let $G$ be a finite group with a normal Sylow subgroup for each prime that divides its order. Then elements of different ones commute, and $G$ is their direct product. Conversely, in a direct product of groups whose orders are powers of different primes, the factors are normal, and they are the Sylow subgroups.
:::

A Sylow subgroup is normal exactly when it is the only one for its prime. So the condition is that for each prime $p$ the number $n_p$ of Sylow $p$-subgroups is $1$.

::drills the-parts

::live grp-sylow/own-grid

:::pause
Suppose that in a finite group any two elements commute whenever their orders have no common factor. Is the group the product of its Sylow subgroups?
+++
Yes. Take $P$ for the prime $p$. The elements of the Sylow subgroups for the other primes commute with those of $P$, so they keep $P$ under conjugation, and $P$ keeps itself. So the normaliser of $P$ contains a Sylow subgroup for every prime. Its order is divisible by the order of each, and it is all of $G$.

So every finite group that is not such a product contains two elements that do not commute and whose orders have no common factor. And one such pair is enough to show that it is not a product, for in $P_1 \times \dots \times P_k$ the order of an element is the product of the orders of its parts. If the orders of $x$ and $y$ have no common factor, then for each $i$ the part of $x$ or the part of $y$ in $P_i$ is $e$, and so $x$ and $y$ commute. In $S_3$ one finds them at once.
:::

## Out, and back inside

Suppose that a Sylow subgroup $P$ is not normal. Then its normaliser is a proper subgroup $M$ of $G$. Look at $M$. What is the normaliser of that?

Suppose that $g$ keeps $M$, that is, $gMg^{-1} = M$. It carries $P$ to $gPg^{-1}$, which is again in $M$, and which has the right order to be a Sylow subgroup of $M$. But $P$ is normal in $M$, so $M$ has no other Sylow subgroup for this prime. So $gPg^{-1} = P$, and $g$ was in $M$ already. The normaliser of $M$ is $M$. We went one step up, and there is no second step.

What was used about $M$? That it contains the normaliser of $P$, that it contains $gPg^{-1}$ as well as $P$, and that inside $M$ we know how the two are related. In $M$ they are equal, but it would have been enough for them to be conjugate. So take any subgroup $H$ that contains the normaliser of $P$, and let $g$ keep $H$. Then $P$ and $gPg^{-1}$ are Sylow subgroups of $H$. So [some $h$ in $H$ brings the second back][^back]:

$$h\,(gPg^{-1})\,h^{-1} = P .$$

Then $hg$ normalises $P$, so $hg$ is in $H$, and therefore $g$ is.

[^back]: ![back]
  $g$ carries $P$ to another place in $H$. Something in $H$ carries it back. The round trip keeps $P$.

:::atom grp.sylow.normaliser-self-normalising | Above the normaliser
Let $P$ be a Sylow subgroup of a finite group $G$, and let $H$ be a subgroup that contains the normaliser of $P$. Then $H$ is its own normaliser.
:::

::drills nothing-above

So if some Sylow subgroup is not normal, there are proper subgroups that are their own normalisers, and one of them is *maximal*, that is, a proper subgroup with no other proper subgroup above it: take a maximal subgroup that contains $M$. Turn this round. If every maximal subgroup is normal, or if every proper subgroup is smaller than its normaliser, then all Sylow subgroups are normal, and $G$ is their product.

And in a product it is so. In a group whose order is a power of a prime, every proper subgroup is smaller than its normaliser. When the orders of the $P_i$ have no common factors, a subgroup of $P_1 \times \dots \times P_k$ is [a product of subgroups of the factors][^split]. If it is proper, then at least one of these is proper in its factor, and there [its normaliser is larger][^grow]. So in a product every proper subgroup is smaller than its normaliser. In particular the normaliser of a maximal subgroup is the whole group, and the maximal subgroup is normal.

[^grow]: ![grow]
  On the left the eight symmetries of a square: from the two elements $e$ and $s$, where $s$ is a reflection, one climbs from normaliser to normaliser up to the whole group. On the right $S_3$: the subgroup $\lbrace e, (1\,2) \rbrace$ is its own normaliser, and the climb never reaches the whole group. The numbers are the orders.

[^split]: An element $(x_1, \dots, x_k)$ has among its powers $(x_1, e, \dots, e)$ and the others like it, because the orders have no common factor. So a subgroup contains the parts of its elements.

:::atom grp.nilpotent.finite-characterisation | One kind of group, described five times
For a finite group $G$ the following say the same.

- $G$ is the direct product of its Sylow subgroups.
- Every Sylow subgroup of $G$ is normal.
- Every maximal subgroup of $G$ is normal.
- Every proper subgroup of $G$ is smaller than its normaliser.
- Any two elements of $G$ whose orders have no common factor commute.

Such a group is called *nilpotent*.
:::

The word has a definition of its own, by a chain of subgroups that starts at the centre, and it applies to infinite groups too. For finite groups it comes to this.

::drills five-tests

::live grp-sylow/climb show=all

## The same move in a normal subgroup

We conjugated $P$ away and brought it back from inside. The inside was a subgroup $H$ with $gPg^{-1}$ in it. We had that because $g$ kept $H$. In a normal subgroup $N$ we have it for every $g$ in $G$, without any further condition.

So let $N$ be normal in $G$, and let $P$ be a Sylow subgroup of $N$; it need not be one of $G$. Take any $g$ in $G$. Then $gPg^{-1}$ lies in $N$ and is a Sylow subgroup of $N$. So some $h$ in $N$ brings it back, $hg$ normalises $P$, and

$$g = h^{-1} \cdot (hg)$$

is an element of $N$ times an element of the normaliser of $P$. We have also seen that $G$ carries $P$ only to Sylow subgroups of $N$, and that $N$ alone already carries $P$ to all of them. So their number is the index of the normaliser of $P$ in $G$.

:::atom grp.sylow.frattini-argument | The Frattini argument
Let $N$ be a normal subgroup of a finite group $G$, and let $P$ be a Sylow subgroup of $N$. Then

$$G = N \cdot N_G(P) ,$$

and the number of Sylow subgroups of $N$ for that prime is the index of $N_G(P)$ in $G$.
:::

In $S_4$ take $N = A_4$ and let $P$ be generated by $(1\,2\,3)$. The normaliser of $P$ in $S_4$ consists of the six permutations that keep $4$. So every permutation of four things is an even one times one that keeps $4$. The use of such a statement is that it moves a question from $G$ to two subgroups, $N$ and the normaliser of $P$. Often both are smaller than $G$, and in the second $P$ is normal.

:::aloud
$N \cdot N_G(P)$ | N times the normaliser of P in G
:::

::drills frattini

:::pause
In $A_4$ let $N$ be the normal subgroup of order $4$, and let $Q$ be generated by $(1\,2)(3\,4)$. Then $N \cdot N_{A_4}(Q)$ is only $N$. Which step of the argument breaks?
+++
Take $g = (1\,2\,3)$. It carries $Q$ to the subgroup of $(2\,3)(1\,4)$, which is in $N$, as it should be. But nothing in $N$ brings it back: $N$ is abelian, so conjugating inside $N$ moves nothing. The way back was Sylow's theorem in $N$, and $Q$ is not a Sylow subgroup of $N$, only a subgroup of order $2$.
:::

## What the parts leave out

Return to $C_6$ and $S_3$. In both, the subgroup of order $3$ is normal, and an element of order $2$ acts on it by conjugation. In $C_6$ it moves nothing. In $S_3$ it exchanges the two elements of order $3$. That is all the difference there is.

In $S_3$ the part at $3$ is normal and the part at $2$ is not, and the action goes one way. In $A_4$ it is the part at $2$ that is normal, and an element of order $3$ turns its three elements of order $2$ round. [Three groups, three ways to act][^act]. In $A_5$ [no part is normal][^afive], and then one cannot even say which part acts on which. So the Sylow subgroups are what a group is made of, one prime at a time, and what they leave out is how the primes act on each other. A nilpotent group is one in which they do not.

[^act]: ![act]
  An element of order $2$ or $3$ conjugates a normal part. The dots are the elements of that part, without $e$: two of order $3$ for $C_6$ and $S_3$, three of order $2$ for $A_4$.

[^afive]: $A_5$ has $5$, $10$ and $6$ Sylow subgroups for the primes $2$, $3$ and $5$.

::drills what-is-left-out

:::recall guess
What did you want to know besides the two parts? Can you now say it in terms of conjugation?
:::

## What to take with you

- A finite group is the direct product of its Sylow subgroups exactly when all of them are normal.
- To show that two normal subgroups with only $e$ in common commute with each other, look at $xyx^{-1}y^{-1}$ and put the brackets in two ways.
- When $g$ has carried a Sylow subgroup to another place inside some subgroup, bring it back from inside. The element that makes the round trip normalises the Sylow subgroup.
- When an argument works for one subgroup, ask what it used of it, and then look for the other subgroups that have that.
- Two groups may agree at every prime and still differ. Ask how the part at one prime acts on the part at another.

:::write whole-proof proof | The product of the parts, from memory
Let $G$ be a finite group whose order is divisible by exactly two primes. Let $P$ and $Q$ be Sylow subgroups for the two, and suppose that both are normal in $G$. Prove that $(x, y) \mapsto xy$ is an isomorphism from $P \times Q$ to $G$.
+++ hint
First show that $x$ and $y$ commute. Then compare the number of elements.
+++
An element of $P \cap Q$ has an order that divides $|P|$ and $|Q|$. These have no common factor, and so $P \cap Q = \lbrace e \rbrace$.

Let $x$ be in $P$ and $y$ in $Q$. The element $xyx^{-1}y^{-1}$ is $(xyx^{-1})y^{-1}$, a product of two elements of $Q$, because $Q$ is normal. It is also $x(yx^{-1}y^{-1})$, a product of two elements of $P$. So it is $e$, and $xy = yx$.

Therefore $(xy)(x'y') = (xx')(yy')$, and the map is a homomorphism. If $xy = e$, then $x = y^{-1}$ lies in $P \cap Q$, so $x = y = e$. So the map is injective. Both groups have $|P| \cdot |Q| = |G|$ elements, and so it is an isomorphism.
:::

## Problems

The last asks you to find the statement before you prove it.

::problem x.grp.sylow.normalisers-and-inheritance.07

::problem x.grp.sylow.normalisers-and-inheritance.06

::problem x.grp.sylow.normalisers-and-inheritance.14

::problem x.grp.sylow.normalisers-and-inheritance.20
