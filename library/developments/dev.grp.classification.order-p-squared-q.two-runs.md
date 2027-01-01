---
id: dev.grp.classification.order-p-squared-q.two-runs
title: What are the groups of order $p^2q$?
status: draft
commission: p2q in docs/proposals/levels/designs/small-groups.yaml
purpose: >-
  For a reader who knows the groups of order pq and semidirect products: a count of elements that makes a Sylow
  subgroup for one of the two primes normal, the two groups whose order is the square of a prime, and a plan in two runs
  that finds every group of order p squared times q, the two abelian ones in both runs and each other one once.
raised: 2026-12-27
mathematics-changed: yes
assumes:
  - {atom: grp.sylow.existence, capability: apply}
  - {atom: grp.sylow.counting, capability: apply}
  - {atom: grp.sylow.conjugacy, capability: apply}
  - {atom: grp.products.internal-semidirect-product, capability: apply}
  - {atom: grp.products.semidirect-isomorphism-criterion, capability: read}
  - {atom: grp.pgroups.order-p-squared, capability: state}
---

:::write guess short | A guess
How many groups with twelve elements are there, if isomorphic ones count once? Name those that you know. Does one of them have no normal subgroup of order $3$? Does one have no normal subgroup of order $4$?
:::

A group with twelve elements has a subgroup of order $3$ and a subgroup of order $4$, by Sylow's theorem. Suppose that it has four subgroups of order $3$. [Any two of them][^twelve] have only $e$ in common, since an element of order $3$ generates the subgroup that it lies in. Each contains two elements of order $3$. So there are eight elements of order $3$.

[^twelve]: ![twelve]
  Twelve elements, as dots. Each of the four ovals holds the two elements of order $3$ of one subgroup. The four light dots are the elements that are left over. One of them is $e$, which belongs to all four subgroups.

:::pause
Four elements are left. What do they form?
+++
There is a subgroup of order $4$, and it contains no element of order $3$. So it consists of these four elements. There is no room for a second one. So this subgroup is the only one of its order, and it is normal.
:::

We have counted elements of order $3$ and learned something about the subgroups of order $4$. This happens in $A_4$, the group of the even permutations of four things. Its eight three-cycles lie in four subgroups of order $3$. The other four elements are $e$, $(1\,2)(3\,4)$, $(1\,3)(2\,4)$ and $(1\,4)(2\,3)$.

## One of the two is normal

Let $p$ and $q$ be different primes, and let $G$ have order $p^2q$. A *Sylow $p$-subgroup* of $G$ is here a subgroup of order $p^2$, and a *Sylow $q$-subgroup* is a subgroup of order $q$. Let $n_p$ and $n_q$ be their numbers. Sylow's theorems say that $n_p$ divides $q$ and leaves the remainder $1$ on division by $p$, and that $n_q$ divides $p^2$ and leaves the remainder $1$ on division by $q$. They also say that the Sylow subgroups for one prime are conjugate to each other. So such a subgroup is normal exactly when it is the only one.

:::atom grp.sylow.order-p2q-normal-sylow | No room for both
Let $|G| = p^2q$ with different primes $p$ and $q$.

If $p > q$, then $n_p = 1$. If $p < q$, then $n_q = 1$, or $n_q = p^2$ and $n_p = 1$.

So $G$ has a normal Sylow subgroup.
:::

:::atom grp.sylow.order-p2q.proof-count-elements | Count what is left over
Let $p > q$. The divisors of $q$ are $1$ and $q$. As $1 < q < p$, the number $q$ does not leave the remainder $1$ on division by $p$. So $n_p = 1$.

Let $p < q$. The divisors of $p^2$ are $1$, $p$ and $p^2$. As $1 < p < q$, the number $p$ is not possible.

Suppose that $n_q = p^2$. Any two different subgroups of order $q$ have only $e$ in common, since $q$ is a prime. And each element of order $q$ generates one of them. So there are $p^2(q - 1)$ elements of order $q$, and
$$p^2q - p^2(q - 1) = p^2$$
elements are left. A Sylow $p$-subgroup has $p^2$ elements, and none of them has order $q$. So it consists of the elements that are left, and there is only one.
:::

:::pause
For which primes $p < q$ can $n_q = p^2$ happen at all?
+++
$q$ must divide $p^2 - 1 = (p - 1)(p + 1)$. As $q$ is a prime, it divides $p - 1$ or $p + 1$. It is larger than $p$, so $q = p + 1$. Two consecutive numbers are both prime only if they are $2$ and $3$. So it can happen only for the order $12$, and there it does, in $A_4$.
:::

For the order $12$ there is another way. A group with twelve elements and four subgroups of order $3$ permutes these four by conjugation. They are all conjugate, so the elements that fix one of them form a subgroup of order $12 : 4 = 3$, and this is that subgroup itself. So only $e$ fixes all four, and the group is isomorphic to a group of twelve permutations of four things. The only one is the group of all even permutations. The count is shorter. The other way says more, for it [names the group](/atom/grp.classification.order-12-normal-sylow).

::proofs count-permute

::drills allowed-numbers

## The two groups with $p^2$ elements

A Sylow $q$-subgroup has the prime order $q$, so it is cyclic. What can a Sylow $p$-subgroup be? We use that every group of order $p^2$ is abelian. Write $C_n$ for a cyclic group with $n$ elements.

:::atom grp.pgroups.order-p-squared-classification | Two groups
Let $p$ be a prime. A group of order $p^2$ is isomorphic to $C_{p^2}$ or to $C_p \times C_p$, and not to both. It is cyclic exactly when it has an element of order $p^2$.
:::

:::atom grp.pgroups.order-p-squared-classification.proof-split-by-largest-element-order | Two lines that fill the group
If there is an element of order $p^2$, it generates the group.

If there is none, each element other than $e$ has order $p$. [Choose][^grid] $x \neq e$, and $y$ outside $\langle x \rangle$. The subgroups $\langle x \rangle$ and $\langle y \rangle$ have only $e$ in common, since both have a prime number of elements and they are different. So the $p^2$ products $x^iy^j$ with $0 \le i, j < p$ are all different, and they fill the group. As it is abelian, one multiplies them by adding the exponents modulo $p$. This is $C_p \times C_p$.

In $C_p \times C_p$ no element has order $p^2$. So the two groups are not isomorphic.
:::

[^grid]: ![grid]
  The group $C_3 \times C_3$ with $e$ in the middle. The dark dots are the elements of $\langle x \rangle$ other than $e$, and the light ones those of $\langle y \rangle$. Each hollow dot is the product of a dark one and a light one.

::drills order-p-squared

## Putting the parts together

Let $N$ be a normal Sylow subgroup of $G$, and let $H$ be a Sylow subgroup for the other prime. The order of an element of $N \cap H$ divides $|N|$ and $|H|$, which have no common prime factor. So $N \cap H = \lbrace e \rbrace$. Then the products $nh$ with $n$ in $N$ and $h$ in $H$ are all different. For from $nh = n'h'$ it follows that $n'^{-1}n = h'h^{-1}$ lies in $N \cap H$. So it is $e$, and $n = n'$ and $h = h'$. There are $|N| \cdot |H| = |G|$ of these products. So each element of $G$ is such a product in exactly one way.

To multiply, one must bring $h$ past $n'$:
$$nh \cdot n'h' = n\,(hn'h^{-1}) \cdot hh'.$$

So $G$ is known as soon as we know $N$, $H$ and what conjugation by $h$ does on $N$. As $N$ is normal, conjugation by $h$ is an automorphism of $N$. This gives a homomorphism $\varphi : H \to \operatorname{Aut}(N)$ into the group of the automorphisms of $N$, with $\varphi(h)(n) = hnh^{-1}$. One writes $G = N \rtimes_\varphi H$, a *semidirect product*.

Conversely, any two groups $N$ and $H$ and any homomorphism $\varphi : H \to \operatorname{Aut}(N)$ [give such a group](/atom/grp.products.semidirect-product-is-a-group). Its elements are the pairs $(n, h)$, and they are multiplied by the same rule:
$$(n, h)(n', h') = (n\,\varphi(h)(n'),\ hh').$$
We write $nh$ for the pair $(n, h)$ here too.

:::aloud
$N \rtimes_\varphi H$ | N semidirect H, by phi
:::

Different homomorphisms may give isomorphic groups. It does no harm to rename the elements of $N$ by an automorphism $\alpha$ of $N$, and those of $H$ by an automorphism $\beta$ of $H$. Call $\varphi$ and $\psi$ *equivalent* if they differ only by such a renaming, that is, if there are such $\alpha$ and $\beta$ with the following property: for all $h$ in $H$
$$\psi(\beta(h)) = \alpha \circ \varphi(h) \circ \alpha^{-1}.$$

:::pause yes
Let $G$ have $p^2q$ elements, let $N$ be a normal Sylow subgroup and $H$ a Sylow subgroup for the other prime, and suppose that the only homomorphism from $H$ to $\operatorname{Aut}(N)$ is the trivial one. Must $G$ be abelian?
+++
Conjugation by $h$ then changes no element of $N$. So the elements of $H$ commute with those of $N$. The orders of $N$ and $H$ are a prime and the square of a prime, so $N$ and $H$ are abelian. So all products $nh$ commute with each other.
:::

To be equivalent seems to ask for more than an isomorphism of the whole groups. Only the names inside $N$ and inside $H$ may be changed, while an isomorphism might mix the two parts. But here, if there is an isomorphism at all, there is also one that keeps the two parts. This is what makes the following plan work.

:::atom grp.classification.order-p-squared-q-scheme | The two runs
Let $p$ and $q$ be different primes.

1. Every group of order $p^2q$ is a semidirect product $N \rtimes_\varphi H$ of a normal Sylow subgroup $N$ and a Sylow subgroup $H$ for the other prime.

2. For given $N$ and $H$ of this kind, two homomorphisms $\varphi$ and $\psi$ give isomorphic groups exactly when they are equivalent.

3. So one finds all groups in two runs. In the first run $N$ is $C_{p^2}$ or $C_p \times C_p$, and $H = C_q$. In the second run $N = C_q$, and $H$ is $C_{p^2}$ or $C_p \times C_p$. Take one homomorphism from each class of equivalent ones. The trivial homomorphisms give the two abelian groups, in both runs. Every other group appears once.
:::

The first part we have just seen. In the third part one may put $C_{p^2}$, $C_p \times C_p$ and $C_q$ for the subgroups $N$ and $H$ that are isomorphic to them. For one can carry $\varphi$ along the two isomorphisms. If two homomorphisms are equivalent, $nh \mapsto \alpha(n)\beta(h)$ is an isomorphism. For the condition says that it carries $hnh^{-1}$ to $\beta(h)\alpha(n)\beta(h)^{-1}$, and all products are calculated from this. The rest needs an idea.

:::atom grp.classification.order-p-squared-q-scheme.proof-conjugate-the-complement | Move the second factor into place
Let $f$ be an isomorphism from $N \rtimes_\varphi H$ to $N \rtimes_\psi H$.

In the second group $N$ is a normal Sylow subgroup, so it is the only subgroup of its order. So $f(N) = N$.

The subgroup $f(H)$ need not be $H$. But it is a Sylow subgroup for the same prime. So it is conjugate to $H$, and $gf(H)g^{-1} = H$ for some $g$. Replace $f$ by $x \mapsto gf(x)g^{-1}$. This is again an isomorphism, it still carries $N$ to $N$, and now it carries $H$ to $H$.

So $f$ gives an automorphism $\alpha$ of $N$ and an automorphism $\beta$ of $H$. Apply $f$ to $hnh^{-1} = \varphi(h)(n)$. This gives $\psi(\beta(h))(\alpha(n)) = \alpha(\varphi(h)(n))$ for all $n$ and $h$. So $\varphi$ and $\psi$ are equivalent.

*The two runs.* Within one run, the two choices for the group of order $p^2$ give groups whose Sylow $p$-subgroups are not isomorphic. So the groups are not isomorphic either. A group that appears in both runs has a normal subgroup of order $p^2$ and one of order $q$. Take $n$ in the subgroup of order $p^2$ and $h$ in the one of order $q$. The product $nhn^{-1}h^{-1}$ lies in both, as one sees from the brackets $(nhn^{-1})h^{-1}$ and $n(hn^{-1}h^{-1})$. So it is $e$, and $n$ and $h$ commute. So the homomorphism is trivial. Conversely, a trivial homomorphism gives the direct product, and this one is found in both runs.
:::

## The plan at work

How many groups the plan gives depends on $p$ and $q$. Let us find the groups of order $12$, with $p = 2$ and $q = 3$. The group $C_2 \times C_2$ with its three elements of order $2$ is also called $V_4$.

:::pause
First run: $N$ is $C_4$ or $V_4$, and $H = C_3$. An automorphism of $C_4$ sends a generator $c$ to $c$ or to $c^{-1}$. An automorphism of $V_4$ permutes the three elements of order $2$, and every permutation is allowed, since each of them has the square $e$ and the product of two different ones is always the third. Which homomorphisms are there from $C_3$ to $\operatorname{Aut}(C_4)$ and to $\operatorname{Aut}(V_4)$?
+++
$\operatorname{Aut}(C_4)$ has two elements. An element of order $3$ can only go to the identity. This gives $C_4 \times C_3$, which is $C_{12}$, since a pair of generators has order $12$.

For $V_4$ there is the trivial homomorphism, with the group $V_4 \times C_3$. This is also $C_6 \times C_2$, since $C_2 \times C_3$ is $C_6$. And a generator of $C_3$ can [turn the three elements of order $2$ round][^turn], in one direction or in the other. The two are equivalent, by the automorphism $h \mapsto h^{-1}$ of $C_3$. So there is one more group. It must be $A_4$. For $A_4$ has a normal $V_4$, so it is found here, and it is not abelian, so its homomorphism is not trivial.
:::

:::pause
Second run: $N = C_3$, with the two automorphisms $a \mapsto a$ and $a \mapsto a^{-1}$. And $H$ is $C_4$ or $V_4$. Which groups do you find?
+++
For $H = C_4$ a generator does nothing to $N$, or it inverts the elements of $N$. For $H = V_4$ all elements do nothing, or two of the three elements of order $2$ invert and the third does nothing. Which one is the third does not matter, since the automorphisms of $V_4$ permute them.

So there are four groups in this run. Two of them are the abelian ones. The other two are $D_6$, with $H = V_4$, and a group with $H = C_4$. Both are described below.
:::

[^turn]: ![turn]
  An arrow leads from an element to its image. Left: a generator of $C_3$ acts on $V_4$. Right: a generator of $C_4$ acts on $C_3$ by inversion. The light dot is $e$ each time. It stays where it is and has no arrow.

In all there are [five groups][^runs] of order $12$. In $D_6$, the group of the symmetries of a regular hexagon, the turns by multiples of a third of a circle form $N$. The half turn and a reflection generate a subgroup $H = V_4$, and the reflection inverts the elements of $N$. No element has order $4$. The group with $H = C_4$ has an element of order $4$ that inverts the elements of $N$. It is called the *dicyclic group* $\mathrm{Dic}_3$.

[^runs]: ![runs]
  The groups of order $12$. In the left oval a subgroup of order $4$ is normal, in the right one a subgroup of order $3$.

:::recall guess
Which of the five did you name? $A_4$ is the only one without a normal subgroup of order $3$. $D_6$ and $\mathrm{Dic}_3$ are the only ones without a normal subgroup of order $4$.
:::

::drills the-plan

::live grp-classification/plan

## Where the plan needs Sylow

When we compared two homomorphisms for the same $N$ and $H$, the orders of $N$ and $H$ were powers of different primes. Is this only a matter of convenience?

:::atom grp.classification.false-inequivalent-actions-differ | Different actions, different groups
*For any two finite groups $N$ and $H$, homomorphisms $\varphi$ and $\psi$ that are not equivalent give groups that are not isomorphic.*

This is false. Let $D_4$ be the group of the symmetries of a square, $s$ a reflection in it, and $h$ the element of order $2$ in $C_2$. In $D_4 \times C_2$ the element $h$ commutes with all of $D_4$. So with $H = \lbrace e, h \rbrace$ the homomorphism is trivial.

But we can also take $H' = \lbrace e, sh \rbrace$. It is a subgroup with two elements, since $s$ and $h$ commute, so that $(sh)^2 = s^2h^2 = e$, and $sh \ne e$. It meets $D_4$ only in $e$, and $D_4$ and $H'$ generate the whole group, as $h = s \cdot sh$. Conjugation by $sh$ does on $D_4$ what conjugation by $s$ does. This is not trivial, since $s$ does not commute with the quarter turn.

Both $H$ and $H'$ are copies of $C_2$. So one group is a semidirect product of $D_4$ and $C_2$ in two ways, and the two homomorphisms are not equivalent. For what is equivalent to a trivial homomorphism is trivial.
:::

Where does the proof fail here? The subgroups $H$ and $H'$ are not conjugate. The element $h$ commutes with everything, so its only conjugate is $h$ itself. When $|N|$ and $|H|$ are powers of different primes, Sylow's theorem excludes this.

::drills two-complements

## What to take with you

- Count the elements of one order. What is left over may be too small for two subgroups of another order.
- To list the semidirect products of $N$ and $H$, find the homomorphisms $H \to \operatorname{Aut}(N)$. Count those as one that differ only by an automorphism of $N$ and one of $H$. If the orders of $N$ and $H$ are powers of different primes, then for these $N$ and $H$ no group appears twice.
- Show that a list is complete, and show that nothing appears in it twice. These are two different tasks.

:::write whole-proof proof | One proof from memory
Let $p$ and $q$ be different primes. Prove that a group with $p^2q$ elements has a normal subgroup of order $p^2$ or a normal subgroup of order $q$.
+++ hint
If there are $p^2$ subgroups of order $q$, how many elements do not have order $q$?
+++
Let $n_p$ and $n_q$ be the numbers of subgroups of order $p^2$ and of order $q$. By Sylow's theorem there is at least one of each. A conjugate of a subgroup has the same order, so a subgroup is normal if it is the only one of its order.

Let $p > q$. Then $n_p$ divides $q$ and is $1$ modulo $p$. As $1 < q < p$, it is not $q$. So $n_p = 1$.

Let $p < q$. Then $n_q$ divides $p^2$ and is $1$ modulo $q$. As $1 < p < q$, it is not $p$. If it is $1$, we are done. If it is $p^2$, any two subgroups of order $q$ have only $e$ in common, since $q$ is a prime. Each element of order $q$ generates one of them. So there are $p^2(q - 1)$ elements of order $q$, and $p^2$ others. A subgroup of order $p^2$ contains no element of order $q$. So it consists of these $p^2$ elements, and $n_p = 1$.
:::

## Problems

A *witness* is an example that refutes a claim. For $n \ge 3$, $D_n$ is the group of the $2n$ symmetries of a regular polygon with $n$ corners. For $n \ge 2$, $\mathrm{Dic}_n$ is the group with $4n$ elements that is generated by an element $x$ of order $2n$ and an element $y$ with $y^2 = x^n$ and $yxy^{-1} = x^{-1}$. For $n = 3$ this is the group found above: if $a$ generates $N = C_3$ and $y$ generates $H = C_4$, take $x = ay^2$. In the last problem use that the automorphisms of $C_5 \times C_5$ are the invertible $2 \times 2$ matrices over the residues modulo $5$. They form the group $GL_2(\mathbb{F}_5)$. It has $24 \cdot 20 = 480$ elements, since the first column can be any pair other than $(0, 0)$, and the second any pair that is not a multiple of the first.

::problem x.grp.classification.orders-4p-and-p-squared-q.02

::problem x.grp.classification.five-groups-of-order-12.13

::problem x.grp.classification.orders-4p-and-p-squared-q.07

::problem x.grp.classification.orders-4p-and-p-squared-q.15
