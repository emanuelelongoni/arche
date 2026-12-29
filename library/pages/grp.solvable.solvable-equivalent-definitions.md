---
id: grp.solvable.solvable-equivalent-definitions
status: draft
reading:
  - id: dev.grp.solvable.rounds.four-books
    says: Four books, three rounds of commutators, and why the fifth book changes everything.
  - id: dev.grp.solvable.commutators.order-of-factors
    says: What a commutator measures, and what is left of a group if one does not look at the order of the factors.
  - id: dev.grp.solvable.maximal.friends-and-layers
    says: What the layers of a finite solvable group look like if one asks for subgroups that are normal in the whole group.
  - id: dev.grp.solvable.orders.harmless-numbers
    says: How one sees from the number of elements that a group is solvable.
says: |-
  A group $G$ is called *solvable* if one of the following holds. Then the other holds too.

  (a) The derived series $G \supseteq G' \supseteq G'' \supseteq \cdots$ reaches $\{e\}$ after finitely many steps.

  (b) There is a finite chain $G = G_0 \supseteq G_1 \supseteq \cdots \supseteq G_n = \{e\}$ in which each $G_{i+1}$ is normal in $G_i$ and each quotient $G_i/G_{i+1}$ is commutative.

  If $G$ is finite, one can choose the chain in (b) so that all quotients have prime order.
needs: 'Normal subgroups and [quotients](/read/dev.grp.cosets.quotient-group.cosets-form-a-group). $G''$ is the subgroup that all commutators $aba^{-1}b^{-1}$ generate. It is the [smallest normal subgroup with commutative quotient](/atom/grp.solvable.abelian-quotient-criterion).'
techniques:
  - name: Take it apart
    says: 'Find one normal subgroup $N$, other than $\{e\}$ and $G$. If $N$ and $G/N$ are solvable, $G$ is. So one goes on with two smaller groups.'
  - name: Look for something perfect
    says: 'To show that $G$ is not solvable, find a subgroup $H \ne \{e\}$ with $H'' = H$. It lies in every term of the derived series.'
  - name: Begin at the end
    says: 'The last term of the derived series that is not $\{e\}$ is commutative, normal in $G$ and carried to itself by all automorphisms. Many proofs on solvable groups divide by it.'
neighbours:
  stronger:
    items:
      - atom: grp.solvable.supersolvable-group
        name: Supersolvable
        says: 'All terms of the chain are normal in the *whole* group, and the quotients are cyclic. $A_4$ is solvable and not supersolvable.'
      - atom: grp.solvable.chief-factors-elementary-abelian
        name: Layers that are spaces
        says: 'In a finite solvable group a chain of subgroups that are normal in the whole group and cannot be refined has vector spaces over fields with $p$ elements as layers.'
  confused:
    items:
      - atom: grp.solvable.false-solvable-has-composition-series
        name: Prime steps for every solvable group?
        says: 'Only for finite groups. The integers are commutative, but no chain with quotients of prime order reaches $0$ from them in finitely many steps.'
      - atom: grp.solvable.false-derived-length-is-additive
        name: Do the lengths add up?
        says: 'The length for $G$ is at most the sum of those for $N$ and $G/N$. It can be smaller.'
      - atom: grp.solvable.false-infinite-product-of-solvable-is-solvable
        name: Products of infinitely many
        says: 'Each factor may need more steps than the one before. Then no number of steps is enough for all.'
  next:
    items:
      - atom: grp.solvable.an-perfect
        name: Five letters are too many
        says: '$A_n$ is equal to its derived subgroup for $n \ge 5$. So $S_n$ is not solvable.'
      - atom: grp.solvable.hall-existence
        name: Subgroups for several primes
        says: 'A finite solvable group has a subgroup for every set of primes, with the full powers of these primes as order.'
      - atom: grp.solvable.burnside-paqb
        name: Two primes
        says: 'Every group whose order has at most two different prime divisors is solvable.'
---

## How far down is it?

Take the invertible matrices with two rows and entries modulo $3$. There are $48$ of them, and they do not commute. Form commutators. Their determinant is $1$, so one lands among the $24$ matrices of determinant $1$. Form commutators of these. What is left is a group with $8$ elements, a copy of the quaternion group. Its commutators are $1$ and $-1$, and these commute. So after four steps one arrives at the identity:

$$48,\quad 24,\quad 8,\quad 2,\quad 1 .$$

For the group of the $120$ permutations of five letters the numbers are $120, 60, 60, 60, \dots$ It gets stuck.

:::note
![stairs]
*Two groups of permutations.* The derived series of $S_4$ reaches the bottom, that of $S_5$ does not.
:::

| group | orders in the derived series | steps |
| --- | --- | --- |
| a commutative group with $n > 1$ elements | $n, 1$ | $1$ |
| the symmetries of a triangle | $6, 3, 1$ | $2$ |
| the symmetries of a square | $8, 2, 1$ | $2$ |
| $S_4$ | $24, 12, 4, 1$ | $3$ |
| the invertible $2 \times 2$ matrices modulo $3$ | $48, 24, 8, 2, 1$ | $4$ |
| $S_5$ | $120, 60, 60, \dots$ | never |

The number of steps is called the *derived length*. It does not measure how large a group is: a commutative group with a million elements needs one step.

::drills series

## The move it allows

Description (b) lets you choose. So a group can be recognised as solvable without a calculation.

- *From above and below.* If $N$ is normal in $G$, then $G$ is solvable exactly if $N$ and $G/N$ are.
- *From the order.* Every group with a power of a prime as order is solvable, since its [centre](/read/dev.grp.actions.class-equation.conjugating-itself) is not trivial and one can divide by it. So is [every group with fewer than $60$ elements](/read/dev.grp.solvable.orders.harmless-numbers).

Description (a) forbids. If the derived series stops at some $H \ne \{e\}$, then $H' = H$, and no chain as in (b) can exist.

:::pause
Is the group of the $168$ invertible matrices with three rows modulo $2$ solvable? You may use that it is simple.
+++
No. The derived subgroup is normal, so it is $\{e\}$ or the whole group. It is not $\{e\}$, since the group is not commutative. So the derived series does not move at all.
:::

::drills moves

## Why the two descriptions agree

**From (a) to (b).** The derived series is such a chain. Each term is the derived subgroup of the one before, so it is normal in it with commutative quotient.

**From (b) to (a).** We show $G^{(i)} \subseteq G_i$. For $i = 0$ both are $G$. Let it be true for $i$. A commutator of elements of $G^{(i)}$ is a commutator of elements of $G_i$. As $G_i/G_{i+1}$ is commutative, it lies in $G_{i+1}$. So $G^{(i+1)} \subseteq G_{i+1}$. For $i = n$ we get $G^{(n)} = \{e\}$.

*So the derived series goes down fastest.* The derived length is the smallest length of a chain as in (b). And one gets something for free: the terms of the derived series are normal in the whole group. So whenever there is a chain as in (b), there is one whose terms are all normal in $G$.

**Prime steps in a finite group.** Leave out repeated terms of the chain. Let $G_i/G_{i+1}$ be commutative and finite with more than one element. If its order is not a prime, it has a subgroup other than $\{e\}$ and itself, for example the one that an element of prime order generates. All its subgroups are normal. So one can put a group between $G_i$ and $G_{i+1}$, and both new quotients are commutative. As $G$ is finite, this ends. In the end every quotient has prime order.

:::pause
The new terms are normal in the one before. Are they normal in $G$?
+++
In general not. In $A_4$ the four elements $e, (1\,2)(3\,4), (1\,3)(2\,4), (1\,4)(2\,3)$ form a normal subgroup $V$. The subgroup $\{e, (1\,2)(3\,4)\}$ between $V$ and $\{e\}$ is normal in $V$, but not in $A_4$.
:::

## What one must not leave out

*The quotients must be commutative.* A chain in which each term is normal in the one before always exists. For $S_5$ it is $S_5 \supset A_5 \supset \{e\}$, and $A_5$ is not commutative.

*The chain must be finite.* Take the product of the groups $H_1, H_2, H_3, \dots$, where $H_n$ is a finite solvable group with derived length $n$. In each place the derived series reaches $e$. But after $n$ steps the place $n + 1$ is still not done. So this product is not solvable.

*Normal in the one before is enough.* So one can put a chain of $N$ under one of $G/N$, and the property goes from $N$ and $G/N$ to $G$. If one asked for cyclic quotients and terms normal in the whole group, [it would no longer do so](/read/dev.grp.solvable.supersolvable.every-divisor).

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

:::write last-term proof | The end of the series
Let $G \ne \{e\}$ be a solvable group. Show that $G$ has a commutative normal subgroup $A \ne \{e\}$ that every automorphism of $G$ carries to itself.
+++ hint
Look at the last term of the derived series that is not $\{e\}$.
+++
Let $d$ be the smallest number with $G^{(d)} = \{e\}$. As $G \ne \{e\}$, we have $d \ge 1$. Put $A = G^{(d-1)}$. Then $A \ne \{e\}$ and $A' = \{e\}$, so $A$ is commutative.

Let $f$ be an automorphism of $G$. If $f$ carries a subgroup $H$ onto itself, it carries the commutators of elements of $H$ to commutators of elements of $H$, and each of these is reached, since $f^{-1}$ has the same property. So $f$ carries $H'$ onto itself. Beginning with $H = G$ we see that $f$ carries every term of the derived series onto itself, and so $A$. In particular this holds for conjugating with an element of $G$. So $A$ is normal.
:::

:::write permutations proof | Solvable subgroups of $S_5$
Show that a subgroup $G$ of $S_5$ is solvable if and only if it does not contain $A_5$. You may use that every group with fewer than $60$ elements is solvable, and that $A_5$ is simple.
+++ hint
Look at $G \cap A_5$.
+++
$A_5$ is simple and not commutative, so it is equal to its derived subgroup and not solvable. A group that contains it is not solvable either, since subgroups of solvable groups are solvable.

Let $G$ not contain $A_5$, and let $N = G \cap A_5$. This is a subgroup of $A_5$ other than $A_5$, so it has fewer than $60$ elements and is solvable. The elements of $G$ in $N$ are those with sign $1$. So $N$ is normal in $G$, and $G/N$ has one or two elements. So $G$ is solvable.
:::

::problem x.grp.solvable.derived-series.12
