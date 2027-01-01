---
id: grp.solvable.hall-existence
status: draft
reading:
  - id: dev.grp.solvable.hall.several-primes
    says: How one builds such a subgroup layer by layer, and how one cuts off a layer.
  - id: dev.grp.solvable.complements.locked-up
    says: Why such subgroups exist for all sets of primes only in solvable groups.
says: |-
  Let $G$ be a finite solvable group with $n$ elements, and let $\pi$ be a set of primes. Write $n = n_\pi \cdot m$, where $n_\pi$ has only prime factors in $\pi$ and $m$ has none in $\pi$. Then $G$ has a subgroup with $n_\pi$ elements, and any two such subgroups are conjugate.
needs: '[Solvable groups](/atom/grp.solvable.solvable-equivalent-definitions), [normal subgroups and quotients](/read/dev.grp.homs.correspondence.subgroups-of-a-quotient), and the case of one commutative layer: a commutative normal subgroup whose order and index have no common factor [has a complement, and any two are conjugate](/atom/grp.solvable.schur-zassenhaus-abelian-case). The subgroups of the theorem are called *Hall subgroups* for $\pi$.'
techniques:
  - name: Keep it or cut it off
    says: 'Go through a normal chain from the top. Keep the layers whose prime belongs to $\pi$, and cut off the others by a complement.'
  - name: Correct by an element of N
    says: 'If the subgroups of some kind in a normal subgroup $N$ are conjugate in $N$, then $G = N \cdot N_G(H)$ for each of them. What $g$ does to $H$ can be undone in $N$.'
  - name: Count by the normaliser
    says: 'As all are conjugate, their number is the index of $N_G(H)$.'
neighbours:
  weaker:
    items:
      - atom: grp.solvable.schur-zassenhaus
        name: A normal Hall subgroup has a complement
        says: 'Here $N$ is a normal subgroup whose order and index have no common factor. The whole group need not be solvable.'
  stronger:
    items:
      - atom: grp.solvable.hall-containment
        name: Every one lies in a full one
        says: 'A subgroup of a finite solvable group whose order has only prime factors in $\pi$ lies in a Hall subgroup for $\pi$.'
      - atom: grp.solvable.hall-converse
        name: The converse
        says: 'A finite group with a Hall subgroup for every set of primes is solvable. It is enough to have those for all primes except one, for each of them.'
  confused:
    items:
      - atom: grp.solvable.false-solvable-has-subgroup-of-every-order
        name: A subgroup for every divisor?
        says: 'The theorem speaks only of divisors that contain each prime fully or not at all. $A_4$ has no subgroup with $6$ elements.'
      - atom: grp.solvable.false-intersection-with-subgroup-is-hall
        name: Do they stay Hall subgroups in subgroups?
        says: 'With a normal subgroup $N$ the intersection $H \cap N$ is one of $N$. With an arbitrary subgroup it need not be.'
      - atom: grp.solvable.false-hall-subgroups-conjugate-in-every-group
        name: Conjugate in every group?
        says: 'In a group that is not solvable two Hall subgroups for the same primes need not be conjugate.'
  next:
    items:
      - atom: grp.solvable.sylow-systems-exist
        name: Sylow subgroups that fit together
        says: 'One Sylow subgroup for each prime, such that any two commute as sets.'
      - atom: grp.solvable.huppert-converse
        name: Huppert's theorem
        says: 'All maximal subgroups have prime index exactly if the group is supersolvable. The proof uses a Hall subgroup for all primes except the largest.'
---

## Three groups and all their Hall subgroups

By Sylow's theorem a finite group has a subgroup for the full power of each single prime. What about the parts for two primes together? Here all of them were counted.

| group | $2$ | $3$ | $5$ | $2, 3$ | $2, 5$ | $3, 5$ |
| --- | --- | --- | --- | --- | --- | --- |
| symmetries of a polygon with $15$ corners | $15$ | $1$ | $1$ | $5$ | $3$ | $1$ |
| $A_4 \times C_5$ | $1$ | $4$ | $1$ | $1$ | $1$ | $4$ |
| $A_5$ | $5$ | $10$ | $6$ | $5$ | none | none |

In each column stands the number of subgroups whose order is the part of $|G|$ made of these primes. The first two groups are solvable, and nowhere is a zero. The third is not.

:::pause
The polygon has $30$ symmetries. Which are the five subgroups with six elements, and why are they conjugate?
+++
In the polygon one can draw five equilateral triangles whose corners are corners of the polygon. For each of them six symmetries of the polygon carry it to itself. Turning by one corner carries each triangle to another one, and after five such turns it is the first again. So the five subgroups are conjugate.
:::

::drills orders

## The move it allows

In a finite solvable group you may write: *let $H$ be a Hall subgroup for $\pi$.* The most useful cases are these.

- *All primes except $p$.* If $P$ is a normal Sylow subgroup for $p$, then $G = PQ$ and $P \cap Q = \{e\}$ for a Hall subgroup $Q$. So one can study how $Q$ acts on $P$.
- *Two primes.* A question about a solvable group with many primes can often be answered in the Hall subgroups for two of them, and there every element is a product of one from a Sylow subgroup for the first prime and one from a Sylow subgroup for the second.
- *In a normal subgroup.* It is enough that $N$ is solvable. Then $G = N \cdot N_G(H)$ for a Hall subgroup $H$ of $N$.

What it does not give is a subgroup for each divisor. And to choose a Hall subgroup for $\{2\}$ and another for $\{3\}$ does not give one for $\{2, 3\}$: [the choices must fit together](/read/dev.grp.solvable.hall.several-primes).

::drills use

## The proof

Let $G = G_0 \supset G_1 \supset \cdots \supset G_r = \{e\}$ be a chain of normal subgroups of $G$ whose layers $G_i/G_{i+1}$ are commutative and have [powers of primes as orders](/read/dev.grp.solvable.maximal.friends-and-layers). We show for $i = 0, 1, \dots, r$ that $G/G_i$ has a Hall subgroup for $\pi$, and that any two are conjugate. For $i = 0$ the group has one element.

:::note
![ladder]
*The group $S_4$ and the prime $2$.* The layer with three elements is cut off.
:::

**One more layer.** Let the claim be true for $G/G_i$. Write $\bar G = G/G_{i+1}$ and $M = G_i/G_{i+1}$, and let $|M|$ be a power of $p$. A Hall subgroup of $\bar G/M$ has the form $L/M$.

- If $p$ belongs to $\pi$, then $|L| = |L/M| \cdot |M|$ is the full part of $|\bar G|$. So $L$ is a Hall subgroup.
- If $p$ does not belong to $\pi$, then $|M|$ and $|L/M|$ have no common factor. So $M$ has a complement $H$ in $L$. It has $|L/M|$ elements, and this is the full part of $|\bar G|$.

**Two of them.** Let $H$ and $K$ be Hall subgroups of $\bar G$. Then $HM/M$ and $KM/M$ are Hall subgroups of $\bar G/M$. So they are conjugate, and after replacing $H$ by a conjugate we have $HM = KM$. If $p$ belongs to $\pi$, then $|HM|$ has only prime factors in $\pi$, so $HM = H$ and $KM = K$. So $H = K$. If not, $H$ and $K$ are complements of $M$ in $HM$, and they are conjugate.

## No condition can be spared

This is the proof that a Hall subgroup exists, line by line. Take a condition away, and say which line falls first.

::bench grp.solvable.hall-existence

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

::problem x.grp.solvable.hall-theorems.04

:::write two-by-two proof | Normal if normal two by two
Let $G$ be a finite solvable group and $p$ a prime. Suppose that for each other prime $q$ that divides $|G|$ there is a Hall subgroup for $\{p, q\}$ in which a Sylow subgroup for $p$ is normal. Show that the Sylow subgroup for $p$ is normal in $G$.
+++ hint
Fix a Sylow subgroup $P$. Why may one suppose that each of the given Hall subgroups contains $P$?
+++
Fix a Sylow subgroup $P$ of $G$ for $p$. Let $q \ne p$ be a prime that divides $|G|$, and let $H$ be a Hall subgroup as in the assumption, with the normal Sylow subgroup $P_1$. As $|H|$ contains the full power of $p$, the group $P_1$ is a Sylow subgroup of $G$. So $P = gP_1g^{-1}$ for some $g$. Then $gHg^{-1}$ is a Hall subgroup for $\{p, q\}$, and $P$ is normal in it.

So the normaliser $N_G(P)$ contains $gHg^{-1}$, and $|N_G(P)|$ is a multiple of the full power of $q$ in $|G|$. This holds for every $q \ne p$, and it holds for $p$, because $P \subseteq N_G(P)$. So $|N_G(P)|$ is a multiple of $|G|$, and $N_G(P) = G$.
:::

::problem x.grp.solvable.hall-theorems.11
