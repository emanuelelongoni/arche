---
id: dev.grp.solvable.complements.locked-up
title: Can subgroups prove that a group is solvable?
status: draft
commission: the reading "what-complements-prove" of the inquiry "solvable" in docs/proposals/levels/designs/solvable.yaml
mathematics: dev.grp.solvable.complements.locked-up/mathematics.yaml
assumes: []
raised: 2026-12-29
mathematics-changed: yes
---

[The invertible matrices with three rows and columns over the field with two elements](/atom/grp.sylow.eg-gl3-f2) form a simple group with $168 = 8 \cdot 3 \cdot 7$ elements. The matrices that keep a given vector $v \ne 0$ form a subgroup of index $7$. The normaliser of a subgroup with $7$ elements has the index $8$. Is there a subgroup of index $3$?

:::pause
Suppose that it does. Let the group act on the three cosets. What is wrong?
+++
This gives a homomorphism to $S_3$. It is not trivial, since the group carries every coset to every other one. Its kernel is a normal subgroup, and it is not $\{e\}$, because $168 > 6$. But the group is simple, so this is impossible.
:::

So among the full powers $8$, $3$ and $7$ of the primes in $168$ one is missing as an index. For $A_5$ it is worse. There $5$ is the index of a subgroup, but $4$ and $3$ are not.

:::write guess line
Suppose now that a finite group has, for *each* prime $p$ that divides its order, a subgroup whose index is the full power of $p$ in this order. What do you expect of such a group?
:::

Such a subgroup is called a [*$p$-complement*](/atom/grp.solvable.p-complement), because its order is what is left of $|G|$ if one takes away the prime $p$. We know that [every finite solvable group has them all](/read/dev.grp.solvable.hall.several-primes): it is the subgroup for all primes except $p$. *Is this a sign by which one can recognise solvable groups?*

## Two of them meet

Let $A$ and $B$ be subgroups of a finite group $G$ whose indices $a$ and $b$ have no common prime factor. How large is $A \cap B$?

:::pause
Show that the index of $A \cap B$ is a multiple of $ab$. Then show that it is at most $ab$.
+++
The index of $A \cap B$ is the index of $A \cap B$ in $A$ times the index $a$ of $A$. So it is a multiple of $a$. In the same way it is a multiple of $b$. As $a$ and $b$ have no common factor, it is a multiple of $ab$.

Send the coset $g(A \cap B)$ to the pair $(gA, gB)$. If $gA = hA$ and $gB = hB$, then $g^{-1}h$ lies in $A \cap B$. So different cosets have different pairs. There are only $ab$ pairs.
:::

So the index is exactly $ab$. For $168$ the subgroups of index $7$ and $8$ always meet in $168 / 56 = 3$ elements. And [every coset of $A$ meets every coset of $B$][^pairs], so $G = AB$.

[^pairs]: ![pairs]
  The cosets of $A$ as rows, those of $B$ as columns. Each box is one coset of $A \cap B$.

If there is a $p$-complement $H_p$ for each prime, one can go on meeting them. Their indices are powers of different primes.

:::pause
Let $|G| = 60 = 4 \cdot 3 \cdot 5$, and let $H_2, H_3, H_5$ exist. How many elements have they, and how many have $H_2 \cap H_3$ and $H_2 \cap H_5$?
+++
They have $15$, $20$ and $12$ elements. $H_2 \cap H_3$ has index $4 \cdot 3$, so $5$ elements. $H_2 \cap H_5$ has index $4 \cdot 5$, so $3$ elements.
:::

:::atom grp.solvable.hall-subgroups-from-p-complements | All from a few
Let the finite group $G$ have a $p$-complement $H_p$ for each prime $p$ that divides $|G|$. Then for each set $\pi$ of primes the intersection of the $H_p$, over all those $p$ that do not lie in $\pi$, is a Hall subgroup for $\pi$.
:::

::live grp-solvable/meet

## A smallest counterexample

:::atom grp.solvable.hall-converse | The converse
Let $G$ be a finite group that has a $p$-complement for every prime $p$. Then $G$ is solvable.
:::

Philip Hall proved this in $1937$. Suppose it is false, and take a counterexample $G$ with the fewest elements.

:::pause
Let $N$ be a normal subgroup of $G$. Let $H$ be a $p$-complement of $G$. [Show that $H \cap N$ is one of $N$, and $HN/N$ one of $G/N$.][^count] What follows for our $G$?
+++
$HN/N$ has $|H| / |H \cap N|$ elements, which is not divisible by $p$. Its index is the index of $HN$ in $G$. It divides the index of $H$, so it is a power of $p$. And $H \cap N$ has a number of elements that is not divisible by $p$. Its index in $N$ is $|N| / |H \cap N| = |HN| / |H|$, which divides the index of $H$ in $G$. So it is a power of $p$.

If $\{e\} \ne N \ne G$, then $N$ and $G/N$ are smaller and have all complements. So they are solvable, and $G$ is too. This is not so. Hence $G$ is simple, and it is not commutative.
:::

[^count]: *The tool is* $|HN| = |H| \cdot |N| / |H \cap N|$.

How many primes divide $|G|$? If there are at most two, then [Burnside's theorem says that $G$ is solvable](/read/dev.grp.extensions.prime-power-class.two-primes). [This is the deep part.][^deep] So there are at least three.

[^deep]: One cannot avoid it. A group with $p^aq^b$ elements has complements for both primes, namely its Sylow subgroups. So Burnside's theorem is a special case of what we prove here.

Now choose a prime $p$ that divides $|G|$, and let $A$ be a $p$-complement. As at least three primes divide $|G|$, we have $\{e\} \ne A \ne G$. For each other prime $q$ the subgroup $A \cap H_q$ is a $q$-complement in $A$. So $A$ has all complements, and it is smaller than $G$. Hence *$A$ is solvable*. Hence it has a minimal normal subgroup $N$, and [the number of its elements is a power of a prime $q$](/read/dev.grp.solvable.maximal.friends-and-layers).

Here one uses that a third prime $r$ divides $|G|$, different from $p$ and $q$. Let $B = H_r$ be its complement. As $r$ divides $|G|$, we have $B \ne G$.

:::pause
Why may one suppose that $N$ lies in $B$? And why do then all conjugates $gNg^{-1}$ with $g$ in $G$ lie in $B$?
+++
The index of $A \cap B$ in $A$ is the full power of $r$, so it is not divisible by $q$. So $A \cap B$ contains a Sylow subgroup $S$ of $A$ for the prime $q$. A normal subgroup of $A$ with a power of $q$ as number of elements [lies in every such Sylow subgroup][^everysylow]. So $N \subseteq S \subseteq B$. One need not even choose.

The indices of $A$ and $B$ have no common factor, so $G = BA$. Write $g = ba$. Then $gNg^{-1} = b(aNa^{-1})b^{-1} = bNb^{-1}$, because $N$ is normal in $A$. And this lies in $B$, because $b$ and $N$ do.
:::

[^everysylow]: It lies in one of them, since [every subgroup with a power of $q$ as number of elements does](/read/dev.grp.sylow.conjugacy.conjugate-and-counted). All the others are conjugate to this one, and conjugating does not change a normal subgroup.

The conjugates of $N$ generate a normal subgroup of $G$. It is not $\{e\}$, and it lies in $B \ne G$. But $G$ is simple. So there is no counterexample. $\blacksquare$

*One subgroup is normal in $A$, and it is locked up in $B$. As every element of $G$ is made of one from $B$ and one from $A$, it cannot leave.*

:::write third line
At which place does the proof break down if $|G|$ has only two prime divisors? Say it in one sentence.
:::

## One is not enough

:::atom grp.solvable.false-one-p-complement-implies-solvable | Is one a good sign?
A finite group that has a $p$-complement for some prime $p$ that divides its order is solvable.
:::

This is false. $A_5$ has one for $p = 5$, namely the even permutations that fix the letter $5$. The simple group with $168$ elements even has a $2$-complement and a $7$-complement, and only a $3$-complement is missing. *So even the complements for all primes but one need not be enough.*

::drills meet

## Sylow subgroups that get along

Let a finite group have all $p$-complements $H_p$. For each prime $q$ let $S_q$ be the intersection of all $H_p$ with $p \ne q$. This is a Sylow subgroup for $q$.

:::pause
Let $q$ and $r$ be two different primes. Show that $S_qS_r = S_rS_q$, and that this is a subgroup.
+++
Let $D$ be the intersection of all $H_p$ with $p \ne q$ and $p \ne r$. It is a Hall subgroup for $\{q, r\}$, and it contains $S_q$ and $S_r$. These two meet only in $e$. So the set $S_qS_r$ has $|S_q| \cdot |S_r| = |D|$ elements, and it lies in $D$. So it is $D$. For $S_rS_q$ it is the same.
:::

So one can choose [one Sylow subgroup for each prime][^system] in such a way that any two of them commute as sets. This is called a [*Sylow system*](/atom/grp.solvable.sylow-system).

[^system]: ![system]
  The symmetries of a regular polygon with $15$ corners. Each edge joins two subgroups of a system, and their product stands on it.

:::atom grp.solvable.sylow-systems-exist | Sylow subgroups that fit together
Every finite solvable group has a Sylow system, that is, one Sylow subgroup $S_p$ for each prime $p$ that divides its order, with $S_pS_q = S_qS_p$ for all $p$ and $q$. Any two Sylow systems are conjugate.
:::

For the last sentence [see here](/atom/grp.solvable.sylow-systems-exist). For the $30$ symmetries of a regular polygon with $15$ corners let $r$ be the rotation by one step and $s$ a reflection. Take the subgroups that $s$, $r^5$ and $r^3$ generate. They have $2$, $3$ and $5$ elements, and their products in pairs have $6$, $10$ and $15$. In $A_5$ there is no system, for there two of its members would give a subgroup with $15$ elements.

:::write whole-proof proof | The heart, with nothing in front of you
Let $G$ be a finite group, and let $A$ and $B$ be subgroups with $G = BA$ and $B \ne G$. Let $N \ne \{e\}$ be a normal subgroup of $A$ that lies in $B$. Prove that $G$ is not simple.
+++ hint
Where do the conjugates of $N$ lie?
+++
Let $g$ be in $G$, and write $g = ba$ with $b$ in $B$ and $a$ in $A$. As $N$ is normal in $A$, we have $gNg^{-1} = b(aNa^{-1})b^{-1} = bNb^{-1}$. This lies in $B$, since $N \subseteq B$. Let $R$ be the subgroup that all $gNg^{-1}$ generate. Conjugating with an element of $G$ permutes these subgroups, so $R$ is normal in $G$. It contains $N \ne \{e\}$, and it lies in $B \ne G$. So $R$ is a normal subgroup different from $\{e\}$ and $G$.
:::

:::recall guess
This was what you expected of a group with a complement for every prime:
:::

It is solvable. And more: by intersecting the complements one gets a Hall subgroup for every set of primes.

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- If the indices $a$ and $b$ have no common factor, the intersection has the index $ab$, and $G = AB$.
- From one complement for each prime one gets a subgroup for every set of primes, by intersecting.
- A finite group is solvable exactly if it has a complement for every prime.
- In the proof a normal subgroup of $A$ is locked up in $B$. This needs a third prime. For two primes one needs Burnside's theorem.
- The complements for all primes but one need not be enough. The simple group with $168$ elements has a $2$-complement and a $7$-complement, but no $3$-complement.
:::

## Problems

::problem x.grp.solvable.hall-theorems.10

::problem x.grp.solvable.hall-theorems.07

:::write two-solvable proof | Three solvable subgroups
Let $G$ be a finite group with three solvable subgroups $A$, $B$, $C$ whose indices have pairwise no common prime factor. Show that $G$ is solvable.
+++ hint
Take a smallest counterexample, and a minimal normal subgroup $N$ of $A$. Its number of elements is a power of a prime $q$. Can $q$ divide the indices of both $B$ and $C$?
+++
Suppose that it is false, and let $G$ be a counterexample with the fewest elements. Let $L$ be a normal subgroup of $G$. The groups $AL/L$, $BL/L$, $CL/L$ are solvable subgroups of $G/L$, and their indices divide those of $A$, $B$, $C$. If $L \ne \{e\}$, then $G/L$ is smaller and so it is solvable.

If $A = \{e\}$, then the index of $A$ is $|G|$. So the index of $B$, which divides $|G|$ and has no common factor with it, is $1$. Then $G = B$ is solvable, which is not so. So $A \ne \{e\}$. Let $N$ be a minimal normal subgroup of $A$, and let $|N|$ be a power of the prime $q$. As the indices of $B$ and $C$ have no common factor, $q$ does not divide both. By symmetry let it not divide the index of $B$.

The index of $A \cap B$ in $A$ is the index of $B$ in $G$, since the indices of $A$ and $B$ have no common factor. So $q$ does not divide it. Hence $A \cap B$ contains a Sylow subgroup of $A$ for $q$, and $N$ lies in it, because $N$ is normal in $A$. So $N \subseteq B$. As $G = BA$, all conjugates of $N$ lie in $B$. They generate a normal subgroup $L \ne \{e\}$ of $G$ that lies in $B$. So $L$ is solvable, and $G/L$ is solvable by the first step. So $G$ is solvable, a contradiction.
:::
