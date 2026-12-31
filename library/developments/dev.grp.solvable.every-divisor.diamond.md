---
id: dev.grp.solvable.every-divisor.diamond
title: What if every subgroup has a subgroup for every divisor?
status: draft
commission: the reading "what-divisors-know" of the inquiry "solvable" in docs/proposals/levels/designs/solvable.yaml
mathematics: dev.grp.solvable.every-divisor.diamond/mathematics.yaml
assumes: []
raised: 2026-12-29
mathematics-changed: yes
---

The group $S_4$ has a subgroup for each divisor of $24$. But [it is not supersolvable](/read/dev.grp.solvable.supersolvable.every-divisor), and its subgroup $A_4$ has no subgroup with $6$ elements. So ask for more. *In a finite group $G$ every subgroup $H$ shall have a subgroup for every divisor of its own order.*

:::write guess line
Which groups with at most $24$ elements do you know that pass this test? Which fail? What do you think the groups that pass have in common?
:::

Here are four groups with at most $24$ elements that [fail][^four]. One of them is $A_4$, two contain $A_4$, and one has $24$ elements and no subgroup with $12$.

[^four]: Two contain $A_4$: $S_4$ and $A_4 \times C_2$. The last one consists of the matrices with two rows, entries modulo $3$ and determinant $1$.

::live grp-solvable/lattice

One direction is clear. [Subgroups of supersolvable groups are supersolvable, and such a group has a subgroup for every divisor.](/read/dev.grp.solvable.supersolvable.every-divisor) So every supersolvable group passes the test. Is there any other?

:::atom grp.layers.every-divisor | Every divisor in every subgroup
A finite group is supersolvable if and only if each of its subgroups $H$ has a subgroup with $d$ elements for each divisor $d$ of $|H|$.
:::

This is a [known theorem][^known]. The proof uses nearly everything that one knows about layers.

[^known]: One calls groups with subgroups for all divisors *Lagrangian*, because they are those for which the converse of Lagrange's theorem holds.

## Which induction?

For solvable groups one takes a normal subgroup $N$ and goes on with $N$ and $G/N$.

:::pause
Does the test pass on to subgroups? Does it pass on to quotients?
+++
To subgroups at once, because it speaks of all subgroups. For $G/N$ let $d$ be a divisor of $|G/N|$. The group $G$ has a subgroup with $d \cdot |N|$ elements. But it need not contain $N$. If it misses a part of $N$, its image in $G/N$ has more than $d$ elements. So this simple way does not settle the question.
:::

The test does pass to quotients, [as a longer argument shows][^quotients], and it also follows from the theorem in the end. But we do not need it. *We use induction only with subgroups.* Let $G$ pass the test, and suppose that the theorem holds for all smaller groups. Then every subgroup of $G$ except $G$ itself is supersolvable.

If $|G|$ is a power of a prime, $G$ is supersolvable. So let $q$ be the smallest and $p$ the largest prime divisor of $|G|$, with $q < p$. We shall use the test for $G$ itself only twice: for a subgroup of index $q$ and for one of index $p$.

## The subgroup of index q

Let $H$ be a subgroup of index $q$. [It is normal, because $q$ is the smallest prime divisor.](/read/dev.grp.actions.smallest-prime-index.image-or-orbits) And it is supersolvable.

:::pause
Let $P$ be a Sylow subgroup of $H$ for the prime $p$. Why is it normal in $H$? Why is it normal in $G$, and a Sylow subgroup of $G$?
+++
$p$ is the largest prime divisor of $|H|$ as well. In a supersolvable group the Sylow subgroup for the largest prime is normal. So it is the only one in $H$. Conjugating with an element of $G$ carries $H$ to itself, so also $P$. The index of $H$ is $q \ne p$. So $|P|$ is the full power of $p$ in $|G|$.
:::

Also $G$ is solvable, since $H$ and $G/H$ are. So [$P$ has a complement $Q$](/read/dev.grp.solvable.hall.several-primes), with $G = PQ$ and $P \cap Q = \{e\}$.

How does one show that $G$ is supersolvable? [It is enough that every maximal subgroup $M$ has prime index.](/read/dev.grp.solvable.huppert.hidden-floor)

:::pause
Let $M$ contain $P$. Why is the index a prime?
+++
$G/P$ is a copy of $Q$. This is a subgroup different from $G$, so it is supersolvable. And $M/P$ is a maximal subgroup of $G/P$. So its index is a prime, and it is the index of $M$.
:::

*Here a quotient was needed after all.* But the complement gives us a copy of it inside $G$.

## A maximal subgroup that misses P

Now let $M$ not contain $P$. Then $G = PM$, because $PM$ is a subgroup larger than $M$. Let $D = P \cap M$. Then the index of $M$ in $G$ is the index of $D$ in $P$. It is a power of $p$. We want to show that it is $p$.

First, $D$ is normal in $G$. It is carried to itself by $M$. And there is an element of $P$ outside $D$ that [carries $D$ to itself][^grow]. It does not lie in $M$. So the normaliser of $D$ is larger than $M$, and it is $G$.

[^grow]: *Why.* Let $D$ act on its cosets in $P$ by multiplying. The orbits have powers of $p$ as sizes, and the number of cosets is a multiple of $p$. The coset $D$ is fixed. So there is another fixed coset $gD$. This says $g^{-1}Dg = D$.

:::pause
Show that no normal subgroup $L$ of $G$ lies strictly between $D$ and $P$. Then show that $P/D$ is commutative.
+++
Let $D \subset L \subseteq P$ with $L \ne D$. Then $L$ does not lie in $M$, since $P \cap M = D$. So $LM = G$, and $L \cap M = D$. Hence the index of $D$ in $L$ is the index of $M$ in $G$, and this is the index of $D$ in $P$. So $L = P$.

The derived subgroup of $P/D$ is normal in $G/D$. As $P/D$ is solvable and has more than one element, it is not all of $P/D$. So by what we have just shown it is trivial.
:::

So [everything between $D$ and $P$ that $Q$ carries to itself][^between] is $D$ or $P$. For as $P/D$ is commutative, $P$ carries it to itself as well.

[^between]: That is, every subgroup $L$ with $D \subseteq L \subseteq P$ and $xLx^{-1} = L$ for $x$ in $Q$.

This is the picture of a layer $P/D$ that cannot be refined. *Is it only a line?*

## The subgroup of index p

Now use the test for the second time. Let $K$ be a subgroup of index $p$, and let $E = P \cap K$.

:::pause
Show that $E$ has the index $p$ in $P$, and that $E$ is normal in $G$.
+++
$|K|$ is not a multiple of $|P|$, so $K$ does not contain $P$. The number of elements of $PK$ is $|K|$ times the index of $E$ in $P$. This index is a power of $p$ and not $1$, and it is at most the index $p$ of $K$. So it is $p$, and $PK = G$.

$E$ is normal in $P$, as a subgroup whose index is the smallest prime divisor of $|P|$. And $K$ carries $P$ and $K$ to themselves, so also $E$. So $E$ is normal in $PK = G$.
:::

So we have two pieces of $P$. The maximal subgroup cuts out $D$, about which we want to know something. And the test gives $E$, of which we know that it is large.

If $E \subseteq D$, then $E = D$, because no subgroup lies strictly between $E$ and $P$ and $D \ne P$. So the index of $D$ is $p$, and we are done.

:::pause
Let $E$ not lie in $D$. What is $DE$? Which layer does one see [in the diamond][^diamond] of $P$, $D$, $E$ and $D \cap E$?
+++
$DE$ is a normal subgroup of $G$ and larger than $D$. So $DE = P$. The cosets of $D$ in $P = DE$ all contain elements of $E$, and two elements of $E$ lie in the same coset of $D$ exactly if they lie in the same one of $D \cap E$. So $P/D$ is a copy of $E/(D \cap E)$.
:::

[^diamond]: ![diamond]
  Two pieces of $P$. Opposite sides belong to the same quotient.

*Now the layer lies in a smaller group.* The group $EQ$ has the index $p$ in $G$. So it is supersolvable. The subgroup $D \cap E$ is normal in it. If $E/(D \cap E)$ cannot be refined by normal subgroups of $EQ$, it has a prime number of elements, and then $P/D$ has too.

:::pause
Let $L$ be a normal subgroup of $EQ$ with $D \cap E \subseteq L \subseteq E$. Look at $DL$. What can it be?
+++
$DL$ lies between $D$ and $P$, and $Q$ carries it to itself. So it is $D$ or $P$. And $DL \cap E = (D \cap E)L = L$: if $dl$ lies in $E$, then so does $d$, since $l$ does.

If $DL = D$, then $L = D \cap E$. If $DL = P$, then $L = P \cap E = E$. So nothing lies strictly between.
:::

So $E/(D \cap E)$ is a minimal normal subgroup of the supersolvable group $EQ/(D \cap E)$. It has a prime number of elements, and this is $p$. Hence the index of $M$ is $p$. In all cases the index of a maximal subgroup is a prime, and $G$ is supersolvable. $\blacksquare$

::drills diamond

## Where a group fails

The proof says more than the theorem. Take a group that is not supersolvable, and in it a smallest subgroup $H$ that is not supersolvable. Then all smaller subgroups of $H$ are supersolvable. So $H$ itself lacks a divisor, and [we know where to look][^two].

[^two]: In the proof the test was used for $G$ itself only with the indices $q$ and $p$.

:::pause
Which index does $H$ lack? Test it with $A_4$, and with the matrices with two rows, entries modulo $3$ and determinant $1$.
+++
$H$ has no subgroup whose index is its smallest prime $q$, or none whose index is its largest prime $p$. Otherwise the proof would show that $H$ is supersolvable.

$A_4$ lacks a subgroup of index $2$. It has one of index $3$. The $24$ matrices have [no subgroup of index $2$ either][^twelve]. All other subgroups with fewer elements are supersolvable there, for they have $1, 2, 3, 4, 6$ or $8$ elements.
:::

[^quotients]: *Why.* Let $N \subseteq H \subseteq G$, let $\pi : H \to H/N$ send $h$ to $hN$, and let $d$ divide $|H/N|$. Among the subgroups $T$ of $H$ for which $d$ divides $|\pi(T)|$ take one with the fewest elements. As $|T| = |\pi(T)| \cdot |T \cap N|$, the test gives a subgroup $U$ of $T$ with $d \cdot |T \cap N|$ elements. Then $|\pi(U)| = d \cdot |T \cap N| / |U \cap N|$ is a multiple of $d$. So $U = T$, and $|\pi(T)| = d$.

[^twelve]: *Why.* There are $8 \cdot 3 = 24$ matrices with determinant $1$: choose a first column that is not $0$, and then three of the second columns fit. They permute the four lines through $0$ in the plane over $\mathbb F_3$. Only $I$ and $-I$ keep all four lines, so the permutations that occur form a group with $12$ elements in $S_4$, and this is $A_4$. Let $x \ne I$ be one of the $24$ matrices with $x^2 = I$. As $t^2 - 1$ has the two different roots $1$ and $-1$, $x$ is diagonal in a suitable basis, and each entry on the diagonal is $1$ or $-1$. The determinant is $1$, so the two entries are equal, and $x = -I$. A subgroup with $12$ elements would contain such an $x$ by Cauchy's theorem, so it would contain $-I$. Its image in $A_4$ would have $6$ elements. But $A_4$ has no such subgroup.

::drills fail

:::write whole-proof proof | The diamond, with nothing in front of you
Let $D$ and $E$ be normal subgroups of a group, and let $P = DE$. Show that every subgroup $L$ with $D \cap E \subseteq L \subseteq E$ satisfies $DL \cap E = L$. Conclude that $L \mapsto DL$ sends different subgroups $L$ to different subgroups between $D$ and $P$.
+++ hint
Write an element of $DL \cap E$ as $dl$.
+++
$D$ is normal, so $DL$ is a subgroup. It contains $D$ and lies in $DE = P$. Clearly $L \subseteq DL \cap E$. Let $x$ be in $DL \cap E$, and write $x = dl$ with $d$ in $D$ and $l$ in $L$. Then $d = xl^{-1}$ lies in $E$, since $x$ and $l$ do. So $d$ lies in $D \cap E \subseteq L$, and $x = dl$ lies in $L$. Hence $DL \cap E = L$.

If $DL = DL'$, then $L = DL \cap E = DL' \cap E = L'$.
:::

:::recall guess
These were your groups with at most $24$ elements:
:::

Four that fail are $A_4$, $S_4$, $A_4 \times C_2$, and the $24$ matrices with two rows, entries modulo $3$ and determinant $1$. In each of them there is a [layer with four elements][^layer] that no normal subgroup divides.

[^layer]: In $A_4$ and $S_4$ it is the subgroup $V$ of the double exchanges, and in $A_4 \times C_2$ its copy $V \times \{e\}$. The matrices permute four lines like $A_4$, and $I$ and $-I$ keep all lines. Take the $8$ matrices that act on the lines like elements of $V$. Modulo $\{I, -I\}$ they form a copy of $V$. In each case some element of the group acts on $V$ like conjugation by a cycle of three. It carries each of the three elements $\ne e$ of $V$ to the next, so nothing between $\{e\}$ and $V$ is normal.

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- A finite group is supersolvable exactly if every subgroup has a subgroup for every divisor of its order. To ask it only for the whole group is not enough.
- A property that speaks of all subgroups calls for an induction in which all smaller subgroups are known. We use the induction only for subgroups. That $G/P$ is supersolvable we know because it is a copy of the complement $Q$.
- The subgroup of index $q$ makes the Sylow subgroup $P$ for the largest prime normal. The one of index $p$ cuts a large piece out of $P$.
- In the diamond of $D$ and $E$ opposite sides belong to the same quotient. So one can look at a layer in a smaller group.
- A smallest group that is not supersolvable lacks a subgroup of index $q$ or of index $p$.
:::

## Problems

::problem x.grp.solvable.supersolvable-groups.17

::problem x.grp.solvable.supersolvable-groups.07

::problem x.grp.solvable.supersolvable-groups.13
