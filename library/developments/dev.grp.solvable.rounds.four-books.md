---
id: dev.grp.solvable.rounds.four-books
title: Do nested commutators always come to an end?
status: draft
commission: the reading "which-groups-built-from-abelian" of the inquiry "solvable" in docs/proposals/levels/designs/solvable.yaml
mathematics: dev.grp.solvable.rounds.four-books/mathematics.yaml
assumes: []
raised: 2026-12-29
mathematics-changed: yes
---

Four books stand on a shelf. Write down any eight ways to rearrange them, as wild as you like. Call them $g_1, \dots, g_8$. In the first round form the four commutators $[g_1, g_2]$, $[g_3, g_4]$, $[g_5, g_6]$, $[g_7, g_8]$, where $[a, b] = aba^{-1}b^{-1}$. In the second round take these in pairs and form two commutators. In the third round form one from these two. Carry it out. Where do the books stand?

They are back where they were. This does not depend on your choice. Now put a fifth book on the shelf.

::live grp-solvable/rounds

:::write guess line
With five books it does not always work after three rounds. Is there a number of rounds after which all books are back, whatever one has chosen? What do you think?
:::

If one lets chance choose, five books are back after three rounds [in about $33$ of $100$ cases][^chance]. After five rounds, with $32$ choices at the beginning, it is about $83$ of $100$, and after seven rounds, with $128$ choices, more than $999$ in $1000$. So trying suggests that ten rounds are enough.

[^chance]: All choices are independent, and each rearrangement has the same chance. A computer can count exactly. Let $c_r(g)$ be the number of choices of $2^r$ rearrangements that lead to $g$ after $r$ rounds. Then $c_0(g) = 1$, and $c_{r+1}(g)$ is the sum of $c_r(a)c_r(b)$ over all pairs with $[a, b] = g$, because the two halves of the choices are independent. With four books the chance to be back is $\frac{25}{48}$ after two rounds, about $52$ of $100$, and $1$ after three.

## Each round has less to play with

Why are four books back? A commutator $aba^{-1}b^{-1}$ of two rearrangements is even. For write $a$ and $b$ as products of exchanges. Then $a^{-1}$ and $b^{-1}$ are the same products backwards, and all four together have an even number of exchanges. So after the first round one plays only in the group $A_4$ of the $12$ even rearrangements. In this group let $V$ consist of $e$ and the three rearrangements that exchange books in two pairs. [It is a normal subgroup][^vier], and $A_4/V$ has three elements, so it is commutative. Hence [all commutators of elements of $A_4$ lie in $V$](/read/dev.grp.solvable.commutators.order-of-factors). After the second round one plays in $V$. And $V$ is commutative. So the third round gives $e$.

[^vier]: Each of the three has the square $e$, and the product of two different ones is the third, in both orders. So $V$ is a commutative subgroup. And conjugating by $g$ gives the books other names. Two pairs become two pairs.

This works for every group. For a group $G$ let $G'$ be the subgroup that its commutators generate, let $G''$ be the same for $G'$, and so on. Write $G^{(0)} = G$ and $G^{(i+1)}$ for the derived subgroup of $G^{(i)}$. This is the *derived series*

$$G = G^{(0)} \supseteq G^{(1)} \supseteq G^{(2)} \supseteq \cdots .$$

After $n$ rounds one is in $G^{(n)}$. If some $G^{(n)}$ is $\{e\}$, the group is called [*solvable*][^word]. For the four books the numbers of elements are [$24, 12, 4, 1$][^stairs]. So far we know that $S_4' \subseteq A_4$ and $A_4' \subseteq V$. And nothing is missing: $[(a\,b), (a\,c)] = (a\,b\,c)$ gives all cycles of three, and they generate $A_4$. In $A_4$ the commutators $[(a\,b\,d), (a\,c\,d)] = (a\,d)(b\,c)$, for all ways to give the four books the names $a, b, c, d$, are the three elements of $V$ other than $e$. So $A_4' = V$.

[^word]: Or *soluble*. The word comes from equations: [a group belongs to each polynomial](/atom/fld.galois.radicals) with rational coefficients that is not constant. It is solvable exactly if one gets all roots from rational numbers by the four operations and by taking roots $\sqrt[n]{\phantom{x}}$, also of complex numbers.

[^stairs]: ![stairs]
  The derived series for four books and for five. On the right the way down ends after the first step.

:::pause
What is the derived series of a commutative group? Of the six rearrangements of three books? Of the eight symmetries of a square?
+++
For a commutative group $G' = \{e\}$, so it is $G, \{e\}$. For three books it has $6, 3, 1$ elements, since $G'$ consists of the even rearrangements, and these are commutative. For the square $G' = \{e, r^2\}$ with the half turn $r^2$, so it has $8, 2, 1$ elements.
:::

## Going down in your own way

For the four books we did not compute all commutators. We only used a chain $S_4 \supset A_4 \supset V \supset \{e\}$, in which each term is normal in the one before and each quotient is commutative. This is enough.

:::pause
Let $G = G_0 \supseteq G_1 \supseteq \cdots \supseteq G_n = \{e\}$ be such a chain. Show that $G^{(i)} \subseteq G_i$ for all $i$.
+++
For $i = 0$ both are $G$. Let $G^{(i)} \subseteq G_i$. Then the commutators of elements of $G^{(i)}$ are commutators of elements of $G_i$. As $G_i/G_{i+1}$ is commutative, they lie in $G_{i+1}$. So $G^{(i+1)} \subseteq G_{i+1}$.
:::

*Among all chains with commutative quotients the derived series goes down fastest.*

:::atom grp.solvable.solvable-equivalent-definitions | Two ways to say solvable
For a group $G$ the following are equivalent.

(a) $G^{(n)} = \{e\}$ for some $n$.

(b) There is a finite chain $G = G_0 \supseteq G_1 \supseteq \cdots \supseteq G_n = \{e\}$ in which each term is normal in the one before, with commutative quotients.
:::

The first is good for proving that a group is *not* solvable. The second is good for proving that it is, for one may choose. The smallest such $n$ is called the *derived length*. It is [the number of rounds that one needs][^needed].

[^needed]: Fewer rounds are not enough. Let $D_n$ be the set of all results after $n$ rounds, and suppose that $D_{n-1}$ generates $G^{(n-1)}$. Conjugation carries $D_n$ to itself, so $D_n$ generates a normal subgroup. Modulo this subgroup the elements of $D_{n-1}$ commute, and so do those of $G^{(n-1)}$. So $D_n$ generates $G^{(n)}$. If $D_n = \{e\}$, then $G^{(n)} = \{e\}$.

::drills series

## Taking apart and putting together

Let $N$ be a normal subgroup of $G$. If one knows $N$ and $G/N$, what does one know about $G$?

:::pause
Suppose that in $G/N$ everything is $e$ after $m$ rounds, and in $N$ after $k$ rounds. How many rounds are enough in $G$?
+++
$m + k$. Play $m$ rounds in $G$ and look only at the cosets of $N$. There one has the coset of $e$ after $m$ rounds. So the result lies in $N$. From then on one plays in $N$, and $k$ more rounds give $e$.
:::

:::atom grp.solvable.closure-properties | Parts of solvable groups
(a) Subgroups and quotients of solvable groups are solvable.

(b) If a normal subgroup $N$ of $G$ and the quotient $G/N$ are solvable, then $G$ is solvable.
:::

For (a) note that who plays in a subgroup plays in $G$. And [each element of $G/N$ is the coset of an element of $G$][^lift], so a game in $G/N$ is the picture of a game in $G$.

[^lift]: Choose for each of the first elements one in its coset. All commutators are then pictures of commutators.

*This is the tool that one uses most.* To see that a group is solvable, look for a normal subgroup $N$, and show that $N$ and $G/N$ are solvable. If $G$ is finite and $N$ is neither $\{e\}$ nor $G$, both have fewer elements than $G$. But one cannot simply add the derived lengths.

:::atom grp.solvable.false-derived-length-is-additive | Do the numbers of rounds add up?
Let $N$ be a normal subgroup of a solvable group $G$. Then the derived length of $G$ is the sum of those of $N$ and of $G/N$.
:::

This is false. Take the cyclic group with four elements, and $N$ with two. Both parts need one round, and so does $G$. The sum is only a bound from above.

::drills parts

## The fifth book

Each round makes the group smaller, it seems. So in a finite group the game should come to an end. But what if a round does *not* make it smaller?

With five books look at a cycle $(a\,b\,c)$ of three of them. Two books, $d$ and $e$, are [left over][^spare]. Form the commutator of $(a\,b\,d)$ and $(a\,c\,e)$.

[^spare]: Here $e$ is a book and not the neutral element.

:::pause
Compute $(a\,b\,d)(a\,c\,e)(a\,b\,d)^{-1}(a\,c\,e)^{-1}$. The factor on the right acts first. Follow each of the five letters.
+++
- $a \to e \to e \to a \to b$
- $b \to b \to a \to c \to c$
- $c \to a \to d \to d \to a$
- $d \to d \to b \to b \to d$
- $e \to c \to c \to e \to e$

So the result is $(a\,b\,c)$.
:::

*Every cycle of three books is a commutator of two such cycles.* So if one begins with the right cycles, there are cycles again after each round. You can choose them backwards: decide which cycle you want at the end, write it as a commutator of two cycles, each of these again as a commutator, and so on. No number of rounds brings the books back for certain. [So five books can tell whether all of many switches are on](/read/dev.grp.solvable.five-objects.four-switches).

:::atom grp.solvable.an-perfect | A round that changes nothing
Let $n \ge 5$. Every cycle of three letters is a commutator of two such cycles. So the group $A_n$ of the even permutations is equal to its derived subgroup, and $S_n$ and $A_n$ are not solvable.
:::

For [the cycles of three letters generate $A_n$][^gen]. A group with $G' = G$ is called *perfect*. The derived series of $S_5$ has $120, 60, 60, 60, \dots$ elements. The group $\{e\}$ is perfect too. Every other perfect group has at least $60$ elements, as $A_5$ has, for [every group with fewer elements is solvable](/read/dev.grp.solvable.orders.harmless-numbers).

[^rare]: Let $q_r$ be the chance that the books are not back after $r$ rounds, for independent uniform choices. A commutator can differ from $e$ only if both of its elements do, and these come from independent halves. So $q_{r+1} \le q_r^2$. From $q_7 < \frac1{1000}$ one gets $q_8 < 10^{-6}$, $q_9 < 10^{-12}$, and so on.

[^gen]: *Why.* An even permutation is a product of an even number of exchanges. Two exchanges in a row give $e$, a cycle $(a\,b)(a\,c) = (a\,c\,b)$, or $(a\,b)(c\,d) = (a\,b)(a\,c) \cdot (a\,c)(c\,d)$.

And chance? It is a bad adviser here. For every number of rounds there are choices after which the books are not back. But if the number is large, [they are so rare][^rare] that a few trials will hardly find one. *That something happens in $999$ of $1000$ cases does not make it a law.*

:::atom grp.solvable.false-three-cycle-argument-with-four-points | The same with four?
Every cycle of three letters is a commutator of two such cycles. So $A_4$ is perfect too.
:::

This is false, as we know. With four books there is only one left over, so $d$ and $e$ would have to be the same. Then the calculation gives $[(a\,b\,d), (a\,c\,d)] = (a\,d)(b\,c)$, and this lies in $V$. *It takes two free places.*

::drills five

:::write whole-proof proof | Put together, with nothing in front of you
Let $N$ be a normal subgroup of $G$, and let $(G/N)^{(m)}$ and $N^{(k)}$ be trivial. Prove that $G^{(m+k)} = \{e\}$.
+++ hint
Show first that $G^{(m)} \subseteq N$.
+++
Let $\pi : G \to G/N$ send $g$ to $gN$. We show $\pi(G^{(i)}) \subseteq (G/N)^{(i)}$ by induction. For $i = 0$ it is clear. Let it hold for $i$. For $a, b$ in $G^{(i)}$ we have $\pi([a, b]) = [\pi(a), \pi(b)]$, and this is a commutator of elements of $(G/N)^{(i)}$. So it lies in $(G/N)^{(i+1)}$. As these commutators generate $G^{(i+1)}$ and $\pi$ respects products and inverses, $\pi(G^{(i+1)}) \subseteq (G/N)^{(i+1)}$.

For $i = m$ this says that $\pi$ sends $G^{(m)}$ to the neutral element. So $G^{(m)} \subseteq N$.

If $H \subseteq K$ are subgroups, then $H' \subseteq K'$, because commutators of elements of $H$ are commutators of elements of $K$. From $G^{(m)} \subseteq N$ we get $G^{(m+1)} \subseteq N'$, and after $k$ such steps $G^{(m+k)} \subseteq N^{(k)} = \{e\}$.
:::

:::recall guess
This was your guess about five books:
:::

There is no such number of rounds. With four books there was one. *Look at your own eight arrangements of four books again: after the first round all four commutators lie in $A_4$, after the second both lie in $V$, and in $V$ everything commutes.*

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- A group is solvable if nested commutators come to an end after a fixed number of rounds, whatever one begins with.
- It is the same to have a finite chain from the group down to $\{e\}$ in which each term is normal in the one before, with commutative quotients. The derived series is the fastest such chain.
- If a normal subgroup and the quotient are solvable, so is the group. The numbers of rounds add up to a bound.
- From five letters on every cycle of three letters is a commutator of two such cycles. So $S_n$ is not solvable for $n \ge 5$.
- To show that a group is not solvable, find in it a subgroup other than $\{e\}$ that is equal to its derived subgroup.
:::

## Problems

::problem x.grp.solvable.closure-properties.06

:::write triangular proof | Triangular matrices
Let $K$ be a field, and let $B$ be the group of the invertible matrices $\begin{pmatrix} a & b \\ 0 & d \end{pmatrix}$ over $K$. Show that $B$ is solvable, and that two rounds are enough.
+++ hint
Look at the pair $(a, d)$.
+++
The product of the matrices with the entries $a, b, d$ and $a', b', d'$ has the diagonal entries $aa'$ and $dd'$. So the map that sends a matrix to the pair $(a, d)$ is a homomorphism from $B$ to a commutative group. Its kernel $N$ consists of the matrices with $a = d = 1$. So $B/N$ is commutative. And $\begin{pmatrix} 1 & b \\ 0 & 1 \end{pmatrix} \begin{pmatrix} 1 & b' \\ 0 & 1 \end{pmatrix} = \begin{pmatrix} 1 & b + b' \\ 0 & 1 \end{pmatrix}$. So $N$ is commutative too. Hence $B' \subseteq N$ and $B'' \subseteq N' = \{e\}$.
:::

::problem x.grp.solvable.closure-properties.15
