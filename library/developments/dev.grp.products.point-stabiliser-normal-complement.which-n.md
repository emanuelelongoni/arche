---
id: dev.grp.products.point-stabiliser-normal-complement.which-n
title: For which $n$ does the stabiliser of a point in $S_n$ have a normal complement?
status: draft
commission: point-stabiliser in docs/proposals/levels/designs/complements.yaml
purpose: >-
  For a reader who knows complements and conjugation in symmetric groups: why the Klein group in S_4 has no counterpart
  for five or more points, shown by an automorphism that cannot exist.
raised: 2026-12-27
assumes:
  - {atom: grp.products.complement-is-transversal-subgroup, capability: apply}
  - {atom: grp.products.semidirect-structure, capability: read}
  - {atom: grp.permutations.alternating-group, capability: read}
  - {atom: grp.permutations.conjugacy-is-cycle-type, capability: apply}
---

Where can a permutation of $1, 2, 3, 4$ send the number $4$? To four places, and for each of them there are six permutations that do it. But the four permutations

$$e, \qquad (1\,4)(2\,3), \qquad (2\,4)(1\,3), \qquad (3\,4)(1\,2)$$

are enough: they send $4$ to $4$, $1$, $2$ and $3$, each of them [to a different place][^places]. They form a group $V$, for the product of two of the last three is the third. (Products are read from right to left.) And $V$ is normal in $S_4$, since it contains all products of two disjoint transpositions, and conjugation only changes the names of the points.

[^places]: ![places]
  The three elements of $V$ other than $e$. Each exchanges the points in pairs, and each sends $4$, the dark point, to another place, the coloured one.

So four elements replace twenty-four, as far as the point $4$ is concerned. Can one always do this? Is there in $S_n$ a normal subgroup $K$ that contains, for each place $i$, exactly one element that sends $n$ to $i$?

:::write guess line | A guess
For which $n$ do you expect such a subgroup: for all, only up to some $n$, or only for special ones?
:::

## What we are looking for

Let $P$ be the *stabiliser* of $n$, the subgroup of all permutations that leave $n$ in its place. It is a copy of $S_{n-1}$.

:::pause
Show that $K$ has what we want exactly when $K$ is a normal complement of $P$. That is, $K$ is normal, $K \cap P = \lbrace e \rbrace$ and $KP = S_n$.
+++
Two permutations send $n$ to the same place exactly when they lie in the same coset $gP$. So $K$ should have exactly one element in each coset of $P$. Two elements $k$ and $k'$ of a subgroup $K$ lie in the same coset exactly when $k^{-1}k'$ is in $P$. So there is at most one in each coset exactly when $K \cap P = \lbrace e \rbrace$. And $KP = S_n$ says that every coset is met.
:::

If we do not ask that $K$ is normal, there is always an answer. The powers of the cycle $(1\,2\,\cdots\,n)$ send $n$ to each place exactly once. But for $n = 5$ [they do not form a normal subgroup][^pentagon]. So the word *normal* carries the question.

[^pentagon]: ![pentagon]
  On the left the cycle $(1\,2\,3\,4\,5)$, on the right its conjugate by $(1\,2)$, in which $1$ and $2$ have exchanged their names. A power of the first cycle moves all points equally far around. The second does not.

::drills without-normal

Small cases are easy. For $n = 1$ and $n = 2$ take $K = S_n$. For $n = 3$ take the three rotations, $K = A_3$. For $n = 4$ take $V$.

:::atom grp.products.sn-as-semidirect | The Klein group in $S_4$
The group $V$ is normal in $S_4$. The stabiliser $P$ of $4$, a copy of $S_3$, is a complement of it. So $S_4 = V \rtimes P$ and $S_4 / V \cong S_3$.
:::

What comes for $n = 5$? One could go through the normal subgroups of $S_5$. But there is a way that also explains the answer.

## What $P$ does to $K$

Suppose that $K$ is a normal complement of $P$. Then $P$ acts on $K$ by conjugation. Let us see how, in the case of $V$.

:::pause
Give each element of $V$ the name of the place to which it sends $4$. Conjugate the element with the name $1$ by $\sigma = (1\,2)$. What is the name of the result?
+++
The element with the name $1$ is $(1\,4)(2\,3)$. Conjugation by $\sigma$ replaces each number $i$ by $\sigma(i)$, and gives $(2\,4)(1\,3)$. This has the name $2$, and $2 = \sigma(1)$.
:::

This holds in general. Let $k$ in $K$ have the name $i$, so $k(n) = i$, and let $\sigma$ be in $P$. Then $\sigma^{-1}(n) = n$, and

$$(\sigma k \sigma^{-1})(n) = \sigma(k(n)) = \sigma(i) .$$

So [conjugation by $\sigma$ moves the elements of $K$ as $\sigma$ moves their names][^names]. The identity has the name $n$ and stays. The other elements have the names $1, \ldots, n - 1$, and $\sigma$ may be any permutation of these.

:::aloud
$K \cap P = \lbrace e \rbrace$ | K and P meet only in e
$\sigma k \sigma^{-1}$ | sigma k sigma inverse
$S_4 = V \rtimes P$ | S four is the semidirect product of V and P
:::

[^names]: ![names]
  The case $n = 4$, with $a = (1\,4)(2\,3)$ and $b = (2\,4)(1\,3)$. Above are the elements of $K$, below the places to which they send $4$. Here $\sigma = (1\,2)$ exchanges two places, and conjugation by $\sigma$ exchanges the two elements above them.

Now remember that conjugation by $\sigma$ is an automorphism of $K$. So *every* permutation of the elements of $K$ other than $e$ is an automorphism. A group must be very small to allow this.

::drills names

## Too many automorphisms

Take two different elements $a$ and $b$ of $K$, neither of them $e$, with $ab \neq e$. An automorphism that fixes $a$ and $b$ also fixes $ab$. So it cannot move $ab$ while $a$ and $b$ stay. But if $K$ has a further element $d$, different from $e$, $a$, $b$ and $ab$, some $\sigma$ in $P$ exchanges the names of $ab$ and $d$ and leaves those of $a$ and $b$ alone. That is a contradiction.

:::atom grp.products.point-stabiliser-normal-complement | Only up to four
The stabiliser of a point in $S_n$ has a normal complement exactly when $n \le 4$. In these cases there is only one: $\lbrace e \rbrace$ for $n = 1$, then $S_2$, $A_3$ and $V$.
:::

The stabilisers of the points are conjugate, so a normal complement of one of them is a complement of all. It is enough to look at the point $n$.

:::atom grp.products.point-stabiliser-normal-complement.proof-stabiliser-acts-on-the-complement | No room for five
Let $n \ge 5$ and suppose that there is a normal complement $K$. It has $n$ elements.

Choose $a \neq e$ in $K$, and then $b$ in $K$ different from $e$, $a$ and $a^{-1}$. Then $ab$ is not $e$, not $a$ and not $b$, because $b \neq a^{-1}$, $b \neq e$ and $a \neq e$. Since $K$ has at least five elements, there is a further one $d$, different from $e$, $a$, $b$ and $ab$.

Let [$\sigma$ exchange the names of $ab$ and $d$][^room], and leave all other places fixed. Neither of the two is named $n$, so $\sigma$ is in $P$. Conjugation by $\sigma$ fixes $a$ and $b$ and carries $ab$ to $d$. But it is an automorphism, so it must fix $ab$. This is a contradiction.
:::

[^room]: ![room]
  Five elements of $K$. Conjugation by $\sigma$ exchanges the two dark ones and leaves $e$, $a$ and $b$ alone.

:::pause
Why does the same argument not exclude $V$ and $A_3$?
+++
In $V$ the elements $e$, $a$, $b$ and $ab$ are already all. There is no $d$. In $A_3$ one cannot even choose $b$, since $e$, $a$ and $a^{-1}$ are all. And indeed every permutation of the elements other than $e$ is an automorphism of $V$ and of $A_3$.
:::

This settles $n \ge 5$. For $n \le 3$ there is only one normal complement, because it has $n$ elements, and $S_n$ has only one subgroup with $n$ elements.

:::pause
For $n = 4$, why is $V$ the only normal complement? Which kinds of permutations could another one contain?
+++
Let $K$ be one. Only $e$ in $K$ sends $4$ to $4$. If some $k \neq e$ in $K$ fixed another point $i$, then a conjugate of $k$ would fix $4$. It would also lie in $K$ and not be $e$, and this is impossible. So the elements of $K$ other than $e$ move all points. They are cycles of length four, or products of two disjoint transpositions. There are six of the first kind, and all are conjugate. If $K$ contained one, it would contain all six. But $K$ has only four elements. So $K$ consists of $e$ and the three of the second kind.
:::

:::recall guess
Up to $n = 4$ there is one, and from $n = 5$ on there is none.
:::

::live grp-products/exchange

::drills automorphisms

We have found more than we asked for. Let $K$ be a finite group in which every permutation of the elements other than $e$ is an automorphism. The proof shows that $K$ has at most four elements. The cyclic group with four elements is not among them, for in it one element has order two and two have order four. So $K$ is trivial, has two or three elements, or is a copy of $V$.

## Other ways to split $S_n$

The subgroup $P$ has no normal complement from $n = 5$ on. But for every $n \ge 2$ one can split $S_n$ with $A_n$ as the normal factor: $S_n = A_n \rtimes \lbrace e, t \rbrace$ for every odd permutation $t$ with $t^2 = e$. For $n \ge 3$ this product is never direct.

:::atom grp.products.sn-as-semidirect.proof-sign-and-centre | Split off a sign
Let $n \ge 2$ and let $t$ be an odd permutation with $t^2 = e$, for instance a transposition. The subgroup $\lbrace e, t \rbrace$ meets $A_n$ only in $e$, because $t$ is odd. And $A_n$ contains half of all permutations. So $\lbrace e, t \rbrace$ is a complement of $A_n$.

For $n \ge 3$ it is never normal. Otherwise every conjugate of $t$ would be $t$, so $t$ would commute with all permutations. But for $n \ge 3$ only $e$ does that: if $t(i) = j \neq i$, take a third point $l$, and $t$ does not commute with $(j\,l)$. For the same reason no subgroup with two elements is normal. So $S_n$ is not the direct product of $A_n$ and a group with two elements.
:::

:::atom grp.products.eg-complements-of-an-in-sn | How many complements has $A_n$?
Let $n \ge 2$. The complements of $A_n$ are the subgroups $\lbrace e, t \rbrace$, one for each odd permutation $t$ of order two. Such a $t$ is a product of an odd number of disjoint transpositions. Two complements are conjugate exactly when these numbers are the same.

For $n = 3, 4, 5$ there are $3$, $6$ and $10$ complements, all conjugate. From $n = 6$ on there is a second class, given by the products of three disjoint transpositions, and from $n = 10$ on a third.
:::

::drills sign

## What to take with you

- To show that a subgroup does not exist, suppose that you have it, and ask what the rest of the group would do to it.
- Conjugation gives automorphisms. If there would be too many of them, or one of an impossible kind, you have a contradiction.
- Choose a point. If a normal subgroup has, for each place, exactly one element that sends the chosen point there, name the elements by these places. Then conjugation by any element of the whole group that leaves the chosen point alone moves the elements as this element moves the names.
- When an argument begins at a certain number, look at the case just before it, and see what is missing there.

:::write whole-proof proof | One proof from memory
Let $n \ge 5$, and let $P$ be the subgroup of the permutations in $S_n$ that leave $n$ in its place. Prove that no normal subgroup $K$ of $S_n$ satisfies $K \cap P = \lbrace e \rbrace$ and $KP = S_n$.
+++ hint
Give each element $k$ of $K$ the name $k(n)$. What does conjugation by an element of $P$ do to the names?
+++
Suppose that there is such a $K$. For each $i$ some $g$ in $S_n$ sends $n$ to $i$. Write $g = kp$ with $k$ in $K$ and $p$ in $P$. Then $k(n) = i$. If also $k'(n) = i$ with $k'$ in $K$, then $k^{-1}k'$ is in $K \cap P$, so $k' = k$. So $K$ has exactly one element $k_i$ with $k_i(n) = i$, for each $i$.

Let $\sigma$ be in $P$. Then $\sigma k_i \sigma^{-1}$ is in $K$, and it sends $n$ to $\sigma(i)$. So it is $k_{\sigma(i)}$.

Now $K$ has $n \ge 5$ elements. Choose $a \neq e$ in $K$, then $b$ in $K$ different from $e$, $a$ and $a^{-1}$. Then $ab$ is different from $e$, $a$ and $b$. Choose $d$ in $K$ different from $e$, $a$, $b$ and $ab$. Let $\sigma$ exchange the names of $ab$ and $d$ and fix all other numbers. Neither name is $n$, because only $e$ has the name $n$, so $\sigma$ is in $P$. Conjugation by $\sigma$ fixes $a$ and $b$, and so it fixes $ab$. But it carries $ab$ to $d \neq ab$. This is a contradiction.
:::

## Problems

The first problem asks the same question for other groups of permutations. There $\mathbb{F}_q$ is a field with $q$ elements, $\operatorname{Aff}(\mathbb{F}_q)$ is the group of the maps $x \mapsto ax + b$ with $a \neq 0$, and $T$ is the subgroup of the translations $t_b \colon x \mapsto x + b$. For $n \ge 3$ the group $D_n$ consists of the symmetries of the regular polygon with the corners $0, \ldots, n - 1$, where $r$ is the rotation by one corner and $s$ the reflection that leaves the corner $0$ in its place. The second problem is about $V$ inside $S_4$. There $V_4$ is the group called $V$ here, $K$ is a subgroup that contains it, $\mathrm{Stab}(4)$ is the stabiliser of $4$, and an *involution* is an element of order two.

::problem x.grp.products.semidirect-families.20

::problem x.grp.products.complements-and-splitting.05
