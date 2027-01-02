---
id: dev.grp.sylow.conjugacy.conjugate-and-counted
title: Why are any two Sylow $p$-subgroups of a finite group conjugate, and how many are there?
status: draft
commission: the entry "sylow-conjugate" in docs/vision/maps/orbit-sums.md (inquiry "orbit sums", the spine)
checks: dev.grp.sylow.conjugacy.conjugate-and-counted/checks/
purpose: >-
  Let P have the full power of p for its order. Any p-subgroup H acts on the cosets of P, has to fix one,
  and so lies in a conjugate of P. So all Sylow p-subgroups are conjugate, and their number is the index
  of a normaliser. Then P alone acts on them all and fixes only itself, which gives the number modulo p.
raised: 2026-12-27
mathematics-changed: yes
assumes:
  - {atom: grp.sylow.existence, capability: state}
  - {atom: grp.actions.fixed-point-congruence, capability: apply}
  - {atom: grp.actions.fixed-point-exists, capability: apply}
  - {atom: grp.actions.coset-action, capability: apply}
  - {atom: grp.actions.number-of-conjugates, capability: apply}
  - {atom: grp.cosets.product-formula, capability: state}
  - {atom: grp.cosets.normaliser, capability: read}
---

Write the numbers $1, 2, 3, 4$ at the corners of a square, in this order as you go round. The eight symmetries of the square permute the numbers, and so they are a subgroup of $S_4$ of order $8$. As $24 = 8 \cdot 3$, that is the full power of $2$.

Somebody else goes round in the order $1, 2, 4, 3$ and gets another subgroup of order $8$. If we do not tell a square from its turned and reflected copies, there are [three squares][^squares], since what matters is only which number is opposite to $1$. So we have three subgroups of order $8$, and each is a conjugate of the others: to renumber the corners is to conjugate. They are different, because $(1\,3)$, $(1\,4)$ and $(1\,2)$ each belong to only one of them.

[^squares]: ![squares]
  The three squares. Opposite to $1$ stands $3$, or $4$, or $2$.

:::write guess short | A guess
Now let $H$ be any subgroup of $S_4$ whose order is $2$, $4$ or $8$, given by someone who has never thought of a square. Is it part of the symmetries of one of the three? What could be the reason?
:::

::drills which-square

$H$ always belongs to one of the squares. There are three of them, and $H$ permutes them, because a renumbering turns a square into one of the three. As three is odd, and the order of $H$ is a power of $2$, some square [stays in its place][^kept]. Then $H$ consists of symmetries of that square, because a renumbering that keeps opposite corners opposite is one of the eight.

What we used is the *fixed-point congruence*: if $p$ is a prime and a group whose order is a power of $p$ acts on a finite set, the number of points it fixes is congruent to the size of the set modulo $p$.

[^kept]: ![kept]
  The group $H = \lbrace e, (1\,2) \rbrace$ moves the squares. Up to a turn or a reflection, the first two change places, and the third, in which $1$ and $2$ are opposite, stays.

The argument was so short because we had the squares. In a general group we cannot count on anything of the kind. We only have a subgroup $P$ of the right order. What could take the place of the squares?

## Cosets instead of squares

Each of the three squares belongs to a conjugate of the first subgroup $P$. The conjugate $gPg^{-1}$ can be named by the coset $gP$: if we replace $g$ by $gx$ with $x$ in $P$, [the conjugate is the same][^same]. In other groups different cosets may give the same conjugate, and this does no harm. If $P$ is normal and not all of $G$, there are at least two left cosets, and they all give $P$. So let $H$ act on the left cosets of $P$ by $h \cdot gP = hgP$. When does $h$ leave a coset where it is?

$$hgP = gP \iff g^{-1}hg \in P \iff h \in gPg^{-1} .$$

[^same]: For $x$ in $P$ we have $(gx)P(gx)^{-1} = g(xPx^{-1})g^{-1} = gPg^{-1}$.

So a coset $gP$ that all of $H$ leaves in place gives us a conjugate of $P$ that contains $H$, namely $gPg^{-1}$. The left cosets are a set of the kind we like: a fixed point tells us what we want to know. The size of this set is the index of $P$, and here it matters that $P$ has the full power of $p$, because then $p$ does not divide the index. So the number of cosets that $H$ leaves in place is not a multiple of $p$. It is not $0$, and there is such a coset.

:::atom grp.actions.p-subgroup-fixes-a-coset | A place for every $p$-subgroup
Let $P$ be a subgroup of $G$ whose index is finite and not divisible by the prime $p$. Let $H$ be a subgroup of $G$ whose order is a power of $p$. Then $H \le gPg^{-1}$ for some $g$ in $G$.
:::

::drills a-place

## What follows

Let $G$ be finite, $p$ a prime, and write $|G| = p^n m$, where $p$ does not divide $m$. A *$p$-subgroup* of $G$ is a subgroup whose order is a power of $p$. A *Sylow $p$-subgroup* is a $p$-subgroup that is not contained in a larger one. We know that there is a subgroup $P$ of order $p^n$. Now let $H$ be any Sylow $p$-subgroup. It lies in some $gPg^{-1}$. That is again a $p$-subgroup, and $H$ does not lie in a larger one. So $H = gPg^{-1}$.

:::atom grp.sylow.maximal-has-full-order | The full order
Every Sylow $p$-subgroup of a group of order $p^n m$, where the prime $p$ does not divide $m$, has order $p^n$.
:::

Conversely, a subgroup of order $p^n$ is a Sylow $p$-subgroup, since by Lagrange's theorem no larger power of $p$ is the order of a subgroup.

The definition does not say this. One might have feared that some $p$-subgroup cannot be enlarged although it is smaller.

All Sylow $p$-subgroups are conjugates of the one subgroup $P$, and so they are conjugates of each other.

:::atom grp.sylow.conjugacy | Sylow's second theorem
Any two Sylow $p$-subgroups of a finite group are conjugate.
:::

And since a $p$-subgroup $H$ of any size has its place in a conjugate of $P$, we also have the following.

:::atom grp.sylow.containment | Any one will do
Let $S$ be a Sylow $p$-subgroup of a finite group. Then every $p$-subgroup lies in a conjugate of $S$.
:::

::live grp-sylow/own-place

::drills this-one

Sylow's second theorem speaks only of the largest $p$-subgroups. Two smaller ones may have the same order and [not be conjugate][^smaller]. It is instructive to see how the proof reacts.

[^smaller]: In $S_4$ the swap $(1\,2)$ generates a subgroup of order $2$, and so does $(1\,2)(3\,4)$. No renumbering turns one into the other.

::drills same-order

## How many: one orbit

Let $n_p$ be the number of Sylow $p$-subgroups of $G$. The group permutes them by conjugation, and by the second theorem they are a single orbit. The size of an orbit is the index of a stabiliser. What keeps $S$ in place under conjugation is its normaliser $N_G(S)$. So

$$n_p = [G : N_G(S)] .$$

The normaliser contains $S$. So the index of $S$, which is $m$, is a multiple of the index of the normaliser. That is, [$n_p$ divides $m$][^tower].

[^tower]: ![tower]
  From $S$ up to $G$ the index is $m$. The normaliser lies between them, and so $m$ is the product of two indices. The upper one is $n_p$.

For $S_4$ and $p = 2$ this gives at most three, and we have seen three. So there are no others, and each is its own normaliser.

## How many: one fixed point

To divide $m$ is one condition. The fixed-point congruence has a second one for us, if we find the right action.

Take the same set, all the Sylow $p$-subgroups, but let only $S$ act on it. Now the acting group has order a power of $p$, and this time we want to know the size of the set. So we should find the fixed points. One is obvious: $S$ conjugates itself to itself. Are there others?

Suppose that $S$ leaves $R$ in place, so that $sRs^{-1} = R$ for every $s$ in $S$. Then the products $rs$ form [a subgroup $RS$][^product], and it has

$$|RS| = \frac{|R| \cdot |S|}{|R \cap S|}$$

elements, a power of $p$. It contains $R$, and $R$ is not contained in a larger $p$-subgroup. So $RS = R$, and $S$ lies in $R$. But $S$ is not contained in a larger $p$-subgroup either, and so $S = R$.

[^product]: Since $sR = Rs$, we have $(rs)(r's') = r(sr's^{-1})(ss')$, which has again an element of $R$ in front and one of $S$ behind. As $RS$ is finite, it contains with $x$ also $x^{-1}$, which is a power of $x$. And it contains $e$.

So $S$ leaves [no Sylow $p$-subgroup in place except itself][^alone]. There is exactly one fixed point, and we know the size of the set modulo $p$.

[^alone]: ![alone]
  The Sylow $p$-subgroups, moved by one of them. It stays, and the others go round in orbits whose sizes are multiples of $p$. Here $p = 3$, and there are seven.

:::atom grp.sylow.counting | Sylow's third theorem
Let $G$ be a group of order $p^n m$, where the prime $p$ does not divide $m$, and let $S$ be a Sylow $p$-subgroup. The number $n_p$ of Sylow $p$-subgroups is $[G : N_G(S)]$. It divides $m$, and

$$n_p \equiv 1 \pmod p .$$
:::

::drills one-stays

::live grp-sylow/own-sylows show=alone

:::pause
Two actions on the same set gave two facts. Which of them needed the second theorem?
+++
The first. To say that $n_p$ is the size of one orbit, we must know that there is only one. For the congruence it does not matter how many orbits the whole group has: $S$ acts on all the Sylow $p$-subgroups, and only $S$ stays.
:::

The proof that there is a subgroup of order $p^n$ counts subsets with $p^n$ elements. If one goes on and counts all orbits, it also gives the number of these subgroups modulo $p$,[^subsets] without comparing two of them, and we know now that they are the Sylow $p$-subgroups. The proof here does compare them: it says which subgroup stays in its place, and one can go on and ask how large the other orbits are.

[^subsets]: The subsets whose stabiliser has order $p^n$ are the right cosets of the subgroups of this order, and the stabiliser tells which subgroup it is. Each of these subgroups has $m$ right cosets. The other orbits have sizes divisible by $p$. So $m\,n_p$ and the number of all subsets with $p^n$ elements leave the same remainder modulo $p$. That number [leaves the same remainder as $m$](/atom/grp.sylow.binomial-congruence), and $p$ does not divide $m$. So $n_p \equiv 1 \pmod p$.

## What the two conditions leave

The conditions are easy to use, because they involve only the order of $G$. Take $15 = 3 \cdot 5$. The number $n_3$ divides $5$ and is $1$ more than a multiple of $3$, so it is $1$. The number $n_5$ divides $3$ and is $1$ more than a multiple of $5$, so it is $1$ as well.

::live counts n=15

The last line uses a word that will return: a group is *simple* if it has exactly two normal subgroups, $\lbrace e \rbrace$ and itself. A group whose order is $p^a$ with $a \ge 2$ [is never simple][^power]. Why the number $1$ has to do with normal subgroups is the next question.

[^power]: Let the group conjugate its own elements. The number of elements that stay is a multiple of $p$, and it is not $0$, since $e$ stays. So some $z \ne e$ [commutes with everything](/atom/grp.pgroups.centre-nontrivial). A power of $z$ has order $p$, and it also commutes with everything. So the subgroup it generates is normal. It has $p$ elements, and because $a \ge 2$ it is neither $\lbrace e \rbrace$ nor the whole group.

If there is only one Sylow $p$-subgroup, it has no conjugate but itself, and so it is normal. Conversely, if one of them is normal, it is its only conjugate, and by the second theorem there are no others.

:::atom grp.sylow.normal-iff-unique | Alone means normal
A Sylow $p$-subgroup of a finite group is normal exactly when it is the only one.
:::

So every group of order $15$ has a normal subgroup of order $3$ and one of order $5$. We have not looked at a single product in the group. And such a group is not simple. This is so whenever at least two primes divide the order and the conditions leave only $1$ for one of them: the Sylow subgroup for this prime is normal, and it is neither $\lbrace e \rbrace$ nor the whole group.

Often more than one number passes both conditions. For the order $12$ and the prime $3$ [they leave $1$ and $4$][^candidates], and [both of them occur][^both]. The theorem does not decide between them.

[^candidates]: ![both]
  Above, the divisors of $4$. Below, the numbers that are $1$ modulo $3$. Only $1$ and $4$ are in both rows.

[^both]: A cyclic group of order $12$ has one subgroup of order $3$. In $A_4$ there are four, one for each point that is left alone.

::drills what-is-left

:::recall guess
You gave a reason why $H$ belongs to one of the squares. Does your reason also work in a group in which nobody has seen squares? What takes their place?
:::

## What to take with you

- In a finite group any two Sylow $p$-subgroups are conjugate, and every $p$-subgroup lies in one of them.
- If a group acts on a finite set whose size $p$ does not divide, every finite $p$-subgroup leaves some point of the set in its place. Choose the set so that this point tells you what you want.
- To find the conjugates of $P$ that contain $H$, let $H$ act on the left cosets of $P$ and look for those that stay. If the order of $H$ is a power of $p$, and the index of $P$ is finite and not divisible by $p$, there is one.
- One set can be used twice. The action of the whole group gave a divisor, and the action of one Sylow $p$-subgroup gave a remainder.
- The conditions on $n_p$ only exclude. If they leave more than one number, some of these may still be impossible.

:::write whole-proof proof | Any two are conjugate, from memory
Let $G$ be a group of order $p^n m$, where $p$ is a prime that does not divide $m$. Let $P$ and $Q$ be two subgroups of order $p^n$. Prove that $Q = gPg^{-1}$ for some $g$ in $G$.
+++ hint
Let $Q$ act on the left cosets of $P$. How many are there? What does it mean that a coset stays in its place?
+++
Let $Q$ act on the set of left cosets of $P$ by $y \cdot gP = ygP$. There are $m$ of them.

The order of $Q$ is a power of $p$. So the size of each orbit is a power of $p$, and it is $1$ or a multiple of $p$. If no orbit had size $1$, then $p$ would divide $m$. So some coset $gP$ stays in its place.

This says that $ygP = gP$ for all $y$ in $Q$. So $g^{-1}yg \in P$, that is, $y \in gPg^{-1}$. Hence $Q$ lies in $gPg^{-1}$. Both have $p^n$ elements, and so $Q = gPg^{-1}$.
:::

## Problems

The third is an argument with one wrong step. The last lets a Sylow subgroup act where the whole group has one orbit.

::problem x.grp.sylow.conjugacy-and-counting.01

::problem x.grp.sylow.conjugacy-and-counting.03

::problem x.grp.sylow.conjugacy-and-counting.07

::problem x.grp.sylow.conjugacy-and-counting.13
