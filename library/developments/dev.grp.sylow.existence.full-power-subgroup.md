---
id: dev.grp.sylow.existence.full-power-subgroup
title: Why is there a subgroup of the full power of p?
status: draft
commission: the entry "sylow-exists" in docs/vision/maps/orbit-sums.md (inquiry "orbit sums", issue 581, the spine)
checks: dev.grp.sylow.existence.full-power-subgroup/checks/
purpose: >-
  For a reader who can read the sum of the orbit sizes modulo a prime: why a finite group has a
  subgroup whose order is the largest power of a prime p that divides the order of the group. The
  group translates its own subsets of that size; their number is not divisible by p, so the
  stabiliser of one of them has order divisible by that power; and a stabiliser under translation
  has order dividing the size of its subset. The reader sees that no fixed point is counted, which
  subsets the proof can end on, where the count of subsets comes from, and that the same argument
  gives a subgroup of each smaller power of p.
assumes:
  - {atom: grp.actions.orbit-of-size-prime-to-p, capability: apply}
  - {atom: grp.actions.orbit-stabiliser-finite-count, capability: apply}
  - {atom: grp.actions.orbits-partition, capability: apply}
  - {atom: grp.actions.action, capability: read}
  - {atom: grp.actions.orbit, capability: read}
  - {atom: grp.actions.stabiliser, capability: read}
  - {atom: grp.actions.stabiliser-is-subgroup, capability: state}
  - {atom: grp.actions.subset-actions-preserve-size, capability: read}
  - {atom: grp.cosets.coset, capability: read}
  - {atom: grp.cosets.right-cosets-partition, capability: state}
  - {atom: grp.cosets.cosets-same-size, capability: state}
  - {atom: grp.cosets.lagrange, capability: state}
  - {atom: grp.foundations.order-of-element, capability: read}
  - {atom: grp.foundations.subgroups-of-cyclic, capability: state}
  - {atom: grp.actions.cauchy, capability: state}
---

Lagrange's theorem says that the order of a subgroup of a finite group $G$ divides $|G|$. It does not say which divisors of $|G|$ are orders of subgroups, and the claim that all of them are is false (`grp.cosets.false-converse-of-lagrange`). Cauchy's theorem gives one family of divisors that always occur: if a prime $p$ divides $|G|$, then $G$ has an element of order $p$, and the powers of that element form a subgroup of order $p$.

This development asks for the most that could be hoped for in the same direction. Write

$$|G| = p^n m, \qquad p \nmid m ,$$

so that $p^n$ is the largest power of $p$ dividing $|G|$. A subgroup whose order is a power $p^j$ of $p$ has $j \le n$, because $p^j$ divides $p^n m$ and $p$ does not divide $m$. Is there a subgroup for which $j = n$?

Cauchy's theorem found its subgroup by finding an element. In general that cannot be done here.

::atom grp.sylow.false-element-of-full-p-power-order

::atom grp.sylow.false-element-of-full-p-power-order.witness

The second paragraph of the witness speaks of a proof that we shall not meet. Its first paragraph is what matters now.

::check check-01

So the subgroup has to be found without a generator, and we must ask where else subgroups come from. One source needs no element to start from: when a group acts on a set, the stabiliser of each point is a subgroup. And for a finite group the order of a stabiliser is known as soon as the size of the orbit is, since

$$|G| = |G \cdot x| \cdot |G_x| .$$

If the orbit of $x$ happens to have a size that $p$ does not divide, then none of the $n$ factors $p$ of $|G|$ is in $|G \cdot x|$, and all of them are in $|G_x|$. You have met the statement that says when such an orbit must exist. Here it is again; we need assertions (a) and (b) now, and the graded form at the very end.

::atom grp.actions.orbit-of-size-prime-to-p

::check check-02

That gives a stabiliser whose order is *divisible* by $p^n$. We want one whose order *is* $p^n$. So we are looking for a set $X$ on which $G$ acts with two properties: $p$ does not divide $|X|$, and no stabiliser has more than $p^n$ elements.

The two properties pull against each other, as the two simplest actions of $G$ show. Let $G$ act on itself by left multiplication. If $gx = x$ then $g = e$, so every stabiliser is trivial: small enough. But the set has $p^n m$ elements, and when $n \ge 1$ the prime $p$ divides that number, so the statement above tells us nothing. Now let $G$ act on a set with one point. The prime $p$ does not divide $1$, and the statement gives a stabiliser of order divisible by $p^n$; but the stabiliser is $G$ itself, which has more than $p^n$ elements unless $m = 1$. So the first action has small enough stabilisers but can fail on the number of points, and the second has the right kind of number but can fail on the stabiliser. The set that works has both properties at once, and it is built from $G$ for the purpose.

## 1. The group moves its subsets

::atom grp.actions.action-on-subsets

Of the two rules we shall use the first, left translation, and we shall let $G$ act on the subsets of one size. Which size will be decided by what we need, and the next section says what that is.

One example will be with us throughout. Let $G = S_3$ and $p = 2$, so that $|G| = 6 = 2 \cdot 3$, with $p^n = 2$ and $m = 3$. A product of permutations is read from the right: $(1\,3)(1\,2)$ means $(1\,2)$ first and then $(1\,3)$, which is $(1\,2\,3)$. The group $S_3$ has $\binom{6}{2} = 15$ subsets with two elements. Look at two of them:

$$S = \lbrace e,\ (1\,2) \rbrace, \qquad T = \lbrace e,\ (1\,2\,3) \rbrace .$$

::check check-03

## 2. A stabiliser is no larger than its subset

Why was the stabiliser of $T$ so easy to find? Because $T$ contains $e$. If $gT = T$, then $g = g e$ is an element of $gT$, so $g$ is an element of $T$, and there were only two candidates to try. Nothing here is special to $T$ or to $e$: if $gS = S$ and $s$ is any element of $S$, then $gs$ is an element $t$ of $S$, and $g = ts^{-1}$. An element of the stabiliser is determined by where it sends $s$, and there are only $|S|$ places for $s$ to go. This is the fact that will hold the stabilisers down, and it comes with something sharper.

::atom grp.actions.stabiliser-of-subset-under-translation

::atom grp.actions.stabiliser-of-subset-under-translation.proof-union-of-cosets

In the example, $S = \lbrace e, (1\,2) \rbrace$ has a stabiliser of order $2$ and is a single right coset of it, so $m = 1$ in assertion 3. The subset $T = \lbrace e, (1\,2\,3) \rbrace$ has a trivial stabiliser, whose right cosets are the one-element sets, and $T$ is the union of two of them: $m = 2$.

The second paragraph of the theorem gives two warnings, and both are worth a moment.

::atom grp.actions.false-stabiliser-of-a-subset-has-its-size

Our $T$ is a witness: it has two elements and its stabiliser has one.

::atom grp.actions.false-conjugation-stabiliser-divides-size

For a witness, take any group $G$ with more than one element and the subset $\lbrace e \rbrace$. Since $g e g^{-1} = e$ for every $g$, the stabiliser of $\lbrace e \rbrace$ under conjugation is all of $G$, and $|G|$ does not divide $1$. Under left translation the same subset has the stabiliser $\lbrace g : g e = e \rbrace = \lbrace e \rbrace$.

::check check-04

We can now choose the size. Assertion 3 says that the stabiliser of a subset with $p^n$ elements has order dividing $p^n$. If such a subset also lies in an orbit whose size $p$ does not divide, its stabiliser has order divisible by $p^n$, and the two together leave only $p^n$. So $G$ should act on the set of its subsets with exactly $p^n$ elements, and everything now depends on one number: how many such subsets there are, and whether $p$ divides it.

## 3. How many subsets

A set with $p^n m$ elements has $\binom{p^n m}{p^n}$ subsets with $p^n$ elements. In the example that number is $\binom{6}{2} = 15$, which is odd. That is no accident.

::atom grp.sylow.binomial-congruence

The statement is about whole numbers and has no group in it. We shall use it before proving it. Its proof is in section 6, and it is one more use of the action of section 1; that proof cites the fact that translation keeps the size of a subset, the lemma of section 5, a fact about cyclic groups, the partition of a set into orbits and the formula $|G| = |G \cdot x| \cdot |G_x|$, and it does not cite the theorem of section 4. For now we need only the second display, the case $k = n$. The first display will be wanted in section 7.

::check check-05

## 4. The theorem

::atom grp.sylow.existence

The second paragraph uses a name, Sylow $p$-subgroup, and cites statements that this development does not need and does not show. They belong to the questions that come after this one, about how the subgroups of order $p^n$ are related to each other and to the other subgroups whose order is a power of $p$. Read the paragraph here for two of its sentences: the theorem gives a subgroup and not an element, as we saw at the start; and for $n = 0$ the subgroup is $\lbrace e \rbrace$.

Every piece of the proof is now on the table.

::atom grp.sylow.existence.proof-wielandt-subsets

Follow it in the example. The set $\Omega$ has $15$ members and $15$ is odd, as Step 2 promises, since $m = 3$ is odd. The orbit of $S = \lbrace e, (1\,2) \rbrace$ has three members, and $2$ does not divide $3$; so $S$ will serve in Step 3, and its stabiliser, of order $2$, is the subgroup the proof produces. The orbit of $T$ has six members, and $T$ would not serve.

Three things should be said about what the proof does.

First, the orbit it finds has exactly $m$ members. For $|G \cdot S| = |G| / |H| = p^n m / p^n = m$. The proof asked only that $p$ should not divide the size of the orbit, and it turns out afterwards that the size is the whole of $m$.

Secondly, the two divisibilities of Steps 3 and 4 come from different places and do not depend on each other. Step 3 is true of any action of $G$ on any finite set whose size $p$ does not divide; it knows nothing of subsets. Step 4 is true of any finite non-empty subset of any group, of whatever size; it knows nothing of $p$. The set $\Omega$ was chosen so that both apply to the same subgroup.

Thirdly, no fixed point is counted. When a group whose order is a power of $p$ acts on a finite set, the number of points fixed by the whole group is congruent to the size of the set modulo $p$ (`grp.actions.fixed-point-congruence`). That congruence is not used here, and when $m > 1$ it could not be: the group that acts is $G$, whose order $p^n m$ is a power of $p$ only when $m = 1$. In fact, when $m > 1$ the action of $G$ on $\Omega$ has no fixed point at all, because by the theorem of section 2 the stabiliser of a subset with $p^n$ elements has at most $p^n$ elements, and $G$ has more. (When $m = 1$ the only member of $\Omega$ is $G$ itself, which is fixed, and the subgroup of order $p^n$ is $G$.) What the proof reads modulo $p$ is the sum of the sizes of all the orbits, and what it takes from the sum is one orbit of size prime to $p$.

Now put the proof together yourself.

::check check-06

::check check-07

## 5. Which subsets the proof ends on

The orbit of $S = \lbrace e, (1\,2) \rbrace$ in the example has three members:

$$\lbrace e,\ (1\,2) \rbrace, \qquad (1\,3)S = \lbrace (1\,3),\ (1\,2\,3) \rbrace, \qquad (2\,3)S = \lbrace (2\,3),\ (1\,3\,2) \rbrace .$$

Step 3 of the proof may choose any of the three. Suppose it chooses $S' = \lbrace (1\,3), (1\,2\,3) \rbrace$. Which subgroup does the proof then produce? Since $(2\,3)(1\,3) = (1\,2\,3)$ and $(2\,3)(1\,2\,3) = (1\,3)$, the element $(2\,3)$ exchanges the two elements of $S'$, so $(2\,3)S' = S'$. The stabiliser of $S'$ has order $6/3 = 2$, so it is

$$H' = \lbrace e,\ (2\,3) \rbrace .$$

So the proof, run on $S'$, produces $H'$, a different subgroup from the stabiliser of $S$; and the subset $S'$ it started from is not a subgroup, since it does not contain $e$. One might have expected otherwise.

::atom grp.sylow.false-stabilised-subset-is-a-subgroup

The subset $S'$ is a witness, with $p^n = 2$: it has two elements, its stabiliser $H'$ has order $2$, and $S' \ne H'$.

What is true is that $S'$ is a right coset of its stabiliser: $H'(1\,3) = \lbrace (1\,3),\ (2\,3)(1\,3) \rbrace = S'$. That is the general fact, and it comes with a description of the whole orbit. The lemma that states it repeats, as its parts 1 and 2, what section 2 proved; its part 3 is new. Take care with the numbering from here on: "part 3" of this lemma is the case of equality, while assertion 3 of the theorem of section 2 is the divisibility, which this lemma calls part 2.

::atom grp.sylow.stabiliser-of-a-subset

::atom grp.sylow.stabiliser-of-a-subset.proof-free-on-the-subset

Read part 3 in the example, with $S' = H'(1\,3)$ and $s = (1\,3)$. The subgroup $K$ is $(1\,3)^{-1} H' (1\,3)$, and $(1\,3)(2\,3)(1\,3) = (1\,2)$, so $K = \lbrace e, (1\,2) \rbrace$. The lemma says that the orbit of $S'$ is the set of left cosets of $K$, and it is: the three subsets displayed at the head of this section are $K$, $(1\,3)K$ and $(2\,3)K$. And $K$ is the only one of the three that contains $e$.

Which subsets, then, can Wielandt's proof end on? Step 3 may choose any subset of size $p^n$ whose orbit has size prime to $p$. We saw that such a subset has a stabiliser of order $p^n$; and conversely a subset whose stabiliser has order $p^n$ has an orbit of $p^n m / p^n = m$ members, a number that $p$ does not divide. So they are the subsets of size $p^n$ with a stabiliser of order $p^n$, and by part 3 of the lemma those are exactly the right cosets of the subgroups of order $p^n$. The remarks at the end of the proof said that the subset chosen is such a coset.

The two subsets $S$ and $T$ are only two of fifteen. You can now sort all of them.

::problem x.grp.sylow.existence.02

::check check-08

Here is the same count for a larger group.

::atom grp.sylow.eg-subsets-of-s4

In $S_4$, and in $S_3$ with $p = 2$ if you have done the problem, more than one orbit has size prime to $p$. The proof needed one and did not ask how many there are.

::atom grp.sylow.false-one-orbit-of-size-prime-to-p

::atom grp.sylow.false-one-orbit-of-size-prime-to-p.witness

## 6. Where the number came from

Section 3 took the congruence $\binom{p^n m}{p^n} \equiv m \pmod p$ on trust. The number on the left counts the subsets of size $p^n$ of a set with $p^n m$ elements, and it does not matter which set. In the proof of the theorem the set was the group $G$, about whose subgroups nothing was known; that was the point. To compute the number we are free to take a group of the same order about which everything is known.

::atom grp.sylow.binomial-congruence.proof-count-in-a-cyclic-group

The proof is the picture of section 5 drawn in a cyclic group. There the subsets with the largest possible stabiliser are the cosets of subgroups of order $p^k$, and a cyclic group has exactly one such subgroup, so those subsets form one orbit and its size is known. Every other orbit is larger by at least one factor of $p$.

Nothing is circular in the order we have followed. The proof just shown cites parts 2 and 3 of the lemma of section 5, which were proved there from the definition of the stabiliser and from facts about cosets, and it does not cite the theorem of section 4.

::check check-09

## 7. Every power of $p$

The congruence was stated for subsets of size $p^k$ with any $k \le n$, and section 4 used only $k = n$. The rest of it gives more, by the same argument.

Let $0 \le k \le n$, and let $G$ act by left translation on the set $\Omega_k$ of its subsets with exactly $p^k$ elements. By the last sentence of the first part of the binomial congruence, since $p \nmid m$, the exact power of $p$ dividing $|\Omega_k| = \binom{p^n m}{p^k}$ is $p^{n-k}$. So $p^{n-k+1}$ does not divide $|\Omega_k|$. This is the hypothesis of the graded form of the statement on orbits, shown before section 1, if the integer which that statement calls $k$ is taken to be $n - k$; that is allowed, because $0 \le n - k \le n$. Its assertion (c) gives a subset $S \in \Omega_k$ whose orbit has size not divisible by $p^{n-k+1}$, and its assertion (d) says that the stabiliser $H$ of $S$ has order divisible by $p^{n-(n-k)} = p^k$. By assertion 3 of the theorem of section 2, $|H|$ divides $|S| = p^k$. So $H$ is a subgroup of $G$ of order $p^k$. For $k = n$ this is the proof of section 4 again.

That proves the first sentence of the following theorem. The second sentence follows from the first: a subgroup $P$ of order $p^n$ is itself a finite group, $p^k$ divides its order when $k \le n$, and a subgroup of $P$ is a subgroup of $G$.

::atom grp.sylow.prime-power-subgroups

For $k = 1$ the subgroup has order $p$. If $g$ is an element of it other than $e$, the order of $g$ divides $p$ by Lagrange's theorem and is not $1$, so it is $p$. So the argument of this section, at $k = 1$, proves Cauchy's theorem. None of the four proofs shown on this page cites Cauchy's theorem. They do cite results about cosets, orbits and cyclic groups which this development assumes, and a reader who wants Cauchy's theorem from this argument must be sure that those were proved without it; that is not examined here. The catalogue holds a proof of Cauchy's theorem on these lines, `grp.actions.cauchy.proof-stabiliser-of-a-subset-of-prime-power-size`.

## 8. What the theorem leaves open

The theorem says that a subgroup of order $p^n$ exists. The examples show that there may be several: $S_3$ has the three subgroups of order $2$ generated by its transpositions, and $S_4$ has four subgroups of order $3$. The theorem does not say how many there are, how two of them are related, or whether a subgroup of order $p^k$ with $k < n$ lies inside one of order $p^n$.

One thing about the method should be kept in mind when those questions are taken up. Here the group that acted was the group of the theorem, all of $G$, whose order need not be a power of $p$; and what was read from the action was the sum of the orbit sizes modulo $p$, not a count of fixed points. The last problem below shows that this same action has more to say about the number of subgroups of order $p^n$. The other questions are not answered here.

## Work

The problems are in increasing order of demand. The first is practice with the congruence. The second asks you to find the false step in a version of the proof. The third is a full count of orbits, in the manner of the example of $S_4$. The fourth separates subgroups from elements. The last asks you to find, and prove, what the examples of section 5 have in common.

::problem x.grp.sylow.existence.01

::problem x.grp.sylow.existence.13

::problem x.grp.sylow.existence.06

::problem x.grp.sylow.existence.04

::problem x.grp.sylow.existence.18
