---
id: dev.grp.sylow.conjugacy.conjugate-and-counted
title: Why are any two Sylow subgroups conjugate, and how many are there?
status: draft
commission: the entry "sylow-conjugate" in docs/vision/maps/orbit-sums.md (inquiry "orbit sums", issue 581, the spine)
checks: dev.grp.sylow.conjugacy.conjugate-and-counted/checks/
purpose: >-
  For a reader who has the fixed-point congruence and knows that a finite group has a subgroup
  of the full power of p: what the congruence says when a p-subgroup multiplies the cosets of
  that subgroup, why it follows that every p-subgroup lies in a conjugate of it, that the
  maximal p-subgroups are the subgroups of that order and are all conjugate, and how many of
  them there are: an index that divides the part of the order prime to p, and a number
  congruent to 1 modulo p. The same congruence is read twice, on two sets, once to find a
  fixed point and once to count a set.
assumes:
  - {atom: grp.pgroups.p-group, capability: read}
  - {atom: grp.sylow.sylow-subgroup, capability: read}
  - {atom: grp.sylow.first-facts, capability: state}
  - {atom: grp.sylow.existence, capability: state}
  - {atom: grp.actions.fixed-point-congruence, capability: apply}
  - {atom: grp.actions.fixed-point-exists, capability: apply}
  - {atom: grp.actions.coset-action, capability: read}
  - {atom: grp.actions.cosets-fixed-by-a-subgroup, capability: read}
  - {atom: grp.actions.orbit-stabiliser-index, capability: apply}
  - {atom: grp.actions.orbit-stabiliser-finite-count, capability: apply}
  - {atom: grp.actions.stabilisers-conjugate, capability: state}
  - {atom: grp.actions.number-of-conjugates, capability: apply}
  - {atom: grp.cosets.coset-equality, capability: apply}
  - {atom: grp.cosets.index, capability: read}
  - {atom: grp.cosets.lagrange, capability: apply}
  - {atom: grp.cosets.index-multiplicative, capability: apply}
  - {atom: grp.cosets.conjugate-subgroup, capability: read}
  - {atom: grp.cosets.normaliser, capability: read}
  - {atom: grp.cosets.product-is-subgroup, capability: state}
  - {atom: grp.cosets.product-formula, capability: state}
---

Let $G$ be a finite group and $p$ a prime, and write $|G| = p^n m$ with $p \nmid m$. A *$p$-subgroup* of $G$ is a subgroup whose order is a power of $p$. A *Sylow $p$-subgroup* of $G$ is a $p$-subgroup that is contained in no larger $p$-subgroup of $G$: a maximal one. The set of Sylow $p$-subgroups is written $\operatorname{Syl}_p(G)$, and the number of them $n_p$. Throughout this development the word "Sylow" has this meaning, the meaning by maximality. The definition in the library ([[grp.sylow.sylow-subgroup]]) calls it formulation (A), and gives the name formulation (B) to a second description, a subgroup of order exactly $p^n$; two of the statements shown below use these letters. That the two describe the same subgroups is not yet known to us, and is one of the things to be proved.

Three things follow from maximality with little work ([[grp.sylow.first-facts]]), and we shall use them freely.

- Every $p$-subgroup of $G$ lies in a Sylow $p$-subgroup. Among the $p$-subgroups that contain a given one, take one of the largest order; there are finitely many, because $G$ is finite. No larger $p$-subgroup contains it.
- A conjugate $gSg^{-1}$ of a Sylow $p$-subgroup $S$ is a Sylow $p$-subgroup. It is a subgroup with as many elements as $S$. And if a $p$-subgroup $Q$ contained it, then $g^{-1}Qg$ would be a $p$-subgroup containing $S$, so $g^{-1}Qg = S$ and $Q = gSg^{-1}$.
- A subgroup of order $p^n$ is a Sylow $p$-subgroup. The order of a $p$-subgroup is a power of $p$ that divides $p^n m$, by Lagrange's theorem, so it is at most $p^n$; a subgroup of order $p^n$ therefore has no room above it.

The third of these would be empty if there were no subgroup of order $p^n$. There is one.

::atom grp.sylow.existence

So we hold one Sylow $p$-subgroup, and we know its order. That leaves a good deal open. Maximality is a condition on what lies above a subgroup, and it says nothing about size: nothing so far prevents a $p$-subgroup of order less than $p^n$ from being maximal, with no larger $p$-subgroup containing it. And nothing so far relates two Sylow $p$-subgroups to one another, or says how many there are.

Look at the smallest case in which there is something to see. The group $S_3$ has order $6 = 2 \cdot 3$. For $p = 2$ the full power is $2$, and there are three subgroups of order $2$,

$$\langle (1\,2) \rangle, \qquad \langle (1\,3) \rangle, \qquad \langle (2\,3) \rangle ,$$

one for each transposition. They are conjugate to one another: conjugating a permutation by $g$ renames the points by $g$, so $(2\,3)(1\,2)(2\,3)^{-1} = (1\,3)$, and $(1\,3)(1\,2)(1\,3)^{-1} = (2\,3)$. For $p = 3$ there is a single subgroup of order $3$, made of the identity and the two $3$-cycles. So in $S_3$ the subgroups of full order are conjugate for each prime, and their numbers are $3$ and $1$.

We shall prove three things for every finite group and every prime: that the Sylow $p$-subgroups are the subgroups of order $p^n$; that any two of them are conjugate; and that their number divides $m$ and is congruent to $1$ modulo $p$, as $3$ and $1$ are here. The tool is one you have already.

::atom grp.actions.fixed-point-congruence

A congruence between two numbers is of use when one of them is known. If the size of $X$ is known and is not a multiple of $p$, then the number of fixed points is not $0$, since $0$ is a multiple of $p$: a fixed point exists. If the fixed points are known, the size of $X$ is known modulo $p$. These are readings (a) and (c) of the congruence ([[tech.count-fixed-points-mod-p]]), and the first is part of [[grp.actions.fixed-point-exists]]. We shall use each of them once.

## 1. A $p$-subgroup among the cosets

To use the congruence we need a group whose order is a power of $p$ and a finite set for it to act on. The group $G$ will not do, unless $m = 1$. But $G$ has $p$-subgroups, and the existence theorem has given us a set whose size we know. Let $P$ be a subgroup of order $p^n$. By Lagrange's theorem it has $|G| / |P| = m$ left cosets, and $p$ does not divide $m$.

Now let $H$ be any $p$-subgroup of $G$. The group $G$ acts on the left cosets of $P$ by left multiplication, $a \cdot gP = agP$, and so does $H$, by the same rule with only its own elements acting. Here is a group whose order is a power of $p$, acting on a set of $m$ points, and $p \nmid m$. By reading (a), $H$ fixes a coset.

It remains to say what that means. Try it in $S_3$, with $P = \langle (1\,2) \rangle$, whose cosets are $P$, $(1\,3)P$ and $(2\,3)P$, and with $H = \langle (1\,3) \rangle$. The element $(1\,3)$ fixes the coset $gP$ when $(1\,3)gP = gP$, and two left cosets $aP$ and $bP$ are equal exactly when $a^{-1}b \in P$; so the condition is $g^{-1}(1\,3)g \in P$. For $g = e$ this element is $(1\,3)$, which is not in $P$. For $g = (1\,3)$ it is again $(1\,3)$. For $g = (2\,3)$ it is $(2\,3)(1\,3)(2\,3) = (1\,2)$, which is in $P$. So $H$ fixes exactly one of the three cosets, $(2\,3)P$; and $1 \equiv 3 \pmod 2$, as the congruence requires. Now read the condition the other way: $g^{-1}(1\,3)g \in P$ says that $(1\,3) \in gPg^{-1}$. The fixed coset $(2\,3)P$ names a conjugate of $P$, namely $(2\,3)P(2\,3)^{-1} = \langle (1\,3) \rangle$, and $H$ lies in it.

::check check-01

In every row the number of fixed cosets is odd, as it must be for a group of order a power of $2$ acting on three points. Here is the general statement.

::atom grp.actions.p-subgroup-fixes-a-coset

The statement is wider than our situation. It asks nothing of $P$ but that its index be finite, and for statement 3 that the index be prime to $p$; our $P$, of order $p^n$ in a group of order $p^n m$, is the case described in its last paragraph.

::check check-02

::atom grp.actions.p-subgroup-fixes-a-coset.proof-count-the-fixed-cosets

::check check-03

Two things in this proof are worth keeping apart. Step 2 is not about $p$ at all: it translates "fixed coset" into the language of subgroups, and it would hold for any subgroup $H$. Steps 3 and 4 are the congruence and its reading (a), and they are where the order of $H$ and the index of $P$ are used. Notice also which group acts. The theorem we are after is about $G$, and the congruence is applied to the $p$-subgroup $H$.

## 2. Any two are conjugate

Take for $H$ a Sylow $p$-subgroup $S$. By statement 3, $S \le gPg^{-1}$ for some $g$. The subgroup $gPg^{-1}$ has $p^n$ elements, so it is a $p$-subgroup; and $S$ is contained in no larger $p$-subgroup. So $S = gPg^{-1}$. Every Sylow $p$-subgroup is a conjugate of the one subgroup $P$, and two conjugates of $P$ are conjugates of each other.

::atom grp.sylow.conjugacy

::atom grp.sylow.conjugacy.proof-fixed-coset

::check check-04

Step 3 of the proof contains more than the theorem states. It shows that an arbitrary Sylow $p$-subgroup $S$ is equal to $gPg^{-1}$ for some $g$, and $gPg^{-1}$ has as many elements as $P$. So the first of our open questions is answered too.

::atom grp.sylow.maximal-has-full-order

The argument just given is set out as a proof of its own in [[grp.sylow.maximal-has-full-order.proof-conjugate-to-one-of-full-order]]. With the third of the facts we began with, it says that the Sylow $p$-subgroups of $G$ are exactly the subgroups of order $p^n$. From here on we may recognise a Sylow $p$-subgroup by its order, and every Sylow $p$-subgroup $S$ has index $[G : S] = p^n m / p^n = m$.

In particular every Sylow $p$-subgroup can now play the part that $P$ played. Statement 3 of the theorem of section 1, applied to a Sylow $p$-subgroup $S$, whose index $m$ is prime to $p$, and to a $p$-subgroup $T$, gives $T \le gSg^{-1}$ for some $g$.

::atom grp.sylow.containment

The proof of conjugacy used the maximality of $S$ and of $T$ in Step 3, to pass from an inclusion in $gPg^{-1}$ to equality. The order of $P$ served it twice: in Steps 1 and 2, where the number of cosets is $m$ and is prime to $p$, and in Step 3, where $gPg^{-1}$ is a $p$-subgroup. Maximality is a hypothesis of the theorem. If the theorem is remembered without it, as a statement about $p$-subgroups of equal order, it is false.

::atom grp.sylow.false-same-order-means-conjugate

::atom grp.sylow.false-same-order-means-conjugate.witness

The second paragraph of the witness speaks of two proofs of conjugacy. The second of them is the proof you have just read. The first, [[grp.sylow.conjugacy.proof-fixed-point-among-conjugates]], is another proof which this development does not show; $\Omega$ is a set that occurs in it, and the sentence about it can be passed over here.

::check check-05

## 3. How many: an index

The Sylow $p$-subgroups are permuted by $G$: the group acts on $\operatorname{Syl}_p(G)$ by conjugation, $g \cdot R = gRg^{-1}$, since a conjugate of a Sylow $p$-subgroup is one. The conjugacy theorem says that this action has a single orbit. The number of points of an orbit is the index of a stabiliser, and the stabiliser of a subgroup under conjugation has a name.

::atom grp.cosets.normaliser

::atom grp.actions.number-of-conjugates

Fix a Sylow $p$-subgroup $S$. Its conjugates are Sylow $p$-subgroups, and by the conjugacy theorem every Sylow $p$-subgroup is one of its conjugates. So $n_p$ is the number of conjugates of $S$, which is $[G : N_G(S)]$; and by the second consequence above it divides $[G : S]$, which we have found to be $m$.

::atom grp.sylow.counting

::atom grp.sylow.counting.proof-orbit-stabiliser-on-sylows

Steps 1 and 3 are the argument we have just made, with the division $[G : S] = n_p \cdot [N_G(S) : S]$ written out. Step 2 does not prove the congruence; it reports a proof of it, which is the subject of the next section.

In $S_4$, of order $24 = 2^3 \cdot 3$, the check of section 1 displayed a subgroup $P$ of order $8$ and three different conjugates of it. For $p = 2$ we have $m = 3$, so $n_2$ divides $3$; three Sylow $2$-subgroups have been seen; so $n_2 = 3$, and those three are all. Then $[S_4 : N(P)] = 3$, so the normaliser of $P$ has order $8$ and is $P$ itself.

::check check-06

## 4. How many: a congruence

The index $[G : N_G(S)]$ is a divisor of $m$, and that is all the last section tells us about it. There is a second condition on $n_p$, and it comes from the congruence again, on another set.

Let a Sylow $p$-subgroup $S$ act on $\operatorname{Syl}_p(G)$ by conjugation, with only its own elements acting. This is a group whose order is a power of $p$, acting on a finite set with $n_p$ points. This time the size of the set is what we do not know. If we knew the fixed points, reading (c) would give us $n_p$ modulo $p$.

A Sylow $p$-subgroup $R$ is fixed by $S$ when $sRs^{-1} = R$ for every $s \in S$, that is, when $S \le N_G(R)$. One fixed point is plain: $S$ itself, since $sSs^{-1} = S$ for $s \in S$. Whether there are others is the question of whether a $p$-subgroup can normalise a Sylow $p$-subgroup without lying inside it.

::atom grp.sylow.p-subgroup-normalising-a-sylow-lies-inside

::atom grp.sylow.p-subgroup-normalising-a-sylow-lies-inside.proof-product-is-a-p-subgroup

::check check-07

So if $S$ fixes $R$, then $S \le R$, and then $S = R$, because $S$ is maximal. The only fixed point is $S$. The number of fixed points is $1$, and reading (c) gives $n_p$ modulo $p$.

::atom grp.sylow.number-is-one-modulo-p

::atom grp.sylow.number-is-one-modulo-p.proof-one-sylow-subgroup-conjugates-the-others

::check check-08

In the check, $n_3 = 4$ in $S_4$: it is congruent to $1$ modulo $3$, and it divides $m = 8$. And $[S_4 : N(Q_4)] = 4$, so the normaliser of $Q_4$ has order $6$.

Read the remarks at the end of the last proof once more. The set on which $S$ acts there is the set of all Sylow $p$-subgroups, and the proof does not cite the conjugacy theorem: it does not ask whether those subgroups form one orbit under $G$. The two halves of the count stand differently in this respect. The proof of parts 1 and 3 that we read cites conjugacy in its first step: orbit and stabiliser count the conjugates of $S$, and it is conjugacy that says that these are all the Sylow $p$-subgroups. The proof of part 2 counts the Sylow $p$-subgroups directly.

## 5. Two sets, two readings

Look back at what was done. A $p$-subgroup acted twice, and the congruence was applied twice.

| | The group that acts | The set | A fixed point is | Known beforehand | What the congruence gave |
|---|---|---|---|---|---|
| Section 1 | any $p$-subgroup $H$ | the left cosets of a subgroup $P$ of order $p^n$ | a coset $gP$ with $H \le gPg^{-1}$ | the set has $m$ points, and $p \nmid m$ | reading (a): a fixed coset, so $H$ lies in a conjugate of $P$ |
| Section 4 | a Sylow $p$-subgroup $S$ | the Sylow $p$-subgroups | a Sylow $p$-subgroup $R$ with $S \le N_G(R)$, and the only one is $S$ | there is exactly one fixed point | reading (c): $n_p \equiv 1 \pmod p$ |

In the first row the congruence produces something: the set was chosen so that a fixed point is the thing wanted. In the second nothing is produced. The fixed points were found by a separate argument, which used the product of two subgroups, and the congruence carried their number over to the size of the set. Between the two rows stands an argument that is not a congruence at all: one orbit of $G$, counted by the index of a stabiliser.

The count is most often used through its two conditions together: $n_p$ divides $m$, and $n_p \equiv 1 \pmod p$. Take a group of order $15 = 3 \cdot 5$. For $p = 3$ we have $m = 5$; the divisors of $5$ are $1$ and $5$, and $5 \equiv 2 \pmod 3$; so $n_3 = 1$. For $p = 5$ we have $m = 3$; the divisors are $1$ and $3$, and $3 \not\equiv 1 \pmod 5$; so $n_5 = 1$. Every group of order $15$ has exactly one subgroup of order $3$ and exactly one of order $5$.

::check check-09

The conditions exclude values; they do not say that a value which passes both is taken. For order $12$ and $p = 3$ they leave $1$ and $4$, and the theorem does not decide between them.

When the answer is $n_p = 1$, something has been learned about the group.

::atom grp.sylow.normal-iff-unique

With what we have, the equivalence of (i) and (ii) is short. The Sylow $p$-subgroups are the conjugates of $S$, by conjugacy and the fact that a conjugate of a Sylow $p$-subgroup is one. So $n_p = 1$ exactly when $S$ has no conjugate but itself, and that is to say that $S$ is normal: it is the third consequence in the statement on the number of conjugates. If $n_p = 1$, then (iii) holds because every $p$-subgroup lies in some Sylow $p$-subgroup and there is only $S$. And (iv) follows from (iii): an element whose order is a power of $p$ generates a subgroup of that order, a $p$-subgroup, which lies in $S$; and the order of an element of $S$ divides $|S|$, so it is a power of $p$. The library holds two proofs of this theorem, neither shown here: [[grp.sylow.normal-iff-unique.proof-conjugacy]], which takes the step from normal to unique from conjugacy as we have just done, and [[grp.sylow.normal-iff-unique.proof-absorb-into-the-normal-one]], which does not use conjugacy.

So a group of order $15$ has a normal subgroup of order $3$ and a normal subgroup of order $5$, and we found them by arithmetic on the number $15$.

## Work

Five problems. The first asks for the Sylow subgroups of one group, found by hand. The second is the arithmetic of the two conditions, and what it does and does not force. The third asks you to put the proof of section 4 in order, among lines that do not belong to it. In the fourth an argument for a false statement has one wrong step. The last is about what a Sylow subgroup does in a transitive action of the whole group.

Some of the solutions refer to things that are not on this page. That of the first problem cites, in its last part, a theorem on $n_p$ modulo higher powers of $p$; the question asked there is settled by the value of $n_2$. That of the second ends with a remark about later lessons, which can be passed over. That of the fourth cites "part 1 of the lemma", which is the statement of section 4 on a $p$-subgroup that normalises a Sylow $p$-subgroup, and names a "Proof A", which is the proof of conjugacy that this development does not show. That of the fifth cites a fact "(F2)": a conjugate of a Sylow $p$-subgroup is a Sylow $p$-subgroup.

::problem x.grp.sylow.conjugacy-and-counting.01

::problem x.grp.sylow.conjugacy-and-counting.03

::problem x.grp.sylow.conjugacy-and-counting.06

::problem x.grp.sylow.conjugacy-and-counting.07

::problem x.grp.sylow.conjugacy-and-counting.13
