---
id: lesson.grp.sylow.conjugacy-and-counting
title: Conjugacy, the number of Sylow subgroups, and the Sylow theorems
cluster: grp.sylow
state: draft
assumes:
  - id: grp.sylow.sylow-subgroup
    reason: A Sylow p-subgroup is taken here in formulation (A), a p-subgroup contained in no larger p-subgroup. The three first facts about maximal p-subgroups are recalled with their reasons at the head of the lesson and used in most proofs.
  - id: grp.sylow.existence
    reason: Used only by Proof B of the conjugacy theorem and by the second proof that a maximal p-subgroup has the full order; both act on the cosets of a subgroup of order p^n supplied by it. No other proof here uses it, and the lesson proves it again.
  - id: grp.sylow.normal-iff-unique
    reason: The statement is taken from the first lesson of the cluster; this lesson adds a second proof of it, by conjugacy.
  - id: grp.actions.fixed-point-congruence
    reason: Both proofs of conjugacy, both proofs of the congruence for n_p, the index factorisation (through step 4 of Proof A of conjugacy), Proof B of containment, and Exercises 11, 13, 14 and 19 count the fixed points of a p-group acting on a finite set.
  - id: grp.actions.orbit-stabiliser
    reason: The counting theorem reads n_p as the size of an orbit under conjugation with stabiliser the normaliser; the index factorisation computes the number of conjugates of S as [G:N(S)] in the same way; the congruence modulo a higher power computes the orbits of one Sylow subgroup on the others.
  - id: grp.actions.cauchy
    reason: The lemma on the normaliser applies Cauchy's theorem to the quotient of the normaliser by the Sylow subgroup.
  - id: grp.actions.coset-action
    reason: Proof B of the conjugacy theorem, the second proof of the congruence and Proof B of containment let a p-subgroup act on the left cosets of a subgroup by left multiplication.
  - id: grp.cosets.normaliser
    reason: The normaliser of a Sylow subgroup appears in the lemma and in the counting theorem, as the stabiliser of the subgroup under conjugation.
  - id: grp.cosets.product-is-subgroup
    reason: Proof A of the lemma needs ST to be a subgroup when T normalises S.
  - id: grp.cosets.product-formula
    reason: Proof A of the lemma needs the order of ST to be a power of p.
  - id: grp.cosets.index-multiplicative
    reason: The factorisation [G:S] = [G:N(S)][N(S):S] is the centre of the proof that a maximal p-subgroup has the full order, and gives that n_p divides [G:S].
  - id: grp.cosets.lagrange
    reason: Orders of subgroups of p-subgroups are powers of p, and the index of a subgroup is the quotient of the orders.
  - id: grp.cosets.quotient-group
    reason: The lemma forms the quotient of the normaliser of S by S.
  - id: grp.homs.correspondence
    reason: The lemma pulls a subgroup of order p of N(S)/S back to a subgroup of N(S) that contains S with index p.
  - id: grp.homs.first-isomorphism
    reason: Proof B of the lemma computes the order of the image of a p-subgroup in N(S)/S.
  - id: grp.homs.second-isomorphism
    reason: Not on the default route; the first solution of Exercise 12 uses PN/N isomorphic to P/(P cap N) to see that |PN/N| is a power of p.
techniques: [tech.act-by-conjugation-on-subgroups, tech.restrict-the-action-to-a-subgroup, tech.count-fixed-points-mod-p, tech.interpret-the-fixed-points, tech.act-on-cosets, tech.turn-coset-equality-into-membership, tech.multiply-by-a-normal-subgroup, tech.lift-from-a-quotient, tech.squeeze-by-coprime-divisibility, tech.slide-across-the-diamond, tech.choose-an-extremal-object, tech.narrow-the-sylow-count, tech.count-elements-by-order, tech.count-elements-until-no-room, tech.normalise-a-sylow-intersection, tech.use-the-smallest-prime-divisor, tech.compare-sizes-to-force-equality, tech.recognise-a-product-from-inside, tech.project-onto-a-factor, tech.realise-inside-a-concrete-group, tech.tabulate-and-guess, tech.test-against-infinite-groups, tech.ask-what-the-proof-used]
connections:
  - from: grp.sylow.conjugacy
    rel: uses
    to: grp.actions.fixed-point-congruence
    reason: Both proofs find a fixed point of a p-subgroup, among the conjugates of S in Proof A and among the cosets of P in Proof B, by counting fixed points modulo p.
  - from: grp.sylow.containment
    rel: generalises
    to: grp.sylow.conjugacy
    reason: Containment for a p-subgroup T that is itself a Sylow p-subgroup says that T lies in a conjugate of S, and then equals it because T is contained in no larger p-subgroup.
  - from: grp.sylow.counting
    rel: uses
    to: grp.actions.orbit-stabiliser
    reason: n_p is the size of the orbit of S when G acts on its Sylow p-subgroups by conjugation, and the stabiliser of S is its normaliser.
  - from: grp.sylow.existence.proof-maximal-subgroup-index
    rel: uses
    to: grp.sylow.maximal-has-full-order
    reason: A p-subgroup of largest order is a maximal p-subgroup, and the index factorisation, which does not use the existence theorem, shows that its order is p^n.
  - from: grp.sylow.normaliser-p-elements
    rel: contrasts-with
    to: grp.pgroups.normalisers-grow
    reason: For a Sylow p-subgroup S the index [N(S):S] is prime to p; for a p-subgroup H that is not a Sylow p-subgroup the index [N(H):H] is divisible by p (Exercise 14), as it is for a proper subgroup of a p-group.
  - from: grp.sylow.counting
    rel: contrasts-with
    to: grp.pgroups.counting-subgroups
    reason: Both say that a number of p-subgroups is 1 modulo p, but the subgroups of a given order below the full power need not be conjugate, and the number of conjugates of one of them need not be 1 modulo p.
  - from: grp.sylow.frattini-argument
    rel: uses
    to: grp.sylow.conjugacy
    reason: The Frattini argument corrects an element of G by an element of a normal subgroup N, using that two Sylow p-subgroups of N are conjugate inside N.
  - from: grp.sylow.normaliser-self-normalising
    rel: uses
    to: grp.sylow.normaliser-p-elements
    reason: Part 4 of the lemma says that S is the only Sylow p-subgroup of N(S), so whatever normalises N(S) normalises S.
  - from: grp.solvable.hall-existence
    rel: generalises
    to: grp.sylow.conjugacy
    reason: In a finite solvable group Hall's theorem gives existence and conjugacy for a set of primes; for a single prime it is the existence and conjugacy of Sylow p-subgroups of a solvable group.
checks:
  scripts: [checks/conjugacy_and_counting.py]
  attack: {date: 2026-12-05, objections: 17, open: 0, note: "two rounds: round 1 read the whole lesson (error 1, gap 2, unclear 5, nit 4; all 12 accepted and fixed); round 2 the 18 units changed after round 1 and the units of the round-1 error and gaps (nit 5; all accepted and fixed by small edits); the small edits after round 2 have not been re-examined"}
---

# Conjugacy, the number of Sylow subgroups, and the Sylow theorems

Throughout, $G$ is a finite group with identity $e$, $p$ is a prime, and $|G| = p^n m$ with $n \ge 0$ and $p \nmid m$. A *$p$-subgroup* of $G$ is a subgroup whose order is a power of $p$; the subgroup $\lbrace e \rbrace$ is one, of order $p^0$. A *$p$-element* is an element whose order is a power of $p$. A *Sylow $p$-subgroup* of $G$ is a $p$-subgroup that is not properly contained in any $p$-subgroup of $G$: this is formulation (A) of [[grp.sylow.sylow-subgroup]], a maximal $p$-subgroup. The set of Sylow $p$-subgroups of $G$ is $\operatorname{Syl}_p(G)$, and $n_p(G)$, or $n_p$, is their number. For a subgroup $H$, the normaliser is $N_G(H) = \lbrace g \in G : gHg^{-1} = H \rbrace$ ([[grp.cosets.normaliser]]); it contains $H$, and $H$ is normal in it.

This lesson does **not** assume that a Sylow $p$-subgroup has order $p^n$. That is proved here, twice. Three facts from the lesson on Sylow subgroups as maximal $p$-subgroups are used throughout. Their reasons are short and are recalled.

- **(F1) Every $p$-subgroup $T$ lies in a Sylow $p$-subgroup.** Among the finitely many $p$-subgroups of $G$ that contain $T$, choose one of largest order. A $p$-subgroup properly containing it would contain $T$ and have larger order, so there is none. In particular $\operatorname{Syl}_p(G)$ is not empty: take $T = \lbrace e \rbrace$.
- **(F2) A conjugate of a Sylow $p$-subgroup is a Sylow $p$-subgroup.** Let $S$ be one and $g \in G$. The conjugate $gSg^{-1}$ has the same order as $S$. If $gSg^{-1} \le Q$ with $Q$ a $p$-subgroup, then $S \le g^{-1}Qg$, a $p$-subgroup, so $S = g^{-1}Qg$ and $gSg^{-1} = Q$.
- **(F3) A subgroup $P$ of order $p^n$ is a Sylow $p$-subgroup.** A $p$-subgroup $Q$ containing $P$ has order $p^k$ dividing $p^n m$ ([[grp.cosets.lagrange]]), so $k \le n$ and $|Q| \le |P|$, hence $Q = P$.

If $n = 0$ the only $p$-subgroup is $\lbrace e \rbrace$, and every statement below holds with $\operatorname{Syl}_p(G) = \lbrace \lbrace e \rbrace \rbrace$ and $n_p = 1$. The statements have content when $p$ divides $|G|$.

## Two cases first

<!-- unit: kind=pair id=grp.sylow.pair-one-sylow-conjugating-the-others check=attacked,script -->
**One subgroup moving the others about.**

*Case 1: $S_3$ and its subgroups of order $2$.* The group $S_3$ has order $6 = 2 \cdot 3$. Its subgroups of order $2$ are

$$A = \lbrace e, (1\,2) \rbrace, \qquad B = \lbrace e, (1\,3) \rbrace, \qquad C = \lbrace e, (2\,3) \rbrace .$$

There is no subgroup of order $4$, because $4$ does not divide $6$, so $A$, $B$ and $C$ are the maximal $2$-subgroups of $S_3$. Let the subgroup $A$ act on the set with the three elements $A, B, C$ by conjugation. For a permutation $g$ and a transposition $(i\,j)$ we have $g (i\,j) g^{-1} = (g(i)\ g(j))$. With $g = (1\,2)$ this gives $g(1\,2)g^{-1} = (1\,2)$, $g(1\,3)g^{-1} = (2\,3)$ and $g(2\,3)g^{-1} = (1\,3)$. So conjugation by $(1\,2)$ leaves $A$ in place and exchanges $B$ and $C$.

*Case 2: $A_4$ and its subgroups of order $3$.* The group $A_4$ has order $12 = 4 \cdot 3$. It contains the eight $3$-cycles on four points, and each subgroup of order $3$ consists of $e$ and two of them. So there are four subgroups of order $3$. Write $P_i$ for the one whose $3$-cycles fix the point $i$:

$$P_4 = \lbrace e, (1\,2\,3), (1\,3\,2) \rbrace, \quad P_3 = \lbrace e, (1\,2\,4), (1\,4\,2) \rbrace, \quad P_2 = \lbrace e, (1\,3\,4), (1\,4\,3) \rbrace, \quad P_1 = \lbrace e, (2\,3\,4), (2\,4\,3) \rbrace .$$

There is no subgroup of order $9$, because $9$ does not divide $12$, so these four are the maximal $3$-subgroups of $A_4$. Let $P_4$ act on the set with the four elements $P_1, P_2, P_3, P_4$ by conjugation. Since $g (a\,b\,c) g^{-1} = (g(a)\ g(b)\ g(c))$, the conjugate $g P_i g^{-1}$ consists of $e$ and the $3$-cycles fixing $g(i)$, so $g P_i g^{-1} = P_{g(i)}$. With $g = (1\,2\,3)$: $P_1 \mapsto P_2 \mapsto P_3 \mapsto P_1$, and $P_4$ stays in place.

**Prompt.** In each case, how many of the subgroups does the acting subgroup leave in place, and what are the sizes of the other orbits? Compare the total number of subgroups with the prime. Could the acting subgroup have left a second subgroup in place? If it had, what would the two subgroups generate together?

<details>
<summary>What the two cases share</summary>

In each case the acting subgroup leaves exactly one subgroup in place, namely itself, and the others fall into one orbit whose size is the prime: $3 = 1 + 2$ and $4 = 1 + 3$. So the number of maximal $p$-subgroups is $1$ more than a multiple of $p$.

The acting subgroup $T$ has order $p$, so each of its orbits has size $1$ or $p$. It leaves a subgroup $R$ in place exactly when $t R t^{-1} = R$ for all $t \in T$, that is, when $T$ normalises $R$. If $T$ normalised a subgroup $R \ne T$ of the same prime order, then $TR$ would be a subgroup, of order $|T| \cdot |R| / |T \cap R| = p^2$, since two different subgroups of prime order meet only in $e$. There is no room for that: $4$ does not divide $6$ and $9$ does not divide $12$. In general the reason is that $R$ is a *maximal* $p$-subgroup, and that is the lemma [[grp.sylow.normaliser-p-elements]]. Counting the subgroups left in place, modulo $p$, is the method of the whole lesson.

</details>

## Statements

<!-- unit: kind=theorem id=grp.sylow.normaliser-p-elements check=attacked -->
**Lemma (what the normaliser of a Sylow subgroup can contain).** Let $S$ be a Sylow $p$-subgroup of the finite group $G$, that is, a maximal $p$-subgroup, and let $N = N_G(S)$. Then:

1. every $p$-subgroup $T$ of $G$ with $T \le N$ satisfies $T \le S$;
2. every $p$-element of $N$ lies in $S$;
3. $p$ does not divide the index $[N : S]$;
4. $S$ is the only Sylow $p$-subgroup of $G$ contained in $N$, and the only Sylow $p$-subgroup of the group $N$.

The hypothesis $T \le N$ in part 1 says that $T$ *normalises* $S$: $tSt^{-1} = S$ for every $t \in T$. Parts 2 and 3 were set as an exercise in the first lesson of the cluster ([[x.grp.sylow.sylow-subgroups.16]]); they are proved here because everything below rests on them. Maximality of $S$ is used in every part; without it parts 1, 2 and 3 are false ([[grp.sylow.false-normalising-p-subgroup-lies-inside]]).

<!-- unit: kind=theorem id=grp.sylow.conjugacy check=attacked -->
**Theorem (conjugacy of Sylow subgroups).** Let $G$ be a finite group and $p$ a prime. If $S$ and $T$ are Sylow $p$-subgroups of $G$, then $T = gSg^{-1}$ for some $g \in G$. Equivalently: $G$ acts on $\operatorname{Syl}_p(G)$ by conjugation, and this action is transitive.

Both hypotheses are needed: $G$ finite ([[grp.sylow.false-conjugacy-in-infinite-groups]]) and $S$, $T$ maximal among $p$-subgroups ([[grp.sylow.false-same-order-means-conjugate]]).

<!-- unit: kind=theorem id=grp.sylow.containment check=attacked -->
**Theorem (every $p$-subgroup lies in a conjugate of a given Sylow subgroup).** Let $G$ be a finite group, $S$ a Sylow $p$-subgroup of $G$ and $T$ any $p$-subgroup of $G$. Then $T \le gSg^{-1}$ for some $g \in G$.

Fact (F1) says only that $T$ lies in *some* Sylow $p$-subgroup. This theorem says that the Sylow $p$-subgroup can be taken among the conjugates of any one chosen in advance.

<!-- unit: kind=theorem id=grp.sylow.counting check=attacked -->
**Theorem (the number of Sylow subgroups).** Let $G$ be a finite group of order $p^n m$ with $p \nmid m$, let $S$ be a Sylow $p$-subgroup of $G$, and let $n_p$ be the number of Sylow $p$-subgroups of $G$. Then:

1. $n_p = [G : N_G(S)]$, so $n_p$ divides $|G|$;
2. $n_p \equiv 1 \pmod p$;
3. $[G : S] = n_p \cdot [N_G(S) : S]$ and $[G : S] = m$, so $n_p$ divides $m$.

Part 2 does not need the conjugacy theorem; parts 1 and 3 do. The equality $[G:S] = m$ in part 3 is the next theorem.

<!-- unit: kind=theorem id=grp.sylow.maximal-has-full-order check=attacked -->
**Theorem (a maximal $p$-subgroup has the full order).** Let $G$ be a finite group of order $p^n m$ with $p \nmid m$. Every Sylow $p$-subgroup of $G$, that is, every $p$-subgroup contained in no larger $p$-subgroup, has order $p^n$. Together with (F3): the Sylow $p$-subgroups of $G$ are exactly the subgroups of order $p^n$, so formulations (A) and (B) of [[grp.sylow.sylow-subgroup]] describe the same subgroups.

<!-- unit: kind=theorem id=grp.sylow.sylow-theorems check=attacked -->
**Theorem (the Sylow theorems, collected).** Let $G$ be a finite group of order $p^n m$, where $p$ is a prime and $p \nmid m$.

1. *Existence and order.* $G$ has a subgroup of order $p^n$. The subgroups of order $p^n$ are exactly the Sylow $p$-subgroups of $G$, the $p$-subgroups contained in no larger $p$-subgroup.
2. *Conjugacy and containment.* Any two Sylow $p$-subgroups of $G$ are conjugate in $G$, so $\operatorname{Syl}_p(G)$ is one conjugacy class of subgroups. Every $p$-subgroup of $G$ lies in a Sylow $p$-subgroup, and indeed in a conjugate of any given one.
3. *Number.* For any Sylow $p$-subgroup $S$: $n_p = [G : N_G(S)]$, $n_p \equiv 1 \pmod p$, and $n_p$ divides $m$.
4. *Normal exactly when alone.* A Sylow $p$-subgroup $S$ is normal in $G$ if and only if $n_p = 1$. In that case $S$ contains every $p$-subgroup and every $p$-element of $G$.

What each part rests on, in this lesson's order of proof:

| Part | Rests on |
|---|---|
| the lemma on the normaliser | Cauchy's theorem, the product formula, Lagrange's theorem, the quotient group, the correspondence theorem |
| conjugacy and containment (Proof A) | the lemma, (F2) and the fixed-point congruence; (F1) for containment |
| the congruence for $n_p$ | the lemma, (F2) and the fixed-point congruence; not conjugacy |
| the formula $n_p = [G : N_G(S)]$ | conjugacy, (F2) and the orbit–stabiliser theorem |
| a maximal $p$-subgroup has order $p^n$ | the lemma, (F2), the fixed-point congruence, orbit–stabiliser, the multiplicativity of the index; not conjugacy, not the existence theorem |
| existence | (F1) for the trivial subgroup, then the line above |
| $n_p$ divides $m$ | the formula for $n_p$ and the order $p^n$ |
| normal exactly when alone | conjugacy, containment |

<!-- unit: kind=theorem id=grp.sylow.counting-mod-higher-power check=attacked -->
**Theorem (the congruence modulo a higher power of $p$).** Let $S$ be a Sylow $p$-subgroup of the finite group $G$ and let $S$ act on $\operatorname{Syl}_p(G)$ by conjugation.

1. The orbit of a Sylow $p$-subgroup $R$ has exactly $[S : S \cap R]$ elements.
2. Let $j \ge 1$. If $[S : S \cap R] \ge p^j$ for every Sylow $p$-subgroup $R \ne S$, then $n_p \equiv 1 \pmod{p^j}$.

By part 1, with $R$ running over one representative of each orbit,

$$n_p = \sum_{R} [S : S \cap R] .$$

For $j = 1$ the hypothesis of part 2 always holds, and part 2 is the congruence $n_p \equiv 1 \pmod p$ again. The converse of part 2 is false for every $j \ge 2$, already for $p = 2$ ([[grp.sylow.false-converse-of-higher-power-congruence]]).

## Proofs

The proofs come in this order: the lemma; conjugacy; the number $n_p$; the order of a maximal $p$-subgroup, and with it existence; containment; the criterion for normality; the collected statement; the congruence modulo a higher power. One reference points forward: part 3 of the counting theorem uses the order of a maximal $p$-subgroup, which is proved in the units after it, by Proof A, without the counting theorem. So the order of dependence is: the lemma; conjugacy; parts 1 and 2 of the counting theorem; the full order (Proof A of the full order uses steps 1 to 4 of Proof A of conjugacy, not its conclusion); existence; part 3 of the counting theorem; and the rest as listed. There is no circle. Only two proofs use the existence theorem of the previous lesson, Proof B of conjugacy and Proof B of the full order, and each of them says so; no other proof in this lesson uses it.

<!-- unit: kind=proof id=grp.sylow.normaliser-p-elements.proof-absorb-then-cauchy of=grp.sylow.normaliser-p-elements check=attacked -->
**Proof A of the lemma: absorb $T$ into $S$, then look for an element of order $p$ in the quotient.**

*Idea.* Inside $N$ the subgroup $S$ is normal, so $S$ times any $p$-subgroup of $N$ is again a $p$-subgroup, and it cannot be larger than $S$. An element of order $p$ in $N/S$ would likewise give a $p$-subgroup larger than $S$.

*Part 1.* Let $T \le N$ be a $p$-subgroup. For $s \in S$ and $t \in T$ we have $tst^{-1} \in S$ and $t^{-1}st \in S$, because $t \in N$. So $ts = (tst^{-1})\,t \in ST$ and $st = t\,(t^{-1}st) \in TS$, which shows $TS \subseteq ST$ and $ST \subseteq TS$. Hence $ST = TS$, and $ST$ is a subgroup of $G$ ([[grp.cosets.product-is-subgroup]]). Its order is

$$|ST| = \frac{|S| \cdot |T|}{|S \cap T|}$$

by [[grp.cosets.product-formula]]. Here $|S|$ and $|T|$ are powers of $p$, and $|S \cap T|$ divides $|T|$ ([[grp.cosets.lagrange]]), so it is a power of $p$ too. The quotient is a whole number of the form $p^a p^b / p^c$, a power of $p$. So $ST$ is a $p$-subgroup of $G$, and it contains $S$, since $s = se$. As $S$ is contained in no larger $p$-subgroup, $ST = S$. Therefore $T \subseteq ST = S$.

*Part 2.* Let $x \in N$ have order $p^k$. Then $\langle x \rangle$ is a $p$-subgroup of $G$ contained in $N$, so $\langle x \rangle \le S$ by part 1, and $x \in S$.

*Part 3.* Suppose, for a contradiction, that $p$ divides $[N : S]$. Since $S$ is normal in $N$, the quotient group $N/S$ exists ([[grp.cosets.quotient-group]]) and has order $[N : S]$. By Cauchy's theorem ([[grp.actions.cauchy]]) it has an element of order $p$, which generates a subgroup $C$ of $N/S$ of order $p$. By the correspondence theorem ([[grp.homs.correspondence]]) the set $K = \lbrace x \in N : xS \in C \rbrace$ is a subgroup of $N$ containing $S$, with $K/S = C$. So $|K| = |K/S| \cdot |S| = p\,|S|$, a power of $p$. Then $K$ is a $p$-subgroup of $G$ that properly contains $S$, which contradicts the maximality of $S$. So $p \nmid [N : S]$.

*Part 4.* Let $R$ be a Sylow $p$-subgroup of $G$ with $R \le N$. By part 1, $R \le S$; and $R$ is contained in no larger $p$-subgroup, so $R = S$. For the group $N$: $S$ is a $p$-subgroup of $N$, and any $p$-subgroup of $N$ containing $S$ is a $p$-subgroup of $G$ containing $S$, so it is $S$; thus $S$ is a Sylow $p$-subgroup of $N$. If $R$ is any Sylow $p$-subgroup of $N$, then $R$ is a $p$-subgroup of $G$ inside $N$, so $R \le S$ by part 1, and $R = S$ because $R$ is contained in no larger $p$-subgroup of $N$. $\blacksquare$

*Uses.* [[grp.cosets.product-is-subgroup]], [[grp.cosets.product-formula]], [[grp.cosets.lagrange]], [[grp.cosets.quotient-group]], [[grp.actions.cauchy]], [[grp.homs.correspondence]]. Not [[grp.sylow.existence]], and no Sylow theorem.
*Packaging.* Parts 1, 2 and 4 direct; part 3 by contradiction.

<!-- unit: kind=proof id=grp.sylow.normaliser-p-elements.proof-no-p-part-in-the-quotient of=grp.sylow.normaliser-p-elements check=attacked -->
**Proof B of the lemma: the quotient $N/S$ has order prime to $p$, so a $p$-subgroup has no image in it.**

*Idea.* Prove part 3 first. Then a $p$-subgroup of $N$ maps into $N/S$ onto a subgroup whose order divides both a power of $p$ and a number prime to $p$.

*Part 3* is proved exactly as in Proof A, with Cauchy's theorem and the correspondence theorem; that argument does not use parts 1 or 2.

*Part 1.* Let $T \le N$ be a $p$-subgroup and let $\pi : N \to N/S$ be the quotient map, $\pi(x) = xS$. The restriction of $\pi$ to $T$ is a homomorphism with kernel $T \cap S$, so by the first isomorphism theorem ([[grp.homs.first-isomorphism]]) the image $\pi(T)$ has order $|T| / |T \cap S|$, which divides $|T|$ and so is a power of $p$. Also $\pi(T)$ is a subgroup of $N/S$, so its order divides $|N/S| = [N : S]$ ([[grp.cosets.lagrange]]), which is prime to $p$ by part 3. A power of $p$ that divides a number prime to $p$ is $1$. So $\pi(T)$ is trivial, which says $T \le \ker \pi = S$.

*Parts 2 and 4* follow from part 1 as in Proof A. $\blacksquare$

*Uses.* [[grp.actions.cauchy]], [[grp.homs.correspondence]], [[grp.homs.first-isomorphism]], [[grp.cosets.lagrange]], [[grp.cosets.quotient-group]].
*Packaging.* Part 3 by contradiction; part 1 direct, by two divisibilities.

**Comparing the two proofs of the lemma.** They share part 3. For part 1, Proof A multiplies $T$ into $S$ and uses maximality a second time; it needs the product formula but no quotient. For part 1, Proof B uses maximality only through part 3, and then only arithmetic: the image of $T$ has order dividing two coprime numbers. (Part 4 uses maximality again in both proofs.) Proof A is the argument of the first lesson of the cluster that a normal maximal $p$-subgroup contains every $p$-subgroup, applied to the group $N$, in which $S$ is normal. The idea of Proof A's part 1, to multiply $T$ into $S$, survives in infinite groups, where there are no orders to compare: the count of $|ST|$ is replaced there by an argument on elements (Exercise 19, step 1). Proof B's part 1 has no such replacement, since it rests on the order of $N/S$.

<!-- unit: kind=proof id=grp.sylow.conjugacy.proof-fixed-point-among-conjugates of=grp.sylow.conjugacy check=attacked -->
**Proof A of the conjugacy theorem: a $p$-subgroup acting on the conjugates of $S$ leaves one in place.**

*Idea.* Let $\Omega$ be the set of conjugates of $S$. When $S$ acts on $\Omega$ by conjugation it leaves only itself in place, so $|\Omega| \equiv 1 \pmod p$. When another $p$-subgroup $T$ acts on $\Omega$, the number it leaves in place is also $1$ modulo $p$, so it is not $0$; and to be left in place by $T$ is to contain $T$.

Fix a Sylow $p$-subgroup $S$ and let

$$\Omega = \lbrace gSg^{-1} : g \in G \rbrace ,$$

a finite set. By (F2) every member of $\Omega$ is a Sylow $p$-subgroup of $G$.

*Step 1: any $p$-subgroup acts on $\Omega$.* Let $T$ be a $p$-subgroup of $G$. For $t \in T$ and $R = gSg^{-1} \in \Omega$ put $t \cdot R = tRt^{-1} = (tg)S(tg)^{-1}$, again a member of $\Omega$. This is an action: $eRe^{-1} = R$ and $(tt')R(tt')^{-1} = t\,(t'Rt'^{-1})\,t^{-1}$.

*Step 2: the fixed points.* A member $R$ of $\Omega$ is fixed by $T$ exactly when $tRt^{-1} = R$ for all $t \in T$, that is, when $T \le N_G(R)$. If $T \le N_G(R)$ then $T \le R$, by part 1 of the lemma [[grp.sylow.normaliser-p-elements]] applied to the Sylow $p$-subgroup $R$. Conversely, if $T \le R$ then $T \le N_G(R)$, because $R \le N_G(R)$. So the set of fixed points is

$$\operatorname{Fix}_T(\Omega) = \lbrace R \in \Omega : T \le R \rbrace .$$

*Step 3: counting modulo $p$.* $T$ is a group of order a power of $p$ acting on the finite set $\Omega$, so $|\operatorname{Fix}_T(\Omega)| \equiv |\Omega| \pmod p$ by [[grp.actions.fixed-point-congruence]]. (If $T$ is trivial every point is fixed and the two sides are equal.)

*Step 4: take $T = S$.* By step 2, $\operatorname{Fix}_S(\Omega) = \lbrace R \in \Omega : S \le R \rbrace$. Each $R \in \Omega$ is a $p$-subgroup and $S$ is contained in no larger $p$-subgroup, so $S \le R$ forces $R = S$; and $S = eSe^{-1}$ is in $\Omega$. So $S$ fixes exactly one point, and by step 3

$$|\Omega| \equiv 1 \pmod p .$$

*Step 5: any $p$-subgroup $T$.* By steps 3 and 4, $|\operatorname{Fix}_T(\Omega)| \equiv |\Omega| \equiv 1 \pmod p$. So the number of fixed points is not $0$: there is $R = gSg^{-1} \in \Omega$ with $T \le R$.

*Step 6: $T$ a Sylow $p$-subgroup.* Now let $T$ be a Sylow $p$-subgroup. By step 5, $T \le gSg^{-1}$ for some $g$, and $gSg^{-1}$ is a $p$-subgroup. Since $T$ is contained in no larger $p$-subgroup, $T = gSg^{-1}$. $\blacksquare$

Two things have been proved on the way and are used again below: $|\Omega| \equiv 1 \pmod p$ (step 4, which needs no second Sylow subgroup), and every $p$-subgroup of $G$ lies in a conjugate of $S$ (step 5).

*Uses.* [[grp.sylow.normaliser-p-elements]], [[grp.actions.fixed-point-congruence]], (F2). Not [[grp.sylow.existence]].
*Packaging.* Direct. The same argument is often set out as a contradiction: if a Sylow $p$-subgroup $T$ were not in $\Omega$ it would lie in no member of $\Omega$ (lying in one, it would equal it), so by step 2 it would fix nothing and $|\Omega| \equiv 0$, against $|\Omega| \equiv 1$ from the action of $S$. That is the same idea, not a second proof.

<!-- unit: kind=proof id=grp.sylow.conjugacy.proof-fixed-coset of=grp.sylow.conjugacy check=attacked -->
**Proof B of the conjugacy theorem: a $p$-subgroup acting on the cosets of a subgroup of order $p^n$ fixes a coset.**

*Idea.* The existence theorem gives a subgroup $P$ of order $p^n$. It has $m$ cosets, and $p \nmid m$. A $p$-subgroup $H$ acting on these cosets by left multiplication must fix one, and $H$ fixes the coset $gP$ exactly when $H \le gPg^{-1}$.

This proof uses the existence theorem of the previous lesson. By [[grp.sylow.existence]] there is a subgroup $P \le G$ of order $p^n$. Let $X$ be the set of left cosets of $P$ in $G$; then $|X| = [G : P] = m$ ([[grp.cosets.lagrange]]).

Let $H$ be any $p$-subgroup of $G$, and let $H$ act on $X$ by $h \cdot gP = hgP$; this is the action of $G$ on the cosets of $P$ ([[grp.actions.coset-action]]) with only the elements of $H$ acting. By [[grp.actions.fixed-point-congruence]] the number of cosets fixed by $H$ is congruent to $m$ modulo $p$. As $p \nmid m$, that number is not $0$: some coset $gP$ is fixed by $H$. For $h \in H$,

$$hgP = gP \iff g^{-1}hg \in P \iff h \in gPg^{-1} ,$$

the first step being the criterion for two left cosets to be equal. So $H \le gPg^{-1}$. This shows:

$$\text{every } p\text{-subgroup of } G \text{ lies in a conjugate of } P . \qquad (\ast)$$

Now let $S$ and $T$ be Sylow $p$-subgroups of $G$. By $(\ast)$, $S \le gPg^{-1}$ for some $g$. The subgroup $gPg^{-1}$ has order $p^n$, so it is a $p$-subgroup, and $S$ is contained in no larger $p$-subgroup; hence $S = gPg^{-1}$. In the same way $T = hPh^{-1}$ for some $h$. Then $P = g^{-1}Sg$ and

$$T = h\,g^{-1}Sg\,h^{-1} = (hg^{-1})\,S\,(hg^{-1})^{-1} . \qquad \blacksquare$$

*Uses.* [[grp.sylow.existence]], [[grp.actions.coset-action]], [[grp.actions.fixed-point-congruence]], [[grp.cosets.lagrange]]. Not the lemma, and not Cauchy's theorem beyond what the existence theorem itself used.
*Packaging.* Direct.

**Comparing the two proofs of conjugacy.** They are different ideas: Proof A lets a $p$-subgroup act on subgroups by conjugation, Proof B lets it act on cosets by multiplication.

- *What each uses.* Proof A needs the lemma, and through it Cauchy's theorem, but not the existence of a subgroup of order $p^n$. Proof B needs exactly that existence, and nothing about normalisers.
- *What each shows on the way.* Proof A shows that the number of conjugates of $S$ is $1$ modulo $p$, which becomes the congruence for $n_p$, and from it the order of $S$ (below). Proof B shows at once that every Sylow $p$-subgroup is a conjugate of $P$ and so has order $p^n$; it says nothing about how many there are.
- *Same idea elsewhere.* In the previous lesson, a subgroup $H$ acting on the cosets of $P$ has an orbit of size prime to $p$, and the stabiliser $H \cap gPg^{-1}$ of a point of it has the full $p$-power order of $H$. Proof B is that argument for a $p$-group $H$: an orbit of a $p$-group of size prime to $p$ is a single point, and the stabiliser is then all of $H$. One idea in two packagings.
- *Which generalises.* The argument of Proof A works in any group, finite or not, in which a maximal $p$-subgroup has finitely many conjugates, once two of its steps are rewritten (Exercise 19): the lemma's part 1 is proved on elements instead of by counting $|ST|$, and the fixed-point congruence is applied to the finite image of the acting $p$-subgroup in the permutations of $\Omega$. Proof B, run with any subgroup $H$ in place of a $p$-subgroup, is the descent of the previous lesson.

<!-- unit: kind=proof id=grp.sylow.counting.proof-orbit-stabiliser-on-sylows of=grp.sylow.counting check=attacked -->
**Proof A of the counting theorem: $G$ and then $S$ acting on the set of Sylow subgroups.**

*Idea.* The number $n_p$ is the size of one orbit of $G$, hence an index. The same set with only $S$ acting has exactly one fixed point, hence $n_p \equiv 1$.

*Part 1.* $G$ acts on $\operatorname{Syl}_p(G)$ by $g \cdot R = gRg^{-1}$: the conjugate is a Sylow $p$-subgroup by (F2), and the two axioms hold as in step 1 of Proof A of [[grp.sylow.conjugacy]]. By the conjugacy theorem the orbit of $S$ is all of $\operatorname{Syl}_p(G)$. The stabiliser of $S$ is $\lbrace g \in G : gSg^{-1} = S \rbrace = N_G(S)$. By the orbit–stabiliser theorem ([[grp.actions.orbit-stabiliser]]),

$$n_p = |\operatorname{Syl}_p(G)| = [G : N_G(S)] ,$$

and this divides $|G|$ because $|G| = [G : N_G(S)] \cdot |N_G(S)|$.

*Part 2.* Let only the elements of $S$ act. A Sylow $p$-subgroup $R$ is fixed by $S$ exactly when $S \le N_G(R)$. Then $S \le R$ by part 1 of the lemma [[grp.sylow.normaliser-p-elements]], and so $S = R$, because $S$ is contained in no larger $p$-subgroup. Conversely $S$ is fixed by $S$. So $S$ has exactly one fixed point on $\operatorname{Syl}_p(G)$, and [[grp.actions.fixed-point-congruence]] gives $n_p \equiv 1 \pmod p$. Nothing in this part used that the action of $G$ is transitive.

*Part 3.* Since $S \le N_G(S) \le G$, the index is multiplicative ([[grp.cosets.index-multiplicative]]):

$$[G : S] = [G : N_G(S)] \cdot [N_G(S) : S] = n_p \cdot [N_G(S) : S] ,$$

using part 1. By [[grp.sylow.maximal-has-full-order]], $|S| = p^n$, so $[G : S] = p^n m / p^n = m$, and $n_p$ divides $m$. That theorem is proved below, and its Proof A does not use the counting theorem, so this forward reference makes no circle. $\blacksquare$

*Uses.* [[grp.sylow.conjugacy]] (part 1), [[grp.sylow.normaliser-p-elements]] (part 2), [[grp.actions.orbit-stabiliser]], [[grp.actions.fixed-point-congruence]], [[grp.cosets.index-multiplicative]], [[grp.sylow.maximal-has-full-order]] (part 3, for $[G:S] = m$).
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.sylow.counting.proof-fixed-cosets-of-the-sylow of=grp.sylow.counting check=attacked -->
**Proof B of part 2 of the counting theorem: $S$ acting on its own cosets.**

*Idea.* Let $S$ act on the left cosets of $S$. The cosets it fixes are those inside $N_G(S)$, so $[N_G(S):S] \equiv [G:S] \pmod p$; divide by $[N_G(S):S]$, which is prime to $p$.

Write $N = N_G(S)$. Let $S$ act on the set $X$ of left cosets of $S$ in $G$ by $s \cdot gS = sgS$. For $g \in G$,

$$sgS = gS \text{ for all } s \in S \iff g^{-1}sg \in S \text{ for all } s \in S \iff g^{-1}Sg \le S \iff g^{-1}Sg = S \iff g \in N .$$

The third step holds because $g^{-1}Sg$ and $S$ are finite of the same order; the last because $g^{-1} \in N$ exactly when $g \in N$, as $N$ is a subgroup. So the fixed cosets are the cosets $gS$ with $g \in N$, which are the left cosets of $S$ in $N$: there are $[N : S]$ of them. By [[grp.actions.fixed-point-congruence]],

$$[N : S] \equiv [G : S] \pmod p .$$

By part 1 of the theorem and [[grp.cosets.index-multiplicative]], $[G : S] = n_p\,[N : S]$. So $p$ divides $(n_p - 1)\,[N : S]$. By part 3 of the lemma [[grp.sylow.normaliser-p-elements]], $p \nmid [N : S]$; as $p$ is prime, $p$ divides $n_p - 1$. $\blacksquare$

*Uses.* [[grp.actions.coset-action]], [[grp.actions.fixed-point-congruence]], [[grp.sylow.normaliser-p-elements]] (part 3), [[grp.sylow.conjugacy]] (through part 1 of the theorem), [[grp.cosets.index-multiplicative]].
*Packaging.* Direct.

**Comparing the two proofs of the congruence.** Proof A acts on subgroups and uses part 1 of the lemma; it does not need conjugacy, and it is the argument that gives the finer congruence modulo a higher power $p^j$ ([[grp.sylow.counting-mod-higher-power]]). Proof B acts on cosets and uses part 3 of the lemma; it needs conjugacy to turn $[G:N]$ into $n_p$, but its middle step, $[N_G(H) : H] \equiv [G : H] \pmod p$, holds for every $p$-subgroup $H$ whether maximal or not, and that general congruence is a tool of its own (Exercise 14). A third proof, with a different idea, carries one step further the count of the subsets of size $p^n$ under translation, from the first proof of existence in the previous lesson: that count gives the number of subgroups of order $p^n$ modulo $p$ without mentioning normalisers. It is not written out here.

<!-- unit: kind=proof id=grp.sylow.maximal-has-full-order.proof-index-factorisation of=grp.sylow.maximal-has-full-order check=attacked -->
**Proof A that a maximal $p$-subgroup has order $p^n$: factorise the index.**

*Idea.* $[G : S] = [G : N_G(S)] \cdot [N_G(S) : S]$. The first factor is the number of conjugates of $S$, which is $1$ modulo $p$. The second is prime to $p$ by the lemma. So $p$ does not divide $[G:S]$, and all of $p^n$ must sit in $|S|$.

Let $S$ be a Sylow $p$-subgroup of $G$ and write $N = N_G(S)$. Let $\Omega$ be the set of conjugates of $S$. The group $G$ acts on $\Omega$ by conjugation, with a single orbit by the definition of $\Omega$, and the stabiliser of $S$ is $N$. So $|\Omega| = [G : N]$ by [[grp.actions.orbit-stabiliser]]. By step 4 of Proof A of [[grp.sylow.conjugacy]], in which $S$ acts on $\Omega$ and fixes only itself, $|\Omega| \equiv 1 \pmod p$. So $p \nmid [G : N]$. By part 3 of the lemma [[grp.sylow.normaliser-p-elements]], $p \nmid [N : S]$. Since $p$ is prime and divides neither factor, it does not divide the product

$$[G : S] = [G : N] \cdot [N : S]$$

([[grp.cosets.index-multiplicative]]). Now $|S| = p^k$ for some $k$, and $p^n m = |G| = |S| \cdot [G : S] = p^k \cdot [G:S]$ with $p \nmid m$ and $p \nmid [G : S]$. Comparing the powers of $p$ on the two sides gives $k = n$. So $|S| = p^n$. $\blacksquare$

*Uses.* [[grp.sylow.normaliser-p-elements]], step 4 of [[grp.sylow.conjugacy.proof-fixed-point-among-conjugates]] (which uses the lemma, applied through step 2 to the members of $\Omega$, which are Sylow $p$-subgroups by (F2), and [[grp.actions.fixed-point-congruence]]), (F2), [[grp.actions.orbit-stabiliser]], [[grp.cosets.index-multiplicative]]. Not [[grp.sylow.existence]], and not the conjugacy theorem itself: only the conjugates of the one subgroup $S$ appear.
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.sylow.maximal-has-full-order.proof-conjugate-to-one-of-full-order of=grp.sylow.maximal-has-full-order check=attacked -->
**Proof B that a maximal $p$-subgroup has order $p^n$: it is a conjugate of one that has.**

*Idea.* The existence theorem gives one subgroup of order $p^n$, and the fixed-coset argument puts every $p$-subgroup inside a conjugate of it.

This proof uses the existence theorem of the previous lesson. Let $P$ be a subgroup of order $p^n$ ([[grp.sylow.existence]]) and let $S$ be a Sylow $p$-subgroup of $G$. By statement $(\ast)$ in Proof B of [[grp.sylow.conjugacy]], $S \le gPg^{-1}$ for some $g \in G$. The subgroup $gPg^{-1}$ is a $p$-subgroup, and $S$ is contained in no larger one, so $S = gPg^{-1}$ and $|S| = |P| = p^n$. $\blacksquare$

*Uses.* [[grp.sylow.existence]], [[grp.sylow.conjugacy.proof-fixed-coset]].
*Packaging.* Direct.

**Comparing the two.** Proof B is two lines once a subgroup of order $p^n$ is known to exist, and it cannot be used to prove that. Proof A assumes no such subgroup, so it can be turned round into a proof of existence, which is the next unit. Proof A also shows why the order is full: the index of $S$ splits into a factor that counts conjugates and a factor that the maximality of $S$ keeps prime to $p$.

<!-- unit: kind=proof id=grp.sylow.existence.proof-maximal-subgroup-index of=grp.sylow.existence check=attacked -->
**A fourth proof of the existence theorem: a $p$-subgroup of largest order has index prime to $p$.**

*Idea.* A maximal $p$-subgroup exists for free. Proof A above shows its order is $p^n$.

The statement to prove is [[grp.sylow.existence]]: a finite group $G$ of order $p^n m$ with $p \nmid m$ has a subgroup of order $p^n$. The set of $p$-subgroups of $G$ is finite and not empty, since it contains $\lbrace e \rbrace$. Choose a $p$-subgroup $S$ of largest order. A $p$-subgroup that properly contained $S$ would have larger order, so there is none: $S$ is a Sylow $p$-subgroup in the sense of formulation (A). By [[grp.sylow.maximal-has-full-order.proof-index-factorisation]], $|S| = p^n$. $\blacksquare$

No circle: that proof uses the lemma (Cauchy's theorem, the product formula, the correspondence theorem), the fact (F2) that a conjugate of a maximal $p$-subgroup is one, the fixed-point congruence and the orbit–stabiliser theorem. None of these rests on the existence theorem: (F2) is proved at the head of the lesson from the definition, and Cauchy's theorem is proved in [[grp.actions.cauchy]] by counting tuples.

*Uses.* [[grp.sylow.maximal-has-full-order.proof-index-factorisation]], and through it [[grp.actions.cauchy]], (F2), [[grp.actions.fixed-point-congruence]], [[grp.actions.orbit-stabiliser]].
*Packaging.* Direct: an extremal choice, then a computation of an index.

**Against the three proofs of the previous lesson.** Those construct a subgroup of order $p^n$: as the stabiliser of a subset under translation, by induction through a centraliser or a central quotient, or by descent from a larger group in which one is visible. This proof constructs nothing: it takes any $p$-subgroup that cannot be enlarged and shows by counting that $p$ no longer divides its index. It needs Cauchy's theorem for the group $N_G(S)/S$, which the translation proof does not. Exercise 14 turns the same counting into a construction: a $p$-subgroup whose index is divisible by $p$ can always be enlarged by a factor of exactly $p$.

<!-- unit: kind=proof id=grp.sylow.containment.proof-enlarge-then-conjugate of=grp.sylow.containment check=attacked -->
**Proof A of the containment theorem: enlarge $T$ to a Sylow subgroup and conjugate.**

*Idea.* $T$ lies in some Sylow $p$-subgroup, and that one is a conjugate of $S$.

By (F1), $T \le R$ for some Sylow $p$-subgroup $R$ of $G$. By [[grp.sylow.conjugacy]], $R = gSg^{-1}$ for some $g \in G$. So $T \le gSg^{-1}$. $\blacksquare$

*Uses.* (F1), [[grp.sylow.conjugacy]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.sylow.containment.proof-fixed-coset of=grp.sylow.containment check=attacked -->
**Proof B of the containment theorem: $T$ fixes a coset of $S$.**

*Idea.* $S$ has index prime to $p$, so the $p$-group $T$ fixes one of its cosets.

By [[grp.sylow.maximal-has-full-order]], $[G : S] = m$ is prime to $p$. Let $T$ act on the left cosets of $S$ by left multiplication. By [[grp.actions.fixed-point-congruence]] the number of fixed cosets is congruent to $m$ modulo $p$, so it is not $0$. If $gS$ is fixed then $tgS = gS$ for all $t \in T$, that is, $g^{-1}tg \in S$ for all $t \in T$, that is, $T \le gSg^{-1}$. $\blacksquare$

*Uses.* [[grp.sylow.maximal-has-full-order]], [[grp.actions.coset-action]], [[grp.actions.fixed-point-congruence]].
*Packaging.* Direct.

**Comparing the two.** Proof A treats conjugacy as known and adds only (F1). Proof B does not use conjugacy at all; it gives conjugacy back when $T$ is a Sylow $p$-subgroup, and it is Proof B of the conjugacy theorem with $S$ in the place of $P$. Step 5 of Proof A of the conjugacy theorem is a third route, which proves containment before conjugacy and uses neither (F1) nor the order of $S$.

<!-- unit: kind=proof id=grp.sylow.normal-iff-unique.proof-conjugacy of=grp.sylow.normal-iff-unique check=attacked -->
**A second proof that a Sylow subgroup is normal exactly when it is the only one: the conjugacy class is a single subgroup.**

*Idea.* The Sylow $p$-subgroups are the conjugates of $S$. A subgroup is normal when it is its only conjugate.

The statement is [[grp.sylow.normal-iff-unique]]: a Sylow $p$-subgroup $S$ of a finite group $G$ is normal in $G$ if and only if $n_p = 1$, and then $S$ contains every $p$-subgroup and every $p$-element of $G$.

$S$ is normal in $G$ exactly when $gSg^{-1} = S$ for every $g \in G$, that is, when the set of conjugates of $S$ is $\lbrace S \rbrace$. By [[grp.sylow.conjugacy]] together with (F2), the set of conjugates of $S$ is $\operatorname{Syl}_p(G)$. So $S$ is normal exactly when $\operatorname{Syl}_p(G) = \lbrace S \rbrace$, that is, when $n_p = 1$. The same follows from part 1 of [[grp.sylow.counting]]: $n_p = [G : N_G(S)]$ is $1$ exactly when $N_G(S) = G$.

Suppose $S$ is normal, and let $T$ be a $p$-subgroup. By [[grp.sylow.containment]], $T \le gSg^{-1} = S$ for some $g$. A $p$-element $x$ generates a $p$-subgroup $\langle x \rangle$, so $x \in S$. $\blacksquare$

*Uses.* [[grp.sylow.conjugacy]], [[grp.sylow.containment]], (F2).
*Packaging.* Direct; a chain of equivalences.

**Against the proof in the first lesson of the cluster.** That proof uses no Sylow theorem: if $S$ is normal then $ST$ is a $p$-subgroup containing $S$ for every $p$-subgroup $T$, so $T \le S$, and in particular every other Sylow $p$-subgroup equals $S$; conversely every conjugate of $S$ is a Sylow $p$-subgroup, so if there is only one then $S$ is normal. The proof here is shorter but stands on conjugacy. The earlier one is the one that had to come first, since Proof A of the lemma in this lesson is the same multiplication carried out inside $N_G(S)$.

<!-- unit: kind=proof id=grp.sylow.sylow-theorems.proof-assemble of=grp.sylow.sylow-theorems check=attacked -->
**Proof of the collected statement.**

*Idea.* Each part has been proved above; this unit only says where.

Throughout, conjugacy, containment, the counting theorem and the full order are taken with their Proofs A, none of which uses the existence theorem of the previous lesson; their Proofs B of conjugacy and of the full order do use it, and are not needed here.

*Part 1.* By (F1) there is a Sylow $p$-subgroup, and by Proof A of [[grp.sylow.maximal-has-full-order]] it has order $p^n$. That is the fourth proof of existence, [[grp.sylow.existence.proof-maximal-subgroup-index]], and it does not use the existence theorem of the previous lesson. A subgroup of order $p^n$ is a Sylow $p$-subgroup by (F3), and a Sylow $p$-subgroup has order $p^n$ by [[grp.sylow.maximal-has-full-order]].

*Part 2.* Conjugacy is [[grp.sylow.conjugacy]]. A conjugate of a Sylow $p$-subgroup is one by (F2), so $\operatorname{Syl}_p(G)$ is exactly one orbit of $G$ under conjugation, one conjugacy class of subgroups. Containment is (F1) and [[grp.sylow.containment]].

*Part 3* is [[grp.sylow.counting]].

*Part 4* is [[grp.sylow.normal-iff-unique]].

If $n = 0$ all four parts hold with $\operatorname{Syl}_p(G) = \lbrace \lbrace e \rbrace \rbrace$: the only $p$-subgroup is trivial, it is normal, $n_p = 1$, and $1$ divides $m$. $\blacksquare$

*Uses.* (F1), (F2), (F3), [[grp.sylow.existence.proof-maximal-subgroup-index]], [[grp.sylow.maximal-has-full-order]], [[grp.sylow.conjugacy]], [[grp.sylow.containment]], [[grp.sylow.counting]], [[grp.sylow.normal-iff-unique]]. Not the existence theorem of the previous lesson.
*Packaging.* Direct; an assembly.

<!-- unit: kind=proof id=grp.sylow.counting-mod-higher-power.proof-orbits-of-one-sylow of=grp.sylow.counting-mod-higher-power check=attacked -->
**Proof of the congruence modulo a higher power: compute every orbit of $S$, not only the fixed points.**

*Idea.* The stabiliser in $S$ of another Sylow subgroup $R$ is $S \cap N_G(R)$, and the lemma says this is $S \cap R$. So the orbit of $R$ has $[S : S \cap R]$ elements, a power of $p$ that the hypothesis makes a multiple of $p^j$.

*Part 1.* Let $S$ act on $\operatorname{Syl}_p(G)$ by conjugation and let $R$ be a Sylow $p$-subgroup. The stabiliser of $R$ in $S$ is

$$\lbrace s \in S : sRs^{-1} = R \rbrace = S \cap N_G(R) .$$

We show $S \cap N_G(R) = S \cap R$. Since $R \le N_G(R)$, we have $S \cap R \le S \cap N_G(R)$. For the other inclusion, $S \cap N_G(R)$ is a subgroup of $S$, so its order is a power of $p$ ([[grp.cosets.lagrange]]), and it is contained in $N_G(R)$; by part 1 of the lemma [[grp.sylow.normaliser-p-elements]], applied to the Sylow $p$-subgroup $R$, it is contained in $R$. It is also contained in $S$. So $S \cap N_G(R) \le S \cap R$. By [[grp.actions.orbit-stabiliser]] the orbit of $R$ has $[S : S \cap R]$ elements. The orbits partition $\operatorname{Syl}_p(G)$, which gives the formula for $n_p$ as a sum.

*Part 2.* The orbit of $S$ is $\lbrace S \rbrace$, of size $[S : S] = 1$. Let $R \ne S$. The number $[S : S \cap R]$ divides $|S|$, so it is a power of $p$; by hypothesis it is at least $p^j$; a power of $p$ that is at least $p^j$ is a multiple of $p^j$. So every orbit other than $\lbrace S \rbrace$ has size divisible by $p^j$, and

$$n_p = 1 + (\text{a sum of multiples of } p^j) \equiv 1 \pmod{p^j} .$$

For $j = 1$ the hypothesis always holds: if $R \ne S$ then $S \cap R \ne S$, since otherwise $S \le R$ and then $S = R$ by maximality of $S$; so $[S : S \cap R] \ge p$. $\blacksquare$

*Uses.* [[grp.sylow.normaliser-p-elements]], [[grp.actions.orbit-stabiliser]], [[grp.cosets.lagrange]].
*Packaging.* Direct. No second proof with a different idea is known to the writer of this lesson.

## Examples and false neighbours

<!-- unit: kind=example id=grp.sylow.eg-sylow-subgroups-of-s4 check=attacked,script -->
**Example (every statement of the lesson, read off in $S_4$).** The group $S_4$ has order $24 = 2^3 \cdot 3$.

*The Sylow $2$-subgroups.* Label the corners of a square $1, 2, 3, 4$ in the order in which they are met going round. The eight symmetries of the square, written as permutations of the corners, form a subgroup of $S_4$ of order $8$. There are three ways to arrange four labels round a square up to symmetry, and so three such subgroups:

$$\begin{aligned}
D_a &= \lbrace e,\ (1\,2\,3\,4),\ (1\,3)(2\,4),\ (1\,4\,3\,2),\ (1\,3),\ (2\,4),\ (1\,2)(3\,4),\ (1\,4)(2\,3) \rbrace && \text{(order } 1, 2, 3, 4\text{)} \\
D_b &= \lbrace e,\ (1\,2\,4\,3),\ (1\,4)(2\,3),\ (1\,3\,4\,2),\ (1\,4),\ (2\,3),\ (1\,2)(3\,4),\ (1\,3)(2\,4) \rbrace && \text{(order } 1, 2, 4, 3\text{)} \\
D_c &= \lbrace e,\ (1\,3\,2\,4),\ (1\,2)(3\,4),\ (1\,4\,2\,3),\ (1\,2),\ (3\,4),\ (1\,3)(2\,4),\ (1\,4)(2\,3) \rbrace && \text{(order } 1, 3, 2, 4\text{)}
\end{aligned}$$

Each has order $8 = 2^3$, so each is a Sylow $2$-subgroup by (F3). The counting theorem says $n_2$ divides $3$ and is odd, so $n_2$ is $1$ or $3$; three have been found, so $n_2 = 3$ and these are all. Then $[S_4 : N(D_a)] = 3$ gives $|N(D_a)| = 8$: the subgroup $D_a$ is its own normaliser, and $[N(D_a) : D_a] = 1$ is prime to $2$ as the lemma requires.

Any two of the three meet in the same subgroup $V = \lbrace e, (1\,2)(3\,4), (1\,3)(2\,4), (1\,4)(2\,3) \rbrace$, of index $2$ in each. Let $D_a$ act on the three by conjugation. By part 1 of [[grp.sylow.counting-mod-higher-power]] the orbit of $D_b$ has $[D_a : D_a \cap D_b] = 2$ elements, so the orbits are $\lbrace D_a \rbrace$ and $\lbrace D_b, D_c \rbrace$: $3 = 1 + 2$. Here $n_2 = 3$ is $1$ modulo $2$ but not modulo $4$, although $4$ divides $|D_a|$; the hypothesis of part 2 of that theorem fails for $j = 2$.

*The Sylow $3$-subgroups.* The eight $3$-cycles lie two to a subgroup of order $3$, so there are four subgroups of order $3$: $Q_4 = \langle (1\,2\,3) \rangle$, $Q_3 = \langle (1\,2\,4) \rangle$, $Q_2 = \langle (1\,3\,4) \rangle$, $Q_1 = \langle (2\,3\,4) \rangle$, where $Q_i$ fixes the point $i$. So $n_3 = 4$, which is $1$ modulo $3$ and divides $8$. The normaliser of $Q_4$ has order $24/4 = 6$; it is the set of permutations fixing the point $4$, a copy of $S_3$, since $gQ_4g^{-1} = Q_{g(4)}$. The index $[N(Q_4) : Q_4] = 2$ is prime to $3$. With $Q_4$ acting by conjugation the orbits are $\lbrace Q_4 \rbrace$ and $\lbrace Q_1, Q_2, Q_3 \rbrace$: $4 = 1 + 3$.

*One prime acting on the Sylow subgroups of the other.* $D_a$ acts on the four subgroups $Q_i$ as it acts on the four points, transitively: one orbit of size $4$ and no fixed point, in agreement with $4 \equiv 0 \pmod 2$. $Q_4$ acts on $D_a, D_b, D_c$ with one orbit of size $3$ and no fixed point, in agreement with $3 \equiv 0 \pmod 3$. A $p$-subgroup need not fix any Sylow subgroup for a different prime.

*Fixed cosets (Proof B).* $D_a$ has three left cosets in $S_4$. A $2$-subgroup $H$ fixes the coset $gD_a$ exactly when $H \le gD_ag^{-1}$, and because $N(D_a) = D_a$ the three cosets correspond one to one to the three conjugates. So the number of cosets fixed by $H$ is the number of Sylow $2$-subgroups containing $H$:

| $H$ | lies in | fixed cosets |
|---|---|---|
| $\langle (1\,2) \rangle$ | $D_c$ only | $1$ |
| $\langle (1\,2\,3\,4) \rangle$ | $D_a$ only | $1$ |
| $\langle (1\,2)(3\,4) \rangle$ | all three | $3$ |
| $V$ | all three | $3$ |
| $D_a$ | $D_a$ only | $1$ |

Each count is odd, as the fixed-point congruence demands of a $2$-group acting on $3$ points, and each $H$ lies in at least one Sylow $2$-subgroup, which is [[grp.sylow.containment]].

<!-- unit: kind=example id=grp.sylow.eg-order-twenty check=attacked,script -->
**Example (what the counting theorem allows in order $20$, and what happens).** Let $|G| = 20 = 2^2 \cdot 5$. By [[grp.sylow.counting]], $n_5$ divides $4$ and is $1$ modulo $5$: of the divisors $1, 2, 4$ only $1$ qualifies, so $n_5 = 1$ and the Sylow $5$-subgroup is normal in every group of order $20$. And $n_2$ divides $5$ and is odd, so $n_2$ is $1$ or $5$. Three groups of order $20$ show what can happen.

- The cyclic group $C_{20}$: $n_2 = 1$.
- The dihedral group $D_{10}$, with rotation $r$ of order $10$ and a reflection $s$: $n_2 = 5$. The Sylow $2$-subgroups are $\lbrace e, r^5, sr^i, sr^{i+5} \rbrace$ for $i = 0, \dots, 4$. Any two of them meet in the centre $\lbrace e, r^5 \rbrace$, of index $2$. One of them acting on all five by conjugation has orbits of sizes $1, 2, 2$.
- The group of maps $x \mapsto ax + b$ of the integers modulo $5$ with $a \ne 0$ ([[grp.zoo.f20]]): $n_2 = 5$. The Sylow $2$-subgroups are cyclic of order $4$, the stabilisers of the five points, and any two meet only in $e$. One of them acting on all five has orbits of sizes $1, 4$.

So both allowed values of $n_2$ occur. In the third group the hypothesis of part 2 of [[grp.sylow.counting-mod-higher-power]] holds with $j = 2$, and indeed $5 \equiv 1 \pmod 4$. In $D_{10}$ it fails, and $5 \equiv 1 \pmod 4$ all the same: $1 + 2 + 2$.

<!-- unit: kind=example id=grp.sylow.eg-higher-power-congruence check=attacked,script -->
**Example (the congruence modulo $p^2$ at work).**

- $A_5$, $p = 2$. For each set $Y$ of four of the points $1, \dots, 5$ the identity and the three products of two disjoint transpositions on $Y$ form a subgroup of order $4$, a Sylow $2$-subgroup of $A_5$ since $60 = 4 \cdot 15$. These five subgroups are permuted among themselves by conjugation, so by conjugacy they are all the Sylow $2$-subgroups: $n_2 = 5$. A non-identity element of one of them moves exactly the four points of its $Y$, so two different ones meet only in $e$, with index $4 = 2^2$. Part 2 of the theorem with $j = 2$ predicts $n_2 \equiv 1 \pmod 4$, and $5 = 1 + 4$.
- $A_6$, $p = 3$. The order is $360 = 8 \cdot 9 \cdot 5$. The subgroup $\langle (1\,2\,3), (4\,5\,6) \rangle$ has order $9$, so it is a Sylow $3$-subgroup. Its orbits on the six points are the two triples of the splitting $\lbrace 1, 2, 3 \rbrace, \lbrace 4, 5, 6 \rbrace$, and it is generated by a $3$-cycle on each triple. Each conjugate is obtained in the same way from another splitting of the six points into two triples, and by conjugacy every Sylow $3$-subgroup is such a conjugate. There are $\binom{6}{3}/2 = 10$ splittings, and each of them arises from an element of $A_6$: a permutation carrying the first splitting to another one can be made even, if it is odd, by applying $(1\,2)$ first, which preserves the first splitting. So $n_3 = 10$. Each non-identity element of such a subgroup has as its orbits of size $3$ one or both triples of the splitting, and two different splittings have no triple in common, so two different Sylow $3$-subgroups meet only in $e$, with index $9 = 3^2$. The theorem predicts $n_3 \equiv 1 \pmod 9$, and $10 = 1 + 9$.
- $S_4$, $p = 2$. Two Sylow $2$-subgroups meet with index $2$, the hypothesis fails for $j = 2$, and $n_2 = 3$ is not $1$ modulo $4$.

<!-- unit: kind=false-statement id=grp.sylow.false-same-order-means-conjugate check=attacked,script -->
**False: "two $p$-subgroups of the same order are conjugate" (maximality dropped from the conjugacy theorem).**

*Why it is tempting.* The conjugacy theorem is often remembered as "subgroups of order $p^n$ are conjugate", and conjugate subgroups always have the same order.

*Witness.* The smallest is $V_4$, of order $4$: it has three subgroups of order $2$, each normal because the group is abelian, so none is conjugate to another. Here $p = 2$ and the full power is $4$. A witness in which the group is not abelian and the two subgroups are even isomorphic: in $S_4$ the subgroups $V = \lbrace e, (1\,2)(3\,4), (1\,3)(2\,4), (1\,4)(2\,3) \rbrace$ and $W = \lbrace e, (1\,2), (3\,4), (1\,2)(3\,4) \rbrace$ both have order $4$ and both are copies of $V_4$. $V$ is normal in $S_4$, so its only conjugate is itself; $W$ has three conjugates and $V$ is not one of them.

*Where the argument fails.* In step 2 of Proof A, which needs the lemma for the members of $\Omega$: a $p$-subgroup that normalises $R$ lies in $R$ only when $R$ is a maximal $p$-subgroup. In Proof B the cosets of a subgroup $P$ of order less than $p^n$ number $[G:P]$, which is divisible by $p$, so nothing forces a fixed coset.

<!-- unit: kind=false-statement id=grp.sylow.false-conjugate-count-of-any-p-subgroup check=attacked,script -->
**False: "the number of conjugates of a $p$-subgroup is $1$ modulo $p$" (maximality dropped from the counting theorem).**

*Why it is tempting.* For a Sylow $p$-subgroup the number of conjugates is $n_p$. And the number of *all* subgroups of a given $p$-power order in a $p$-group is $1$ modulo $p$ ([[grp.pgroups.counting-subgroups]]), which sounds like the same statement.

*Witness.* In $D_4$, of order $8$, the subgroup generated by one reflection has exactly $2$ conjugates, and $2 \not\equiv 1 \pmod 2$. No group of smaller order will do: a $p$-subgroup with a number of conjugates other than $1$ is not normal, so the group is not abelian; the only non-abelian group of order less than $8$ is $S_3$ ([[grp.classification.order-up-to-7]]), and in $S_3$ every non-trivial $p$-subgroup has prime order $2$ or $3$, the full power of that prime in $6$, so it is a Sylow subgroup.

*Where the argument fails.* In step 4 of Proof A of the conjugacy theorem. A $p$-subgroup $H$ acting on its own conjugates fixes itself, but it may fix other conjugates too: it fixes $R$ whenever it normalises $R$, and for a subgroup that is not maximal this no longer forces $H \le R$. In $D_4$ the reflection $s$ commutes with $sr^2$, so $\langle s \rangle$ normalises its other conjugate $\langle sr^2 \rangle$ and fixes both points.

<!-- unit: kind=false-statement id=grp.sylow.false-normalising-p-subgroup-lies-inside check=attacked,script -->
**False: "a $p$-subgroup that normalises a $p$-subgroup $R$ lies in $R$, and $p$ does not divide $[N_G(R) : R]$" (maximality dropped from the lemma).**

*Why it is tempting.* It is the lemma with the words "Sylow" left out, and the words are easy to leave out when the lemma is quoted from memory.

*Witness.* The smallest is $C_2$ with $R = \lbrace e \rbrace$ and $T = C_2$: $T$ normalises $R$, $T \not\le R$, and $[N(R) : R] = 2$. A witness with $R$ non-trivial: in $V_4 = \lbrace e, a, b, ab \rbrace$ take $R = \langle a \rangle$ and $T = \langle b \rangle$. The group is abelian, so $T$ normalises $R$; but $T \not\le R$, and $[N(R) : R] = [V_4 : R] = 2$.

*Where the argument fails.* Proof A of the lemma shows correctly that $RT$ is a $p$-subgroup containing $R$. The step "so $RT = R$" is the maximality of $R$. In the witness $RT = V_4$ is a larger $2$-subgroup. In fact $p$ divides $[N_G(R):R]$ for *every* $p$-subgroup $R$ that is not a Sylow $p$-subgroup (Exercise 14).

<!-- unit: kind=false-statement id=grp.sylow.false-converse-of-higher-power-congruence check=attacked,script -->
**False: "if $n_p \equiv 1 \pmod{p^2}$ and $n_p > 1$, then any two different Sylow $p$-subgroups meet in a subgroup of index at least $p^2$ in each."**

*Why it is tempting.* It is the converse of part 2 of [[grp.sylow.counting-mod-higher-power]], and in $A_5$, $A_6$ and the group of maps $x \mapsto ax + b$ modulo $5$ the congruence and the small intersections do come together.

*Witness.* The smallest is $D_5$, of order $10$, with $p = 2$: its five reflections give $n_2 = 5 \equiv 1 \pmod 4$, and two of its Sylow $2$-subgroups, being of order $2$, meet with index $2$. That witness is degenerate: when $|S| = p$ no intersection can have index $p^2$, so the hypothesis of part 2 could not have held. No group of smaller order is a witness. Since $n_p = [G : N_G(S)] \le [G : S]$, every group satisfies $|G| \ge |S| \cdot n_p$. A witness has $n_p > 1$ and $n_p \equiv 1 \pmod{p^2}$, so $n_p \ge p^2 + 1$: for $p = 2$ that gives $|G| \ge 2 \cdot 5 = 10$, and for $p \ge 3$ it gives $|G| \ge 3 \cdot 10 = 30$.

A witness in which the Sylow subgroups are large enough for the hypothesis to have held: $D_{10}$, of order $20$, with $p = 2$. Its Sylow $2$-subgroups have order $4$ and $n_2 = 5 \equiv 1 \pmod 4$, yet any two of them meet in the centre, of index $2$ ([[grp.sylow.eg-order-twenty]]). No smaller group does this: it needs $|S| \ge p^2$ and $n_p \ge p^2 + 1$, so $|G| \ge 4 \cdot 5 = 20$ for $p = 2$ and $|G| \ge 9 \cdot 10 = 90$ for $p \ge 3$.

*For every exponent $j \ge 2$.* The converse of part 2 with $p^j$ in place of $p^2$ fails too: if $n_p \equiv 1 \pmod{p^j}$ and $n_p > 1$, two Sylow $p$-subgroups may still meet with index $p$. Let $q = 2^j + 1$ and $k = 2^{j-1} q$, and let $G = D_k$, of order $2k = 2^j q$ with $q$ odd, with rotation $r$ of order $k$ and a reflection $s$. The rotation $c = r^q$ has order $2^{j-1}$. For each $i$ let $P_i = \langle c, sr^i \rangle$. The reflection $sr^i$ has order $2$ and conjugates $c$ to $c^{-1}$, so $\langle c \rangle$ is normal in $P_i$ and $P_i = \langle c \rangle \cup sr^i \langle c \rangle$, of order $2^j$. Its rotations are the elements of $\langle c \rangle$, and its reflections are the elements $sr^i c^a = sr^{i + aq}$, that is, the reflections $sr^t$ with $t \equiv i \pmod q$. So $P_0, \dots, P_{q-1}$ are $q$ different subgroups of order $2^j$, the full power of $2$ in $|G|$, and each is a Sylow $2$-subgroup by (F3). By [[grp.sylow.counting]], $n_2$ divides $q$; as $q$ of them have been found, $n_2 = q = 2^j + 1 \equiv 1 \pmod{2^j}$. Two different ones share no reflection and both contain $\langle c \rangle$, so they meet in $\langle c \rangle$, of index $2$. For $j = 2$ this is $D_{10}$ again; for $j = 3$ it is $D_{36}$, of order $72$, with $n_2 = 9$.

*Where the argument fails.* The sum $n_p = \sum_R [S : S \cap R]$ can be $1$ modulo $p^2$ without each term after the first being a multiple of $p^2$: in $D_{10}$ it is $1 + 2 + 2$. Exercise 17 gives $1 + 2 + 2 + 4$.

<!-- unit: kind=false-statement id=grp.sylow.false-every-allowed-count-occurs check=attacked,script -->
**False: "every number that divides $m$ and is $1$ modulo $p$ is the number of Sylow $p$-subgroups of some group of order $p^n m$."**

*Why it is tempting.* The counting theorem gives two conditions on $n_p$, and in small orders every value that passes both is taken by some group. Below order $30$ this is so without exception: for each order $6, 10, 12, 14, 18, 20, 21, 22, 24, 26, 28$ and each allowed value greater than $1$, one of the groups $D_k$ of that order, $A_4$, $S_3 \times C_3$, the group of maps $x \mapsto ax + b$ modulo $7$ with $a \in \lbrace 1, 2, 4 \rbrace$, or $S_4$ has that value; for the remaining orders below $30$ the only allowed value is $1$.

*Witness.* Order $30 = 2 \cdot 3 \cdot 5$ and $p = 5$. The divisors of $6$ that are $1$ modulo $5$ are $1$ and $6$. But no group of order $30$ has $n_5 = 6$.

*Proof that $n_5 \ne 6$.* Let $|G| = 30$ and suppose $n_5 = 6$. The Sylow $5$-subgroups have order $5$, and two different subgroups of prime order meet only in $e$. So the six of them contain $6 \cdot 4 = 24$ elements of order $5$. The number $n_3$ divides $10$ and is $1$ modulo $3$, so it is $1$ or $10$. If $n_3 = 10$ there are $10 \cdot 2 = 20$ elements of order $3$, and $24 + 20 > 30$. So $n_3 = 1$: there is a normal subgroup $Q$ of order $3$. Let $P$ be a Sylow $5$-subgroup. Since $Q$ is normal, $QP$ is a subgroup, of order $15$ because $Q \cap P = \lbrace e \rbrace$. Inside the group $QP$ the number of Sylow $5$-subgroups divides $3$ and is $1$ modulo $5$, so it is $1$, and $P$ is normal in $QP$. Hence $QP \le N_G(P)$, so $|N_G(P)| \ge 15$ and $n_5 = [G : N_G(P)] \le 2$, against $n_5 = 6$. $\blacksquare$

The same argument with the two primes exchanged shows that $n_3 = 10$, which the counting theorem also allows, does not occur either. The four groups of order $30$ ([[grp.classification.order-30]]) have $(n_2, n_3, n_5) = (1, 1, 1)$, $(3, 1, 1)$, $(5, 1, 1)$ and $(15, 1, 1)$.

*Where the argument fails.* The counting theorem gives necessary conditions on $n_p$ one prime at a time. The Sylow subgroups for different primes live in one group and have to fit into it together: here the elements of order $5$ leave too little room, and a normal Sylow $3$-subgroup then enlarges the normaliser of $P$.

<!-- unit: kind=false-statement id=grp.sylow.false-prime-power-in-place-of-prime check=attacked,script -->
**False: "the theorems hold with a prime power, or any integer $d > 1$, in place of the prime $p$."**

*Why it is tempting.* The statements make sense for any $d$: write $|G| = d^n m$ with $d^n$ the largest power of $d$ dividing $|G|$ and ask about the subgroups of order $d^n$.

*Witness.* For $d = 4$: the group $D_4$ has order $8 = 4 \cdot 2$, and it has three subgroups of order $4$, one cyclic and two copies of $V_4$. Each is normal, having index $2$, so no two are conjugate; they are not all isomorphic; and their number $3$ is not $1$ modulo $4$. So conjugacy and the congruence both fail. Existence fails as well, for $d = 6$: $A_4$ has order $12 = 6 \cdot 2$ and no subgroup of order $6$ ([[grp.permutations.a4-no-subgroup-of-order-6]]). No group of order less than $8$ is a witness for $d = 4$: a witness has order divisible by $4$ but not a power of $4$, and the orders below $8$ divisible by $4$ are only $4$ itself.

*Where the argument fails.* The fixed-point congruence [[grp.actions.fixed-point-congruence]] is a statement about groups of prime power order: an orbit of such a group has size $1$ or a multiple of $p$. An orbit of a group of order $6$ can have size $2$ or $3$, and then nothing is learnt modulo $6$. For sets of primes in place of one prime, the right hypothesis is solvability ([[grp.solvable.hall-existence]]).

<!-- unit: kind=false-statement id=grp.sylow.false-conjugacy-in-infinite-groups check=attacked -->
**False: "in any group, finite or not, two maximal $p$-subgroups are conjugate" (finiteness dropped).**

In an infinite group a *$p$-subgroup* is a subgroup in which every element has order a power of $p$; for finite subgroups this agrees with the definition above, by Cauchy's theorem and Lagrange's theorem.

*Why it is tempting.* The definition of a maximal $p$-subgroup makes sense in any group, and Proof A never divides by the order of $G$.

*Witness.* The infinite dihedral group ([[grp.zoo.infinite-dihedral]]): the maps of the integers $x \mapsto \varepsilon x + k$ with $\varepsilon = \pm 1$ and $k$ an integer, under composition. The maps with $\varepsilon = 1$ and $k \ne 0$ are translations, of infinite order. The maps $\rho_k : x \mapsto -x + k$ are reflections, of order $2$. The composite $\rho_k \rho_l$ is the translation $x \mapsto x + (k - l)$, of infinite order when $k \ne l$. So a $2$-subgroup contains no translation other than the identity and at most one reflection: the maximal $2$-subgroups are the subgroups $\lbrace e, \rho_k \rbrace$. Conjugating $\rho_k$ by the translation $x \mapsto x + a$ gives $\rho_{k + 2a}$, and conjugating it by $\rho_b$ gives $\rho_{2b - k}$. Both have the same parity of $k$. So $\lbrace e, \rho_0 \rbrace$ and $\lbrace e, \rho_1 \rbrace$ are maximal $2$-subgroups that are not conjugate. There are two conjugacy classes of them, each infinite.

*Where the argument fails.* In step 3 of Proof A. The set $\Omega$ of conjugates of $\lbrace e, \rho_0 \rbrace$ is infinite, and the fixed-point congruence compares two finite numbers. Indeed $\lbrace e, \rho_1 \rbrace$ acts on $\Omega$ with no fixed point, in orbits of size $2$. If a maximal $p$-subgroup has only finitely many conjugates, Proof A goes through in any group once two of its steps are rewritten, the lemma's part 1 on elements and the fixed-point congruence through a finite image (Exercise 19).

## Exercises

<!-- unit: kind=exercise id=x.grp.sylow.conjugacy-and-counting.01 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 1.** The group $D_6$ of the twelve symmetries of a regular hexagon consists of the rotations $r^i$ and the reflections $sr^i$ for $i = 0, \dots, 5$, where $r$ is the rotation through $60^\circ$, $s$ is one reflection, and $srs^{-1} = r^{-1}$.

(a) List the Sylow $2$-subgroups of $D_6$ and give $n_2$.
(b) Find the normaliser of one of them.
(c) Find $n_3$ and the Sylow $3$-subgroups.
(d) Is $n_2 \equiv 1 \pmod 4$?

<details>
<summary>Solution</summary>

**Answer.** (a) $n_2 = 3$; the Sylow $2$-subgroups are $S_i = \lbrace e, r^3, sr^i, sr^{i+3} \rbrace$ for $i = 0, 1, 2$. (b) $N(S_i) = S_i$. (c) $n_3 = 1$; the only Sylow $3$-subgroup is $\lbrace e, r^2, r^4 \rbrace$. (d) No: $n_2 = 3$.

(a) $|D_6| = 12 = 2^2 \cdot 3$, so by [[grp.sylow.maximal-has-full-order]] the Sylow $2$-subgroups are the subgroups of order $4$. The element $r^3$ commutes with $r$, and $s r^3 s^{-1} = r^{-3} = r^3$, so $r^3$ commutes with every element. Each reflection $sr^i$ has order $2$. So $\langle r^3 \rangle$ and $\langle sr^i \rangle$ are subgroups of order $2$ whose elements commute, and their product $S_i = \lbrace e, r^3, sr^i, sr^i r^3 = sr^{i+3} \rbrace$ is a subgroup of order $4$ ([[grp.cosets.product-is-subgroup]]). The exponents are read modulo $6$, and $i = 0, 1, 2$ give three different subgroups. By [[grp.sylow.counting]], $n_2$ divides $3$, so $n_2 \le 3$. Three have been found, so $n_2 = 3$ and there are no others.

(b) By part 1 of [[grp.sylow.counting]], $[D_6 : N(S_i)] = 3$, so $|N(S_i)| = 4$. Since $S_i \le N(S_i)$ and both have order $4$, $N(S_i) = S_i$.

(c) $n_3$ divides $4$ and is $1$ modulo $3$, so it is $1$ or $4$. A Sylow $3$-subgroup has order $3$ and contains two elements of order $3$. The reflections have order $2$; $r$ and $r^5$ have order $6$; $r^3$ has order $2$; so the only elements of order $3$ are $r^2$ and $r^4$. Hence there is one subgroup of order $3$, namely $\lbrace e, r^2, r^4 \rbrace$, and $n_3 = 1$.

(d) $3 \not\equiv 1 \pmod 4$. Two different $S_i$ meet in $\lbrace e, r^3 \rbrace$, of index $2$, so part 2 of [[grp.sylow.counting-mod-higher-power]] gives nothing beyond $n_2 \equiv 1 \pmod 2$.

**Techniques.** [[tech.narrow-the-sylow-count]].

**Where else.** The same two steps, a short list of allowed values and then enough subgroups found by hand to decide, settle the Sylow numbers of every dihedral group ([[grp.zoo.dn]]) and of the groups of order $pq$ ([[grp.sylow.order-pq]]).

</details>

<!-- unit: kind=exercise id=x.grp.sylow.conjugacy-and-counting.02 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 2.** The group $A_5$ has order $60$. Apart from the identity it contains $24$ elements of order $5$ (the $5$-cycles), $20$ of order $3$ (the $3$-cycles) and $15$ of order $2$ (the products of two disjoint transpositions).

(a) Find $n_5$, $n_3$ and $n_2$, and the order of the normaliser of a Sylow $p$-subgroup for each of the three primes.
(b) A Sylow $5$-subgroup $P$ acts by conjugation on $\operatorname{Syl}_5(A_5)$, on $\operatorname{Syl}_3(A_5)$ and on $\operatorname{Syl}_2(A_5)$. Give the sizes of the orbits in each case.
(c) The Sylow $2$-subgroup $V$ that fixes the point $5$ acts by conjugation on $\operatorname{Syl}_2(A_5)$ and on $\operatorname{Syl}_3(A_5)$. Give the sizes of the orbits in each case.

<details>
<summary>Solution</summary>

**Answer.** (a) $n_5 = 6$, $n_3 = 10$, $n_2 = 5$; the normalisers have orders $10$, $6$ and $12$. (b) $1, 5$ on $\operatorname{Syl}_5$; $5, 5$ on $\operatorname{Syl}_3$; $5$ on $\operatorname{Syl}_2$. (c) $1, 4$ on $\operatorname{Syl}_2$; $2, 2, 2, 4$ on $\operatorname{Syl}_3$.

(a) $60 = 2^2 \cdot 3 \cdot 5$, so the Sylow subgroups have orders $5$, $3$ and $4$ ([[grp.sylow.maximal-has-full-order]]).

*$p = 5$.* A subgroup of order $5$ contains four elements of order $5$, and each element of order $5$ lies in exactly one subgroup of order $5$, the one it generates. So $n_5 = 24/4 = 6$. By part 1 of [[grp.sylow.counting]] the normaliser has order $60/6 = 10$.

*$p = 3$.* In the same way $n_3 = 20/2 = 10$ and the normaliser has order $60/10 = 6$.

*$p = 2$.* For a set $Y$ of four of the five points let $V_Y$ consist of $e$ and the three products of two disjoint transpositions on $Y$. This is a subgroup of order $4$ (the three elements commute, and the product of two of them is the third), so it is a Sylow $2$-subgroup. For $g \in A_5$, $gV_Yg^{-1} = V_{g(Y)}$. By [[grp.sylow.conjugacy]] every Sylow $2$-subgroup is a conjugate of $V_Y$, hence one of the five subgroups $V_Y$. So $n_2 = 5$, and the normaliser has order $60/5 = 12$.

These agree with [[grp.sylow.counting]]: $6 \equiv 1 \pmod 5$ and $6$ divides $12$; $10 \equiv 1 \pmod 3$ and $10$ divides $20$; $5$ is odd and divides $15$.

(b) $P$ has order $5$, so every orbit has size $1$ or $5$ ([[grp.actions.orbit-stabiliser]]), and a subgroup $R$ is fixed exactly when $P \le N(R)$.

On $\operatorname{Syl}_5$: the only fixed point is $P$ (part 2 of the proof of [[grp.sylow.counting]]). The other five form one orbit: $6 = 1 + 5$.

On $\operatorname{Syl}_3$: $N(R)$ has order $6$, which $5$ does not divide, so $P \not\le N(R)$ and there is no fixed point: $10 = 5 + 5$.

On $\operatorname{Syl}_2$: $N(R)$ has order $12$, which $5$ does not divide; no fixed point: one orbit of size $5$.

(c) $V = V_Y$ with $Y$ the set of the points $1, 2, 3, 4$.

On $\operatorname{Syl}_2$: by part 1 of [[grp.sylow.counting-mod-higher-power]] the orbit of $V_{Y'}$ has $[V : V \cap V_{Y'}]$ elements. A non-identity element of $V_{Y'}$ moves exactly the four points of $Y'$, so $V \cap V_{Y'} = \lbrace e \rbrace$ when $Y' \ne Y$. The orbits have sizes $1$ and $4$.

On $\operatorname{Syl}_3$: there are ten subgroups of order $3$, one for each set $Z$ of three points, generated by a $3$-cycle on $Z$; and $g \langle c \rangle g^{-1}$ belongs to the set $g(Z)$. So the orbits of $V$ on $\operatorname{Syl}_3$ are its orbits on the ten $3$-element sets. If $5 \notin Z$ then $Z$ is the set $1, 2, 3, 4$ with one point $i$ removed, and $V$ carries $i$ to each of the four points: one orbit of size $4$. If $5 \in Z$ then $Z$ is $5$ together with a pair of points from $1, 2, 3, 4$; the element $(1\,2)(3\,4)$ fixes the pairs $\lbrace 1, 2 \rbrace$ and $\lbrace 3, 4 \rbrace$, and the other two non-identity elements of $V$ exchange them; likewise for the other two ways to split the four points into two pairs. So the six pairs form three orbits of size $2$. The sizes are $2, 2, 2, 4$, and there is no fixed point, in agreement with $10 \equiv 0 \pmod 2$.

**Techniques.** [[tech.count-elements-by-order]], [[tech.restrict-the-action-to-a-subgroup]], [[tech.interpret-the-fixed-points]].

**Where else.** The data sheet of this group is [[grp.zoo.a5]]. The normaliser of order $12$ found in (a) is a subgroup of index $5$, and the action on the five Sylow $2$-subgroups is how a simple group of order $60$ is identified in [[grp.sylow.simple-of-order-60]].

</details>

<!-- unit: kind=exercise id=x.grp.sylow.conjugacy-and-counting.03 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 3.** For a group of each of the orders $40$, $56$ and $105$, and each prime $p$ dividing the order, list the values of $n_p$ that are not excluded by the theorem on the number of Sylow subgroups. For which of the three orders does that list alone show that some Sylow subgroup is normal?

<details>
<summary>Solution</summary>

**Answer.**

| Order | Lists |
|---|---|
| $40 = 2^3 \cdot 5$ | $n_2 \in \lbrace 1, 5 \rbrace$, $n_5 \in \lbrace 1 \rbrace$ |
| $56 = 2^3 \cdot 7$ | $n_2 \in \lbrace 1, 7 \rbrace$, $n_7 \in \lbrace 1, 8 \rbrace$ |
| $105 = 3 \cdot 5 \cdot 7$ | $n_3 \in \lbrace 1, 7 \rbrace$, $n_5 \in \lbrace 1, 21 \rbrace$, $n_7 \in \lbrace 1, 15 \rbrace$ |

Only for order $40$ does the list force a normal Sylow subgroup: the Sylow $5$-subgroup.

By [[grp.sylow.counting]], $n_p$ divides $m = |G|/p^n$ and $n_p \equiv 1 \pmod p$. So list the divisors of $m$ and keep those that are $1$ modulo $p$.

*Order $40$.* For $p = 2$: $m = 5$, divisors $1, 5$, both odd. For $p = 5$: $m = 8$, divisors $1, 2, 4, 8$, of which only $1$ is $1$ modulo $5$.

*Order $56$.* For $p = 2$: $m = 7$, divisors $1, 7$, both odd. For $p = 7$: $m = 8$, divisors $1, 2, 4, 8$; $1$ and $8$ are $1$ modulo $7$.

*Order $105$.* For $p = 3$: $m = 35$, divisors $1, 5, 7, 35$, with residues $1, 2, 1, 2$ modulo $3$. For $p = 5$: $m = 21$, divisors $1, 3, 7, 21$, with residues $1, 3, 2, 1$ modulo $5$. For $p = 7$: $m = 15$, divisors $1, 3, 5, 15$, with residues $1, 3, 5, 1$ modulo $7$.

A Sylow $p$-subgroup is normal exactly when $n_p = 1$ ([[grp.sylow.normal-iff-unique]]). For order $40$ the list for $p = 5$ is $\lbrace 1 \rbrace$. For $56$ and $105$ every list has a second entry, so the lists alone decide nothing; later lessons of the cluster bring in further arguments for such orders.

**Techniques.** [[tech.narrow-the-sylow-count]].

**Where else.** This list is the first step in [[grp.sylow.order-pq]], [[grp.sylow.order-p2q]], [[grp.sylow.order-pqr]] and in every line of the table behind [[grp.sylow.no-simple-below-60]].

</details>

<!-- unit: kind=exercise id=x.grp.sylow.conjugacy-and-counting.04 form=true-false marking=rule level=2 check=attacked,script -->
**Exercise 4.** True or false? Give a proof or a witness for each. Throughout, $G$ is a finite group and $p$ is a prime.

(a) Any two Sylow $p$-subgroups of $G$ are isomorphic as groups.
(b) If $P$ is a Sylow $p$-subgroup of $G$ and $P \le H \le G$, then every Sylow $p$-subgroup of $H$ is a Sylow $p$-subgroup of $G$, and $n_p(H) \le n_p(G)$.
(c) If $p^2$ divides $|G|$, then $n_p(G) \equiv 1 \pmod{p^2}$.
(d) Every group of order $99$ is abelian.
(e) If $n_q(G) = 1$ for every prime $q$, then $G$ is abelian.

<details>
<summary>Solution</summary>

**Answer.** (a) True. (b) True. (c) False. (d) True. (e) False.

(a) By [[grp.sylow.conjugacy]], if $S$ and $T$ are Sylow $p$-subgroups then $T = gSg^{-1}$ for some $g$, and $x \mapsto gxg^{-1}$ is an isomorphism from $S$ to $T$: it is a homomorphism because $g(xy)g^{-1} = (gxg^{-1})(gyg^{-1})$, and it has the inverse $y \mapsto g^{-1}yg$.

(b) $P$ is a $p$-subgroup of $H$, and a $p$-subgroup of $H$ that contains $P$ is a $p$-subgroup of $G$ that contains $P$, so it equals $P$. Hence $P$ is a Sylow $p$-subgroup of $H$. By [[grp.sylow.conjugacy]] applied to the group $H$, every Sylow $p$-subgroup of $H$ is $hPh^{-1}$ for some $h \in H$, and that is a Sylow $p$-subgroup of $G$ by (F2). So $\operatorname{Syl}_p(H) \subseteq \operatorname{Syl}_p(G)$ and $n_p(H) \le n_p(G)$.

(c) *Witness.* $D_6$ with $p = 2$: the order $12$ is divisible by $4$ and $n_2 = 3$ (Exercise 1). No group of smaller order is a witness: if $n_p \ne 1$ the order is not a power of $p$, and the least number divisible by the square of a prime without being a prime power is $12$.

(d) Let $|G| = 99 = 3^2 \cdot 11$. By [[grp.sylow.counting]], $n_3$ divides $11$ and is $1$ modulo $3$; of $1$ and $11$ only $1$ qualifies. And $n_{11}$ divides $9$ and is $1$ modulo $11$; of $1, 3, 9$ only $1$ qualifies. So there are a normal subgroup $P$ of order $9$ and a normal subgroup $Q$ of order $11$ ([[grp.sylow.normal-iff-unique]]). The order of $P \cap Q$ divides $9$ and $11$, so $P \cap Q = \lbrace e \rbrace$, and then $|PQ| = 9 \cdot 11 = 99$ ([[grp.cosets.product-formula]]), so $PQ = G$. Two normal subgroups with trivial intersection and product $G$ make $G$ their internal direct product ([[grp.products.internal-direct-product]]); in particular every element of $P$ commutes with every element of $Q$. $P$ is abelian because its order is the square of a prime ([[grp.pgroups.order-p-squared]]), and $Q$ is cyclic because its order is prime. For $a, a' \in P$ and $b, b' \in Q$,

$$(ab)(a'b') = aa'bb' = a'ab'b = (a'b')(ab) ,$$

so $G$ is abelian.

(e) *Witness.* $D_4$, or $Q_8$: a non-abelian group of order $8$ is its own unique Sylow $2$-subgroup, and for every other prime $q$ the only $q$-subgroup is trivial. No group of smaller order is a witness, because the only non-abelian group of order less than $8$ is $S_3$ ([[grp.classification.order-up-to-7]]), which has $n_2 = 3$.

**Techniques.** [[tech.narrow-the-sylow-count]] and [[tech.recognise-a-product-from-inside]] in (d). Parts (a) and (b) apply [[grp.sylow.conjugacy]] directly.

**Where else.** Part (d) is the pattern "all Sylow subgroups normal, so the group is their direct product", which is one of the descriptions of a finite nilpotent group in [[grp.nilpotent.finite-characterisation]]; part (e) shows that this pattern does not give commutativity by itself. Part (b) is the first step of the argument that $N_G(P)$ is its own normaliser ([[grp.sylow.normaliser-self-normalising]]).

</details>

<!-- unit: kind=exercise id=x.grp.sylow.conjugacy-and-counting.05 form=fill-step marking=rule level=1 check=attacked -->
**Exercise 5.** Let $P$ and $H$ be subgroups of a group $G$, and let $H$ act on the left cosets of $P$ by $h \cdot gP = hgP$. Supply the missing condition, and the reason for the two equivalences next to it, in this proof that $H$ fixes the coset $gP$ exactly when $H \le gPg^{-1}$.

> Let $h \in H$. Then $hgP = gP$ if and only if $\underline{\qquad\qquad}$, if and only if $h \in gPg^{-1}$. So $gP$ is fixed by every $h \in H$ exactly when every $h \in H$ lies in $gPg^{-1}$.

<details>
<summary>Solution</summary>

**Answer.** The missing condition is $g^{-1}hg \in P$.

*First equivalence.* Two left cosets $aP$ and $bP$ are equal exactly when $b^{-1}a \in P$ ([[grp.cosets.coset]]). With $a = hg$ and $b = g$ this reads: $hgP = gP$ exactly when $g^{-1}hg \in P$.

*Second equivalence.* If $g^{-1}hg = u$ with $u \in P$ then $h = gug^{-1} \in gPg^{-1}$; and if $h = gug^{-1}$ with $u \in P$ then $g^{-1}hg = u \in P$.

**Techniques.** [[tech.turn-coset-equality-into-membership]], [[tech.interpret-the-fixed-points]].

**Where else.** With $H = G$ the same computation shows that the elements fixing every coset of $P$ form the intersection of all conjugates of $P$, the kernel in [[grp.actions.coset-action]] and in [[grp.actions.n-factorial]]. With $H = P$ it shows that the cosets fixed by $P$ are those inside $N_G(P)$, the first step of [[grp.sylow.counting.proof-fixed-cosets-of-the-sylow]].

</details>

<!-- unit: kind=exercise id=x.grp.sylow.conjugacy-and-counting.06 form=order-lines marking=rule level=2 check=attacked -->
**Exercise 6.** The lines below, put in the right order, prove that the number $n_p$ of Sylow $p$-subgroups of a finite group $G$ satisfies $n_p \equiv 1 \pmod p$. Two lines do not belong to the proof. Give the order and name the two lines.

- **A.** For that $R$ it follows that $S = R$, because $S$ is contained in no larger $p$-subgroup.
- **B.** By the orbit–stabiliser theorem, the orbit of $S$ under the whole group $G$ has $[G : N_G(S)]$ elements.
- **C.** A Sylow $p$-subgroup $R$ is a fixed point of this action exactly when $S \le N_G(R)$.
- **D.** The number of fixed points of a group of $p$-power order acting on a finite set is congruent modulo $p$ to the size of the set. Hence $1 \equiv n_p \pmod p$.
- **E.** Fix a Sylow $p$-subgroup $S$, and let $S$ act on the set of all Sylow $p$-subgroups of $G$ by $s \cdot R = sRs^{-1}$.
- **F.** Since $S$ is normal in $G$, every $R$ satisfies $sRs^{-1} = R$ for all $s \in S$.
- **G.** So the action has exactly one fixed point, $S$ itself, which is fixed because $S \le N_G(S)$.
- **H.** If $R$ is such a fixed point then $S \le R$, because a $p$-subgroup contained in the normaliser of a Sylow $p$-subgroup $R$ is contained in $R$.

<details>
<summary>Solution</summary>

**Answer.** E, C, H, A, G, D. Lines B and F do not belong.

E sets up the action, and every other line of the proof refers to it. C describes the fixed points of "this action", so it follows E. H starts from a fixed point as described in C and reaches $S \le R$; A starts from "that $R$" with $S \le R$ and reaches $S = R$; so the order is C, H, A. G draws the conclusion that $S$ is the only fixed point and checks that $S$ is one. D turns "exactly one fixed point" into the congruence and must come last.

Line B is true but is not used: it concerns the action of all of $G$, and it gives the formula $n_p = [G:N_G(S)]$ only with the conjugacy theorem. Line F is false in general, since $S$ need not be normal in $G$; and if it were used it would make every point fixed, not one.

**Techniques.** [[tech.restrict-the-action-to-a-subgroup]], [[tech.interpret-the-fixed-points]], [[tech.count-fixed-points-mod-p]].

**Where else.** The same three moves, in the same order, prove that a non-trivial $p$-group has a non-trivial centre ([[grp.pgroups.centre-nontrivial]]: the group acts on itself by conjugation and the fixed points are the central elements) and Cauchy's theorem ([[grp.actions.cauchy]]).

</details>

<!-- unit: kind=exercise id=x.grp.sylow.conjugacy-and-counting.07 form=find-flaw marking=rule level=2 check=attacked -->
**Exercise 7.** The following argument claims to show that any two subgroups of order $p$ of a finite group $G$ are conjugate. Exactly one step is wrong. Which, and why?

> Let $A$ and $B$ be subgroups of $G$ of order $p$, and let $\Omega$ be the set of conjugates of $A$. Both $A$ and $B$ act on $\Omega$ by conjugation.
> (1) A member $R$ of $\Omega$ is fixed by $A$ exactly when $A \le N_G(R)$, and fixed by $B$ exactly when $B \le N_G(R)$.
> (2) A $p$-subgroup of $G$ that is contained in $N_G(R)$ is contained in $R$.
> (3) So if $A$ fixes $R$ then $A \le R$ by (2), and $A = R$ because both have order $p$. Hence $A$ fixes exactly one member of $\Omega$, namely $A$.
> (4) The number of members of $\Omega$ fixed by a group of order $p$ is congruent to $|\Omega|$ modulo $p$. By (3), $|\Omega| \equiv 1 \pmod p$.
> (5) By (4) applied to $B$, the number of members of $\Omega$ fixed by $B$ is $1$ modulo $p$, so $B$ fixes some $R \in \Omega$.
> (6) By (1) and (2), $B \le R$, and $B = R$ because both have order $p$. So $B$ is a conjugate of $A$.

<details>
<summary>Solution</summary>

**Answer.** Step (2).

Step (2) is part 1 of the lemma [[grp.sylow.normaliser-p-elements]] with its hypothesis left out: the lemma needs $R$ to be a Sylow $p$-subgroup, that is, a maximal $p$-subgroup. For a subgroup $R$ of order $p$ that is not maximal the step is false: in $V_4$, with $R$ and $T$ two different subgroups of order $2$, $T$ lies in $N(R) = V_4$ and not in $R$.

Every other step is correct as an inference from the steps before it: (1) is the meaning of a fixed point under conjugation; (3) and (6) follow from (1) and (2); (4) is the fixed-point congruence together with (3); (5) follows from (4).

The claim itself is false: the three subgroups of order $2$ of $V_4$ are not conjugate ([[grp.sylow.false-same-order-means-conjugate]]). When $p$ divides $|G|$ and $p^2$ does not, the subgroups of order $p$ are the Sylow $p$-subgroups, step (2) is the lemma, and the argument is Proof A of [[grp.sylow.conjugacy]].

**Techniques.** None from the registry. Each step is tested against the hypotheses of the statement it quotes.

**Where else.** The same missing word "maximal" is the content of [[grp.sylow.false-normalising-p-subgroup-lies-inside]] and of [[grp.sylow.false-conjugate-count-of-any-p-subgroup]]. For subgroups of a given order $p^k$ below the full power, what survives is a count modulo $p$ of all of them, not conjugacy ([[grp.pgroups.counting-subgroups]]).

</details>

<!-- unit: kind=exercise id=x.grp.sylow.conjugacy-and-counting.08 form=example-hunt marking=rule level=2 check=attacked,script -->
**Exercise 8.** For each item, give a finite group with the stated property, or show that there is none.

(a) Exactly $4$ Sylow $3$-subgroups.
(b) Exactly $7$ Sylow $2$-subgroups.
(c) Exactly $7$ Sylow $3$-subgroups.
(d) Order $100$ and exactly $4$ Sylow $5$-subgroups.
(e) Exactly $2$ Sylow $p$-subgroups, for some prime $p$.
(f) Order $20$ and exactly $6$ Sylow $5$-subgroups.

<details>
<summary>Solution</summary>

**Answer.** (a) $A_4$. (b) $D_7$. (c) The group of the $21$ maps $x \mapsto ax + b$ of the integers modulo $7$ with $a \in \lbrace 1, 2, 4 \rbrace$. (d) None. (e) None. (f) None.

(a) $A_4$ has order $12$ and four subgroups of order $3$ ([[grp.sylow.pair-one-sylow-conjugating-the-others]]). $S_4$ is another example.

(b) $D_7$ has order $14 = 2 \cdot 7$, so its Sylow $2$-subgroups have order $2$. The elements of order $2$ are the seven reflections, since the rotations other than $e$ have order $7$. So there are seven subgroups of order $2$.

(c) Let $G$ be the set of maps $x \mapsto ax + b$ of the integers modulo $7$ with $a \in \lbrace 1, 2, 4 \rbrace$ and $b$ arbitrary. The set $\lbrace 1, 2, 4 \rbrace$ is closed under multiplication modulo $7$ ($2 \cdot 2 = 4$, $2 \cdot 4 = 1$, $4 \cdot 4 = 2$), the composite of $x \mapsto ax + b$ after $x \mapsto a'x + b'$ is $x \mapsto aa'x + (ab' + b)$, and the inverse of $x \mapsto ax + b$ is $x \mapsto a^{-1}x - a^{-1}b$; so $G$ is a group, of order $3 \cdot 7 = 21$. Its Sylow $3$-subgroups have order $3$. By [[grp.sylow.counting]], $n_3$ divides $7$, so $n_3$ is $1$ or $7$. The subgroup $T = \lbrace x \mapsto ax : a \in \lbrace 1, 2, 4 \rbrace \rbrace$ has order $3$. Conjugating $x \mapsto 2x$ by the translation $x \mapsto x + 1$ gives $x \mapsto 2(x - 1) + 1 = 2x - 1$, which is not in $T$. So $T$ is not normal, $n_3 \ne 1$ ([[grp.sylow.normal-iff-unique]]), and $n_3 = 7$.

(d) $n_5 \equiv 1 \pmod 5$ by [[grp.sylow.counting]], and $4 \not\equiv 1 \pmod 5$.

(e) $n_p \equiv 1 \pmod p$ would give $p$ dividing $2 - 1 = 1$.

(f) In order $20 = 4 \cdot 5$, $n_5$ divides $4$, and $6$ does not.

**Techniques.** [[tech.narrow-the-sylow-count]]; [[tech.realise-inside-a-concrete-group]] in (c).

**Where else.** The group in (c) is the non-abelian group of order $21$ ([[grp.zoo.c7-c3]]); groups of maps $x \mapsto ax + b$ are the standard non-abelian examples in [[grp.sylow.order-pq]]. Exercise 18 asks which numbers can occur as $n_3$ at all.

</details>

<!-- unit: kind=exercise id=x.grp.sylow.conjugacy-and-counting.09 form=prove marking=judged level=2 check=attacked -->
**Exercise 9.** Let $P$ and $Q$ be two different Sylow $p$-subgroups of a finite group $G$, of order $p^n$. Write $PQ$ for the set of products $xy$ with $x \in P$ and $y \in Q$.

(a) Show that $PQ$ is not a subgroup of $G$.
(b) Show that $Q$ does not normalise $P$.
(c) Show that $PQ$ has at least $p^{n+1}$ elements, and exactly $p^{2n}$ if $P \cap Q = \lbrace e \rbrace$.

<details>
<summary>Solution</summary>

By [[grp.cosets.product-formula]], whether or not $PQ$ is a subgroup,

$$|PQ| = \frac{|P| \cdot |Q|}{|P \cap Q|} = \frac{p^{2n}}{|P \cap Q|} . \qquad (\ast)$$

The order of $P \cap Q$ divides $|P| = p^n$, so it is a power of $p$, and so is $|PQ|$.

(a) Suppose $PQ$ is a subgroup. By $(\ast)$ it is a $p$-subgroup, and it contains $P$ and $Q$. Since $P$ is contained in no larger $p$-subgroup, $PQ = P$, so $Q \le P$. Since $Q$ is contained in no larger $p$-subgroup, $Q = P$. That contradicts $P \ne Q$.

(b) Suppose $Q \le N_G(P)$. Then for $x \in P$ and $y \in Q$ we have $yx = (yxy^{-1})\,y \in PQ$ and $xy = y\,(y^{-1}xy) \in QP$, so $PQ = QP$ and $PQ$ is a subgroup ([[grp.cosets.product-is-subgroup]]), against (a). Alternatively: part 1 of [[grp.sylow.normaliser-p-elements]] would give $Q \le P$ and then $Q = P$.

(c) $P \cap Q \ne P$, since otherwise $P \le Q$ and then $P = Q$. So $P \cap Q$ is a proper subgroup of $P$ and $|P \cap Q| \le p^{n-1}$. By $(\ast)$, $|PQ| \ge p^{2n}/p^{n-1} = p^{n+1}$. If $P \cap Q = \lbrace e \rbrace$ then $(\ast)$ gives $|PQ| = p^{2n}$. $\blacksquare$

**Techniques.** [[tech.multiply-by-a-normal-subgroup]], used in the contrapositive: the product of a subgroup with one it normalises would be a subgroup of a forbidden order.

**Where else.** Proof A of [[grp.sylow.normaliser-p-elements]] is this argument inside the normaliser. The bound $|PQ| = p^{2n}/|P \cap Q| \le |G|$ forces two Sylow $p$-subgroups to overlap when $p^{2n} > |G|$, which is where the arguments about intersections in [[grp.sylow.no-simple-below-60]] start.

</details>

<!-- unit: kind=exercise id=x.grp.sylow.conjugacy-and-counting.10 form=prove marking=judged level=2 check=attacked -->
**Exercise 10.** Let $P$ be a Sylow $p$-subgroup of a finite group $G$ and let $H$ be a subgroup of $G$ with $N_G(P) \le H$. Prove that $[G : H] \equiv 1 \pmod p$.

<details>
<summary>Solution</summary>

Write $N = N_G(P)$, so $P \le N \le H \le G$.

*$P$ is a Sylow $p$-subgroup of $H$.* It is a $p$-subgroup of $H$, and a $p$-subgroup of $H$ containing $P$ is a $p$-subgroup of $G$ containing $P$, so it equals $P$.

*The normaliser of $P$ in $H$ is $N$.* $N_H(P) = \lbrace h \in H : hPh^{-1} = P \rbrace = H \cap N = N$, because $N \le H$.

*Count in both groups.* By [[grp.sylow.counting]] applied to $G$ and to $H$,

$$n_p(G) = [G : N] \equiv 1 \pmod p, \qquad n_p(H) = [H : N_H(P)] = [H : N] \equiv 1 \pmod p .$$

By [[grp.cosets.index-multiplicative]], $[G : N] = [G : H] \cdot [H : N]$. Reading this modulo $p$ gives $1 \equiv [G : H] \cdot 1$, that is, $[G : H] \equiv 1 \pmod p$. $\blacksquare$

**Techniques.** None from the registry. The solution applies [[grp.sylow.counting]] twice, in $G$ and in $H$, and divides one index by the other.

**Where else.** The subgroups $H$ containing $N_G(P)$ are the subject of [[grp.sylow.normaliser-self-normalising]]: each of them is its own normaliser. Applying a Sylow theorem inside a subgroup that contains $P$ is also the step that makes [[grp.sylow.frattini-argument]] work.

</details>

<!-- unit: kind=exercise id=x.grp.sylow.conjugacy-and-counting.11 form=prove marking=judged level=2 check=attacked -->
**Exercise 11.** Let $T$ be a $p$-subgroup of a finite group $G$. Prove that the number of Sylow $p$-subgroups of $G$ that contain $T$ is congruent to $1$ modulo $p$.

<details>
<summary>Solution</summary>

Let $T$ act on $\operatorname{Syl}_p(G)$ by conjugation, $t \cdot R = tRt^{-1}$; the conjugate is a Sylow $p$-subgroup by (F2). A Sylow $p$-subgroup $R$ is fixed by $T$ exactly when $T \le N_G(R)$. If $T \le N_G(R)$ then $T \le R$ by part 1 of [[grp.sylow.normaliser-p-elements]]; conversely if $T \le R$ then $T \le N_G(R)$, since $R \le N_G(R)$. So the fixed points of $T$ are exactly the Sylow $p$-subgroups that contain $T$.

$T$ has order a power of $p$ and acts on a finite set of $n_p$ elements, so by [[grp.actions.fixed-point-congruence]] the number of fixed points is congruent to $n_p$ modulo $p$. And $n_p \equiv 1 \pmod p$ by [[grp.sylow.counting]]. $\blacksquare$

In particular the number is not $0$, which is (F1) again. For $T = \lbrace e \rbrace$ the statement is $n_p \equiv 1$. In $S_4$ the subgroup $\langle (1\,2)(3\,4) \rangle$ lies in all $3$ Sylow $2$-subgroups and $\langle (1\,2) \rangle$ in exactly $1$ ([[grp.sylow.eg-sylow-subgroups-of-s4]]).

**Techniques.** [[tech.restrict-the-action-to-a-subgroup]], [[tech.interpret-the-fixed-points]], [[tech.count-fixed-points-mod-p]].

**Where else.** This is step 5 of [[grp.sylow.conjugacy.proof-fixed-point-among-conjugates]] with the count kept instead of only its being non-zero. Counts of subgroups modulo $p$ inside a $p$-group are [[grp.pgroups.counting-subgroups]].

</details>

<!-- unit: kind=exercise id=x.grp.sylow.conjugacy-and-counting.12 form=prove marking=judged level=2 check=attacked -->
**Exercise 12.** Let $N$ be a normal subgroup of a finite group $G$ whose index $[G : N]$ is not divisible by $p$. Prove that every Sylow $p$-subgroup of $G$ is contained in $N$, and that $N$ and $G$ have the same Sylow $p$-subgroups.

<details>
<summary>Solution</summary>

*Every Sylow $p$-subgroup $P$ of $G$ lies in $N$.* Since $N$ is normal, $PN$ is a subgroup of $G$ containing $N$, and $PN/N \cong P/(P \cap N)$ by the second isomorphism theorem ([[grp.homs.second-isomorphism]]). So $|PN/N|$ divides $|P|$ and is a power of $p$. Also $PN/N$ is a subgroup of $G/N$, so $|PN/N|$ divides $[G : N]$, which is prime to $p$. A power of $p$ dividing a number prime to $p$ is $1$. So $PN = N$, that is, $P \le N$.

*$\operatorname{Syl}_p(G) \subseteq \operatorname{Syl}_p(N)$.* A Sylow $p$-subgroup $P$ of $G$ is a $p$-subgroup of $N$ by the first part, and a $p$-subgroup of $N$ containing it is a $p$-subgroup of $G$ containing it, so equals it.

*$\operatorname{Syl}_p(N) \subseteq \operatorname{Syl}_p(G)$.* Let $Q$ be a Sylow $p$-subgroup of $N$. By (F1), $Q \le P$ for some Sylow $p$-subgroup $P$ of $G$. By the first part $P \le N$, so $P$ is a $p$-subgroup of $N$ containing $Q$, and $P = Q$. $\blacksquare$

*A second solution, by orders and conjugacy.* $|N| = |G|/[G:N]$ is divisible by $p^n$, the full power of $p$ in $|G|$. Let $Q$ be a Sylow $p$-subgroup of $N$; one exists by (F1) applied in $N$. It has order $p^n$ ([[grp.sylow.maximal-has-full-order]] in $N$) and is a Sylow $p$-subgroup of $G$ by (F3). Any Sylow $p$-subgroup of $G$ is $gQg^{-1}$ for some $g$ ([[grp.sylow.conjugacy]]), and $gQg^{-1} \le gNg^{-1} = N$. Such a subgroup $gQg^{-1}$ has order $p^n$, the full power of $p$ in $|N|$, so it is a Sylow $p$-subgroup of $N$ by (F3) applied in $N$. So every Sylow $p$-subgroup of $G$ lies in $N$ and is one of $N$, and every Sylow $p$-subgroup of $N$ is one of $G$: $\operatorname{Syl}_p(N) = \operatorname{Syl}_p(G)$.

**Techniques.** [[tech.slide-across-the-diamond]], [[tech.squeeze-by-coprime-divisibility]].

**Where else.** The same squeeze is Proof B of [[grp.sylow.normaliser-p-elements]], where the normal subgroup is $S$ and the group is $N_G(S)$. With $p = 2$ and $N$ of odd index it says that all elements of order a power of $2$ lie in $N$. Sylow subgroups of normal subgroups in general are behind [[grp.sylow.frattini-argument]].

</details>

<!-- unit: kind=exercise id=x.grp.sylow.conjugacy-and-counting.13 form=prove marking=judged level=3 check=attacked -->
**Exercise 13.** Let a finite group $G$ act transitively on a set $X$, and let $P$ be a Sylow $p$-subgroup of $G$.

(a) Suppose $|X| = p^k$ for some $k \ge 0$. Prove that $P$ acts transitively on $X$.
(b) Suppose instead that $p$ does not divide $|X|$. Prove that $P$ fixes some point of $X$, and that the stabiliser of every point of $X$ contains a Sylow $p$-subgroup of $G$.

<details>
<summary>Solution</summary>

Write $|G| = p^n m$ with $p \nmid m$, so $|P| = p^n$ by [[grp.sylow.maximal-has-full-order]].

(a) Fix $x \in X$. The action of $G$ is transitive, so by [[grp.actions.orbit-stabiliser]] $|G| = |X| \cdot |G_x| = p^k\,|G_x|$, hence $|G_x| = p^{n-k} m$; in particular $k \le n$. The stabiliser of $x$ in $P$ is $P \cap G_x$. It is a subgroup of $P$, so its order is a power of $p$; it is a subgroup of $G_x$, so its order divides $p^{n-k} m$. As $p \nmid m$, its order is at most $p^{n-k}$. By [[grp.actions.orbit-stabiliser]] for the action of $P$,

$$|P \cdot x| = \frac{|P|}{|P \cap G_x|} \ge \frac{p^n}{p^{n-k}} = p^k = |X| .$$

The orbit $P \cdot x$ is a subset of $X$ with at least $|X|$ elements, so $P \cdot x = X$.

(b) $P$ is a group of order a power of $p$ acting on the finite set $X$, so the number of points fixed by $P$ is congruent to $|X|$ modulo $p$ ([[grp.actions.fixed-point-congruence]]), hence not $0$. Let $y$ be a fixed point; then $P \le G_y$. For any $x \in X$ choose $g$ with $x = g \cdot y$; then $G_x = gG_yg^{-1}$ ([[grp.actions.stabilisers-conjugate]]) contains $gPg^{-1}$, a Sylow $p$-subgroup of $G$ by (F2). $\blacksquare$

**Techniques.** [[tech.restrict-the-action-to-a-subgroup]] and [[tech.compare-sizes-to-force-equality]] in (a); [[tech.count-fixed-points-mod-p]] in (b).

**Where else.** Part (a) for $G = S_{p^k}$ acting on $p^k$ points says that a Sylow $p$-subgroup of that symmetric group is transitive, as the explicit description in [[grp.sylow.sylow-of-sn]] shows. Part (b) for $X$ the set of cosets of a subgroup of index prime to $p$ is Proof B of [[grp.sylow.containment]].

</details>

<!-- unit: kind=exercise id=x.grp.sylow.conjugacy-and-counting.14 form=prove marking=judged level=3 check=attacked -->
**Exercise 14.** Let $H$ be a $p$-subgroup of a finite group $G$ of order $p^n m$, $p \nmid m$. Here $H$ is any $p$-subgroup, not necessarily a Sylow $p$-subgroup.

(a) Prove that $[N_G(H) : H] \equiv [G : H] \pmod p$.
(b) Prove that if $p$ divides $[G : H]$, then $G$ has a $p$-subgroup $K$ with $H$ normal in $K$ and $[K : H] = p$.
(c) Deduce that $G$ has subgroups $\lbrace e \rbrace = H_0 \le H_1 \le \dots \le H_n$ with $|H_i| = p^i$ and each $H_i$ normal in $H_{i+1}$.
(d) Deduce that a $p$-subgroup $H$ of $G$ is a Sylow $p$-subgroup if and only if $p$ does not divide $[N_G(H) : H]$.

<details>
<summary>Solution</summary>

Write $N = N_G(H)$.

(a) Let $H$ act on the set $X$ of left cosets of $H$ in $G$ by $h \cdot gH = hgH$. For $g \in G$,

$$hgH = gH \text{ for all } h \in H \iff g^{-1}hg \in H \text{ for all } h \in H \iff g^{-1}Hg \le H \iff g^{-1}Hg = H \iff g \in N .$$

The first step is the criterion for equality of cosets; the third holds because $g^{-1}Hg$ and $H$ are finite of the same order; the last because $N$ is a subgroup, so $g^{-1} \in N$ exactly when $g \in N$. So the cosets fixed by $H$ are the cosets $gH$ with $g \in N$, that is, the left cosets of $H$ in $N$; there are $[N : H]$ of them. Since $H$ has order a power of $p$ and $|X| = [G : H]$, [[grp.actions.fixed-point-congruence]] gives $[N : H] \equiv [G : H] \pmod p$. (If $H$ is trivial then $N = G$ and both sides are $|G|$.)

(b) If $p$ divides $[G : H]$ then by (a) $p$ divides $[N : H]$, the order of the quotient group $N/H$. By Cauchy's theorem ([[grp.actions.cauchy]]) $N/H$ has a subgroup $C$ of order $p$. By the correspondence theorem ([[grp.homs.correspondence]]) $K = \lbrace x \in N : xH \in C \rbrace$ is a subgroup of $N$ containing $H$ with $K/H = C$. So $|K| = p\,|H|$ is a power of $p$, $[K : H] = p$, and $H$ is normal in $K$ because $K \le N = N_G(H)$.

(c) Start with $H_0 = \lbrace e \rbrace$. Suppose $H_i$ of order $p^i$ has been found, with $i < n$. Then $[G : H_i] = p^{n-i} m$ is divisible by $p$, and (b) gives $H_{i+1}$ of order $p^{i+1}$ in which $H_i$ is normal. After $n$ steps the chain is complete.

(d) If $H$ is a Sylow $p$-subgroup then $p \nmid [N : H]$ by part 3 of [[grp.sylow.normaliser-p-elements]]. If $H$ is not a Sylow $p$-subgroup then $|H| \ne p^n$ by (F3), so $|H| = p^k$ with $k < n$ and $p$ divides $[G : H] = p^{n-k}m$; by (a), $p$ divides $[N : H]$. $\blacksquare$

*Remarks.* Part (c) is a fifth proof of the existence theorem, and it shows more: there are subgroups of every order $p^i$ with $i \le n$. It uses neither the lemma of this lesson nor conjugacy, only Cauchy's theorem and the fixed-point congruence. Part (b) also proves again that a $p$-subgroup which cannot be enlarged has index prime to $p$.

**Techniques.** [[tech.act-on-cosets]], [[tech.interpret-the-fixed-points]], [[tech.count-fixed-points-mod-p]], [[tech.lift-from-a-quotient]].

**Where else.** For $G$ itself a $p$-group, (a) says that a proper subgroup is properly contained in its normaliser ([[grp.pgroups.normalisers-grow]]), and (c) is close to [[grp.pgroups.subgroups-of-every-order]]. With $H$ a Sylow $p$-subgroup, (a) is the middle of [[grp.sylow.counting.proof-fixed-cosets-of-the-sylow]].

</details>

<!-- unit: kind=exercise id=x.grp.sylow.conjugacy-and-counting.15 form=prove marking=judged level=3 check=attacked,script -->
**Exercise 15.** Let $P$ be a Sylow $p$-subgroup of a finite group $G$.

(a) Let $x$ and $y$ be elements of $G$, each of which commutes with every element of $P$. Prove that if $y = gxg^{-1}$ for some $g \in G$, then $y = uxu^{-1}$ for some $u \in N_G(P)$.
(b) Deduce that if $P$ is abelian, two elements of $P$ that are conjugate in $G$ are conjugate in $N_G(P)$.
(c) Show by an example in $S_4$ that the conclusion of (b) can fail when $P$ is not abelian.

<details>
<summary>Solution</summary>

(a) Let $C = C_G(y) = \lbrace c \in G : cy = yc \rbrace$, a subgroup of $G$ ([[grp.cosets.centraliser]]).

*Both $P$ and $gPg^{-1}$ lie in $C$.* Every element of $P$ commutes with $y$, so $P \le C$. For $w \in P$, the element $gwg^{-1}$ commutes with $gxg^{-1} = y$, because $w$ commutes with $x$: $(gwg^{-1})(gxg^{-1}) = g(wx)g^{-1} = g(xw)g^{-1} = (gxg^{-1})(gwg^{-1})$. So $gPg^{-1} \le C$.

*Both are Sylow $p$-subgroups of $C$.* $P$ and $gPg^{-1}$ are Sylow $p$-subgroups of $G$ (the second by (F2)). A $p$-subgroup of $C$ containing one of them is a $p$-subgroup of $G$ containing it, so equals it.

*Correct $g$ inside $C$.* By [[grp.sylow.conjugacy]] applied to the group $C$, there is $c \in C$ with $c\,(gPg^{-1})\,c^{-1} = P$. Put $u = cg$. Then $uPu^{-1} = P$, so $u \in N_G(P)$, and

$$uxu^{-1} = c\,(gxg^{-1})\,c^{-1} = cyc^{-1} = y ,$$

since $c$ commutes with $y$.

(b) If $P$ is abelian, every element of $P$ commutes with every element of $P$, so (a) applies to any $x, y \in P$.

(c) In $S_4$ take $P = D_a$, the Sylow $2$-subgroup of [[grp.sylow.eg-sylow-subgroups-of-s4]], with $N(D_a) = D_a$. The elements $x = (1\,3)(2\,4)$ and $y = (1\,2)(3\,4)$ both lie in $D_a$, and they are conjugate in $S_4$, having the same cycle type ([[grp.permutations.conjugacy-is-cycle-type]]). But $x$ is the square of the $4$-cycle $(1\,2\,3\,4)$ and commutes with every element of $D_a$, so its only conjugate under $N(D_a) = D_a$ is $x$ itself. Hence $x$ and $y$ are not conjugate in $N(D_a)$. Here $y$ does not commute with every element of $D_a$, so (a) does not apply. $\blacksquare$

**Techniques.** None from the registry fits exactly. The move is to apply the conjugacy theorem inside a subgroup that contains two Sylow $p$-subgroups of $G$ (here a centraliser), and to use the element found there to correct the given conjugating element. Its nearest relative in the registry is [[tech.frattini-argument]].

**Where else.** In [[grp.sylow.frattini-argument]] the subgroup is a normal subgroup $N$ and the two Sylow subgroups are $P$ and $gPg^{-1}$ inside $N$. The statement (b) is what lets one compute a transfer into an abelian Sylow subgroup, on the way to [[grp.extensions.burnside-normal-complement]].

</details>

<!-- unit: kind=exercise id=x.grp.sylow.conjugacy-and-counting.16 form=prove marking=judged level=3 check=attacked,script -->
**Exercise 16.** (a) Let $S$ be a Sylow $p$-subgroup of a finite group $G$, and suppose that $n_p \not\equiv 1 \pmod{p^2}$. Prove that there is a Sylow $p$-subgroup $R \ne S$ such that $D = S \cap R$ has index $p$ in $S$ and in $R$, that $D$ is normal in both, and that $N_G(D)$ contains both $S$ and $R$.

(b) Let $G$ be a group of order $36$ with exactly four Sylow $3$-subgroups. Prove that $G$ has a normal subgroup of order $3$.

<details>
<summary>Solution</summary>

(a) If $[S : S \cap R] \ge p^2$ held for every Sylow $p$-subgroup $R \ne S$, then part 2 of [[grp.sylow.counting-mod-higher-power]] with $j = 2$ would give $n_p \equiv 1 \pmod{p^2}$. So there is a Sylow $p$-subgroup $R \ne S$ with $[S : S \cap R] < p^2$. This index is a power of $p$, and it is not $1$, since $S \cap R = S$ would give $S \le R$ and $S = R$. So $[S : D] = p$ for $D = S \cap R$. Since $|R| = |S|$ ([[grp.sylow.maximal-has-full-order]]), also $[R : D] = p$.

$D$ is a subgroup of index $p$ in the group $S$, whose order is a power of $p$; so $p$ is the smallest prime dividing $|S|$, and a subgroup whose index is the smallest prime dividing the order is normal ([[grp.actions.smallest-prime-index]]). So $D$ is normal in $S$, and for the same reason in $R$. That says $S \le N_G(D)$ and $R \le N_G(D)$.

(b) $36 = 2^2 \cdot 3^2$ and $n_3 = 4 \not\equiv 1 \pmod 9$. By (a) there are Sylow $3$-subgroups $S \ne R$, of order $9$, with $D = S \cap R$ of order $3$, and $M = N_G(D)$ contains $S$ and $R$. Since $S \le M \le G$, the order of $M$ is a multiple of $9$ dividing $36$: it is $9$, $18$ or $36$. $S$ and $R$ are subgroups of $M$ of order $9$, the full power of $3$ in $|M|$, so they are two different Sylow $3$-subgroups of $M$, and $n_3(M) \ge 2$. But if $|M|$ were $9$ or $18$ then $n_3(M)$ would divide $1$ or $2$ and be $1$ modulo $3$, so $n_3(M) = 1$. Hence $|M| = 36$, that is, $N_G(D) = G$: the subgroup $D$ of order $3$ is normal in $G$. $\blacksquare$

Such groups exist: $C_3 \times A_4$ has order $36$ and four Sylow $3$-subgroups, any two of which meet in the factor $C_3$.

**Techniques.** [[tech.normalise-a-sylow-intersection]], [[tech.use-the-smallest-prime-divisor]], [[tech.narrow-the-sylow-count]] (inside $M$).

**Where else.** This is how the orders at which counting elements fails, because Sylow subgroups overlap, are handled in [[grp.sylow.no-simple-below-60]]; the same normaliser of an intersection produces a subgroup of index $5$ in [[grp.sylow.simple-of-order-60]].

</details>

<!-- unit: kind=exercise id=x.grp.sylow.conjugacy-and-counting.17 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 17.** Let $G$ be the group of all permutations of the points $1, \dots, 6$ that carry the set of the points $1, 2, 3$ to itself; it is a copy of $S_3 \times S_3$, of order $36$. Let $S = \lbrace e, (1\,2), (4\,5), (1\,2)(4\,5) \rbrace$.

(a) Find $n_2(G)$ and describe the Sylow $2$-subgroups.
(b) $S$ acts on $\operatorname{Syl}_2(G)$ by conjugation. Give the sizes of the orbits.
(c) Is $n_2 \equiv 1 \pmod 4$? Does the theorem on the congruence modulo a higher power predict it?

<details>
<summary>Solution</summary>

**Answer.** (a) $n_2 = 9$: the subgroups $S_{a,b} = \lbrace e, a, b, ab \rbrace$, with $a$ a transposition of two of the points $1, 2, 3$ and $b$ a transposition of two of the points $4, 5, 6$. (b) $1, 2, 2, 4$. (c) Yes, $9 \equiv 1 \pmod 4$; no, the theorem does not predict it, because its hypothesis fails for $j = 2$.

(a) $36 = 2^2 \cdot 9$, so the Sylow $2$-subgroups are the subgroups of order $4$. For $a$ and $b$ as in the answer, $a$ and $b$ are disjoint, so they commute, and $S_{a,b}$ is a subgroup of order $4$. There are $3 \cdot 3 = 9$ choices, giving nine different subgroups, since $S_{a,b}$ contains exactly one transposition of each kind. By [[grp.sylow.counting]], $n_2$ divides $9$, so $n_2 \le 9$. Hence $n_2 = 9$ and these are all. $S = S_{(1\,2),(4\,5)}$.

(b) By part 1 of [[grp.sylow.counting-mod-higher-power]] the orbit of $R = S_{a,b}$ has $[S : S \cap R]$ elements. The elements of $S_{a,b}$ are $e$, $a$ (moving only points among $1, 2, 3$), $b$ (moving only points among $4, 5, 6$) and $ab$ (moving points of both kinds). So $S \cap S_{a,b}$ consists of $e$, of $a$ if $a = (1\,2)$, of $b$ if $b = (4\,5)$, and of $ab$ if both hold.

- $a = (1\,2)$ and $b = (4\,5)$: $R = S$, an orbit of size $1$.
- $a = (1\,2)$ and $b \ne (4\,5)$: two subgroups, each with $|S \cap R| = 2$ and so in an orbit of size $2$. Conjugation by an element of $S$ fixes $(1\,2)$, so the orbit of each stays among these two; they form one orbit of size $2$.
- $a \ne (1\,2)$ and $b = (4\,5)$: likewise one orbit of size $2$.
- $a \ne (1\,2)$ and $b \ne (4\,5)$: four subgroups, each with $S \cap R = \lbrace e \rbrace$ and so in an orbit of size $4$; they form one orbit.

So $9 = 1 + 2 + 2 + 4$.

(c) $9 = 2 \cdot 4 + 1$. The hypothesis of part 2 of the theorem with $j = 2$ would need $[S : S \cap R] \ge 4$ for all $R \ne S$, and four of the eight have index $2$. The congruence holds because the two orbits of size $2$ add up to a multiple of $4$.

**Techniques.** [[tech.restrict-the-action-to-a-subgroup]].

**Where else.** [[grp.sylow.eg-order-twenty]] has the same effect in $D_{10}$ with $5 = 1 + 2 + 2$; both are witnesses for [[grp.sylow.false-converse-of-higher-power-congruence]]. The description of the Sylow subgroups of a direct product as products of Sylow subgroups is proved in Exercise 18.

</details>

<!-- unit: kind=exercise id=x.grp.sylow.conjugacy-and-counting.18 form=explore marking=judged level=3 check=attacked -->
**Exercise 18.** Which numbers occur as the number of Sylow $p$-subgroups of some finite group? The counting theorem says such a number is $1$ modulo $p$.

(a) Find $n_2(D_k)$ for $k$ odd. What does this say for $p = 2$?
(b) Find groups with $n_3 = 4$, $7$, $10$ and $13$.
(c) How is $n_p(G \times H)$ related to $n_p(G)$ and $n_p(H)$? Prove what you find.
(d) State a conjecture about which numbers occur as $n_3$, and test it on every number up to $28$ that is $1$ modulo $3$. Say exactly what your methods settle and what they leave open.

<details>
<summary>Solution</summary>

(a) Let $k$ be odd. $D_k$ has order $2k$, so its Sylow $2$-subgroups have order $2$. The rotations other than $e$ have odd order, so the elements of order $2$ are the $k$ reflections, and $n_2(D_k) = k$. So **every odd number is the number of Sylow $2$-subgroups of some group**: for $p = 2$ the congruence is the only restriction.

(b) $n_3(A_4) = 4$ and $n_3(A_5) = 10$ (the pair at the head of the lesson, and Exercise 2). For $7$ and $13$ use maps $x \mapsto ax + b$. Let $q$ be a prime with $q \equiv 1 \pmod 3$. The non-zero residues modulo $q$ form a group under multiplication of order $q - 1$, which is cyclic ([[grp.abelian.finite-subgroup-of-field-cyclic]]), so it has a subgroup $A$ of order $3$. Let $G_q$ be the set of maps $x \mapsto ax + b$ of the integers modulo $q$ with $a \in A$; as in Exercise 8(c) it is a group, of order $3q$. Its Sylow $3$-subgroups have order $3$, and $n_3$ divides $q$, so $n_3$ is $1$ or $q$. The subgroup $T$ of the maps $x \mapsto ax$ has order $3$ and is not normal: for $a \ne 1$ in $A$, conjugating $x \mapsto ax$ by $x \mapsto x + 1$ gives $x \mapsto ax + (1 - a)$, which is not in $T$. So $n_3(G_q) = q$. For $q = 7$, $A = \lbrace 1, 2, 4 \rbrace$; for $q = 13$, $A = \lbrace 1, 3, 9 \rbrace$.

(c) **Claim.** $n_p(G \times H) = n_p(G) \cdot n_p(H)$; the Sylow $p$-subgroups of $G \times H$ are the subgroups $P \times Q$ with $P \in \operatorname{Syl}_p(G)$ and $Q \in \operatorname{Syl}_p(H)$.

*Proof.* Let $R$ be a $p$-subgroup of $G \times H$. Its image under the projection to $G$ is a subgroup of $G$ whose order divides $|R|$, so a $p$-subgroup; by (F1) it lies in some $P \in \operatorname{Syl}_p(G)$. Likewise its image in $H$ lies in some $Q \in \operatorname{Syl}_p(H)$. An element $(g, h)$ of $R$ has $g \in P$ and $h \in Q$, so $R \le P \times Q$, and $P \times Q$ is a $p$-subgroup, of order $|P| \cdot |Q|$. So every $p$-subgroup lies in one of the subgroups $P \times Q$. Hence a Sylow $p$-subgroup $R$ of $G \times H$, lying in some $P \times Q$ and contained in no larger $p$-subgroup, equals it. Conversely each $P \times Q$ is a Sylow $p$-subgroup: a $p$-subgroup containing it lies in some $P' \times Q'$, and then $P \le P'$ and $Q \le Q'$ force $P = P'$ and $Q = Q'$. Different pairs $(P, Q)$ give different subgroups. $\blacksquare$

So the set of numbers that occur as $n_p$ is closed under multiplication.

(d) *Conjecture.* Every number that is $1$ modulo $3$ occurs as $n_3$.

*Test.* The numbers up to $28$ are $1, 4, 7, 10, 13, 16, 19, 22, 25, 28$.

| $n_3$ | a group |
|---|---|
| $1$ | the trivial group |
| $4$ | $A_4$ |
| $7$ | $G_7$ |
| $10$ | $A_5$ |
| $13$ | $G_{13}$ |
| $16$ | $A_4 \times A_4$, by (c) |
| $19$ | $G_{19}$, with $A = \lbrace 1, 7, 11 \rbrace$ |
| $25$ | see below |
| $28$ | $A_4 \times G_7$, by (c) |

For $25$: let $M$ be the linear map of the plane over the field with $5$ elements given by $M(i, j) = (-j, i - j)$. It satisfies $M^2 + M + 1 = 0$, so $M^3 = 1$ and $M \ne 1$, and $M$ fixes no vector except $0$, since $Mv = v$ would give $3v = (M^2 + M + 1)v = 0$. The maps $v \mapsto M^i v + w$ form a group of order $3 \cdot 25 = 75$. In it $n_3$ divides $25$ and is $1$ modulo $3$, so it is $1$ or $25$ (the divisor $5$ is $2$ modulo $3$). The subgroup generated by $M$ is not normal: conjugating $M$ by the translation by $w$ gives $v \mapsto Mv + (w - Mw)$, which is not a power of $M$ when $w \ne 0$. So $n_3 = 25$.

*What is left open.* The number $22$. It is not a prime power, and it is not a product of smaller numbers that are $1$ modulo $3$, so neither (b), (c) nor the construction for $25$ reaches it. The least order a group with $n_3 = 22$ could have is $66$, and that order is excluded by the argument used for order $30$ in [[grp.sylow.false-every-allowed-count-occurs]]: in order $66$, $n_{11}$ divides $6$ and is $1$ modulo $11$, so there is a normal subgroup $Q$ of order $11$; for a Sylow $3$-subgroup $P$ the subgroup $QP$ has order $33$, in which $n_3$ divides $11$ and is $1$ modulo $3$, so $P$ is normal in $QP$ and $n_3(G) = [G : N_G(P)] \le 2$. That settles one order, not all multiples of $66$. In fact the conjecture is false at $22$: a theorem of Marshall Hall (1967) states that no finite group has exactly $22$ Sylow $3$-subgroups. That theorem is quoted here, not proved, and nothing in this lesson's script checks it.

*What else a reader might find.* The construction of (b) works for every prime power $q \equiv 1 \pmod p$ with the field of $q$ elements in place of the integers modulo $q$; the group of order $75$ above is the case $q = 25$ in another dress. For $p = 2$ part (a) settles everything. For odd $p$ this lesson has no such description.

**Techniques.** [[tech.tabulate-and-guess]], [[tech.realise-inside-a-concrete-group]], [[tech.project-onto-a-factor]], [[tech.narrow-the-sylow-count]].

**Where else.** The groups $G_q$ are the non-abelian groups of order $pq$ of [[grp.sylow.order-pq]]; $G_7$ is [[grp.zoo.c7-c3]]. That a value allowed by the congruence need not occur was first seen, with the order fixed, in [[grp.sylow.false-every-allowed-count-occurs]].

</details>

<!-- unit: kind=exercise id=x.grp.sylow.conjugacy-and-counting.19 form=prove marking=judged level=4 check=attacked -->
**Exercise 19.** Let $G$ be a group, possibly infinite, and $p$ a prime. Call a subgroup of $G$ a *$p$-subgroup* if each of its elements has order a power of $p$, and a *maximal $p$-subgroup* if it is a $p$-subgroup contained in no larger $p$-subgroup of $G$. Let $S$ be a maximal $p$-subgroup of $G$ that has only finitely many conjugates. Prove:

(a) the number of conjugates of $S$ is congruent to $1$ modulo $p$;
(b) every $p$-subgroup of $G$ is contained in a conjugate of $S$;
(c) the maximal $p$-subgroups of $G$ are exactly the conjugates of $S$.

(d) Why is this not contradicted by the infinite dihedral group, in which there are maximal $2$-subgroups that are not conjugate?

<details>
<summary>Solution</summary>

Let $\Omega$ be the set of conjugates of $S$, a finite set by hypothesis.

*Step 0: conjugates of $S$ are maximal $p$-subgroups.* Conjugate elements have the same order, so a conjugate of a $p$-subgroup is a $p$-subgroup. If $gSg^{-1} \le Q$ with $Q$ a $p$-subgroup, then $S \le g^{-1}Qg$, a $p$-subgroup, so $S = g^{-1}Qg$ and $gSg^{-1} = Q$.

*Step 1: a $p$-subgroup $T$ that normalises a maximal $p$-subgroup $R$ lies in $R$.* Suppose $T \le N_G(R)$. As in Proof A of [[grp.sylow.normaliser-p-elements]], $RT = TR$, so $RT$ is a subgroup ([[grp.cosets.product-is-subgroup]]). There are no orders to compare, so we show directly that every element of $RT$ has order a power of $p$. Let $x = rt$ with $r \in R$, $t \in T$. We claim $x^k \in R\,t^k$ for all $k \ge 1$. For $k = 1$ it is the equation $x = rt$. If $x^k = r_k t^k$ with $r_k \in R$, then

$$x^{k+1} = r_k t^k \, r t = r_k\,(t^k r t^{-k})\,t^{k+1} \in R\,t^{k+1} ,$$

because $t^k \in N_G(R)$. Let $p^a$ be the order of $t$. Then $x^{p^a} \in R$, so $x^{p^a}$ has order $p^b$ for some $b$, and $x^{p^{a+b}} = e$. So the order of $x$ divides $p^{a+b}$. Hence $RT$ is a $p$-subgroup containing $R$, so $RT = R$ by maximality, and $T \le R$.

*Step 2: a $p$-subgroup $T$ acting on $\Omega$.* $T$ acts on $\Omega$ by conjugation, as in step 1 of Proof A of [[grp.sylow.conjugacy]]. By steps 0 and 1, exactly as in step 2 of that proof, the fixed points are the members of $\Omega$ that contain $T$.

*Step 3: the fixed-point congruence still applies.* $T$ may be infinite, but it acts on the finite set $\Omega$ through its image $\overline{T}$ in the group of permutations of $\Omega$, and $\overline{T}$ is finite. Each element of $\overline{T}$ is the image of an element of $T$, so its order divides a power of $p$. If a prime $q \ne p$ divided $|\overline{T}|$, Cauchy's theorem ([[grp.actions.cauchy]]) would give an element of order $q$ in $\overline{T}$. So $|\overline{T}|$ is a power of $p$. The orbits and fixed points of $\overline{T}$ on $\Omega$ are those of $T$. By [[grp.actions.fixed-point-congruence]], the number of members of $\Omega$ fixed by $T$ is congruent to $|\Omega|$ modulo $p$.

(a) Take $T = S$. A member $R$ of $\Omega$ fixed by $S$ contains $S$, and $R$ is a $p$-subgroup, so $R = S$ by maximality of $S$. So $S$ fixes exactly one member of $\Omega$, and $|\Omega| \equiv 1 \pmod p$.

(b) Let $T$ be any $p$-subgroup. The number of members of $\Omega$ containing $T$ is congruent to $|\Omega| \equiv 1$ modulo $p$, so it is not $0$.

(c) A conjugate of $S$ is a maximal $p$-subgroup by step 0. Conversely a maximal $p$-subgroup $T$ lies in some $R \in \Omega$ by (b), and $R$ is a $p$-subgroup, so $T = R$.

(d) In the infinite dihedral group a maximal $2$-subgroup $\lbrace e, \rho_k \rbrace$ has infinitely many conjugates ([[grp.sylow.false-conjugacy-in-infinite-groups]]), so the hypothesis fails. $\blacksquare$

The finiteness of $G$ was used in the lesson's Proof A only to make $\Omega$ finite and to speak of orders; the existence of a maximal $p$-subgroup, which is (F1) for finite groups, was here part of the hypothesis.

**Techniques.** [[tech.ask-what-the-proof-used]], [[tech.multiply-by-a-normal-subgroup]], [[tech.count-fixed-points-mod-p]].

**Where else.** In an arbitrary group maximal $p$-subgroups exist by Zorn's lemma ([[grp.order.zorn]]), since the union of a chain of $p$-subgroups is a $p$-subgroup; whether they are conjugate is then a question about the group, and [[grp.zoo.infinite-dihedral]] shows that the answer can be no. The device of step 3, replacing a group by its finite image in a symmetric group, is the one behind [[grp.actions.n-factorial]].

</details>

## Techniques in this lesson

**[[tech.act-by-conjugation-on-subgroups]]: let the group permute a family of its subgroups by conjugation.** The stabiliser of a subgroup is its normaliser, so the number of conjugates is the index of the normaliser. Used here in Proof A of the conjugacy theorem (the family is the set of conjugates of $S$), in Proof A of the counting theorem (the family is $\operatorname{Syl}_p(G)$, and $n_p = [G:N_G(S)]$) and in the index factorisation. Where else: the action on Sylow subgroups gives a homomorphism to a symmetric group in [[grp.sylow.no-simple-below-60]] and [[grp.sylow.simple-of-order-60]]; the count of conjugates of an arbitrary subgroup is in the lesson [[lesson.grp.actions.orbit-stabiliser]].

**[[tech.restrict-the-action-to-a-subgroup]]: let only a subgroup act, and see how an orbit breaks up.** The stabiliser of a point in the subgroup $T$ is $T$ intersected with the full stabiliser. Used here whenever one $p$-subgroup acts on a set that $G$ permutes transitively: steps 1 to 5 of Proof A of the conjugacy theorem, part 2 of the counting theorem, the congruence modulo $p^j$ (where every orbit of $S$ is computed), and Exercises 2, 6, 11, 13 and 17. Where else: [[grp.permutations.class-splitting-in-an]], where a conjugacy class of $S_n$ breaks up under $A_n$; [[grp.sylow.frattini-argument]].

**[[tech.count-fixed-points-mod-p]]: for a $p$-group acting on a finite set, the number of fixed points is the size of the set modulo $p$.** Used here in both proofs of conjugacy, both proofs of the congruence $n_p \equiv 1$, Proof B of containment, and Exercises 6, 11, 13, 14 and 19. Where else: [[grp.actions.cauchy]]; [[grp.pgroups.centre-nontrivial]]; [[grp.pgroups.normal-meets-centre]].

**[[tech.interpret-the-fixed-points]]: say in the language of the group what a fixed point is.** A subgroup $R$ fixed under conjugation by $T$ is one that $T$ normalises, and for a Sylow subgroup $R$ that means $T \le R$; a coset $gP$ fixed under multiplication by $H$ means $H \le gPg^{-1}$. Every proof in this lesson that counts fixed points depends on one of these two translations. Used also in Exercises 2, 5, 6, 11 and 14. Where else: the fixed points of conjugation on elements are the centre ([[grp.actions.class-equation]]); fixed cosets give the kernel of the action on cosets ([[grp.actions.coset-action]]).

**[[tech.act-on-cosets]]: let the group, or a subgroup, act on the cosets of a subgroup by left multiplication.** Used here in Proof B of the conjugacy theorem, Proof B of the congruence, Proof B of containment and Exercise 14. Where else: [[grp.actions.n-factorial]], [[grp.actions.smallest-prime-index]], and the tests with factorials in [[grp.sylow.no-simple-below-60]].

**[[tech.turn-coset-equality-into-membership]]: rewrite $aP = bP$ as $b^{-1}a \in P$.** Used here in the displayed chain of Proof B of the conjugacy theorem, in Proof B of the congruence and in Exercise 5. Where else: [[grp.actions.transporter-is-coset]]; the proof that the map of [[grp.homs.first-isomorphism]] is well defined.

**[[tech.multiply-by-a-normal-subgroup]]: the product of a subgroup with one it normalises is a subgroup, of known order.** Used here in Proof A of the lemma ($ST$ is a $p$-subgroup because $T$ normalises $S$), in the order-$30$ argument ($QP$ of order $15$), in Exercise 9 (in the contrapositive) and in Exercise 19 (where the order has to be replaced by an argument on elements). Where else: [[grp.cosets.product-formula]]; [[grp.homs.second-isomorphism]]; [[grp.sylow.order-pqr]].

**[[tech.lift-from-a-quotient]]: find a subgroup in $G/N$ and take its preimage.** Used here in part 3 of the lemma and in Exercise 14(b): a subgroup of order $p$ of $N_G(H)/H$ pulls back to a subgroup containing $H$ with index $p$. Where else: the inductive proof of [[grp.sylow.existence]] through a central quotient; [[grp.pgroups.subgroups-of-every-order]].

**[[tech.squeeze-by-coprime-divisibility]]: a number dividing two coprime numbers is $1$.** Used here in Proof B of the lemma and in Exercise 12 (the image of a $p$-subgroup in a quotient of order prime to $p$), and in Exercise 4(d) for $P \cap Q$. Where else: [[grp.foundations.commuting-coprime-orders]]; [[grp.products.crt]].

**[[tech.slide-across-the-diamond]]: pass between $PN/N$ and $P/(P \cap N)$.** Used in Exercise 12. Where else: [[grp.homs.second-isomorphism]]; [[grp.solvable.closure-properties]].

**[[tech.choose-an-extremal-object]]: take an object of largest size and show it has the property wanted.** Used here in (F1) and in the fourth proof of existence: a $p$-subgroup of largest order cannot be enlarged, and then its index is prime to $p$. Where else: [[grp.pgroups.maximal-subgroups]]; [[grp.series.composition-series]].

**[[tech.narrow-the-sylow-count]]: list the divisors of $m$ that are $1$ modulo $p$.** Used here in the examples in $S_4$ and in order $20$, in the order-$30$ argument (inside the subgroup of order $15$), and in Exercises 1, 3, 4, 8, 16 and 18. Where else: [[grp.sylow.order-pq]], [[grp.sylow.order-p2q]], [[grp.sylow.order-pqr]], [[grp.sylow.no-simple-below-60]].

**[[tech.count-elements-by-order]]: each subgroup of prime order $q$ holds $q - 1$ elements of order $q$, and two such subgroups share only $e$.** Used in Exercise 2 to find $n_5$ and $n_3$ of $A_5$ from the numbers of elements. Where else: [[grp.foundations.cyclic-by-counting]]; [[grp.zoo.a5]].

**[[tech.count-elements-until-no-room]]: count the elements that many Sylow subgroups of prime order force, and compare with the order.** Used in the proof that no group of order $30$ has $n_5 = 6$. Where else: [[grp.sylow.order-p2q]], [[grp.sylow.order-pqr]], [[grp.classification.order-30]].

**[[tech.normalise-a-sylow-intersection]] and [[tech.use-the-smallest-prime-divisor]].** Used together in Exercise 16: two Sylow subgroups meeting in a subgroup $D$ of index $p$ both normalise $D$, because index $p$ is the smallest prime index in a $p$-group, and then $N_G(D)$ is large. Where else: [[grp.sylow.no-simple-below-60]], [[grp.sylow.simple-of-order-60]]; [[grp.actions.smallest-prime-index]].

**[[tech.compare-sizes-to-force-equality]]: an orbit at least as large as the set is the set.** Used in Exercise 13(a). Where else: Exercise 3 of [[lesson.grp.actions.orbit-stabiliser]], where an orbit of rotations of a solid is forced to be all the vertices.

**[[tech.recognise-a-product-from-inside]] and [[tech.project-onto-a-factor]].** The first is used in Exercise 4(d): two normal Sylow subgroups with trivial intersection whose product is $G$. The second in Exercise 18(c): a $p$-subgroup of $G \times H$ is studied through its two projections. Where else: [[grp.products.internal-direct-product]]; [[grp.nilpotent.finite-characterisation]]; [[grp.products.goursat]].

**[[tech.realise-inside-a-concrete-group]] and [[tech.tabulate-and-guess]].** Used in Exercises 8(c) and 18: groups of maps $x \mapsto ax + b$ supply prescribed values of $n_3$, and a table of the values reached suggests a conjecture and shows where it stops. Where else: [[grp.sylow.order-pq]]; [[grp.zoo.f20]], [[grp.zoo.c7-c3]].

**[[tech.test-against-infinite-groups]] and [[tech.ask-what-the-proof-used]].** The first is the false statement about the infinite dihedral group. The second is Exercise 19, which rereads Proof A and keeps only what it used: a maximal $p$-subgroup with finitely many conjugates. Where else: [[grp.zoo.infinite-dihedral]]; [[grp.abelian.torsion-subgroup]], where statements about finite abelian groups are tested on infinite ones.

Exercises 7, 10 and 15 use no technique from the registry; each says in its solution what it does instead. The move of Exercise 15, applying the conjugacy theorem inside a subgroup that contains two Sylow subgroups, has no entry in the registry yet.

## Connections

- **What the results use.** The lemma uses Cauchy's theorem ([[grp.actions.cauchy]]), the product formula ([[grp.cosets.product-formula]]) and the correspondence theorem ([[grp.homs.correspondence]]). Everything after it uses the fixed-point congruence ([[grp.actions.fixed-point-congruence]]) and the orbit–stabiliser theorem ([[grp.actions.orbit-stabiliser]]). The existence theorem [[grp.sylow.existence]] of the previous lesson is used only in Proof B of conjugacy and Proof B of the full order; the route lemma, step 4 of Proof A of conjugacy, index factorisation is independent of it and proves it again. The counting theorem is not on that route.
- **The two formulations of the definition.** [[grp.sylow.maximal-has-full-order]] together with (F3) shows that "maximal $p$-subgroup" and "subgroup of order $p^n$" are the same notion in a finite group. From here on the cluster uses whichever is convenient.
- **Containment and conjugacy.** [[grp.sylow.containment]] generalises [[grp.sylow.conjugacy]]: conjugacy is containment for a $p$-subgroup that is itself maximal.
- **Same idea in two packagings.** Proof B of conjugacy and the descent of a Sylow subgroup to a subgroup, in the previous lesson, are one argument: a subgroup acting on the cosets of a subgroup of order $p^n$ has an orbit of size prime to $p$. For a $p$-subgroup that orbit is a point.
- **What uses these results.** Every later lesson of the cluster. Conjugacy is the engine of the Frattini argument ([[grp.sylow.frattini-argument]]); part 4 of the lemma gives that $N_G(P)$ is its own normaliser ([[grp.sylow.normaliser-self-normalising]]); the counting theorem is the first step for the groups of order $pq$ ([[grp.sylow.order-pq]]), $p^2q$ ([[grp.sylow.order-p2q]]) and $pqr$ ([[grp.sylow.order-pqr]]), and for [[grp.sylow.no-simple-below-60]]; the congruence modulo $p^2$, read backwards as in Exercise 16, finds two Sylow subgroups with a large intersection.
- **What they contrast with.** For a Sylow $p$-subgroup the index of $S$ in its normaliser is prime to $p$; for any other $p$-subgroup it is divisible by $p$ (Exercise 14), as inside a $p$-group ([[grp.pgroups.normalisers-grow]]). The number of all subgroups of a given $p$-power order is $1$ modulo $p$ ([[grp.pgroups.counting-subgroups]]), but below the full power they need not be conjugate, and the number of conjugates of one of them need not be $1$ modulo $p$.
- **What generalises them.** For a set of primes in place of one prime, existence and conjugacy hold in finite solvable groups ([[grp.solvable.hall-existence]]) and fail in general; for a prime power or another integer in place of $p$ they fail already in order $8$ and $12$ ([[grp.sylow.false-prime-power-in-place-of-prime]]). In infinite groups conjugacy holds for a maximal $p$-subgroup with finitely many conjugates (Exercise 19) and can fail otherwise ([[grp.sylow.false-conjugacy-in-infinite-groups]]).
- **What they are easily confused with.** "Subgroups of the same $p$-power order are conjugate" (false below the full power); "every value of $n_p$ that passes the two tests occurs" (false at order $30$); "$n_p \equiv 1$ modulo the order of $S$" (true only under a condition on intersections). Each is a false statement above with a witness.
- No connection outside group theory was looked for.

## Check record

**Attack, round 1 (5 December 2026).** One attacking agent, given only the lesson file, read the whole lesson: the front matter, the facts (F1) to (F3), every unit from the pair to the last exercise, the techniques section, the connections and this record. It re-derived every proof and solution by hand, retraced each *Uses* line and the order of proof, and found no circular proof: the lemma uses no Sylow theorem, Proof A of conjugacy uses the lemma, (F2) and the fixed-point congruence, and Proof A of the full order uses step 4 of that proof, part 3 of the lemma, the orbit–stabiliser theorem and the multiplicativity of the index, so the fourth proof of existence is not circular. It recomputed every concrete claim by brute force in its own Python, finding Sylow subgroups as maximal $p$-subgroups without using their orders, and everything it recomputed agreed with the lesson. It also computed $D_{36}$, of order $72$. Counts: error 1, gap 2, unclear 5, nit 4; 12 objections in all. The writer checked each again before answering it.

1. *Error: the bookkeeping of where the existence theorem is used* (front matter, the introduction to the Proofs, the proof of the collected statement). Accepted. The proof of the collected statement cited [[grp.sylow.existence]] and listed it in its *Uses*, against the front matter's "only two"; and most proofs did not say whether they use it, against the introduction. Fixed: part 1 of the collected statement now takes a Sylow subgroup from (F1) and its order from Proof A of the full order, which is the fourth proof of existence, and its *Uses* no longer lists the existence theorem; the introduction now says that only Proof B of conjugacy and Proof B of the full order use it, and that each says so. The front matter is then true as it stands.
2. *Gap: the converse of part 2 for every exponent* ([[grp.sylow.counting-mod-higher-power]], [[grp.sylow.false-converse-of-higher-power-congruence]]). Accepted. The witnesses covered only the exponent $2$. Fixed: the false statement now proves, for every $j \ge 2$, that $D_k$ with $k = 2^{j-1}(2^j + 1)$ has $n_2 = 2^j + 1 \equiv 1 \pmod{2^j}$ while any two Sylow $2$-subgroups meet with index $2$. The script asserts the arithmetic for $j \le 30$ and the groups for $j = 2, 3, 4$ ($D_{10}$, $D_{36}$, $D_{136}$). The claim for every $j$ rests on the proof in the unit.
3. *Gap: Exercise 12, second solution.* Accepted. It did not say why a Sylow $p$-subgroup of $G$ is one of $N$. Fixed: one sentence added, by (F3) in $N$.
4. *Unclear: a forward reference in the order of proof* (introduction to the Proofs, Proof A of counting, Connections). Accepted. Part 3 of the counting theorem uses the full order, which is proved after it. Fixed: the introduction now states the order of dependence and the one forward reference; part 3 of Proof A of counting says that the full-order theorem is proved below without the counting theorem; the route to existence in Connections is now "lemma, step 4 of Proof A of conjugacy, index factorisation". The units were not moved.
5. *Unclear: what of Proof A survives in infinite groups* (the comparison of the two proofs of the lemma; "Which generalises" in the comparison of the proofs of conjugacy). Accepted: Exercise 19 rewrites two steps, so the idea survives, not the proof. Fixed in both places, and in the same sentence of [[grp.sylow.false-conjugacy-in-infinite-groups]].
6. *Unclear: $e$ both the identity and an exponent.* Accepted. The exponent is now $j$ throughout the theorem, its proof, the examples, Exercises 16 and 17, the comparison of the proofs of the congruence and the techniques section.
7. *Unclear: the script's method of finding Sylow subgroups* (this record). Accepted, and fixed in the script instead of only in the text: the script now finds every $p$-subgroup by enlarging one $p$-element at a time from the trivial subgroup, and takes the maximal ones, so it checks formulation (A) in every group without any assumption on generators (see **Script** below).
8. *Unclear: (F2) missing from two Uses lines* (the index factorisation and the fourth proof of existence). Accepted. Step 4 of Proof A of conjugacy applies the lemma to members of $\Omega$, which needs (F2). Fixed: (F2) is added to both *Uses* lines and to the paragraph "No circle".
9. *Nit: the table of what each part rests on, and the front matter on (F1) to (F3).* Accepted. The lemma row now lists Cauchy's theorem, the product formula, Lagrange's theorem, the quotient group and the correspondence theorem; the front matter says "used in most proofs".
10. *Nit: $n_3 = 28$ missing from the list of instances.* Accepted. The script now asserts $n_3(A_4 \times G_7) = 28$, and the list below includes it.
11. *Nit: the witness $C_2$ of [[grp.sylow.false-normalising-p-subgroup-lies-inside]] not recorded.* Accepted. The script now asserts the witness in $C_2$ and that the trivial group has no other $p$-subgroup, as well as the witness in $V_4$.
12. *Nit: "Proof B uses maximality once".* Accepted. Now "for part 1, Proof B uses maximality only through part 3", with a note that part 4 uses it again in both proofs.

Open after round 1: none. Rejected: none. Disputed: none.

**Units whose text changed after round 1:** [[grp.sylow.counting-mod-higher-power]], [[grp.sylow.sylow-theorems]] (the table), [[grp.sylow.normaliser-p-elements.proof-no-p-part-in-the-quotient]] (the comparing paragraph, which sits inside this unit), [[grp.sylow.conjugacy.proof-fixed-coset]] (the comparing paragraph), [[grp.sylow.counting.proof-orbit-stabiliser-on-sylows]], [[grp.sylow.counting.proof-fixed-cosets-of-the-sylow]] (the comparing paragraph: the exponent and one reference), [[grp.sylow.maximal-has-full-order.proof-index-factorisation]], [[grp.sylow.existence.proof-maximal-subgroup-index]], [[grp.sylow.sylow-theorems.proof-assemble]], [[grp.sylow.counting-mod-higher-power.proof-orbits-of-one-sylow]] (exponent only), [[grp.sylow.eg-sylow-subgroups-of-s4]] (exponent only), [[grp.sylow.eg-order-twenty]] (exponent only), [[grp.sylow.eg-higher-power-congruence]] (exponent only), [[grp.sylow.false-converse-of-higher-power-congruence]], [[grp.sylow.false-conjugacy-in-infinite-groups]], [[x.grp.sylow.conjugacy-and-counting.12]], [[x.grp.sylow.conjugacy-and-counting.16]] (exponent only), [[x.grp.sylow.conjugacy-and-counting.17]] (exponent only). Outside the units, the front matter, the introduction to the Proofs, the techniques section, the connections and this record changed. These units, with the units of the error and the two gaps, were re-examined in round 2, below. Every unit is marked `attacked` because the round 1 attacker read and examined all of them.

**Attack, round 2 (5 December 2026).** A fresh attacking agent, given only the lesson file, read the front matter, the facts (F1) to (F3), the introduction to the Proofs, this record and the 18 units listed above as changed after round 1, together with the units they cite or that cite them: Proof A of the lemma, Proof A of conjugacy, Proof B of the full order, both proofs of containment, the second proof of [[grp.sylow.normal-iff-unique]], Exercises 13, 14, 18 and 19, the techniques section and the connections. These include the units of the round-1 error and gaps. It re-derived every listed proof and solution by hand and retraced the route to existence through the new part 1 of the collected statement: Proof A of the full order uses steps 1 to 4 of Proof A of conjugacy, part 3 of the lemma, the orbit–stabiliser theorem and the multiplicativity of the index, none of which uses the existence, counting or conjugacy theorems, so there is no circle; and only Proof B of conjugacy and Proof B of the full order cite [[grp.sylow.existence]]. It brute-forced the family $D_k$ in its own Python for $j = 2, 3, 4$ ($D_{10}$, $D_{36}$, $D_{136}$: $n_2 = 5, 9, 17$, Sylow orders $4, 8, 16$, every intersection $\langle c \rangle$ of index $2$, orbit sizes $1, 2, 2$; $1, 2^4$; $1, 2^8$), and recomputed Exercise 17 in $S_3 \times S_3$, Exercise 16 in $C_3 \times A_4$, the infinite dihedral witness, the Sylow $2$-subgroups of $S_4$ and the claims about $A_5$ and $A_6$; all agreed with the lesson. It found the round-1 error and both gaps resolved, and this record accurate. Counts: error 0, gap 0, unclear 0, nit 5. The writer checked each again before answering it.

1. *Nit: the proof of the collected statement names "Proof A" only once* ([[grp.sylow.sylow-theorems.proof-assemble]]). Accepted: its closing "Not the existence theorem" is true only with the Proofs A of conjugacy, containment, counting and the full order, since conjugacy and the full order also have Proofs B that use existence. Fixed: one sentence added after the *Idea* saying that those four are taken with their Proofs A, none of which uses the existence theorem.
2. *Nit: two rows of the table leave out what the proofs use* ([[grp.sylow.sylow-theorems]]). Accepted. The row for the full order now adds (F2) and the multiplicativity of the index, and the row for the congruence adds (F2). For the same reason (F2) is added to the rows for conjugacy and for the formula $n_p = [G : N_G(S)]$, whose proofs list it, and (F1) to the row for containment.
3. *Nit: "Proof A uses only step 4 of the proof of conjugacy"* (the introduction to the Proofs, not a unit). Accepted: step 4 rests on steps 1 to 3, and Proof A was not named. Fixed: "Proof A of the full order uses steps 1 to 4 of Proof A of conjugacy, not its conclusion".
4. *Nit: three reasons in the front matter's `assumes` do not match the proofs* (not a unit). Accepted after checking each *Uses* line: the proof of the congruence modulo a higher power does not use the fixed-point congruence. Fixed: the reason for [[grp.actions.fixed-point-congruence]] now names both proofs of conjugacy, both proofs of the congruence, the index factorisation, Proof B of containment and Exercises 11, 13, 14 and 19; the reason for [[grp.actions.orbit-stabiliser]] adds the index factorisation; the reason for [[grp.actions.coset-action]] adds Proof B of containment.
5. *Nit: Exercise 12* ([[x.grp.sylow.conjugacy-and-counting.12]]). Accepted. The second solution now says that a Sylow $p$-subgroup $Q$ of $N$ exists by (F1) applied in $N$. On the second point: the format asks `assumes` to list what the default route takes as known, and exercises are meant to draw on other lessons without saying so, so the citation of [[grp.homs.second-isomorphism]] in the first solution was not an error; the entry has been added to `assumes` anyway, marked as used only by Exercise 12.

Open after round 2: none. Rejected: none. Disputed: none.

**Units whose text changed after round 2:** [[grp.sylow.sylow-theorems]] (the table), [[grp.sylow.sylow-theorems.proof-assemble]] (one sentence), [[x.grp.sylow.conjugacy-and-counting.12]] (one clause). Outside the units, the front matter (three `assumes` reasons, one new `assumes` entry, `checks.attack`), the introduction to the Proofs and this record changed. These edits have not been re-examined by an attacker, and no further round is planned. None of them adds a concrete claim, so the script is unchanged.

**Script.** `checks/conjugacy_and_counting.py` finds Sylow subgroups by formulation (A), without using their order: starting from the trivial subgroup it enlarges each $p$-subgroup found by one $p$-element at a time, which reaches every $p$-subgroup, and keeps those that no single element enlarges, which are exactly the maximal $p$-subgroups. Each time it does so, it asserts for that group and prime: every maximal $p$-subgroup found has order $p^n$; they form one conjugacy class; $n_p = [G : N_G(S)]$; $n_p \equiv 1 \pmod p$; $n_p$ divides $m$; $p \nmid [N_G(S) : S]$; and every $p$-element of $N_G(S)$ lies in $S$. This is done for $S_3$, $A_4$, $S_4$, $A_5$, $A_6$, $D_4$, $D_6$, $D_{10}$, the dihedral groups $D_k$ for the $k$ used, the group of order $20$ of maps modulo $5$, $C_{20}$, the four groups of order $30$, $S_3 \times C_3$, $S_3 \times S_3$, $C_3 \times A_4$, $A_4 \times A_4$ and $A_4 \times G_7$ (for $p = 3$), the groups $D_{36}$ and $D_{136}$, and the groups of maps modulo $7$, $13$ and $19$.

The units marked `script` have all their concrete claims asserted:

- the pair (the three and the four subgroups, how conjugation moves them, the orbit sizes);
- the example in $S_4$ (the three subgroups of order $8$ element by element, their intersections, the normalisers, all orbit sizes, and the table of fixed cosets);
- the example in order $20$ (the lists of allowed values, the five Sylow $2$-subgroups of $D_{10}$ as listed and their intersections, the orbit sizes $1, 2, 2$ and $1, 4$);
- the example on the congruence modulo $p^2$ ($A_5$, $A_6$ with its ten splittings, $S_4$);
- six false statements: the witnesses in $V_4$ and $S_4$; in $D_4$; in $C_2$ and $V_4$; in $D_5$ and $D_{10}$ with the bounds $10$, $30$, $20$ and $90$, and the family $D_k$ for every $j \ge 2$ (its arithmetic for $j \le 30$ and the groups for $j = 2, 3, 4$; the general case is proved in the unit); the Sylow numbers of the four groups of order $30$, the arithmetic of the proof, and the claim that below order $30$ every allowed value occurs in one of the groups named; the three subgroups of order $4$ of $D_4$ and the absence of a subgroup of order $6$ in $A_4$;
- Exercises 1, 2, 3, 4, 8 and 17 (every number in the answers), the witness of Exercise 15(c), and the arithmetic and the example of Exercise 16.

The script also asserts **instances only**, which do not earn the mark `script`: the conjugation formulas and the parity invariant for the infinite dihedral group in a window of maps; the statements of Exercises 9, 10, 11, 12, 13, 14 and 15(a) on several small groups (for Exercises 11 and 14 over every $p$-subgroup of each group); and for Exercise 18 the values $n_2(D_k) = k$ for odd $k \le 15$ and $n_3 = 4, 7, 10, 13, 16, 19, 25, 28$ in the groups named. The script asserts nothing about the value $22$ in Exercise 18: the theorem quoted there is not proved in this lesson and not checked.

**Not checked by a script.** The general proofs. The non-circularity of the route (the lemma, then step 4 of Proof A of conjugacy, then the index factorisation, then existence) rests on reading the *Uses* lines; the attackers of rounds 1 and 2 each retraced it and found no circle.
