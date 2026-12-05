---
id: lesson.grp.series.series-and-refinements
title: Normal and subnormal series, factors and refinements
cluster: grp.series
state: draft
assumes:
  - id: grp.series.subnormal-subgroup
    reason: Every statement is about series, subnormal series, normal series and their factors and length, as defined in that unit.
  - id: grp.series.refinement
    reason: The pair, the examples of C_12, the false statements on equivalence and on refining, and Exercises 6, 7 and 16 use refinements, proper refinements and equivalent series.
  - id: grp.cosets.index-multiplicative
    reason: Proof A of the order formula is repeated use of [G:K] = [G:H][H:K] for K <= H <= G, with its remark that the left side is finite exactly when both factors are.
  - id: grp.cosets.transversal
    reason: Proof B of the order formula chooses a left transversal of each term in the term above it.
  - id: grp.cosets.quotient-group
    reason: The factors of a subnormal series are quotient groups; their elements are cosets, so the order of a factor is an index.
  - id: grp.cosets.lagrange
    reason: Exercises 2, 5 and 13 and the example of classes of groups compute orders of subgroups and of quotients from Lagrange's theorem.
  - id: grp.cosets.index-two-normal
    reason: The examples of D_4 and the solutions of Exercises 1, 2 and 5 use that a subgroup of index 2 is normal.
  - id: grp.cosets.dedekind-law
    reason: Proof A of the theorem on induced series and the solution of Exercise 12 identify G_i ∩ G_(i+1)N with G_(i+1)(G_i ∩ N).
  - id: grp.homs.first-isomorphism
    reason: Proof B of the theorem on induced series, the proof of the splicing theorem and the solution of Exercise 12 find a factor as the image of a homomorphism and its kernel.
  - id: grp.homs.second-isomorphism
    reason: Proof A of the theorem on induced series applies it inside each term G_i; so does the solution of Exercise 12.
  - id: grp.homs.third-isomorphism
    reason: Proof A of the theorem on induced series and Exercise 16 identify (A/C)/(B/C) with A/B.
  - id: grp.homs.correspondence
    reason: The splicing theorem pulls a series of G/N back to subgroups of G containing N, and Exercise 16 reads a refinement between two terms as a chain in a quotient.
  - id: grp.homs.quotient-universal-property
    reason: Proof B of the theorem on induced series factors a homomorphism defined on G_i through G_i/G_(i+1).
  - id: grp.foundations.subgroups-of-cyclic
    reason: The pair, the example of C_12, the example of classes of groups and Exercises 11, 15 and 16 use that a cyclic group has exactly one subgroup of each order dividing its order and that subgroups of cyclic groups are cyclic.
  - id: grp.classification.order-up-to-7
    reason: The minimality claims in two false statements run through the list of groups of order less than 8.
  - id: grp.classification.order-8
    reason: Exercise 5 runs through the five groups of order 8.
  - id: grp.pgroups.centre-nontrivial
    reason: The solution of Exercise 13 starts from a central element of order p in a non-trivial finite p-group.
techniques: [tech.restrict-and-project-a-series, tech.slide-across-the-diamond, tech.lift-from-a-quotient, tech.assemble-from-normal-subgroup-and-quotient, tech.apply-dedekind-modular-law, tech.induct-along-a-series, tech.induct-through-the-centre, tech.choose-an-extremal-object, tech.distinguish-by-an-invariant, tech.search-the-small-groups-first, tech.test-against-infinite-groups, tech.tabulate-and-guess, tech.drop-a-hypothesis]
connections:
  - from: grp.series.series-on-subgroups-and-quotients
    rel: uses
    to: grp.homs.second-isomorphism
    reason: In Proof A, (H ∩ G_i)/(H ∩ G_(i+1)) is identified with (H ∩ G_i)G_(i+1)/G_(i+1), a subgroup of G_i/G_(i+1), by the second isomorphism theorem applied inside G_i.
  - from: grp.series.splicing-series
    rel: uses
    to: grp.homs.correspondence
    reason: A series of G/N is pulled back term by term to a series of subgroups from G down to N, and normality of a term in G corresponds to normality of its image in G/N.
  - from: grp.series.order-from-factors
    rel: uses
    to: grp.cosets.index-multiplicative
    reason: Proof A multiplies the indices [G_i:G_(i+1)] down the chain, one application of the two-step formula for each term.
  - from: grp.series.series-with-factors-in-a-class
    rel: uses
    to: grp.series.splicing-series
    reason: The extension part of the theorem is the splicing theorem applied to series of N and of G/N with factors in the class.
  - from: grp.solvable.closure-properties
    rel: specialises
    to: grp.series.series-with-factors-in-a-class
    reason: A solvable group is one with a subnormal series with abelian factors; the class of abelian groups is closed under subgroups and quotients, so the theorem gives closure of solvability under subgroups, quotients and extensions.
  - from: grp.series.series-with-factors-in-a-class
    rel: contrasts-with
    to: grp.series.false-normal-series-class-closed-under-extensions
    reason: With subnormal series the extension part holds for every class; with normal series it fails for the class of cyclic groups, witnessed by A_4 with N = V_4.
  - from: x.grp.series.series-and-refinements.12
    rel: specialises
    to: grp.series.schreier-refinement
    reason: Inserting G_(i+1)(G_i ∩ N) between G_i and G_(i+1) is the refinement that Schreier's theorem builds from the given series and the series G ≥ N ≥ 1, and the two isomorphisms of the exercise are the factor matching of that theorem in this case.
checks:
  scripts: [checks/series_and_refinements.py]
  attack: {date: null, objections: 0, open: 0, note: "not yet attacked"}
---

# Normal and subnormal series, factors and refinements

Throughout, $G$ is a group with identity $e$, written $1$ when it stands for the trivial subgroup. A *series* of $G$ is a chain $G = G_0 \ge G_1 \ge \cdots \ge G_n = 1$, written from the top; it is *subnormal* when each $G_{i+1}$ is normal in $G_i$, and then its *factors* are the quotients $G_i / G_{i+1}$; it is *normal* when every $G_i$ is normal in $G$; its *length* is $n$, counting repeated terms ([[grp.series.subnormal-subgroup]]). A *refinement* of a series is a series that contains it as a subsequence, and two subnormal series are *equivalent* when they have the same length and their lists of factors agree up to order and isomorphism ([[grp.series.refinement]]). Lesson [[lesson.grp.series.subnormal-series]] set these up. This lesson asks what the factors of a series know about the group: its order, the series it induces on subgroups and quotients, how series of a normal subgroup and of its quotient glue together, and which properties of factors survive all three operations. Where a count of factors ignores the trivial ones, it says "non-trivial factors"; "length" always counts every step.

## Two cases first

<!-- unit: kind=pair id=grp.series.pair-two-chains-in-z12 check=script -->
**Two chains in the cyclic group of order 12.**

Write the cyclic group of order $12$ additively as $\mathbb{Z}/12 = \lbrace 0, 1, \dots, 11 \rbrace$, with addition modulo $12$. For a divisor $d$ of $12$, let $\langle d \rangle$ be the subgroup generated by $d$; it has $12/d$ elements.

*Case 1.* The chain

$$\mathbb{Z}/12 \ \ge\ \langle 2 \rangle = \lbrace 0, 2, 4, 6, 8, 10 \rbrace \ \ge\ \langle 4 \rangle = \lbrace 0, 4, 8 \rbrace \ \ge\ 0 .$$

The group is abelian, so every subgroup is normal and this is a subnormal series. Its terms have orders $12, 6, 3, 1$. Its factors have orders $12/6 = 2$, $6/3 = 2$ and $3$; a group of prime order is cyclic, so the factors are $C_2, C_2, C_3$, in that order from the top.

*Case 2.* The chain

$$\mathbb{Z}/12 \ \ge\ \langle 3 \rangle = \lbrace 0, 3, 6, 9 \rbrace \ \ge\ \langle 6 \rangle = \lbrace 0, 6 \rbrace \ \ge\ 0 .$$

Its terms have orders $12, 4, 2, 1$, and its factors are $C_3, C_2, C_2$, in that order from the top.

**Prompt.** The two series have no term in common except the ends. Write down what is nevertheless the same for the two of them. Then multiply the orders of the factors in each case, and say why the answer could not have been anything else.

<details>
<summary>What the two cases share</summary>

The two lists of factors are the same up to order: each consists of two copies of $C_2$ and one of $C_3$. So the two series are equivalent in the sense of [[grp.series.refinement]], although their middle terms differ even in their orders ($6$ and $3$ against $4$ and $2$).

In each case the orders of the factors multiply to $2 \cdot 2 \cdot 3 = 12$, the order of the group. That is forced: the order of each factor is the index of one term in the one above it, and indices multiply down a chain. This is the first theorem below, [[grp.series.order-from-factors]].

There is more. Neither series can be refined further by inserting a new subgroup, since every factor has prime order. That two such unrefinable series have the same factors is no accident of $\mathbb{Z}/12$: it is the Jordan–Hölder theorem, [[grp.series.jordan-holder]], proved two lessons on.

</details>

## Statements

The definitions of series, factors, refinement and equivalence are those of lesson [[lesson.grp.series.subnormal-series]], recalled above. One further definition gives a name to a property of the factors.

<!-- unit: kind=definition id=grp.series.poly-x check=none -->
**Definition (classes of groups; poly-$\mathcal{X}$ groups).** A *class of groups* $\mathcal{X}$ is a collection of groups that contains the trivial group and contains every group isomorphic to one of its members. It is

- *closed under subgroups* if every subgroup of a member is a member;
- *closed under quotients* if $G/N$ is a member whenever $G$ is a member and $N \trianglelefteq G$;
- *closed under extensions* if $G$ is a member whenever $G$ has a normal subgroup $N$ such that $N$ and $G/N$ are members.

A group $G$ is *poly-$\mathcal{X}$* if it has a subnormal series all of whose factors lie in $\mathcal{X}$.

Repeated terms do not matter here. If $G_{i+1} = G_i$ in a subnormal series, deleting $G_{i+1}$ leaves a subnormal series (the next term $G_{i+2}$ is normal in $G_{i+1}$, which is $G_i$) whose factors are the old ones with one trivial factor removed; inserting a repeated term adds one trivial factor. Since $\mathcal{X}$ contains the trivial group, $G$ is poly-$\mathcal{X}$ exactly when it has a subnormal series without repetition whose factors lie in $\mathcal{X}$.

For the class of abelian groups the poly-$\mathcal{X}$ groups are the solvable groups ([[grp.solvable.solvable-group]]); for the class of cyclic groups they are called *polycyclic*.

<!-- unit: kind=theorem id=grp.series.order-from-factors check=none -->
**Theorem (the order from the factors).**

1. Let $G = G_0 \ge G_1 \ge \cdots \ge G_n$ be a finite chain of subgroups of $G$; no normality is assumed, and $G_n$ need not be trivial. Then the index $[G : G_n]$ is finite if and only if every index $[G_i : G_{i+1}]$ is finite, and then

$$[G : G_n] = [G_0 : G_1]\,[G_1 : G_2] \cdots [G_{n-1} : G_n] .$$

2. Let $G = G_0 \ge \cdots \ge G_n = 1$ be a subnormal series of $G$. Each factor has order $|G_i / G_{i+1}| = [G_i : G_{i+1}]$. So $G$ is finite if and only if every factor is finite, and then $|G|$ is the product of the orders of the factors, or equally of the non-trivial factors.

<!-- unit: kind=theorem id=grp.series.series-on-subgroups-and-quotients check=none -->
**Theorem (a subnormal series induces subnormal series on subgroups and quotients).** Let $G = G_0 \ge G_1 \ge \cdots \ge G_n = 1$ be a subnormal series of $G$.

1. *Subgroups.* Let $H \le G$. Then

$$H = H \cap G_0 \ \ge\ H \cap G_1 \ \ge\ \cdots\ \ge\ H \cap G_n = 1$$

is a subnormal series of $H$ of the same length $n$, and for each $i$

$$\frac{H \cap G_i}{H \cap G_{i+1}} \ \cong\ \frac{(H \cap G_i)\, G_{i+1}}{G_{i+1}} ,$$

a subgroup of the factor $G_i / G_{i+1}$.

2. *Quotients.* Let $N \trianglelefteq G$. Then each $G_i N$ is a subgroup of $G$ containing $N$, and

$$G/N = G_0 N / N \ \ge\ G_1 N / N \ \ge\ \cdots\ \ge\ G_n N / N = 1$$

is a subnormal series of $G/N$ of the same length $n$. Its $i$-th factor is isomorphic to $G_i N / G_{i+1} N$, and

$$\frac{G_i N}{G_{i+1} N} \ \cong\ \frac{G_i}{G_{i+1}(G_i \cap N)} \ \cong\ \frac{G_i / G_{i+1}}{G_{i+1}(G_i \cap N) / G_{i+1}} ,$$

a quotient of the factor $G_i / G_{i+1}$ by a normal subgroup.

3. If the given series is a normal series of $G$, then the series in 1 is a normal series of $H$ and the series in 2 is a normal series of $G/N$.

The induced series may have repeated terms even when the given one has none; examples follow.

<!-- unit: kind=theorem id=grp.series.splicing-series check=none -->
**Theorem (splicing a series of a quotient onto a series of a normal subgroup).** Let $N \trianglelefteq G$ and let $\pi : G \to G/N$ be the quotient map.

1. Let $G/N = Q_0 \ge Q_1 \ge \cdots \ge Q_m = 1$ be a subnormal series of $G/N$ and $N = N_0 \ge N_1 \ge \cdots \ge N_k = 1$ a subnormal series of $N$. Put $M_i = \pi^{-1}(Q_i)$, the set of $g \in G$ with $gN \in Q_i$. Then

$$G = M_0 \ \ge\ M_1 \ \ge\ \cdots\ \ge\ M_m = N = N_0 \ \ge\ N_1 \ \ge\ \cdots\ \ge\ N_k = 1$$

is a subnormal series of $G$ of length $m + k$, with $M_i / M_{i+1} \cong Q_i / Q_{i+1}$ for $i < m$. So its factors are those of the series of $G/N$ followed by those of the series of $N$. It is called the series *spliced* from the two.

2. Every subnormal series of $G$ that has $N$ as a term arises in this way from exactly one pair of series: if $G_m = N$, the pair is $Q_i = G_i / N$ for $i \le m$ and $N_j = G_{m+j}$.

3. The spliced series is a normal series of $G$ if and only if the series of $G/N$ is a normal series of $G/N$ and every $N_j$ is normal in $G$, not only in $N$.

<!-- unit: kind=theorem id=grp.series.series-with-factors-in-a-class check=none -->
**Theorem (poly-$\mathcal{X}$ groups under subgroups, quotients and extensions).** Let $\mathcal{X}$ be a class of groups ([[grp.series.poly-x]]).

1. If $\mathcal{X}$ is closed under subgroups, every subgroup of a poly-$\mathcal{X}$ group is poly-$\mathcal{X}$.
2. If $\mathcal{X}$ is closed under quotients, every quotient of a poly-$\mathcal{X}$ group is poly-$\mathcal{X}$.
3. For every class $\mathcal{X}$, with no closure assumed: if $N \trianglelefteq G$ and both $N$ and $G/N$ are poly-$\mathcal{X}$, then $G$ is poly-$\mathcal{X}$. So the poly-$\mathcal{X}$ groups form a class closed under extensions.
4. If $\mathcal{X}$ is closed under subgroups and under quotients and $N \trianglelefteq G$, then $G$ is poly-$\mathcal{X}$ if and only if both $N$ and $G/N$ are.

Each closure hypothesis is needed for the part that names it, and part 3 fails for normal series in place of subnormal series, although parts 1 and 2 survive; the witnesses are false statements below.

## Proofs

<!-- unit: kind=proof id=grp.series.order-from-factors.proof-multiply-indices-down-the-chain of=grp.series.order-from-factors check=none -->
**Proof A of the order formula: multiply the indices down the chain.**

*Idea.* The index is multiplicative for one step, $K \le H \le G$; a chain is many steps.

*Statement 1,* by induction on $n$. For $n = 0$ the chain is $G_0 = G$ alone, $[G : G] = 1$ and the product is empty, so equal to $1$. Suppose the statement holds for chains with $n$ steps, and let $G = G_0 \ge \cdots \ge G_{n+1}$. Apply [[grp.cosets.index-multiplicative]] to $G_{n+1} \le G_n \le G$:

$$[G : G_{n+1}] = [G : G_n]\,[G_n : G_{n+1}] ,$$

and the left side is finite exactly when both factors on the right are. By the induction hypothesis, $[G : G_n]$ is finite exactly when $[G_i : G_{i+1}]$ is finite for every $i < n$, and then it equals the product of those indices. Putting the two together, $[G : G_{n+1}]$ is finite exactly when every $[G_i : G_{i+1}]$ with $i \le n$ is finite, and then it is their product.

*Statement 2.* The elements of $G_i / G_{i+1}$ are the left cosets of $G_{i+1}$ in $G_i$ ([[grp.cosets.quotient-group]]), so $|G_i / G_{i+1}| = [G_i : G_{i+1}]$. The left cosets of the trivial subgroup are the one-element sets, so $[G : 1] = |G|$. Statement 1 for the chain ending at $G_n = 1$ gives the rest. A trivial factor contributes $1$ to the product, so the product may be taken over the non-trivial factors only. $\blacksquare$

*Uses.* [[grp.cosets.index-multiplicative]], [[grp.cosets.quotient-group]].
*Packaging.* Induction on the number of steps $n$.

<!-- unit: kind=proof id=grp.series.order-from-factors.proof-normal-form-from-transversals of=grp.series.order-from-factors check=none -->
**Proof B of the order formula: every element has a normal form.**

*Idea.* Choose one representative of each coset at each level. Then every element of $G$ is, in exactly one way, a product of one chosen representative from each level followed by an element of the last term; count the products.

For each $i < n$ choose a left transversal $T_i$ of $G_{i+1}$ in $G_i$: a set containing exactly one element of each left coset of $G_{i+1}$ in $G_i$ ([[grp.cosets.transversal]]). Then $|T_i| = [G_i : G_{i+1}]$, and $T_i$ is not empty, because $G_{i+1}$ is itself one of the cosets. Define

$$\Phi : T_0 \times T_1 \times \cdots \times T_{n-1} \to \lbrace \text{left cosets of } G_n \text{ in } G \rbrace, \qquad (t_0, \dots, t_{n-1}) \mapsto t_0 t_1 \cdots t_{n-1}\, G_n .$$

*$\Phi$ is surjective.* Let $g \in G$. Since $g \in G_0$, it lies in exactly one left coset of $G_1$ in $G_0$; let $t_0 \in T_0$ be the representative of that coset, so $g \in t_0 G_1$ and $g_1 = t_0^{-1} g$ lies in $G_1$. Repeat with $g_1$ in place of $g$: there is $t_1 \in T_1$ with $g_2 = t_1^{-1} g_1 \in G_2$. After $n$ steps, $g_n = t_{n-1}^{-1} \cdots t_1^{-1} t_0^{-1} g$ lies in $G_n$, so $g = t_0 t_1 \cdots t_{n-1} g_n$ and $g G_n = t_0 \cdots t_{n-1} G_n = \Phi(t_0, \dots, t_{n-1})$.

*$\Phi$ is injective,* by induction on $n$; for $n = 0$ both sides have one element. Suppose $t_0 t_1 \cdots t_{n-1} G_n = u_0 u_1 \cdots u_{n-1} G_n$ with $t_i, u_i \in T_i$. Then $u_0 u_1 \cdots u_{n-1} = t_0 t_1 \cdots t_{n-1} h$ for some $h \in G_n$. Every $t_i$ and $u_i$ with $i \ge 1$ lies in $G_i \le G_1$, and $h \in G_n \le G_1$; so the element $x = u_0 (u_1 \cdots u_{n-1}) = t_0 (t_1 \cdots t_{n-1} h)$ lies in both $u_0 G_1$ and $t_0 G_1$. Two left cosets with a common element are equal, so $u_0 G_1 = t_0 G_1$, and since $T_0$ holds only one element of each coset, $u_0 = t_0$. Cancelling it leaves $t_1 \cdots t_{n-1} G_n = u_1 \cdots u_{n-1} G_n$, an equality of cosets of $G_n$ in $G_1$ for the chain $G_1 \ge \cdots \ge G_n$ of $n - 1$ steps, and the induction hypothesis gives $t_i = u_i$ for every $i \ge 1$.

So $\Phi$ is a bijection and $[G : G_n] = |T_0| \cdot |T_1| \cdots |T_{n-1}|$, the product of the indices, as an equality of cardinals. A product of finitely many non-empty sets is finite exactly when each of them is, which gives statement 1. Statement 2 follows from statement 1 as in Proof A. $\blacksquare$

*Uses.* [[grp.cosets.transversal]], [[grp.cosets.quotient-group]].
*Packaging.* An explicit bijection; injectivity by induction on $n$.

**Comparing the two proofs.** Proof A rests on the formula for two steps and inducts; it says nothing about what the cosets of $G_n$ look like. Proof B reproves the two-step formula on the way (its case $n = 2$ is [[grp.cosets.transversal-product]]) and gives more: a *normal form*, $g = t_0 t_1 \cdots t_{n-1} h$ with each $t_i$ from a fixed list. That normal form is how the order of a group of permutations is found in practice: one takes the chain of stabilisers of the points $1, 2, 3, \dots$, whose indices are orbit sizes, and every element is a product of one coset representative from each level. Proof B also gives the equality of cardinals when some indices are infinite, which Proof A gives only if the two-step formula is known in that form.

<!-- unit: kind=proof id=grp.series.series-on-subgroups-and-quotients.proof-second-and-third-isomorphism-theorems of=grp.series.series-on-subgroups-and-quotients check=none -->
**Proof A of the theorem on induced series: the isomorphism theorems inside each term.**

*Idea.* Inside the group $G_i$, the term $G_{i+1}$ is a normal subgroup, so the second isomorphism theorem compares any subgroup of $G_i$ with it. For quotients, compute the kernel of $G_i \to G_i N / G_{i+1} N$ by Dedekind's law.

*1.* Fix $i < n$. The subgroup $H \cap G_i$ of $G_i$ and the normal subgroup $G_{i+1}$ of $G_i$ satisfy the hypotheses of [[grp.homs.second-isomorphism]] inside the group $G_i$. So $(H \cap G_i) G_{i+1}$ is a subgroup of $G_i$, the intersection $(H \cap G_i) \cap G_{i+1}$ is normal in $H \cap G_i$, and

$$\frac{H \cap G_i}{(H \cap G_i) \cap G_{i+1}} \cong \frac{(H \cap G_i) G_{i+1}}{G_{i+1}} .$$

Because $G_{i+1} \le G_i$, the intersection $(H \cap G_i) \cap G_{i+1}$ is $H \cap G_{i+1}$. So $H \cap G_{i+1} \trianglelefteq H \cap G_i$, with the factor stated. The subgroup $(H \cap G_i) G_{i+1}$ contains $G_{i+1}$ and lies in $G_i$, so its quotient by $G_{i+1}$ is a subgroup of $G_i / G_{i+1}$ ([[grp.homs.correspondence]]). The first term is $H \cap G = H$ and the last is $H \cap 1 = 1$, so the chain is a subnormal series of $H$ with $n$ steps.

*2.* Write $M_i = G_i N$. Because $N$ is normal in $G$, the set $M_i$ is a subgroup of $G$, and it contains $N$; and $M_{i+1} \le M_i$ because $G_{i+1} \le G_i$. We show $M_{i+1} \trianglelefteq M_i$. The elements $x$ of $G$ with $x M_{i+1} x^{-1} = M_{i+1}$ form a subgroup, the normaliser of $M_{i+1}$, so it is enough to show that it contains $G_i$ and $N$, since these generate $M_i$.

- For $g \in G_i$: $g G_{i+1} g^{-1} = G_{i+1}$ because $G_{i+1} \trianglelefteq G_i$, and $g N g^{-1} = N$ because $N \trianglelefteq G$; so $g M_{i+1} g^{-1} = (g G_{i+1} g^{-1})(g N g^{-1}) = M_{i+1}$.
- For $m \in N$: take $h \in G_{i+1}$ and $m' \in N$. Then $m h m' m^{-1} = h \cdot (h^{-1} m h) \cdot m' m^{-1}$, and $h^{-1} m h \in N$ because $N \trianglelefteq G$, so $m h m' m^{-1} \in h N \subseteq M_{i+1}$. Hence $m M_{i+1} m^{-1} \subseteq M_{i+1}$. The same with $m^{-1}$ in place of $m$ gives $m^{-1} M_{i+1} m \subseteq M_{i+1}$, that is $M_{i+1} \subseteq m M_{i+1} m^{-1}$. So $m M_{i+1} m^{-1} = M_{i+1}$.

By the correspondence theorem ([[grp.homs.correspondence]]) the quotients $M_i / N$ are subgroups of $G/N$ with $M_{i+1}/N \trianglelefteq M_i / N$, and by [[grp.homs.third-isomorphism]] $(M_i / N) / (M_{i+1} / N) \cong M_i / M_{i+1}$. The ends are $M_0 / N = G/N$ and $M_n / N = N/N = 1$. So the chain is a subnormal series of $G/N$ with $n$ steps, and its $i$-th factor is isomorphic to $G_i N / G_{i+1} N$.

To identify that factor, work inside $M_i$ with its subgroup $G_i$ and its normal subgroup $M_{i+1}$. By the second isomorphism theorem,

$$\frac{G_i M_{i+1}}{M_{i+1}} \cong \frac{G_i}{G_i \cap M_{i+1}} .$$

Here $G_i M_{i+1} = G_i G_{i+1} N = G_i N = M_i$. Put $L_i = G_i \cap M_{i+1} = G_i \cap G_{i+1} N$. Dedekind's law ([[grp.cosets.dedekind-law]]), applied with $G_{i+1} \le G_i$, gives $G_{i+1} N \cap G_i = G_{i+1}(N \cap G_i)$, so $L_i = G_{i+1}(G_i \cap N)$. The second isomorphism theorem also says that $L_i$ is normal in $G_i$, and $L_i$ contains $G_{i+1}$. So by [[grp.homs.third-isomorphism]] $G_i / L_i \cong (G_i / G_{i+1}) / (L_i / G_{i+1})$, a quotient of $G_i / G_{i+1}$.

*3.* Suppose every $G_i$ is normal in $G$. For $h \in H$, $h (H \cap G_i) h^{-1} = H \cap h G_i h^{-1} = H \cap G_i$, so $H \cap G_i \trianglelefteq H$. For $g \in G$, $g G_i N g^{-1} = (g G_i g^{-1})(g N g^{-1}) = G_i N$, so $G_i N \trianglelefteq G$, and then $G_i N / N \trianglelefteq G/N$ by the correspondence theorem. $\blacksquare$

*Uses.* [[grp.homs.second-isomorphism]], [[grp.homs.third-isomorphism]], [[grp.homs.correspondence]], [[grp.cosets.dedekind-law]].
*Packaging.* Direct, one index $i$ at a time.

<!-- unit: kind=proof id=grp.series.series-on-subgroups-and-quotients.proof-restrict-and-compose-quotient-maps of=grp.series.series-on-subgroups-and-quotients check=none -->
**Proof B of the theorem on induced series: one homomorphism for each step.**

*Idea.* Each new factor is the image of a homomorphism defined on an old term. Kernels are normal, so normality comes free, and the first isomorphism theorem gives the factor. The argument works for the image of the series under any homomorphism, of which $G \to G/N$ is one case.

*1.* Fix $i < n$ and let $q_i : G_i \to G_i / G_{i+1}$ be the quotient map, $g \mapsto g G_{i+1}$. Its restriction to $H \cap G_i$ is a homomorphism. An element $x$ of $H \cap G_i$ is in its kernel exactly when $x G_{i+1} = G_{i+1}$, that is $x \in G_{i+1}$, that is $x \in H \cap G_{i+1}$. A kernel is a normal subgroup, so $H \cap G_{i+1} \trianglelefteq H \cap G_i$, and by [[grp.homs.first-isomorphism]] $(H \cap G_i)/(H \cap G_{i+1})$ is isomorphic to the image $q_i(H \cap G_i)$, which is a subgroup of $G_i / G_{i+1}$. The image consists of the cosets $x G_{i+1}$ with $x \in H \cap G_i$, which is $(H \cap G_i) G_{i+1} / G_{i+1}$.

*2.* Let $\varphi : G \to K$ be any homomorphism and put $P_i = \varphi(G_i)$. Each $P_i$ is a subgroup of $K$, $P_{i+1} \le P_i$, $P_0 = \varphi(G)$ and $P_n = 1$. For $g \in G_i$ and $h \in G_{i+1}$, $\varphi(g) \varphi(h) \varphi(g)^{-1} = \varphi(g h g^{-1})$ lies in $P_{i+1}$ because $g h g^{-1} \in G_{i+1}$; so $P_{i+1} \trianglelefteq P_i$. The map $\psi_i : G_i \to P_i / P_{i+1}$, $g \mapsto \varphi(g) P_{i+1}$, is a homomorphism (the restriction of $\varphi$ to $G_i$ followed by a quotient map), it is surjective because $\varphi$ maps $G_i$ onto $P_i$, and $G_{i+1}$ lies in its kernel. By [[grp.homs.quotient-universal-property]], $\psi_i$ induces a homomorphism from $G_i / G_{i+1}$ onto $P_i / P_{i+1}$, so by the first isomorphism theorem $P_i / P_{i+1}$ is isomorphic to a quotient of $G_i / G_{i+1}$ by a normal subgroup. Now take $\varphi = \pi : G \to G/N$. The image of $G_i$ is the set of cosets $gN$ with $g \in G_i$, which is $G_i N / N$; so $P_i = G_i N / N$, and statement 2 follows. Its kernel can be read off too: $g \in G_i$ is sent to the identity of $P_i/P_{i+1}$ exactly when $gN \in G_{i+1}N/N$, that is $g \in G_i \cap G_{i+1} N$.

*3.* If $G_i \trianglelefteq G$, then $H \cap G_i$ is the kernel of the homomorphism $H \to G / G_i$, $h \mapsto h G_i$, so it is normal in $H$. If $\varphi$ is surjective, then for $g \in G$ we get $\varphi(g) P_i \varphi(g)^{-1} = \varphi(g G_i g^{-1}) = P_i$, and every element of $K$ is some $\varphi(g)$; so $P_i \trianglelefteq K$. $\blacksquare$

*Uses.* [[grp.homs.first-isomorphism]], [[grp.homs.quotient-universal-property]].
*Packaging.* Direct.

**Comparing the two proofs.** Proof B is shorter, gets normality from kernels with no computation, and proves more: the image of a subnormal series under any homomorphism is a subnormal series of the image, with factors that are quotients of the old ones. Proof A does the work by hand, and in exchange it names the subgroup by which the factor $G_i / G_{i+1}$ is divided: $G_{i+1}(G_i \cap N) / G_{i+1}$, found by Dedekind's law. That name is what Exercise 12 and the refinement theorem of Schreier ([[grp.series.schreier-refinement]]) need, where a factor is cut into a piece coming from $N$ and a piece coming from $G/N$. The two proofs are close relatives rather than independent ideas: the second isomorphism theorem used in Proof A is itself proved by restricting a quotient map, which is the move of Proof B.

<!-- unit: kind=proof id=grp.series.splicing-series.proof-correspondence-theorem of=grp.series.splicing-series check=none -->
**Proof of the splicing theorem: pull the series of $G/N$ back to $G$.**

*Idea.* The subgroups of $G/N$ are the images of the subgroups of $G$ that contain $N$ ([[grp.homs.correspondence]]), so a series of $G/N$ is a series of $G$ that stops at $N$; below $N$ continue with a series of $N$.

*1.* Each $M_i = \pi^{-1}(Q_i)$ is a subgroup of $G$ containing $N = \pi^{-1}(1)$, as the preimage of a subgroup under a homomorphism. From $Q_{i+1} \le Q_i$ we get $M_{i+1} \le M_i$; and $M_0 = \pi^{-1}(G/N) = G$, $M_m = \pi^{-1}(1) = N$. Since $\pi$ is surjective, every element of $Q_i$ is $\pi(g)$ for some $g \in G$, and that $g$ lies in $M_i$; so $\pi$ maps $M_i$ onto $Q_i$. The map

$$\rho_i : M_i \to Q_i / Q_{i+1}, \qquad g \mapsto \pi(g)\, Q_{i+1},$$

is therefore a surjective homomorphism. Its kernel is the set of $g \in M_i$ with $\pi(g) \in Q_{i+1}$, which is $M_i \cap M_{i+1} = M_{i+1}$. So $M_{i+1} \trianglelefteq M_i$ and, by [[grp.homs.first-isomorphism]], $M_i / M_{i+1} \cong Q_i / Q_{i+1}$. Below $M_m = N$ the chain continues with the given subnormal series of $N$. Together these are a subnormal series of $G$ with $m + k$ steps and the factors stated.

*2.* Let $G = G_0 \ge \cdots \ge G_l = 1$ be a subnormal series of $G$ with $G_m = N$. For $i \le m$ the term $G_i$ contains $G_m = N$, so $Q_i = G_i / N = \pi(G_i)$ is a subgroup of $G/N$, and $\pi^{-1}(Q_i) = G_i N = G_i$. The restriction of $\pi$ maps $G_i$ onto $Q_i$, and the image of the normal subgroup $G_{i+1}$ of $G_i$ under it is normal in $Q_i$ (for $g \in G_i$, $\pi(g) \pi(G_{i+1}) \pi(g)^{-1} = \pi(g G_{i+1} g^{-1}) = \pi(G_{i+1})$); so $Q_{i+1} \trianglelefteq Q_i$. The ends are $Q_0 = G/N$ and $Q_m = N/N = 1$. The terms $N_j = G_{m+j}$ form a subnormal series of $N$. Splicing these two returns $\pi^{-1}(Q_i) = G_i$ for $i \le m$ and $G_{m+j}$ below, that is, the given series. No other pair gives it: the part of a spliced series below $N$ is the series of $N$, and the part above $N$ determines the series of $G/N$, because $\pi(\pi^{-1}(Q)) = Q$ for every subgroup $Q$ of $G/N$, $\pi$ being surjective.

*3.* If $Q_i \trianglelefteq G/N$, then $M_i$ is the kernel of the composite $G \to G/N \to (G/N)/Q_i$, so $M_i \trianglelefteq G$. Conversely, if $M_i \trianglelefteq G$ then $Q_i = \pi(M_i)$ is normal in $G/N$, by the computation in part 2 with $G$ in place of $G_i$. So the terms $M_0, \dots, M_m$ are all normal in $G$ exactly when the series of $G/N$ is a normal series. The remaining terms are the $N_j$, and the spliced series is normal exactly when, in addition, each $N_j$ is normal in $G$. $\blacksquare$

*Uses.* [[grp.homs.correspondence]], [[grp.homs.first-isomorphism]], [[grp.cosets.quotient-group]].
*Packaging.* Direct.

A second proof with a different idea is not offered: the theorem is the correspondence theorem read one step at a time, and the only freedom is whether the factor $M_i / M_{i+1}$ is found by the first isomorphism theorem, as here, or by the third, as $(M_i/N)/(M_{i+1}/N) \cong M_i / M_{i+1}$; that is a change of packaging only.

<!-- unit: kind=proof id=grp.series.series-with-factors-in-a-class.proof-induce-and-splice of=grp.series.series-with-factors-in-a-class check=none -->
**Proof of the theorem on poly-$\mathcal{X}$ groups: induce, or splice.**

*Idea.* For subgroups and quotients, take the induced series: its factors are subgroups or quotients of the old factors. For extensions, splice: the factors of the spliced series are exactly the factors of the two given series.

*1.* Let $G$ have a subnormal series $(G_i)$ with every factor in $\mathcal{X}$, and let $H \le G$. By [[grp.series.series-on-subgroups-and-quotients]], part 1, the series $(H \cap G_i)$ of $H$ is subnormal and each of its factors is isomorphic to a subgroup of $G_i / G_{i+1}$. A subgroup of a member of $\mathcal{X}$ is a member, because $\mathcal{X}$ is closed under subgroups, and a group isomorphic to a member is a member, because $\mathcal{X}$ is a class. So every factor of $(H \cap G_i)$ lies in $\mathcal{X}$.

*2.* The same, with part 2 of that theorem: each factor of the series $(G_i N / N)$ of $G/N$ is isomorphic to a quotient of $G_i / G_{i+1}$ by a normal subgroup, and $\mathcal{X}$ is closed under quotients and isomorphism.

*3.* Choose subnormal series of $G/N$ and of $N$ with all factors in $\mathcal{X}$, and splice them ([[grp.series.splicing-series]], part 1). Each factor of the spliced series is isomorphic to a factor of one of the two given series, so it lies in $\mathcal{X}$, because $\mathcal{X}$ is closed under isomorphism. Nothing else about $\mathcal{X}$ was used. So $G$ is poly-$\mathcal{X}$, and the poly-$\mathcal{X}$ groups are closed under extensions; they contain the trivial group and are closed under isomorphism (carry the series across the isomorphism), so they form a class.

*4.* If $G$ is poly-$\mathcal{X}$ then so are its subgroup $N$, by 1, and its quotient $G/N$, by 2. The converse is 3. $\blacksquare$

*Uses.* [[grp.series.series-on-subgroups-and-quotients]], [[grp.series.splicing-series]], [[grp.series.poly-x]].
*Packaging.* Direct.

The closure hypotheses enter at exactly one place each: closure under subgroups in part 1, closure under quotients in part 2, and none in part 3. The false statements below remove each in turn.

## Examples and false neighbours

<!-- unit: kind=example id=grp.series.eg-series-of-z12 check=script -->
**Example (all the series of $C_{12}$ without repetition).** Write $C_{12}$ as $\mathbb{Z}/12$, as in the pair. It has exactly one subgroup of each order dividing $12$, namely $\langle 12/a \rangle$ of order $a$, and a subgroup of order $a$ contains one of order $b$ exactly when $b$ divides $a$ ([[grp.foundations.subgroups-of-cyclic]]). The group is abelian, so every chain of subgroups is a normal series. A series without repetition is therefore the same thing as a chain of orders $12 = a_0 > a_1 > \cdots > a_k = 1$ in which each $a_{i+1}$ divides $a_i$, and its factors are the cyclic groups of orders $a_i / a_{i+1}$. There are eight such chains:

- length $1$: $12, 1$;
- length $2$: $12, 6, 1$ and $12, 4, 1$ and $12, 3, 1$ and $12, 2, 1$;
- length $3$: $12, 6, 3, 1$ (factors $C_2, C_2, C_3$) and $12, 6, 2, 1$ (factors $C_2, C_3, C_2$) and $12, 4, 2, 1$ (factors $C_3, C_2, C_2$).

Each series of length $3$ refines exactly three others: $12,6,3,1$ refines $12,6,1$ and $12,3,1$ and $12,1$; $12,6,2,1$ refines $12,6,1$ and $12,2,1$ and $12,1$; $12,4,2,1$ refines $12,4,1$ and $12,2,1$ and $12,1$. Of the series of length $2$, the series $12,6,1$ and $12,2,1$ are each refined by two of those of length $3$, and $12,4,1$ and $12,3,1$ by one each. No series of length $3$ refines another, and none of them has a proper refinement, because all its factors have prime order. The three of length $3$ are pairwise equivalent; the four of length $2$ fall into two equivalence classes, $\lbrace 12,6,1;\ 12,2,1 \rbrace$ with factors $C_2$ and $C_6$, and $\lbrace 12,4,1;\ 12,3,1 \rbrace$ with factors $C_3$ and $C_4$.

<!-- unit: kind=example id=grp.series.eg-normal-and-subnormal-series-of-d4 check=script -->
**Example (a normal series and a subnormal series of $D_4$ with the same factors).** Let $D_4$ be the group of the eight symmetries of a square with corners labelled $1, 2, 3, 4$ in order round the square, $r = (1\,2\,3\,4)$ the quarter turn and $s = (2\,4)$ the reflection in the diagonal through $1$ and $3$ ([[grp.zoo.d4]]).

- $D_4 \ge \langle r \rangle \ge \langle r^2 \rangle \ge 1$. The subgroup $\langle r \rangle$ has index $2$, so it is normal ([[grp.cosets.index-two-normal]]); $r^2$ commutes with $r$ and with $s$, so $\langle r^2 \rangle$ is normal in $D_4$. This is a normal series, with factors $C_2, C_2, C_2$.
- $D_4 \ge \langle s, r^2 \rangle \ge \langle s \rangle \ge 1$, where $\langle s, r^2 \rangle = \lbrace e, s, r^2, r^2 s \rbrace \cong V_4$. It has index $2$, so it is normal in $D_4$, and $\langle s \rangle$ is normal in it because it is abelian. This is a subnormal series, again with factors $C_2, C_2, C_2$. It is not a normal series: $r s r^{-1} = r^2 s$, which is not in $\langle s \rangle$.

The two series are equivalent, and only one of them is normal: whether a series is normal is not visible from its factors.

<!-- unit: kind=example id=grp.series.eg-series-induced-from-s4 check=script -->
**Example (the series induced by $S_4 \ge A_4 \ge V_4 \ge 1$).** In $S_4$ let $V_4 = \lbrace e, (1\,2)(3\,4), (1\,3)(2\,4), (1\,4)(2\,3) \rbrace$. The series $S_4 \ge A_4 \ge V_4 \ge 1$ is a normal series with factors $C_2$, $C_3$ and $V_4$ (of orders $2$, $3$ and $4$).

- *On the subgroup $D = \langle (1\,2\,3\,4), (1\,3) \rangle$ of order $8$.* The even elements of $D$ are $e$ and the three products of two disjoint transpositions, so $D \cap A_4 = V_4$, and $D \cap V_4 = V_4$. The induced series is $D \ge V_4 \ge V_4 \ge 1$, with factors $C_2$, $1$, $V_4$: a subgroup of $C_2$, a subgroup of $C_3$ (the trivial one) and a subgroup of $V_4$ (all of it).
- *On the subgroup $S_3$ of permutations fixing $4$.* Here $S_3 \cap A_4 = A_3$ and $S_3 \cap V_4 = 1$, because each element of $V_4$ other than $e$ moves $4$. The induced series is $S_3 \ge A_3 \ge 1 \ge 1$, with factors $C_2$, $C_3$, $1$.
- *On the quotient $S_4 / V_4$.* The terms are $S_4/V_4 \ge A_4 V_4 / V_4 \ge V_4 V_4 / V_4 \ge 1 \cdot V_4 / V_4$, that is $S_4/V_4 \ge A_4/V_4 \ge 1 \ge 1$, of orders $6, 3, 1, 1$, with factors $C_2$, $C_3$, $1$. The last factor is the quotient $V_4 / V_4$ of the factor $V_4$. Since $S_3 \cap V_4 = 1$ and $|S_3| = |S_4 / V_4| = 6$, the map $S_3 \to S_4/V_4$, $g \mapsto g V_4$, is injective and so an isomorphism; the quotient is a copy of $S_3$, and the induced series on it matches the one on the subgroup $S_3$.

In each case the induced series has the same length, $3$, as the original, and repeated terms appear where a factor collapses.

<!-- unit: kind=example id=grp.series.eg-splicing-in-s4 check=script -->
**Example (splicing in $S_4$ through $V_4$).** Take $N = V_4 \trianglelefteq S_4$. The quotient $S_4 / V_4$ has the normal series $S_4/V_4 \ge A_4/V_4 \ge 1$, with factors $C_2, C_3$; pulled back to $S_4$ it becomes $S_4 \ge A_4 \ge V_4$. The group $V_4$ has the series $V_4 \ge T \ge 1$, where $T = \langle (1\,2)(3\,4) \rangle$; it is a normal series of $V_4$, which is abelian. Splicing gives

$$S_4 \ \ge\ A_4 \ \ge\ V_4 \ \ge\ T \ \ge\ 1,$$

a subnormal series with factors $C_2, C_3, C_2, C_2$, whose orders multiply to $24$. It is not a normal series of $S_4$: conjugating $(1\,2)(3\,4)$ by $(1\,3)$ gives $(1\,4)(2\,3)$, which is not in $T$. Both pieces were normal series, of $S_4/V_4$ and of $V_4$, and still the result is not: part 3 of [[grp.series.splicing-series]] asks for $T$ to be normal in $S_4$, not in $V_4$.

<!-- unit: kind=example id=grp.series.eg-classes-of-groups check=none -->
**Example (classes of groups, and what the theorem on poly-$\mathcal{X}$ groups gives for each).** Each class below contains the trivial group and is closed under isomorphism.

1. *Abelian groups.* Closed under subgroups and quotients, not under extensions ($S_3$ has the normal subgroup $A_3 \cong C_3$ with quotient $C_2$). The poly-abelian groups are the solvable groups, and the theorem says that subgroups, quotients and extensions of solvable groups are solvable ([[grp.solvable.closure-properties]]).
2. *Cyclic groups.* Closed under subgroups ([[grp.foundations.subgroups-of-cyclic]]) and quotients (a quotient of $\langle x \rangle$ is generated by the image of $x$), not under extensions ($V_4$ has a subgroup of order $2$ with quotient $C_2$). The poly-cyclic groups are the polycyclic groups; Exercise 11 shows they are finitely generated.
3. *Finite groups.* Closed under subgroups, quotients and extensions (by the order formula); a poly-finite group is finite.
4. *Finite $p$-groups, for a prime $p$,* including the trivial group. Closed under subgroups and quotients (orders divide), and under extensions (orders multiply). A poly-($p$-group) group is a finite $p$-group, by [[grp.series.order-from-factors]].
5. *Groups of order $1$ or a prime.* Closed under subgroups and quotients, because the order of a subgroup or of a quotient divides the order of the group ([[grp.cosets.lagrange]]). The groups of prime order alone would not be a class in our sense: they do not include the trivial group, which is a subgroup and a quotient of each.
6. *The trivial group and the infinite cyclic groups.* Closed under subgroups, since every subgroup of $\mathbb{Z}$ is $0$ or $n\mathbb{Z} \cong \mathbb{Z}$. Not closed under quotients: $\mathbb{Z}/2\mathbb{Z}$.
7. *The groups isomorphic to $1$, $C_2$ or $S_3$.* Closed under quotients: the normal subgroups of $S_3$ are $1$, $A_3$ and $S_3$, with quotients $S_3$, $C_2$ and $1$, and the quotients of $C_2$ are $C_2$ and $1$. Not closed under subgroups: $A_3 \cong C_3$.

Classes 6 and 7 are the witnesses in two of the false statements below.

<!-- unit: kind=false-statement id=grp.series.false-equivalent-series-have-isomorphic-terms check=script -->
**False: "if two subnormal series of $G$ are equivalent, their corresponding terms are isomorphic."**

*Why it is tempting.* Equivalent series have the same factors, and the terms are built from the factors.

*Witness.* In $\mathbb{Z}/6$, the series $\mathbb{Z}/6 \ge \langle 3 \rangle \ge 0$ has factors $C_3, C_2$ and the series $\mathbb{Z}/6 \ge \langle 2 \rangle \ge 0$ has factors $C_2, C_3$. They are equivalent, but their middle terms have orders $2$ and $3$.

*Where the argument fails.* Equivalence matches factors through a permutation $\sigma$ of the positions, and the $i$-th term is built from the factors below position $i$. When $\sigma$ moves a factor from below position $i$ to above it, the terms at position $i$ are built from different factors.

<!-- unit: kind=false-statement id=grp.series.false-factors-determine-the-group check=script -->
**False: "two groups with subnormal series having the same factors in the same order are isomorphic."**

*Why it is tempting.* The order formula recovers $|G|$ from the factors, and the factors are all the pieces.

*Witness.* $C_4 \ge C_2 \ge 1$ and $V_4 \ge C_2 \ge 1$ (any subgroup of order $2$) both have factors $C_2, C_2$ from the top. Order $4$ is the least possible: two groups with series having the same factors have the same order, by [[grp.series.order-from-factors]], and there is only one group of each order $1$, $2$ and $3$ up to isomorphism ([[grp.classification.order-up-to-7]]).

*Where the argument fails.* The factors do not record how the pieces are glued: given $N \cong C_2$ and $G/N \cong C_2$, the group $G$ may be either. Which groups arise from given $N$ and $G/N$ is the extension problem ([[grp.series.extension-problem]]).

<!-- unit: kind=false-statement id=grp.series.false-subnormal-series-is-normal-series check=script -->
**False: "every term of a subnormal series of $G$ is normal in $G$."**

*Why it is tempting.* Each term is normal in the one above, the one above is normal in the one above that, and so on up to $G$.

*Witness.* $D_4 \ge \langle s, r^2 \rangle \ge \langle s \rangle \ge 1$, from the example above: $\langle s \rangle$ is not normal in $D_4$. Order $8$ is the least possible. In an abelian group every subgroup is normal, and the only non-abelian group of order less than $8$ is $S_3$ ([[grp.classification.order-up-to-7]]), whose only subnormal series without repetition are $S_3 \ge 1$ and $S_3 \ge A_3 \ge 1$, both normal; a subgroup of order $2$ in $S_3$ is not normal, and the only subgroup properly containing it is $S_3$.

*Where the argument fails.* Normality is not transitive: $A \trianglelefteq B \trianglelefteq C$ does not give $A \trianglelefteq C$. A term of a subnormal series is a subnormal subgroup, of defect possibly more than $1$ ([[grp.series.subnormal-subgroup]]).

<!-- unit: kind=false-statement id=grp.series.false-every-series-has-an-unrefinable-refinement check=none -->
**False: "every subnormal series of a group has a subnormal refinement that has no proper subnormal refinement."**

*Why it is tempting.* For a finite group it is true: refining properly, and deleting repeated terms, adds a new term each time, and a series without repetition has at most $\log_2 |G|$ non-trivial factors (Exercise 7), so the refining must stop.

*Witness.* The group $\mathbb{Z}$ under addition. Let $\mathbb{Z} = G_0 \ge \cdots \ge G_n = 0$ be any series of $\mathbb{Z}$; it is subnormal, since $\mathbb{Z}$ is abelian. Let $G_j$ be the last term that is not $0$, so $G_j = m\mathbb{Z}$ for some $m \ge 1$ and $G_{j+1} = 0$. Insert $2m\mathbb{Z}$ between $G_j$ and $G_{j+1}$. The result is a subnormal series, and $2m\mathbb{Z}$ is a new term: every earlier term contains $m\mathbb{Z}$, which $2m\mathbb{Z}$ does not, and every later term is $0$. So every subnormal series of $\mathbb{Z}$ has a proper subnormal refinement, and no refinement of it is unrefinable.

*Where the argument fails.* At the bound on the number of non-trivial factors, which needs $|G|$ finite. In a series of $\mathbb{Z}$ without repetition the last non-trivial factor is $m\mathbb{Z}/0 \cong \mathbb{Z}$, infinite cyclic, and an infinite cyclic group always has a proper non-trivial subgroup to insert; nothing bounds the number of non-trivial factors. That $\mathbb{Z}$ has no composition series is taken up in [[lesson.grp.series.composition-series]].

<!-- unit: kind=false-statement id=grp.series.false-induced-series-has-the-same-length check=script -->
**False: "the series induced on a subgroup has as many non-trivial factors as the original."**

*Why it is tempting.* The induced series has the same length, term for term, and its factors are subgroups of the old factors.

*Witness.* The series $S_3 \ge A_3 \ge 1$ has two non-trivial factors, $C_2$ and $C_3$. On $H = \langle (1\,2) \rangle$ it induces $H \ge H \cap A_3 \ge 1$, that is $H \ge 1 \ge 1$, with factors $C_2$ and $1$: one non-trivial factor.

*Where the argument fails.* A subgroup of a factor may be the trivial subgroup. The length in the sense of [[grp.series.subnormal-subgroup]] does stay the same; the number of non-trivial factors can only stay the same or drop.

<!-- unit: kind=false-statement id=grp.series.false-normal-series-class-closed-under-extensions check=script -->
**False: "if $N \trianglelefteq G$, and $N$ and $G/N$ each have a normal series with cyclic factors, then $G$ has a normal series with cyclic factors"** (the theorem on poly-$\mathcal{X}$ groups, part 3, with "normal" in place of "subnormal").

*Why it is tempting.* Part 3 holds for every class with subnormal series, and parts 1 and 2 do hold for normal series (by part 3 of [[grp.series.series-on-subgroups-and-quotients]]).

*Witness.* $G = A_4$ and $N = V_4$. The series $V_4 \ge \langle (1\,2)(3\,4) \rangle \ge 1$ is a normal series of the abelian group $V_4$ with factors $C_2, C_2$, and $A_4 / V_4 \cong C_3$ has the normal series $A_4/V_4 \ge 1$. But the normal subgroups of $A_4$ are $1$, $V_4$ and $A_4$, so the normal series of $A_4$ without repetition are $A_4 \ge 1$ and $A_4 \ge V_4 \ge 1$; each has a factor ($A_4$, or $V_4$) that is not cyclic. Deleting repeated terms removes only trivial factors, so no normal series of $A_4$ has cyclic factors. The subnormal series $A_4 \ge V_4 \ge \langle (1\,2)(3\,4) \rangle \ge 1$ has cyclic factors $C_3, C_2, C_2$, as part 3 promises.

*Where the argument fails.* At part 3 of [[grp.series.splicing-series]]: the spliced series is normal only if the terms taken from $N$ are normal in $G$, and $\langle (1\,2)(3\,4) \rangle$ is normal in $V_4$ but not in $A_4$. The finite groups with a normal series with cyclic factors are the supersolvable groups ([[grp.solvable.supersolvable-group]]), and this witness shows that they are not closed under extensions.

<!-- unit: kind=false-statement id=grp.series.false-series-class-passes-to-subgroups-without-subgroup-closure check=script -->
**False: "for every class $\mathcal{X}$ closed under quotients, a subgroup of a poly-$\mathcal{X}$ group is poly-$\mathcal{X}$"** (part 1 of the theorem with its hypothesis dropped).

*Witness.* Let $\mathcal{X}$ be class 7 of the example above: the groups isomorphic to $1$, $C_2$ or $S_3$. It is closed under quotients. The group $S_3$ is poly-$\mathcal{X}$, by the series $S_3 \ge 1$. Its subgroup $A_3 \cong C_3$ is not: a subnormal series of $C_3$ goes from $C_3$ to $1$, so at the step where the term changes it has the factor $C_3$, which is not in $\mathcal{X}$.

*Where the argument fails.* In part 1 of the proof, the factor $(A_3 \cap S_3)/(A_3 \cap 1) \cong A_3$ of the series induced on $A_3$ by $S_3 \ge 1$ is a subgroup of the factor $S_3$, and $\mathcal{X}$ does not contain that subgroup.

<!-- unit: kind=false-statement id=grp.series.false-series-class-passes-to-quotients-without-quotient-closure check=none -->
**False: "for every class $\mathcal{X}$ closed under subgroups, a quotient of a poly-$\mathcal{X}$ group is poly-$\mathcal{X}$"** (part 2 of the theorem with its hypothesis dropped).

*Witness.* Let $\mathcal{X}$ be class 6: the trivial group and the infinite cyclic groups. It is closed under subgroups. The group $\mathbb{Z}$ is poly-$\mathcal{X}$, by the series $\mathbb{Z} \ge 0$. Its quotient $\mathbb{Z}/2\mathbb{Z}$ is not: every subnormal series of a group of order $2$ has the factor $C_2$ at the step where the term changes, and $C_2$ is finite and not trivial.

*Where the argument fails.* In part 2 of the proof, the factor of the induced series on $\mathbb{Z}/2\mathbb{Z}$ is the quotient $\mathbb{Z}/2\mathbb{Z}$ of the factor $\mathbb{Z}$, and $\mathcal{X}$ does not contain it. Part 3 needs no hypothesis, and there is no witness to drop: the poly-$\mathcal{X}$ groups are closed under extensions for every class $\mathcal{X}$.

## Exercises

<!-- unit: kind=exercise id=x.grp.series.series-and-refinements.01 form=compute marking=rule level=1 check=script -->
**Exercise 1.** For each of the groups $V_4$, $S_3$ and $D_4$, list all its subnormal series without repetition, and mark those that are normal series. (In $D_4$ use $r = (1\,2\,3\,4)$ and $s = (2\,4)$, as in the example above.)

<details>
<summary>Solution</summary>

**Answer.** $V_4$: $4$ series, all normal. $S_3$: $2$ series, both normal. $D_4$: $12$ series, of which $8$ are normal.

*$V_4$.* It is abelian, so every chain of subgroups is a normal series. Its subgroups are $1$, the three subgroups $A_1, A_2, A_3$ of order $2$, and $V_4$. The series without repetition are $V_4 \ge 1$ and $V_4 \ge A_j \ge 1$ for $j = 1, 2, 3$.

*$S_3$.* Its subgroups are $1$, the three subgroups of order $2$ generated by transpositions, $A_3$ and $S_3$. A subgroup of order $2$ is not normal in $S_3$ (conjugating $(1\,2)$ by $(1\,3)$ gives $(2\,3)$), and the only subgroup properly containing it is $S_3$, since a subgroup of $S_3$ containing it has even order dividing $6$ and greater than $2$. So no subnormal series passes through a subgroup of order $2$. The series are $S_3 \ge 1$ and $S_3 \ge A_3 \ge 1$; $A_3$ has index $2$, so both are normal.

*$D_4$.* Its elements are $e, r, r^2, r^3$ and $s, rs, r^2 s, r^3 s$, and its subgroups are $1$; the five subgroups of order $2$, $\langle r^2 \rangle$, $\langle s \rangle$, $\langle r^2 s \rangle$, $\langle rs \rangle$, $\langle r^3 s \rangle$; the three of order $4$, $\langle r \rangle$, $\langle s, r^2 \rangle$, $\langle rs, r^2 \rangle$; and $D_4$ ([[grp.zoo.d4]]). The orders of the terms of a series without repetition strictly decrease and each divides the one before, so they are $8,1$ or $8,4,1$ or $8,2,1$ or $8,4,2,1$.

- *Length $1$:* $D_4 \ge 1$. Normal.
- *Length $2$:* $D_4 \ge K \ge 1$ needs $K \trianglelefteq D_4$. All three subgroups of order $4$ have index $2$ and are normal. Of the subgroups of order $2$ only $\langle r^2 \rangle$ is normal: $r^2$ commutes with $r$ and $s$, while $r (r^k s) r^{-1} = r^{k+2} s \ne r^k s$, so no reflection generates a normal subgroup. That gives $4$ series, all normal.
- *Length $3$:* $D_4 \ge K \ge L \ge 1$ with $|K| = 4$ and $|L| = 2$. Here $K$ is normal in $D_4$, and $L$ is normal in $K$ because $K$ has order $4$ and is abelian. The subgroup $\langle r \rangle$ contains one subgroup of order $2$, namely $\langle r^2 \rangle$; each of $\langle s, r^2 \rangle$ and $\langle rs, r^2 \rangle$ contains three. That gives $1 + 3 + 3 = 7$ series. Such a series is normal exactly when $L$ is normal in $D_4$, that is $L = \langle r^2 \rangle$: $3$ of the $7$.

In all, $1 + 4 + 7 = 12$ series, and $1 + 4 + 3 = 8$ normal ones. The four that are not normal pass through $\langle s \rangle$, $\langle r^2 s \rangle$, $\langle rs \rangle$ or $\langle r^3 s \rangle$.

**Techniques.** None from the registry. The series are listed from the subgroup lattice, using that orders of terms decrease and divide.

**Where else.** The same lists, restricted to series whose factors are all simple, are the composition series of these groups, counted in [[grp.series.counting-composition-series]]. The four reflection subgroups that appear are subnormal of defect $2$ in the sense of [[grp.series.subnormal-subgroup]]: normal in a subgroup of index $2$, but not in $D_4$.

</details>

<!-- unit: kind=exercise id=x.grp.series.series-and-refinements.02 form=compute marking=rule level=1 check=script -->
**Exercise 2.** Let $D_6$ be the group of the twelve symmetries of a regular hexagon, $r$ the rotation by $60^\circ$ and $s$ a reflection, so that $s r s^{-1} = r^{-1}$. Which of the following chains are subnormal series? For each that is, list its factors from the top. Which of them are equivalent?

(a) $D_6 \ge \langle r \rangle \ge \langle r^2 \rangle \ge 1$.
(b) $D_6 \ge \langle r^2, s \rangle \ge \langle s \rangle \ge 1$.
(c) $D_6 \ge \langle r^3, s \rangle \ge \langle s \rangle \ge 1$.
(d) $D_6 \ge \langle r^2, s \rangle \ge \langle r^2 \rangle \ge 1$.
(e) $D_6 \ge \langle r \rangle \ge \langle r^3 \rangle \ge 1$.

<details>
<summary>Solution</summary>

**Answer.** (a), (d) and (e) are subnormal series (indeed normal series); (b) and (c) are not. The factors are $C_2, C_2, C_3$ for (a), $C_2, C_2, C_3$ for (d) and $C_2, C_3, C_2$ for (e). All three are pairwise equivalent.

From $s r s^{-1} = r^{-1}$ we get $r s r^{-1} = r^2 s$, and more generally $r^k s r^{-k} = r^{2k} s$. The subgroup $\langle r^2, s \rangle$ consists of $e, r^2, r^4, s, r^2 s, r^4 s$; it has order $6$ and index $2$. The subgroup $\langle r^3, s \rangle$ consists of $e, r^3, s, r^3 s$; it has order $4$.

(a) $\langle r \rangle$ has index $2$, so it is normal ([[grp.cosets.index-two-normal]]). $\langle r^2 \rangle$ is normal in the cyclic group $\langle r \rangle$, and in fact in $D_6$, since $s r^2 s^{-1} = r^{-2}$. The factors have orders $2$, $6/3 = 2$ and $3$.

(b) $\langle s \rangle$ is not normal in $\langle r^2, s \rangle$: $r^2 s r^{-2} = r^4 s \notin \langle s \rangle$. Not a subnormal series.

(c) $\langle r^3, s \rangle$ is not normal in $D_6$: $r s r^{-1} = r^2 s$ is not among $e, r^3, s, r^3 s$. Not a subnormal series, although $\langle s \rangle$ is normal in $\langle r^3, s \rangle$.

(d) $\langle r^2, s \rangle$ has index $2$; $\langle r^2 \rangle$ has index $2$ in it and is normal in $D_6$, as in (a). Factors of orders $2$, $2$, $3$.

(e) $\langle r^3 \rangle$ is normal in $D_6$: $r^3$ commutes with $r$, and $s r^3 s^{-1} = r^{-3} = r^3$. Factors of orders $2$, $6/2 = 3$ and $2$.

Every factor has prime order and is therefore cyclic. The three lists each consist of two copies of $C_2$ and one of $C_3$, so (a), (d) and (e) are pairwise equivalent ([[grp.series.refinement]]).

**Techniques.** None from the registry. Each chain is tested against the definition, one step at a time, using the relation $r^k s r^{-k} = r^{2k} s$.

**Where else.** The relation $r s r^{-1} = r^2 s$ is the computation that decides normality in every dihedral group ([[grp.zoo.dn]]). In (c), $\langle s \rangle$ is normal in $\langle r^3, s \rangle$ but not subnormal in $D_6$ at all: its normal closure in $D_6$ is $\langle r^2, s \rangle$, and its normal closure in $\langle r^2, s \rangle$ is $\langle r^2, s \rangle$ again, so the series of [[grp.series.normal-closure-series]] never reaches $\langle s \rangle$.

</details>

<!-- unit: kind=exercise id=x.grp.series.series-and-refinements.03 form=compute marking=rule level=2 check=script -->
**Exercise 3.** In $S_4$, let $V_4 = \lbrace e, (1\,2)(3\,4), (1\,3)(2\,4), (1\,4)(2\,3) \rbrace$ and $T = \langle (1\,2)(3\,4) \rangle$, and consider the subnormal series

$$S_4 \ \ge\ A_4 \ \ge\ V_4 \ \ge\ T \ \ge\ 1 .$$

(a) Write down the series it induces on the subgroup $H = \langle (1\,2\,3\,4) \rangle$, and its factors.
(b) Write down the series it induces on the quotient $S_4 / V_4$, and its factors.
(c) For each factor found, say which factor of the original series it is a subgroup of, in (a), or a quotient of, in (b).

<details>
<summary>Solution</summary>

**Answer.** (a) $H \ge \langle (1\,3)(2\,4) \rangle \ge \langle (1\,3)(2\,4) \rangle \ge 1 \ge 1$, with factors $C_2, 1, C_2, 1$. (b) $S_4/V_4 \ge A_4/V_4 \ge 1 \ge 1 \ge 1$, with factors $C_2, C_3, 1, 1$. (c) The original factors are $C_2, C_3, C_2, C_2$. In (a) the factors are subgroups of these: all of $C_2$, the trivial subgroup of $C_3$, all of $C_2$, the trivial subgroup of $C_2$. In (b) they are quotients: $C_2$ by $1$, $C_3$ by $1$, and $C_2$ by itself twice.

(a) The elements of $H$ are $e$, $(1\,2\,3\,4)$, $(1\,3)(2\,4)$ and $(1\,4\,3\,2)$. A $4$-cycle is odd, so $H \cap A_4 = \lbrace e, (1\,3)(2\,4) \rbrace$. This lies in $V_4$, so $H \cap V_4$ is the same subgroup. And $(1\,3)(2\,4) \notin T$, so $H \cap T = 1$. The factors have orders $4/2 = 2$, $1$, $2$ and $1$.

(b) By [[grp.series.series-on-subgroups-and-quotients]], the terms are $X V_4 / V_4$ for $X = S_4, A_4, V_4, T, 1$. Since $V_4 \le A_4$, these are $S_4/V_4$, $A_4/V_4$, $V_4/V_4$, $T V_4 / V_4 = V_4 / V_4$ and $V_4/V_4$, of orders $6, 3, 1, 1, 1$.

**Techniques.** [[tech.restrict-and-project-a-series]].

**Where else.** The same two operations prove [[grp.series.series-with-factors-in-a-class]] and, for the class of abelian groups, [[grp.solvable.closure-properties]]; and they are the first move of [[grp.series.schreier-refinement]], where the terms of one series are intersected with the terms of the other.

</details>

<!-- unit: kind=exercise id=x.grp.series.series-and-refinements.04 form=example-hunt marking=rule level=2 check=script -->
**Exercise 4.** A group $G$ has a subnormal series whose factors, from the top, are $C_2$, $C_3$ and $C_5$.

(a) What is $|G|$?
(b) Find three pairwise non-isomorphic groups with such a series, and prove that they are pairwise non-isomorphic.

<details>
<summary>Solution</summary>

**Answer.** (a) $30$. (b) For instance $C_{30}$, $D_{15}$ and $S_3 \times C_5$; a fourth is $D_5 \times C_3$.

(a) By [[grp.series.order-from-factors]], $|G| = 2 \cdot 3 \cdot 5 = 30$.

(b) Each needs a series $G \ge G_1 \ge G_2 \ge 1$ with $|G_1| = 15$ and $|G_2| = 5$, each term normal in the one before.

- $C_{30} = \langle x \rangle \ge \langle x^2 \rangle \ge \langle x^6 \rangle \ge 1$: the terms have orders $30, 15, 5, 1$, every subgroup is normal, and the factors are cyclic of orders $2, 3, 5$.
- $D_{15} \ge \langle r \rangle \ge \langle r^3 \rangle \ge 1$, where $r$ is a rotation of order $15$: $\langle r \rangle$ has index $2$, and $\langle r^3 \rangle$, of order $5$, is normal in the abelian group $\langle r \rangle$. Factors of orders $2, 3, 5$.
- $S_3 \times C_5 \ge A_3 \times C_5 \ge 1 \times C_5 \ge 1$: $A_3 \times C_5$ has index $2$; $1 \times C_5$ is normal in the abelian group $A_3 \times C_5$. Factors of orders $2, 3, 5$.
- $D_5 \times C_3 \ge \langle r \rangle \times C_3 \ge \langle r \rangle \times 1 \ge 1$, where $r$ is a rotation of order $5$: index $2$, then a subgroup of an abelian group, with factors of orders $2, 3, 5$.

All factors have prime order, so they are $C_2, C_3, C_5$ in that order.

To tell them apart, compute the centres. $C_{30}$ is abelian, with centre of order $30$. In $D_{15}$ a rotation $r^k$ commutes with a reflection $s$ only if $r^k = s r^k s^{-1} = r^{-k}$, that is $r^{2k} = e$, which forces $r^k = e$ because $15$ is odd; and a reflection does not commute with $r$, because $r s r^{-1} = r^2 s \ne s$. So $Z(D_{15}) = 1$. The centre of a direct product is the product of the centres, and $Z(S_3) = 1$, so $Z(S_3 \times C_5)$ has order $5$; likewise $Z(D_5 \times C_3)$ has order $3$. An isomorphism carries centre onto centre, so the four groups are pairwise non-isomorphic.

**Techniques.** [[tech.distinguish-by-an-invariant]].

**Where else.** There are exactly four groups of order $30$ ([[grp.classification.order-30]]), and these are they; so every group of order $30$ has such a series. Telling groups apart by an invariant such as the centre or the orders of elements is the last step of every small classification, for instance [[grp.classification.order-8]].

</details>

<!-- unit: kind=exercise id=x.grp.series.series-and-refinements.05 form=example-hunt marking=rule level=2 check=script -->
**Exercise 5.** Up to isomorphism, which groups of order $8$ have a subnormal series whose non-trivial factors are, from the top,

(a) $C_4$ and then $C_2$;
(b) $C_2$ and then $C_4$?

<details>
<summary>Solution</summary>

**Answer.** (a) $C_8$ and $C_4 \times C_2$. (b) $C_8$, $C_4 \times C_2$, $D_4$ and $Q_8$.

The groups of order $8$ are $C_8$, $C_4 \times C_2$, $C_2 \times C_2 \times C_2$, $D_4$ and $Q_8$ ([[grp.classification.order-8]]). Deleting repeated terms removes only trivial factors, so the series in question has the form $G \ge N \ge 1$ with $N \trianglelefteq G$.

(a) We need a normal subgroup $N$ of order $2$ with $G/N \cong C_4$.
- $C_8 = \langle x \rangle$: $N = \langle x^4 \rangle$, and $G/N$ is generated by the image of $x$, of order $4$. Yes.
- $C_4 \times C_2$: $N = 1 \times C_2$, and $G/N \cong C_4$. Yes.
- $C_2^3$: every element has order at most $2$, so every quotient does too, and none is $C_4$. No.
- $D_4$: the only normal subgroup of order $2$ is $\langle r^2 \rangle$ (Exercise 1), and in $D_4/\langle r^2 \rangle$ the images of $r$ and $s$ both have order $2$ and generate, so the quotient has no element of order $4$. No.
- $Q_8$: its only element of order $2$ is $-1$, so $N = \langle -1 \rangle$; the squares of $\pm i, \pm j, \pm k$ are all $-1 \in N$, so every element of $Q_8/N$ has order at most $2$. No.

(b) We need a normal subgroup $N \cong C_4$; it has index $2$, so it is automatically normal and $G/N \cong C_2$. So the question is which groups of order $8$ have an element of order $4$: $C_8$ (the element $x^2$), $C_4 \times C_2$, $D_4$ (the element $r$) and $Q_8$ (the element $i$), but not $C_2^3$.

So the same two factors, in the two possible orders, are realised by two groups in one order and by four in the other.

**Techniques.** [[tech.search-the-small-groups-first]].

**Where else.** The factors of a series do not determine the group even when their order is fixed: [[grp.series.false-factors-determine-the-group]]. All five groups of order $8$ have composition factors $C_2, C_2, C_2$ ([[grp.series.jordan-holder]]); the question of which groups have a given normal subgroup and quotient is [[grp.series.extension-problem]].

</details>

<!-- unit: kind=exercise id=x.grp.series.series-and-refinements.06 form=true-false marking=rule level=1 check=script -->
**Exercise 6.** True or false? Give a proof or a witness for each.

(a) Two equivalent subnormal series of $G$ have the same number of non-trivial factors.
(b) If $G = G_0 \ge \cdots \ge G_n = 1$ is a normal series of $G$ and $N$ is a normal subgroup of $G$ with $G_{i+1} \le N \le G_i$ for some $i$, then inserting $N$ between $G_i$ and $G_{i+1}$ gives a normal series of $G$.
(c) The same as (b), with "$N$ is a normal subgroup of $G$" replaced by "$G_{i+1} \trianglelefteq N \trianglelefteq G_i$".
(d) If every factor of a subnormal series of $G$ is abelian, then every factor of every subnormal refinement of it is abelian.

<details>
<summary>Solution</summary>

**Answer.** (a) True. (b) True. (c) False. (d) True.

(a) Equivalent series have the same length $n$, and a bijection $\sigma$ of the positions with $G_i / G_{i+1} \cong H_{\sigma(i)} / H_{\sigma(i)+1}$ ([[grp.series.refinement]]). An isomorphism carries a trivial group only to a trivial group, so $\sigma$ carries the positions of trivial factors to positions of trivial factors, and the positions of non-trivial factors to positions of non-trivial factors. So the numbers of non-trivial factors agree.

(b) Every term of the new chain is normal in $G$: the old ones by hypothesis, and $N$ by hypothesis. A chain of subgroups each normal in $G$ is a normal series, since a normal subgroup of $G$ lying in a subgroup is normal in that subgroup.

(c) *Witness.* $D_4 \ge \langle s, r^2 \rangle \ge 1$ is a normal series of $D_4$ (with $r$ and $s$ as in Exercise 1). Insert $\langle s \rangle$, which satisfies $1 \trianglelefteq \langle s \rangle \trianglelefteq \langle s, r^2 \rangle$. The result, $D_4 \ge \langle s, r^2 \rangle \ge \langle s \rangle \ge 1$, is a subnormal series but not a normal one, because $r s r^{-1} = r^2 s \notin \langle s \rangle$.

(d) Let the refinement insert $G_i = K_0 \ge K_1 \ge \cdots \ge K_r = G_{i+1}$ between $G_i$ and $G_{i+1}$, with each $K_{j+1}$ normal in $K_j$. Since $G_{i+1} \trianglelefteq G_i$ and $G_{i+1} \le K_j \le G_i$, the subgroup $G_{i+1}$ is normal in each $K_j$. By [[grp.homs.third-isomorphism]], $K_j / K_{j+1} \cong (K_j / G_{i+1}) / (K_{j+1} / G_{i+1})$, a quotient of the subgroup $K_j / G_{i+1}$ of the abelian group $G_i / G_{i+1}$. Subgroups and quotients of abelian groups are abelian.

**Techniques.** None from the registry. Each part reads off a definition or applies an isomorphism theorem once; the witness in (c) is the standard non-transitivity of normality.

**Where else.** Part (d), with "abelian" replaced by any class closed under subgroups and quotients, is the reason the refinement theorem [[grp.series.schreier-refinement]] keeps a series of a solvable group solvable. Part (c) is [[grp.series.false-subnormal-series-is-normal-series]] in another form.

</details>

<!-- unit: kind=exercise id=x.grp.series.series-and-refinements.07 form=prove marking=judged level=2 check=none -->
**Exercise 7.** Let $G$ be a finite group.

(a) Show that if $G$ has a subnormal series with $k$ non-trivial factors, then $|G| \ge 2^k$, with equality exactly when every non-trivial factor has order $2$.
(b) Show that every subnormal series of $G$ without repetition has a subnormal refinement without repetition that has no proper subnormal refinement.

<details>
<summary>Solution</summary>

(a) By [[grp.series.order-from-factors]], $|G|$ is the product of the orders of the $k$ non-trivial factors. Each of these orders is at least $2$, so the product is at least $2^k$. It equals $2^k$ exactly when no order exceeds $2$, that is when every non-trivial factor has order $2$.

(b) Let $\mathcal{S}$ be a subnormal series of $G$ without repetition, and let $R$ be the set of its subnormal refinements without repetition. It is not empty, since $\mathcal{S}$ is one. A series without repetition with $t$ terms has $t - 1$ non-trivial factors, so by (a) $2^{t-1} \le |G|$, and the number of terms of a member of $R$ is bounded. Choose $\mathcal{R} \in R$ with the largest number of terms.

Suppose $\mathcal{R}$ had a proper subnormal refinement $\mathcal{R}'$. Deleting the repeated terms of $\mathcal{R}'$ keeps it subnormal (see [[grp.series.poly-x]]) and gives a series without repetition whose terms include every term of $\mathcal{R}$, hence of $\mathcal{S}$, in the same order, and at least one subgroup that is not a term of $\mathcal{R}$. So it is a refinement of $\mathcal{S}$ without repetition, it lies in $R$, and it has more terms than $\mathcal{R}$, against the choice of $\mathcal{R}$. So $\mathcal{R}$ has no proper subnormal refinement.

**Techniques.** [[tech.choose-an-extremal-object]].

**Where else.** Part (b) fails for $\mathbb{Z}$: [[grp.series.false-every-series-has-an-unrefinable-refinement]]. A series with no proper subnormal refinement is a composition series ([[grp.series.composition-iff-unrefinable]]), so (b) proves again that every finite group has one ([[grp.series.composition-series-exists]]), and more: every subnormal series of a finite group refines to one.

</details>

<!-- unit: kind=exercise id=x.grp.series.series-and-refinements.08 form=fill-step marking=rule level=1 check=none -->
**Exercise 8.** Supply the missing step in this proof that, for a subnormal series $(G_i)$ of $G$ and a subgroup $H$, the group $(H \cap G_i)/(H \cap G_{i+1})$ is isomorphic to a subgroup of $G_i / G_{i+1}$.

> Let $q : G_i \to G_i / G_{i+1}$ be the quotient map, $g \mapsto g G_{i+1}$, and let $\rho$ be its restriction to $H \cap G_i$; it is a homomorphism.
> $\underline{\qquad\qquad}$
> So $H \cap G_{i+1}$ is normal in $H \cap G_i$, and by the first isomorphism theorem $(H \cap G_i)/(H \cap G_{i+1})$ is isomorphic to the image of $\rho$, which is a subgroup of $G_i / G_{i+1}$.

<details>
<summary>Solution</summary>

**Answer.** *The kernel of $\rho$ is $H \cap G_{i+1}$.* For $x \in H \cap G_i$, we have $\rho(x) = G_{i+1}$, the identity of $G_i / G_{i+1}$, exactly when $x G_{i+1} = G_{i+1}$, that is $x \in G_{i+1}$; and an element of $H \cap G_i$ lies in $G_{i+1}$ exactly when it lies in $H \cap G_{i+1}$.

The next line uses that a kernel is a normal subgroup ([[grp.homs.first-isomorphism]]), and that the image of a homomorphism is a subgroup of its target.

**Techniques.** None from the registry. The step computes a kernel from the definition of the quotient map.

**Where else.** This is part 1 of [[grp.series.series-on-subgroups-and-quotients.proof-restrict-and-compose-quotient-maps]]. Finding a normal subgroup as the kernel of a restricted quotient map is also the proof of the second isomorphism theorem, [[grp.homs.second-isomorphism]].

</details>

<!-- unit: kind=exercise id=x.grp.series.series-and-refinements.09 form=order-lines marking=rule level=2 check=none -->
**Exercise 9.** Let $\mathcal{X}$ be a class of groups and $N \trianglelefteq G$. The lines below, put in the right order, prove that if $N$ and $G/N$ have subnormal series with all factors in $\mathcal{X}$, then so does $G$. Two lines do not belong. Give the order and name the two lines.

- **A.** Let $\pi : G \to G/N$ be the quotient map, and put $M_i = \pi^{-1}(Q_i)$ for $0 \le i \le m$.
- **B.** Choose a subnormal series $G/N = Q_0 \ge \cdots \ge Q_m = 1$ of $G/N$ and a subnormal series $N = N_0 \ge \cdots \ge N_k = 1$ of $N$, all of whose factors lie in $\mathcal{X}$.
- **C.** Because $M_{i+1} \le M_i$ and $\pi$ maps $M_i$ onto $Q_i$, the map $M_i \to Q_i / Q_{i+1}$, $g \mapsto \pi(g) Q_{i+1}$, is a surjective homomorphism with kernel $M_{i+1}$; so $M_{i+1} \trianglelefteq M_i$ and $M_i / M_{i+1} \cong Q_i / Q_{i+1}$, which lies in $\mathcal{X}$ because $\mathcal{X}$ is closed under isomorphism.
- **D.** Since $\mathcal{X}$ is closed under subgroups, each $N_j \cap M_i$ lies in $\mathcal{X}$.
- **E.** Hence $G = M_0 \ge \cdots \ge M_m = N_0 \ge \cdots \ge N_k = 1$ is a subnormal series of $G$ all of whose factors lie in $\mathcal{X}$.
- **F.** Each $M_i$ is a subgroup of $G$ containing $N$; the $M_i$ decrease as $i$ increases; $M_0 = G$ and $M_m = \pi^{-1}(1) = N$.
- **G.** Each $N_j$ is normal in $G$, since $N_j \trianglelefteq N$ and $N \trianglelefteq G$.

<details>
<summary>Solution</summary>

**Answer.** B, A, F, C, E. Lines D and G do not belong.

B introduces the $Q_i$, which A needs. A introduces the $M_i$, about which F states the basic facts. C uses $M_{i+1} \le M_i$, from F. E assembles the chain: above $N$ the factors are those of C, below $N$ they are those of the series of $N$, all in $\mathcal{X}$.

Line D is not needed, and it assumes a closure property that the theorem does not: [[grp.series.series-with-factors-in-a-class]], part 3, holds for every class. Line G is false: a normal subgroup of a normal subgroup need not be normal. It would be needed only to make the spliced series a normal series, and that conclusion can fail ([[grp.series.false-normal-series-class-closed-under-extensions]]).

**Techniques.** [[tech.lift-from-a-quotient]], [[tech.assemble-from-normal-subgroup-and-quotient]].

**Where else.** The same splice can build a composition series of $G$ from one of a maximal normal subgroup ([[grp.series.composition-series-exists]]) and gives the closure of solvability under extensions ([[grp.solvable.closure-properties]]).

</details>

<!-- unit: kind=exercise id=x.grp.series.series-and-refinements.10 form=find-flaw marking=rule level=2 check=script -->
**Exercise 10.** The following argument claims to show that if $N \trianglelefteq G$, $N$ has a normal series and $G/N$ has a normal series, then the series spliced from them is a normal series of $G$. Exactly one step is wrong. Which, and why?

> Let $G/N = Q_0 \ge \cdots \ge Q_m = 1$ be a normal series of $G/N$ and $M_i = \pi^{-1}(Q_i)$, where $\pi : G \to G/N$ is the quotient map.
> (1) $M_i$ is the kernel of the composite $G \to G/N \to (G/N)/Q_i$, so $M_i \trianglelefteq G$.
> (2) Let $N = N_0 \ge \cdots \ge N_k = 1$ be a normal series of $N$, so that each $N_j$ is normal in $N$.
> (3) Since $N_j \trianglelefteq N$ and $N \trianglelefteq G$, each $N_j$ is normal in $G$.
> (4) So every term $M_0, \dots, M_m, N_1, \dots, N_k$ of the spliced series is normal in $G$, and it is a normal series of $G$.

<details>
<summary>Solution</summary>

**Answer.** Step (3).

Normality is not transitive: from $N_j \trianglelefteq N \trianglelefteq G$ nothing follows about conjugating $N_j$ by elements of $G$ outside $N$. The claim is false. In $S_4$ take $N = V_4$, with the normal series $V_4 \ge \langle (1\,2)(3\,4) \rangle \ge 1$ of $V_4$, and the normal series $S_4/V_4 \ge A_4/V_4 \ge 1$ of the quotient. The spliced series $S_4 \ge A_4 \ge V_4 \ge \langle (1\,2)(3\,4) \rangle \ge 1$ is not normal: conjugation by $(1\,3)$ sends $(1\,2)(3\,4)$ to $(1\,4)(2\,3)$.

Step (3) becomes correct if each $N_j$ is characteristic in $N$, since a characteristic subgroup of a normal subgroup is normal ([[grp.homs.characteristic-subgroup]]). Steps (1), (2) and (4) are correct as they stand; (1) is part 3 of [[grp.series.splicing-series]].

**Techniques.** None from the registry. Each step is tested against the definition of a normal subgroup.

**Where else.** The same slip is [[grp.pgroups.false-normality-transitive]]; subnormal subgroups of defect $2$ ([[grp.series.subnormal-subgroup]]) are exactly where it bites.

</details>

<!-- unit: kind=exercise id=x.grp.series.series-and-refinements.11 form=prove marking=judged level=2 check=none -->
**Exercise 11.** Let $G$ have a subnormal series with cyclic factors, $k$ of them non-trivial.

(a) Show that $G$ can be generated by $k$ elements.
(b) Show that every subgroup of $G$ can be generated by $k$ elements.

<details>
<summary>Solution</summary>

(a) Let the series be $G = G_0 \ge \cdots \ge G_n = 1$. We show, by induction downwards on $i$, that $G_i$ is generated by as many elements as there are non-trivial factors below it, among $G_i/G_{i+1}, \dots, G_{n-1}/G_n$. For $i = n$, the group $G_n = 1$ is generated by the empty set. Suppose $G_{i+1}$ is generated by a set $S$ of the stated size. If $G_i = G_{i+1}$, the same set generates $G_i$ and the count is unchanged. Otherwise the factor $G_i/G_{i+1}$ is cyclic and non-trivial, generated by $x G_{i+1}$ for some $x \in G_i$. For $g \in G_i$ there is an integer $a$ with $g G_{i+1} = x^a G_{i+1}$, so $g = x^a h$ with $h \in G_{i+1}$, and $g$ lies in the subgroup generated by $S$ and $x$. So $G_i$ is generated by $S$ together with $x$, one more element for one more non-trivial factor. At $i = 0$ this is (a).

(b) Let $H \le G$. The series $(H \cap G_i)$ of $H$ is subnormal, and each of its factors is isomorphic to a subgroup of the cyclic group $G_i/G_{i+1}$ ([[grp.series.series-on-subgroups-and-quotients]]), hence cyclic ([[grp.foundations.subgroups-of-cyclic]]). Where $G_i = G_{i+1}$ the induced factor is trivial too, so the induced series has at most $k$ non-trivial factors. By (a), $H$ is generated by at most $k$ elements, and so by $k$ elements (repeat one if needed, or add the identity).

So in a polycyclic group every subgroup is finitely generated, which fails for finitely generated groups in general: the free group of rank $2$ has subgroups that are not finitely generated ([[grp.free.finitely-generated-group]]).

**Techniques.** [[tech.induct-along-a-series]], [[tech.restrict-and-project-a-series]].

**Where else.** Exercise 14(b) climbs the same way to show that $\mathbb{Q}$ has no subnormal series with cyclic factors. Reading the number of generators off a quotient is also the content of [[grp.pgroups.burnside-basis]] for finite $p$-groups.

</details>

<!-- unit: kind=exercise id=x.grp.series.series-and-refinements.12 form=prove marking=judged level=3 check=none -->
**Exercise 12.** Let $G = G_0 \ge \cdots \ge G_n = 1$ be a subnormal series of $G$ and let $N \trianglelefteq G$. For each $i$ put $L_i = G_{i+1}(G_i \cap N)$. Show that:

(a) $L_i$ is a subgroup with $G_{i+1} \trianglelefteq L_i \trianglelefteq G_i$;
(b) $L_i / G_{i+1} \cong (G_i \cap N)/(G_{i+1} \cap N)$, the $i$-th factor of the series induced on $N$;
(c) $G_i / L_i \cong G_i N / G_{i+1} N$, which is isomorphic to the $i$-th factor of the series induced on $G/N$.

Deduce that if $G$ is finite, the order of each factor $G_i / G_{i+1}$ is the product of the orders of the $i$-th factors of the series induced on $N$ and on $G/N$.

<details>
<summary>Solution</summary>

(a) $G_i \cap N$ is a subgroup of $G_i$, and it is normal in $G_i$ because $N$ is normal in $G$. The product of two normal subgroups of $G_i$ is a normal subgroup of $G_i$: for $g \in G_i$, $g\, G_{i+1}(G_i \cap N)\, g^{-1} = (g G_{i+1} g^{-1})(g (G_i \cap N) g^{-1}) = G_{i+1}(G_i \cap N)$, and the product $AB$ of two normal subgroups is a subgroup because $AB = BA$. So $L_i \trianglelefteq G_i$. It contains $G_{i+1}$, and $G_{i+1}$, being normal in $G_i$, is normal in every subgroup of $G_i$ that contains it, in particular in $L_i$.

(b) Inside $G_i$, apply the second isomorphism theorem ([[grp.homs.second-isomorphism]]) to the subgroup $G_i \cap N$ and the normal subgroup $G_{i+1}$:

$$\frac{(G_i \cap N) G_{i+1}}{G_{i+1}} \cong \frac{G_i \cap N}{(G_i \cap N) \cap G_{i+1}} = \frac{G_i \cap N}{G_{i+1} \cap N} .$$

The left side is $L_i / G_{i+1}$, since $(G_i \cap N) G_{i+1} = G_{i+1} (G_i \cap N)$ (both subgroups are normal in $G_i$). The right side is the $i$-th factor of the series $(G_j \cap N)$ of $N$.

(c) The map $f : G_i \to G_i N / G_{i+1} N$, $g \mapsto g\, G_{i+1} N$, is a homomorphism (the inclusion of $G_i$ in $G_i N$ followed by the quotient map; $G_{i+1} N \trianglelefteq G_i N$ by [[grp.series.series-on-subgroups-and-quotients]], part 2). It is surjective: an element of $G_i N$ is $g m$ with $g \in G_i$ and $m \in N$, and $g m\, G_{i+1} N = g\, G_{i+1} N$ because $m$ lies in the subgroup $G_{i+1} N$. Its kernel is $G_i \cap G_{i+1} N$. Dedekind's law ([[grp.cosets.dedekind-law]]), with $G_{i+1} \le G_i$, gives

$$G_{i+1} N \cap G_i = G_{i+1} (N \cap G_i) = L_i .$$

By the first isomorphism theorem, $G_i / L_i \cong G_i N / G_{i+1} N$, and by the third this is isomorphic to $(G_i N / N)/(G_{i+1} N / N)$, the $i$-th factor of the series induced on $G/N$.

For finite $G$: $|G_i / G_{i+1}| = [G_i : L_i]\,[L_i : G_{i+1}]$ ([[grp.cosets.index-multiplicative]]), and the two indices are the orders of the two factors found in (b) and (c).

So inserting $L_i$ between each $G_i$ and $G_{i+1}$ refines the series, and in the refinement the factors coming from $N$ and from $G/N$ alternate. Each factor $G_i / G_{i+1}$ has a normal subgroup isomorphic to a factor of the series on $N$, with quotient isomorphic to a factor of the series on $G/N$.

**Techniques.** [[tech.apply-dedekind-modular-law]], [[tech.slide-across-the-diamond]].

**Where else.** This is the refinement theorem [[grp.series.schreier-refinement]] in the case where one of the two series is $G \ge N \ge 1$; in general each cell of the refinement is one application of [[grp.homs.butterfly]]. Dedekind's law is used the same way in [[grp.series.series-on-subgroups-and-quotients.proof-second-and-third-isomorphism-theorems]].

</details>

<!-- unit: kind=exercise id=x.grp.series.series-and-refinements.13 form=prove marking=judged level=3 check=none -->
**Exercise 13.** Let $p$ be a prime and $G$ a group of order $p^n$. Show that $G$ has a series $G = G_0 \ge G_1 \ge \cdots \ge G_n = 1$ in which every term is normal in $G$ and every factor has order $p$. Deduce that $G$ has a normal subgroup of order $p^k$ for each $k$ with $0 \le k \le n$.

<details>
<summary>Solution</summary>

Induction on $n$. For $n = 0$ the series $G = 1$ of length $0$ will do.

Let $n \ge 1$. The centre $Z(G)$ is not trivial ([[grp.pgroups.centre-nontrivial]]). Take $z \ne e$ in $Z(G)$; its order is $p^a$ with $a \ge 1$, by Lagrange's theorem, and $z' = z^{p^{a-1}}$ has order $p$. Put $Z = \langle z' \rangle$. It has order $p$, and it is normal in $G$ because $z'$ commutes with every element, so $g Z g^{-1} = Z$.

The quotient $G/Z$ has order $p^{n-1}$. By the induction hypothesis it has a series $G/Z = Q_0 \ge \cdots \ge Q_{n-1} = 1$ with every $Q_i$ normal in $G/Z$ and every factor of order $p$. Splice it with the series $Z \ge 1$ of $Z$ ([[grp.series.splicing-series]]): the result is

$$G = M_0 \ \ge\ M_1 \ \ge\ \cdots\ \ge\ M_{n-1} = Z \ \ge\ 1, \qquad M_i = \pi^{-1}(Q_i),$$

with $\pi : G \to G/Z$ the quotient map. Its factors are $M_i / M_{i+1} \cong Q_i / Q_{i+1}$, of order $p$, and $Z / 1$, of order $p$; so there are $n$ factors, each of order $p$. By part 3 of the splicing theorem, the series is normal in $G$: the series of $G/Z$ is normal, and the one term taken from $Z$ other than $1$ is $Z$ itself, which is normal in $G$.

By the order formula the term $G_{n-k}$ has order $p^k$, which gives a normal subgroup of each order $p^k$.

**Techniques.** [[tech.induct-through-the-centre]], [[tech.lift-from-a-quotient]].

**Where else.** The statement, with the stronger conclusion that each factor $G_i/G_{i+1}$ is central in $G/G_{i+1}$, is [[grp.pgroups.central-chain]], and its corollary is [[grp.pgroups.subgroups-of-every-order]]. The splice works because the subgroup taken from below was central, hence normal in $G$; without that, [[grp.series.false-normal-series-class-closed-under-extensions]] shows what goes wrong.

</details>

<!-- unit: kind=exercise id=x.grp.series.series-and-refinements.14 form=true-false marking=rule level=3 check=none -->
**Exercise 14.** True or false? Give a proof or a witness for each.

(a) If $G$ has a subnormal series each of whose factors has order $1$ or a prime, then so does every subgroup of $G$ and every quotient of $G$.
(b) If $G$ has a subnormal series with abelian factors, then $G$ has a subnormal series with cyclic factors.
(c) If $N \trianglelefteq G$ and both $N$ and $G/N$ are cyclic, then $G$ has a normal series with cyclic factors.

<details>
<summary>Solution</summary>

**Answer.** (a) True. (b) False. (c) True.

(a) The groups of order $1$ or a prime form a class closed under subgroups and quotients, because the order of a subgroup, and of a quotient, divides the order of the group ([[grp.cosets.lagrange]]); and a group isomorphic to one of order $1$ or a prime has that order. By parts 1 and 2 of [[grp.series.series-with-factors-in-a-class]], every subgroup and every quotient of $G$ has such a series.

(b) *Witness.* The additive group $\mathbb{Q}$. It is abelian, so $\mathbb{Q} \ge 0$ is a subnormal series with abelian factors. Suppose $\mathbb{Q}$ had a subnormal series with cyclic factors, $k$ of them non-trivial. Climbing the series from the bottom, each non-trivial step adds one generator: if $G_{i+1}$ is generated by a set $S$ and $G_i/G_{i+1}$ is generated by $x G_{i+1}$, then $G_i$ is generated by $S$ and $x$. So $\mathbb{Q}$ would be generated by $k$ elements. But any finitely many rationals can be written with one common denominator $d \ge 1$, so the subgroup they generate lies in $\frac{1}{d}\mathbb{Z}$, which does not contain $\frac{1}{2d}$. So $\mathbb{Q}$ is not finitely generated, and has no such series.

For finite groups the statement is true: a finite abelian group $A \ne 1$ has an element of prime order $p$ (take $a \ne e$ of order $m$ and a prime $p$ dividing $m$; then $a^{m/p}$ has order $p$), so by induction on $|A|$, splicing a series of $A/\langle a^{m/p} \rangle$ with $\langle a^{m/p} \rangle \ge 1$, $A$ has a series with factors of prime order; refining each abelian factor of the given series in this way, and pulling the result back between the two terms as in [[grp.series.splicing-series]], gives a series with cyclic factors.

(c) The series $G \ge N \ge 1$ is normal, because $N \trianglelefteq G$, and its factors $G/N$ and $N$ are cyclic.

Compare (c) with [[grp.series.false-normal-series-class-closed-under-extensions]]: there $N = V_4$ has a normal series with cyclic factors but is not itself cyclic, and the terms of its series are not normal in $A_4$.

**Techniques.** [[tech.test-against-infinite-groups]].

**Where else.** The argument of (b) is [[x.grp.series.series-and-refinements.11]], part (a). The finite case of (b) is the statement that the composition factors of a finite solvable group have prime order, met again in [[grp.series.composition-series]]. Groups with a normal series with cyclic factors are the supersolvable groups, [[grp.solvable.supersolvable-group]].

</details>

<!-- unit: kind=exercise id=x.grp.series.series-and-refinements.15 form=explore marking=judged level=3 check=script -->
**Exercise 15.** Let $c(n)$ be the number of subnormal series without repetition of the cyclic group $C_n$.

(a) Compute $c(n)$ for $n = 1, 2, \dots, 12$.
(b) Find a recursion for $c(n)$, and a bijection between these series and another family of objects built from $n$.
(c) Find $c(p^k)$ for a prime $p$, and $c(n)$ when $n$ is a product of $k$ distinct primes for $k = 1, 2, 3, 4$. State a conjecture about what $c(n)$ depends on, and prove it.
(d) When are two of these series equivalent?

<details>
<summary>Solution</summary>

(a) $c(1), \dots, c(12) = 1, 1, 1, 2, 1, 3, 1, 4, 2, 3, 1, 8$.

(b) $C_n$ has exactly one subgroup of each order $d$ dividing $n$, and one of order $d$ contains one of order $d'$ exactly when $d'$ divides $d$ ([[grp.foundations.subgroups-of-cyclic]]). Every subgroup is normal. So a series without repetition is a chain of orders $n = a_0 > a_1 > \cdots > a_k = 1$ with each $a_{i+1}$ dividing $a_i$. Sorting by the second term $a_1 = d$, a proper divisor of $n$, gives

$$c(1) = 1, \qquad c(n) = \sum_{d \mid n,\ d < n} c(d) \quad (n > 1).$$

Sending a chain to the list of its factor orders, $(a_0/a_1, a_1/a_2, \dots, a_{k-1}/a_k)$, gives an *ordered factorisation* of $n$: a list of integers greater than $1$, in order, with product $n$. The chain is recovered from the list by $a_i = n / (f_1 \cdots f_i)$. So $c(n)$ is the number of ordered factorisations of $n$, with the empty list for $n = 1$.

(c) For $n = p^k$ the chains are determined by which of $p^{k-1}, \dots, p$ appear, any subset being allowed, so $c(p^k) = 2^{k-1}$ for $k \ge 1$. For $n$ a product of $k$ distinct primes, an ordered factorisation is an ordered partition of the set of the $k$ primes into non-empty blocks, so $c(n)$ is the number of such partitions: $1, 3, 13, 75$ for $k = 1, 2, 3, 4$.

*Conjecture.* $c(n)$ depends only on the list of exponents in the prime factorisation of $n$, not on the primes. *Proof.* A bijection between the primes dividing $n$ and those dividing $n'$, matching exponents, carries divisors to divisors and preserves divisibility; so it carries chains to chains. For instance $c(12) = c(18) = c(20) = 8$ and $c(36) = c(100) = 26$.

(d) Two series of $C_n$ without repetition are equivalent exactly when their lists of factor orders are rearrangements of each other: equivalence needs the same length and factors matched up to isomorphism, and cyclic groups are determined up to isomorphism by their orders. So the equivalence classes correspond to the factorisations of $n$ into integers greater than $1$ in which the order does not matter.

A reader may also find that $c(n) \ge 2^{\Omega(n) - 1}$, where $\Omega(n)$ is the number of prime factors counted with multiplicity, with equality exactly for prime powers; or that the series with all factors of prime order are counted by the multinomial coefficient of the exponents.

**Techniques.** [[tech.tabulate-and-guess]].

**Where else.** The series with prime factors are the composition series of $C_n$, and the fact that they all have the same factors up to order is the arithmetic content of [[grp.series.jordan-holder]]: unique factorisation of $n$. Counting the series of a group through its subgroup lattice is done for other groups in [[grp.series.counting-composition-series]].

</details>

<!-- unit: kind=exercise id=x.grp.series.series-and-refinements.16 form=prove marking=judged level=4 check=none -->
**Exercise 16.** Let $G$ have a subnormal series with cyclic factors.

(a) Show that every subnormal refinement of such a series also has cyclic factors, and has the same number of infinite factors.
(b) Show that any two subnormal series of $G$ with cyclic factors have the same number of infinite factors.

<details>
<summary>Solution</summary>

(a) Let $G_i \ge G_{i+1}$ be consecutive terms of the series, and let the refinement insert $G_i = K_0 \ge K_1 \ge \cdots \ge K_r = G_{i+1}$ between them, each $K_{j+1}$ normal in $K_j$. As in Exercise 6(d), $G_{i+1}$ is normal in each $K_j$, the quotients $A_j = K_j / G_{i+1}$ form a chain of subgroups of the cyclic group $C = G_i / G_{i+1}$ ([[grp.homs.correspondence]]), and $K_j / K_{j+1} \cong A_j / A_{j+1}$ ([[grp.homs.third-isomorphism]]). A subgroup of a cyclic group is cyclic and a quotient of a cyclic group is cyclic, so every new factor is cyclic.

If $C$ is finite, every $A_j / A_{j+1}$ is finite, and $C$ and its replacements contribute no infinite factor. If $C$ is infinite cyclic, each non-zero subgroup of $C$ is infinite cyclic and has finite index in $C$ ([[grp.foundations.subgroups-of-cyclic]]). Let $t$ be the least index with $A_t = 1$; then $t \ge 1$, since $A_0 = C \ne 1$. For $j < t - 1$, the subgroup $A_{j+1}$ is non-trivial, so $[C : A_{j+1}] = [C : A_j]\,[A_j : A_{j+1}]$ is finite ([[grp.cosets.index-multiplicative]]), and the factor $A_j/A_{j+1}$ is finite. For $j = t - 1$ the factor is $A_{t-1} / 1 \cong A_{t-1}$, infinite. For $j \ge t$ the factor is trivial. So $C$ is replaced by exactly one infinite factor. Summing over $i$, the refinement has as many infinite factors as the series.

(b) Let $\mathcal{S}$ and $\mathcal{T}$ be two subnormal series of $G$ with cyclic factors. By the refinement theorem of Schreier ([[grp.series.schreier-refinement]]) they have equivalent subnormal refinements $\mathcal{S}'$ and $\mathcal{T}'$. By (a), $\mathcal{S}'$ has as many infinite factors as $\mathcal{S}$, and $\mathcal{T}'$ as many as $\mathcal{T}$. Equivalent series have the same factors up to order and isomorphism, and an isomorphism carries an infinite group to an infinite one, so $\mathcal{S}'$ and $\mathcal{T}'$ have the same number of infinite factors. Hence so do $\mathcal{S}$ and $\mathcal{T}$.

The number found is called the *Hirsch length* of the polycyclic group $G$. For instance $\mathbb{Z} \times \mathbb{Z}$ has Hirsch length $2$, and every finite group has Hirsch length $0$.

**Techniques.** None from the registry. The solution finds a number attached to a series that does not change under refinement or under equivalence, and then uses the refinement theorem to compare any two series.

**Where else.** The same pattern, an invariant of series that survives refinement and equivalence, proves that the composition length of a group is well defined, by [[grp.series.jordan-holder]]; and the count of infinite factors in (a) uses the same chain-in-$\mathbb{Z}$ argument as [[grp.series.false-every-series-has-an-unrefinable-refinement]].

</details>

## Techniques in this lesson

**[[tech.restrict-and-project-a-series]]: intersect the terms with a subgroup, or take their images in a quotient.** The result is a series of the subgroup or of the quotient with factors that are subgroups, or quotients, of the old ones. It is the content of [[grp.series.series-on-subgroups-and-quotients]] and is used in both of its proofs, in parts 1 and 2 of [[grp.series.series-with-factors-in-a-class.proof-induce-and-splice]], in the example of $S_4$, and in Exercises 3 and 11. Where else: [[grp.solvable.closure-properties]]; the first move of [[grp.series.schreier-refinement]]; [[grp.series.subnormal-closure-properties]], where a chain from a subnormal subgroup is intersected or mapped term by term.

**[[tech.slide-across-the-diamond]]: compare $H/(H \cap N)$ with $HN/N$.** Used inside each term in Proof A of the theorem on induced series and in Exercise 12(b). Where else: [[grp.homs.second-isomorphism]] itself; [[grp.homs.butterfly]].

**[[tech.apply-dedekind-modular-law]]: intersect a product with a subgroup containing one factor.** It names the kernel $G_i \cap G_{i+1}N = G_{i+1}(G_i \cap N)$ in Proof A of the theorem on induced series and in Exercise 12(c). Where else: [[grp.cosets.dedekind-law]]; [[grp.series.schreier-refinement]], where each term of the refinement is such a product.

**[[tech.lift-from-a-quotient]]: solve the problem in $G/N$ and take preimages.** It is the splicing theorem, [[grp.series.splicing-series]], and it is used in the example of splicing in $S_4$ and in Exercises 9 and 13. Where else: [[grp.homs.correspondence]]; [[grp.pgroups.subgroups-of-every-order]].

**[[tech.assemble-from-normal-subgroup-and-quotient]]: prove a property for $N$ and $G/N$, then pass it to $G$.** Part 3 of [[grp.series.series-with-factors-in-a-class]] and Exercise 9. The false statement [[grp.series.false-normal-series-class-closed-under-extensions]] shows a property, having a normal series with cyclic factors, for which the move fails. Where else: [[grp.solvable.closure-properties]].

**[[tech.induct-along-a-series]]: handle one factor at a time.** Proof A of the order formula (one index per step), Exercise 11 (one generator per non-trivial factor) and Exercise 14(b). Where else: [[grp.series.jordan-holder]]; [[grp.solvable.derived-series]].

**[[tech.induct-through-the-centre]]: split off a central subgroup of order $p$ and induct on $G/Z$.** Exercise 13. Where else: [[grp.pgroups.central-chain]]; [[grp.pgroups.subgroups-of-every-order]].

**[[tech.choose-an-extremal-object]]: take a refinement with as many terms as possible.** Exercise 7(b). Where else: [[grp.series.composition-series-exists]]; [[grp.series.maximal-normal-subgroup]].

**[[tech.distinguish-by-an-invariant]]: compare centres.** Exercise 4. Where else: [[grp.classification.order-8]].

**[[tech.search-the-small-groups-first]]: run through the small groups.** Exercise 5, and the minimality claims in [[grp.series.false-factors-determine-the-group]] and [[grp.series.false-subnormal-series-is-normal-series]]. Where else: [[grp.series.false-every-subgroup-subnormal]].

**[[tech.test-against-infinite-groups]]: try $\mathbb{Z}$ and $\mathbb{Q}$.** Exercise 14(b), and the false statements on unrefinable refinements and on quotients of poly-$\mathcal{X}$ groups, both witnessed by $\mathbb{Z}$. Where else: [[grp.series.composition-series]], where $\mathbb{Z}$ has no composition series; [[grp.series.chain-conditions]].

**[[tech.tabulate-and-guess]]: compute a run of cases and look for the pattern.** Exercise 15. Where else: [[grp.series.counting-composition-series]].

**[[tech.drop-a-hypothesis]]: remove one hypothesis and look for a witness.** The two false statements on poly-$\mathcal{X}$ groups without closure under subgroups or quotients, and the false statement with normal series in place of subnormal series. Where else: [[grp.series.false-every-subgroup-subnormal]].

Exercises 1, 2, 6, 8, 10 and 16 use none of these techniques. Each says so in its solution, with what it does instead. Exercise 16 turns on a move the registry does not hold: find a number attached to a series that is unchanged by refinement and by equivalence; by the refinement theorem it is then a number attached to the group.

## Connections

- **What the results use.** Only the isomorphism theorems, the correspondence theorem, the multiplicativity of the index and, for naming the kernel in the quotient case, Dedekind's law ([[grp.homs.first-isomorphism]], [[grp.homs.second-isomorphism]], [[grp.homs.third-isomorphism]], [[grp.homs.correspondence]], [[grp.cosets.index-multiplicative]], [[grp.cosets.dedekind-law]]). The splicing theorem is the correspondence theorem read one step at a time.
- **What uses them.** The refinement theorem [[grp.series.schreier-refinement]] refines each factor of one series by the series induced from another; Exercise 12 is its case where the other series is $G \ge N \ge 1$. The Jordan–Hölder theorem [[grp.series.jordan-holder]] and the existence of composition series [[grp.series.composition-series-exists]] use splicing and induced series. Solvable groups are the poly-abelian groups, so [[grp.solvable.closure-properties]] is the theorem on poly-$\mathcal{X}$ groups for the class of abelian groups ([[grp.solvable.solvable-group]]).
- **What generalises them.** Proof B of the theorem on induced series works for the image of a series under any homomorphism, not only a quotient map. The order formula holds for chains of arbitrary subgroups, with indices in place of factors; for such chains the analogue of the refinement theorem fails ([[grp.series.false-maximal-chains-of-subgroups-have-equal-length]]).
- **What they are easily confused with.** Normal and subnormal series (a subnormal series need not be normal, and splicing normal series need not give a normal series); equivalent series and series with isomorphic terms; the length of an induced series (unchanged) and its number of non-trivial factors (which may drop). Each is a false statement above with a witness. The finite supersolvable groups, defined by normal series with cyclic factors ([[grp.solvable.supersolvable-group]]), are not closed under extensions, while polycyclic groups, defined by subnormal series with cyclic factors, are.
- No connection was looked for outside group theory, except the remark in Exercise 15 that the series of $C_n$ count ordered factorisations of $n$.

## Check record

**Attack.** This lesson has not yet been attacked: no second reader has re-derived its proofs and solutions. Every unit is marked `check=none` or `check=script` accordingly.

**Script.** `checks/series_and_refinements.py` (plain Python, no libraries; it builds the groups as permutations or as residues and finds subgroups by closing under products) asserts:

- the pair: the two chains in $\mathbb{Z}/12$, their terms and their factors;
- the example of $C_{12}$: the eight series without repetition, all normal, which refine which, how often each series of length $2$ is refined, and the equivalence classes;
- the example of $D_4$: both series, their factors, which is normal, and $r s r^{-1} = r^2 s$;
- the example of $S_4$: the series induced on the subgroup of order $8$, on the copy of $S_3$ and on $S_4/V_4$, with their factors, and that $S_4/V_4 \cong S_3$;
- the example of splicing in $S_4$: the spliced series, its factors, and the conjugation showing it is not normal;
- the witnesses to six of the eight false statements, with two minimality claims: for "factors determine the group", an exhaustive search of all group tables of orders $1$ to $4$, which finds $1, 1, 1, 2$ groups up to isomorphism; for "subnormal series are normal", a check that every subnormal series of $C_1, \dots, C_7$, $V_4$ and $S_3$ is normal (the list of groups of order less than $8$ is taken from [[grp.classification.order-up-to-7]], not searched);
- the answers to Exercises 1, 2 (including the normal closure claim), 3, 4 (the four series and the orders of the four centres), 5 (all five groups of order $8$, built as $\mathbb{Z}/8$, products, $D_4$ and $Q_8$ as permutations of $8$ points), the witnesses of Exercises 6(c) and 10, and the numbers of Exercise 15: $c(n)$ by enumerating series in $\mathbb{Z}/n$ for $n \le 24$ and by the recursion and by ordered factorisations for $n \le 60$, the values for prime powers and squarefree numbers, the lower bound $2^{\Omega(n)-1}$ and its equality case, and the multinomial count, all for $n \le 60$.

The false statements on unrefinable refinements and on quotients without quotient closure, the example of classes of groups, the theorems and proofs, and Exercises 7, 8, 9, 11, 12, 13, 14 and 16 make no claim a finite computation could settle beyond what is listed, and are marked `check=none`.
