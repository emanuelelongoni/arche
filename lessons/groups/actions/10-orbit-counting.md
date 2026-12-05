---
id: lesson.grp.actions.orbit-counting
title: "Counting orbits: the Cauchy–Frobenius lemma"
cluster: grp.actions
state: draft
assumes:
  - id: grp.actions.fixed-points
    reason: Every statement here counts the set Fix(g) of points fixed by one element g, defined there. (Exercise 2 also uses Fix(g^{-1}) = Fix(g), which it proves in one line; it is part (a) of x.grp.actions.actions.15.)
  - id: grp.actions.orbits-partition
    reason: Proof A adds up over X one orbit at a time, which needs the orbits to partition X.
  - id: grp.actions.orbit-stabiliser
    reason: Part 3 of the lemma on fixing pairs (and so Proof A), Proof B, the proof of the weighted form and line F of Exercise 3 replace |G_x| by |G| / |G·x|; the false statement on |X| / |G| and Exercise 5 use it for the size of an orbit; Exercise 2(b) uses that orbit sizes divide |G|; the answer to the prompt of the pair and Exercises 4 and 7(a) and (b) read stabiliser orders off orbit sizes.
  - id: grp.actions.stabilisers-conjugate
    reason: Exercise 4 and the solution of Exercise 11 use that the points of one orbit have conjugate stabilisers, of equal order.
  - id: grp.actions.transitive-action
    reason: The theorem on elements without fixed points and part 2 of the theorem on pairs are stated for transitive actions.
  - id: grp.actions.free-action
    reason: The false statement on |X| / |G| and Exercise 5 say that the formula |X| / |G| is right exactly for free actions.
  - id: grp.actions.permutation-representation
    reason: The false statement on infinite groups and Exercise 14 use the homomorphism from G to the permutations of X (or of one orbit), and that its kernel is the set of elements fixing every point.
  - id: grp.actions.decomposition-into-transitive-actions
    reason: Proof B treats each orbit as a set on which G acts transitively, and adds the counts up; the solution of Exercise 14 uses that every element carries each orbit to itself.
  - id: grp.actions.coset-action
    reason: The new proof that a finite group is not the union of the conjugates of a proper subgroup lets G act transitively on its left cosets.
  - id: grp.actions.transitive-is-coset-action
    reason: The Connections section uses it to say that the theorem on elements without fixed points and the theorem on unions of conjugates are equivalent.
  - id: grp.actions.union-of-conjugates
    reason: Its statement is proved again here, by counting fixed cosets.
  - id: grp.actions.conjugation-action
    reason: The count of commuting pairs and the example of conjugation in S_3 apply orbit counting to G acting on itself by conjugation.
  - id: grp.actions.conjugacy-class
    reason: The orbits of the conjugation action are the conjugacy classes; the theorem on commuting pairs counts them.
  - id: grp.actions.class-size-is-centraliser-index
    reason: The second proof of the count of commuting pairs uses that a class times the centraliser of one of its elements has |G| elements; Exercise 8(b) and (d) use it to make the bounds on a class and a centraliser exact; Exercise 9(b) uses it to count the 24/6 = 4 elements a giving each conjugate a^{-1}ha of a 4-cycle h.
  - id: grp.actions.orbits-on-cosets-are-double-cosets
    reason: The solution of Exercise 9 counts double cosets HgK as the orbits of H on G/K and reads their sizes from part 3 of that theorem.
  - id: grp.actions.eg-class-equation-of-a4
    reason: Exercise 2(a) uses that the 3-cycles of A_4 form two classes, with (1 2 3) and its inverse (1 3 2) in different ones; Exercise 8(c) uses that A_4 has exactly 4 classes; the example of S_4 and A_4 class by class uses the two classes of four 3-cycles.
  - id: x.grp.actions.orbit-stabiliser.14
    reason: "The background of Exercise 13 takes from it the order (p^2 - 1)(p^2 - p) of GL_2(F_p) and that the group is transitive on non-zero vectors; the solution also gives the one-line reason for each."
  - id: grp.cosets.centraliser
    reason: Under conjugation the points fixed by g are the elements of its centraliser C_G(g); used in the count of commuting pairs and in Exercise 8.
  - id: grp.permutations.cycle-decomposition
    reason: The tables for S_4 and S_5 (the example and Exercises 10 and 12) read the points fixed by a permutation off its cycles.
  - id: grp.permutations.conjugacy-is-cycle-type
    reason: The tables for S_4 and S_5 take the conjugacy classes to be the cycle types, and count the elements of each; Exercise 9(b) uses that the 6 four-cycles of S_4 are all conjugate.
techniques: [tech.count-two-ways, tech.count-orbits-by-averaging, tech.average-over-the-group, tech.build-a-set-to-act-on, tech.act-by-conjugation-on-elements, tech.act-on-cosets, tech.interpret-the-fixed-points, tech.restrict-the-action-to-a-subgroup, tech.tabulate-and-guess, tech.act-on-lines]
connections:
  - from: grp.actions.orbit-counting
    rel: uses
    to: grp.actions.orbit-stabiliser
    reason: Proof A counts the pairs (g, x) with g·x = x by x and replaces each |G_x| by |G| / |G·x|; the points of one orbit then contribute |G| in total.
  - from: grp.actions.weighted-orbit-counting
    rel: generalises
    to: grp.actions.orbit-counting
    reason: With the weight w equal to 1 at every point, the weighted form is the orbit-counting lemma multiplied by |G|.
  - from: grp.actions.commuting-pairs
    rel: specialises
    to: grp.actions.orbit-counting
    reason: For G acting on itself by conjugation the orbits are the conjugacy classes and Fix(g) is the centraliser of g, so the lemma says that the number of classes is the average order of a centraliser.
  - from: grp.actions.derangement-exists
    rel: equivalent-to
    to: grp.actions.union-of-conjugates
    reason: "For H = G_x the stabilisers are the conjugates of H, so an element fixing no point is an element in no conjugate of H; conversely G acts transitively on G/H and g fixes aH exactly when g lies in aHa^{-1}. So each statement gives the other, the second in its weak form 'some element lies in no conjugate'."
  - from: grp.actions.orbit-counting
    rel: contrasts-with
    to: grp.actions.fixed-point-congruence
    reason: Both relate fixed points to orbits. The congruence counts the points fixed by the whole of a p-group, modulo p; orbit counting counts the orbits of any finite group exactly, from the points fixed by each element. Exercise 6(c) shows that the number of orbits of a p-group need not be congruent to |X| modulo p.
  - from: grp.actions.orbit-counting
    rel: contrasts-with
    to: grp.actions.false-equal-fixed-point-counts-isomorphic
    reason: The numbers |Fix(g)| determine the number of orbits, by the lemma, but they do not determine the action up to isomorphism.
  - from: grp.actions.colouring-count
    rel: uses
    to: grp.actions.orbit-counting
    reason: Colourings up to symmetry are orbits, and the count of colourings fixed by g by its cycles turns the lemma into a formula; the example of graphs on four vertices here is one case.
checks:
  scripts: [checks/orbit_counting.py]
  attack: {date: 2026-12-05, objections: 21, open: 0, note: "two rounds: round 1 read the whole lesson (1 error, 4 gaps, 3 unclear, 8 nits); round 2 examined the changed units, front matter, sections and Check record (1 error, 1 unclear, 3 nits). All 21 accepted: 20 fixed in the text and 1 (round 1, the check mark of Exercises 15 and 16) answered in the Check record. The round-2 error was the round-1 fix itself, on what the trace argument gives in characteristic p, now corrected and checked by script on instances. Units changed in round 2, and not re-examined by an attacker: grp.actions.orbit-counting.proof-trace-of-the-averaging-operator (the comparison of the three proofs), x.grp.actions.orbit-counting.02 (part (a)), x.grp.actions.orbit-counting.08 (the opening paragraph and part (b)); also five reasons in assumes, the Connections section, this record and the script"}
---

# Counting orbits: the Cauchy–Frobenius lemma

Throughout, $G$ is a group with identity $e$ acting on a set $X$ on the left ([[grp.actions.action]]). For $g \in G$, $\mathrm{Fix}(g) = \lbrace x \in X : g \cdot x = x \rbrace$ is the set of points that $g$ fixes ([[grp.actions.fixed-points]]), $G_x$ is the stabiliser of $x$ and $G \cdot x$ its orbit ([[grp.actions.orbit]], [[grp.actions.stabiliser]]). When $X$ is finite we write $f(g) = |\mathrm{Fix}(g)|$ for the number of points fixed by $g$.

## Two cases first

<!-- unit: kind=pair id=grp.actions.pair-square-colourings-and-three-points check=attacked,script -->
**Two actions, and one number for each element.**

*Case 1: turning a coloured square.* Label the corners of a square $1, 2, 3, 4$ anticlockwise and colour each corner black or white. There are $2^4 = 16$ colourings. The group $C_4 = \lbrace e, r, r^2, r^3 \rbrace$ of rotations, with $r$ the quarter turn anticlockwise, acts on them: $r$ carries a colouring to the colouring that has at corner $r(i)$ the colour the first had at corner $i$. For each rotation, count the colourings it leaves unchanged.

- $e$ leaves all $16$ unchanged.
- A colouring unchanged by $r$ has at corner $2$ the colour of corner $1$, at corner $3$ the colour of corner $2$, and so on round the square: all four corners have one colour. So $r$ leaves $2$ colourings unchanged, and so does $r^3$, for the same reason.
- $r^2$ swaps corners $1, 3$ and swaps corners $2, 4$. A colouring is unchanged exactly when corners $1, 3$ match and corners $2, 4$ match: $2 \times 2 = 4$ colourings.

The total is $16 + 2 + 4 + 2 = 24$. Now sort the colourings into orbits by hand. All white, and all black: two orbits of one colouring each. One black corner: the four such colourings form one orbit, since $r$ carries the black corner round. One white corner: likewise one orbit of four. Two black corners: the four with the black corners adjacent form one orbit, and the two with the black corners opposite form another. That is $6$ orbits, and $1 + 1 + 4 + 4 + 4 + 2 = 16$.

*Case 2: the permutations of three points.* $S_3$ acts on the set with elements $1, 2, 3$. The identity fixes $3$ points, each of the three transpositions fixes $1$ point, and each of the two $3$-cycles fixes none. The total is $3 + 1 + 1 + 1 + 0 + 0 = 6$. There is $1$ orbit.

**Prompt.** In each case divide the total by the order of the group, and compare the result with the number of orbits. Then look for the reason. In Case 1, for each colouring count the rotations that leave it unchanged, and add those numbers up.

<details>
<summary>What the two cases share</summary>

In Case 1, $24 / 4 = 6$, the number of orbits. In Case 2, $6 / 6 = 1$, the number of orbits again. In both, the average number of points fixed by an element of the group is the number of orbits.

The reason is that the total counts a set of pairs: the pairs (element, point) in which the element fixes the point. Adding up by elements gives the total above. Adding up by points instead gives the sum of the orders of the stabilisers. In Case 1 the two one-colour colourings are fixed by all $4$ rotations; each colouring in an orbit of size $4$ is fixed only by $e$; and each of the two colourings with opposite black corners is fixed by $e$ and $r^2$. So by points the total is $4 + 4 + (4 \times 1) \cdot 3 + 2 \times 2 = 24$, and each orbit contributes exactly $4$, the order of the group: an orbit with $m$ points has stabilisers of order $4/m$. So the total is $4$ times the number of orbits. In Case 2 there is one orbit, the three stabilisers have order $2$, and the total is $3 \times 2 = 6$.

</details>

## Statements

<!-- unit: kind=theorem id=grp.actions.fixing-pairs-count check=attacked -->
**Lemma (counting the fixing pairs).** Let a finite group $G$ act on a finite set $X$, and let

$$F = \lbrace (g, x) \in G \times X : g \cdot x = x \rbrace$$

be the set of pairs in which the element fixes the point. Then

1. $|F| = \sum_{g \in G} |\mathrm{Fix}(g)|$;
2. $|F| = \sum_{x \in X} |G_x|$;
3. $|F| = |G| \sum_{x \in X} \dfrac{1}{|G \cdot x|}$.

<!-- unit: kind=theorem id=grp.actions.orbit-counting check=attacked -->
**Theorem (counting orbits; the Cauchy–Frobenius lemma, also called Burnside's lemma).** Let a finite group $G$ act on a finite set $X$, and let $N$ be the number of orbits. Then

$$N = \frac{1}{|G|} \sum_{g \in G} |\mathrm{Fix}(g)| .$$

In words: the number of orbits is the average, over the elements of $G$, of the number of points each one fixes.

Both hypotheses are needed for the formula to say anything. If $G$ is infinite there is no average to take. If $G$ is finite and $X$ infinite, the identity fixes infinitely many points and every orbit is finite, so there are infinitely many orbits: both sides are infinite.

<!-- unit: kind=theorem id=grp.actions.fixed-points-constant-on-classes check=attacked -->
**Proposition (conjugate elements fix equally many points).** Let $G$ act on $X$ and let $g, h \in G$. Then

$$\mathrm{Fix}(h g h^{-1}) = h \cdot \mathrm{Fix}(g) = \lbrace h \cdot x : x \in \mathrm{Fix}(g) \rbrace .$$

So if $X$ is finite, conjugate elements fix the same number of points. If moreover $G$ is finite, with conjugacy classes $C_1, \dots, C_k$ and $g_i$ any element of $C_i$, the number of orbits is

$$N = \frac{1}{|G|} \sum_{i=1}^{k} |C_i| \cdot |\mathrm{Fix}(g_i)| .$$

<!-- unit: kind=theorem id=grp.actions.derangement-exists check=attacked -->
**Theorem (a transitive action has an element with no fixed point).** Let a finite group $G$ act transitively on a set $X$ with at least two elements. Then some element of $G$ fixes no point of $X$.

An element with no fixed point is often called a *derangement*. The set $X$ is finite here, being one orbit of a finite group. Neither the transitivity nor the finiteness of $G$ can be dropped ([[grp.actions.false-no-common-fixed-point-gives-a-derangement]], [[grp.actions.false-derangement-in-infinite-groups]]); and with one point there is nothing to find, since the identity fixes it.

<!-- unit: kind=theorem id=grp.actions.orbits-on-pairs check=attacked -->
**Theorem (orbits on pairs).** Let a finite group $G$ act on a finite set $X$, and let $G$ act on $X \times X$ by $g \cdot (x, y) = (g \cdot x, g \cdot y)$.

1. The number of orbits of $G$ on $X \times X$ is $\dfrac{1}{|G|} \displaystyle\sum_{g \in G} |\mathrm{Fix}(g)|^2$.
2. If $G$ is transitive on $X$ and $x \in X$, this number equals the number of orbits of the stabiliser $G_x$ on $X$.
3. If $G$ is transitive on $X$ and $|X| \ge 2$, this number is at least $2$, with equality exactly when $G$ is transitive on the ordered pairs of distinct points.

The rule $g \cdot (x, y) = (g \cdot x, g \cdot y)$ is an action: $e$ fixes every pair, and $(gh) \cdot (x, y) = ((gh) \cdot x, (gh) \cdot y) = g \cdot (h \cdot (x, y))$ by the axioms for the action on $X$.

So for a transitive action the number of points fixed by an element of $G$ has average $1$ and average square $r$, the number of orbits on pairs; its variance is $r - 1$.

<!-- unit: kind=theorem id=grp.actions.weighted-orbit-counting check=attacked -->
**Theorem (orbit counting with weights).** Let a finite group $G$ act on a finite set $X$, and let $w$ be a function from $X$ to an abelian group $A$, written additively (numbers, polynomials), that is constant on each orbit: $w(g \cdot x) = w(x)$ for all $g$ and $x$. Write $w(O)$ for the value of $w$ on an orbit $O$. Then

$$|G| \sum_{O} w(O) = \sum_{g \in G} \ \sum_{x \in \mathrm{Fix}(g)} w(x) ,$$

the first sum over the orbits. If $A$ is the rational numbers, dividing by $|G|$ gives the sum of $w$ over the orbits as an average over $G$. With $w = 1$ this is [[grp.actions.orbit-counting]].

<!-- unit: kind=theorem id=grp.actions.commuting-pairs check=attacked -->
**Theorem (commuting pairs and the number of classes).** Let $G$ be a finite group with $k$ conjugacy classes. Then the number of ordered pairs $(x, y) \in G \times G$ with $xy = yx$ is $k|G|$. Equivalently, $k$ is the average order of a centraliser:

$$k = \frac{1}{|G|} \sum_{x \in G} |C_G(x)| .$$

So the probability that two elements of $G$, chosen independently and uniformly, commute is $k / |G|$. How large that probability can be for a non-abelian group (at most $5/8$) is left to a later lesson of this cluster, on classes and subgroups.

## Proofs

<!-- unit: kind=proof id=grp.actions.fixing-pairs-count.proof-sort-the-pairs of=grp.actions.fixing-pairs-count check=attacked -->
**Proof of the lemma on fixing pairs.**

*Idea.* Draw $F$ as marks in a grid with a row for each element and a column for each point. The row of $g$ has $|\mathrm{Fix}(g)|$ marks and the column of $x$ has $|G_x|$ marks.

*Part 1.* For each $g \in G$, the pairs in $F$ with first entry $g$ are the pairs $(g, x)$ with $x \in \mathrm{Fix}(g)$, by the definition of $\mathrm{Fix}(g)$; there are $|\mathrm{Fix}(g)|$ of them. Every pair in $F$ has exactly one first entry, so $F$ is the disjoint union of these sets as $g$ runs over $G$, and $|F| = \sum_{g} |\mathrm{Fix}(g)|$.

*Part 2.* For each $x \in X$, the pairs in $F$ with second entry $x$ are the pairs $(g, x)$ with $g \in G_x$, by the definition of the stabiliser; there are $|G_x|$ of them. Sorting $F$ by second entries in the same way gives $|F| = \sum_{x} |G_x|$.

*Part 3.* $G$ is finite, so [[grp.actions.orbit-stabiliser]] gives $|G| = |G \cdot x| \cdot |G_x|$, that is $|G_x| = |G| / |G \cdot x|$, for each $x$. Substituting in part 2 gives part 3. $\blacksquare$

*Uses.* [[grp.actions.fixed-points]], [[grp.actions.stabiliser]], [[grp.actions.orbit-stabiliser]].
*Packaging.* Direct: one finite set counted two ways.

<!-- unit: kind=proof id=grp.actions.orbit-counting.proof-count-pairs-two-ways of=grp.actions.orbit-counting check=attacked -->
**Proof A of the theorem: count the fixing pairs two ways.**

*Idea.* Count the pairs $(g, x)$ with $g \cdot x = x$ by elements and by points. By points, each orbit contributes exactly $|G|$, because along an orbit of $m$ points the stabilisers have order $|G| / m$.

Let $F$ be as in the lemma [[grp.actions.fixing-pairs-count]]. By part 3 of the lemma,

$$|F| = |G| \sum_{x \in X} \frac{1}{|G \cdot x|} .$$

The orbits partition $X$ ([[grp.actions.orbits-partition]]), so the sum may be taken one orbit at a time. For a point $x$ of an orbit $O$ we have $G \cdot x = O$, so the points of $O$ contribute $|O| \cdot \frac{1}{|O|} = 1$ to the sum. There are $N$ orbits, so the sum is $N$ and $|F| = N|G|$. By part 1 of the lemma, $|F| = \sum_{g} |\mathrm{Fix}(g)|$. Setting the two values of $|F|$ equal and dividing by $|G|$ gives the theorem. $\blacksquare$

*Uses.* [[grp.actions.fixing-pairs-count]], [[grp.actions.orbits-partition]].
*Packaging.* Direct: a count of one set in two ways, with the second count sorted by orbits.

<!-- unit: kind=proof id=grp.actions.orbit-counting.proof-reduce-to-one-orbit of=grp.actions.orbit-counting check=attacked -->
**Proof B: reduce to one orbit.**

*Idea.* Both sides add up over the orbits: the number of orbits because it counts them, and the number of points fixed by $g$ because each orbit is carried to itself. So it is enough to show that in a transitive action the fixed points add up to $|G|$, and there every point has a stabiliser of order $|G| / |X|$.

*Splitting.* Let $O_1, \dots, O_N$ be the orbits. Each is carried to itself by every element of $G$, and $G$ acts transitively on each ([[grp.actions.decomposition-into-transitive-actions]]). The orbits are disjoint and cover $X$, so for each $g$ the set $\mathrm{Fix}(g)$ is the disjoint union of the sets $\mathrm{Fix}(g) \cap O_i$, and $\mathrm{Fix}(g) \cap O_i$ is the set of points fixed by $g$ in the action on $O_i$. Hence

$$\sum_{g \in G} |\mathrm{Fix}(g)| = \sum_{i=1}^{N} \ \sum_{g \in G} |\mathrm{Fix}(g) \cap O_i| ,$$

and it is enough to show that each inner sum equals $|G|$.

*The transitive case.* Let $G$ act transitively on a finite set $O$. The inner sum counts the pairs $(g, x) \in G \times O$ with $g \cdot x = x$, sorted by $g$; sorted by $x$ it is $\sum_{x \in O} |G_x|$. Every point has orbit $O$, so [[grp.actions.orbit-stabiliser]] gives $|G_x| = |G| / |O|$ for every $x \in O$, and the sum is $|O| \cdot |G| / |O| = |G|$. $\blacksquare$

*Uses.* [[grp.actions.decomposition-into-transitive-actions]], [[grp.actions.orbit-stabiliser]].
*Packaging.* Direct: reduction to the transitive case, which is a count in two ways.

<!-- unit: kind=proof id=grp.actions.orbit-counting.proof-trace-of-the-averaging-operator of=grp.actions.orbit-counting check=attacked -->
**Proof C: the trace of the averaging map (needs linear algebra; optional).**

*Idea.* Let $G$ permute a basis of a vector space indexed by $X$. The average of the permutation matrices is a projection onto the vectors fixed by $G$. Its trace is the average number of fixed points, and its rank is the number of orbits.

*What is assumed.* Linear algebra over the field $\mathbb{Q}$ of rational numbers: every subspace of a finite-dimensional space has a basis; if $V$ is the direct sum of two subspaces, a basis of the one followed by a basis of the other is a basis of $V$; and the trace of a linear map of a finite-dimensional space is the sum of the diagonal entries of its matrix in any basis, it does not depend on the basis, and it is linear in the map.

Let $V$ be the vector space over $\mathbb{Q}$ with basis $\lbrace e_x : x \in X \rbrace$, of dimension $|X|$. For $g \in G$ let $\rho(g)$ be the linear map with $\rho(g) e_x = e_{g \cdot x}$. By the axioms of an action, $\rho(e)$ is the identity and $\rho(gh) = \rho(g) \rho(h)$, since both send $e_x$ to $e_{(gh) \cdot x} = e_{g \cdot (h \cdot x)}$. Put

$$P = \frac{1}{|G|} \sum_{g \in G} \rho(g) .$$

*$P$ absorbs each $\rho(h)$.* For $h \in G$, $\rho(h) P = \frac{1}{|G|} \sum_{g} \rho(hg)$, and as $g$ runs over $G$ so does $hg$, because $g \mapsto hg$ is a bijection of $G$ (its inverse is $g \mapsto h^{-1} g$). So $\rho(h) P = P$.

*$P$ is a projection onto the fixed vectors.* Let $V^G$ be the set of vectors $v$ with $\rho(g) v = v$ for every $g$. By the last step every vector $Pv$ lies in $V^G$. If $v \in V^G$ then $Pv = \frac{1}{|G|} \sum_g v = v$. So the image of $P$ is exactly $V^G$, and $P(Pv) = Pv$ for every $v$, that is $P^2 = P$.

*The rank of $P$ is $N$.* Write $v = \sum_x c_x e_x$. Then $\rho(g) v = \sum_x c_x e_{g \cdot x}$, whose coefficient at $e_y$ is $c_{g^{-1} \cdot y}$. So $v \in V^G$ exactly when $c_{g^{-1} \cdot y} = c_y$ for all $g$ and $y$, that is, when $x \mapsto c_x$ is constant on each orbit. For an orbit $O$ put $s_O = \sum_{x \in O} e_x$. The vectors $s_O$ lie in $V^G$; they are linearly independent, because they involve disjoint sets of basis vectors; and a vector of $V^G$ with value $c_O$ on the orbit $O$ is $\sum_O c_O s_O$. So the $N$ vectors $s_O$ are a basis of $V^G$, and $\dim V^G = N$.

*The trace of $P$ is $N$.* Every $v$ is $Pv + (v - Pv)$ with $Pv \in V^G$ and $P(v - Pv) = Pv - P^2 v = 0$; and a vector $u$ in $V^G$ with $Pu = 0$ is $u = Pu = 0$. So $V$ is the direct sum of $V^G$ and the kernel of $P$. In a basis made of a basis of $V^G$ followed by a basis of the kernel, the matrix of $P$ is diagonal with $N$ entries $1$ and the rest $0$. So the trace of $P$ is $N$.

*The trace of $P$ is the average number of fixed points.* In the basis $\lbrace e_x \rbrace$, the diagonal entry of $\rho(g)$ at $x$ is $1$ if $g \cdot x = x$ and $0$ otherwise. So the trace of $\rho(g)$ is $|\mathrm{Fix}(g)|$, and by linearity the trace of $P$ is $\frac{1}{|G|} \sum_g |\mathrm{Fix}(g)|$.

Comparing the two values of the trace of $P$ proves the theorem. $\blacksquare$

*Uses.* [[grp.actions.action]], [[grp.actions.fixed-points]], [[grp.actions.orbits-partition]], and the linear algebra stated above.
*Packaging.* Direct: one number, the trace of $P$, computed two ways.

**Comparing the three proofs.** Proofs A and B rest on the same double count of the fixing pairs and on [[grp.actions.orbit-stabiliser]]. They differ only in when the orbits enter: A counts first and sorts the points by orbit afterwards, B splits $X$ into orbits first and counts inside each. By the standard of this library they are one idea in two packagings. B makes plain that the formula is additive over orbits, so that everything rests on the transitive case, where it says that the average number of fixed points is $1$; A gives the intermediate formulas of the lemma, which are useful on their own (Exercise 4, and [[grp.actions.weighted-orbit-counting]]). Proof C is a different idea. It never mentions a stabiliser: it uses that averaging over a finite group produces an invariant projection, and that the trace of a projection is its rank. It needs division by $|G|$ in the field, so the projection $P$ exists over any field whose characteristic does not divide $|G|$. Over a field of characteristic $p$, a prime not dividing $|G|$, every step of Proof C still holds, but the trace is now an element of the field, so the two computations of the trace give only the congruence $|G| N \equiv \sum_g |\mathrm{Fix}(g)| \pmod p$. For one given action this can be enough. The congruence fixes $N$ modulo $p$, and $N$ is one of $0, 1, \dots, |X|$, so when $p > |X|$ it determines $N$. When $p > |G| \cdot |X|$ it gives the theorem itself for that action: both $|G| N$ and $\sum_g |\mathrm{Fix}(g)|$ are whole numbers from $0$ to $|G| \cdot |X|$, so their difference is a multiple of $p$ smaller than $p$ in size, and is $0$. For example, let $C_2$ swap two points and take $p = 5$: the congruence is $2N \equiv 2 + 0 \pmod 5$, so $N \equiv 1 \pmod 5$ and $N = 1$, as the theorem says. But no single $p$ serves every action: for the trivial group acting on $p$ points both sides are $0$ modulo $p$, while $N = p$, and the trace cannot tell $N = p$ from $N = 0$. Over $\mathbb{Q}$, or any field of characteristic $0$, the trace is the whole number $N$ for every action. Proof C is the form that generalises: over a field of characteristic $0$, replacing permutation matrices by any linear action of $G$ gives the dimension of the fixed subspace as the average trace, which is where character theory starts.

<!-- unit: kind=proof id=grp.actions.fixed-points-constant-on-classes.proof-translate-the-fixed-set of=grp.actions.fixed-points-constant-on-classes check=attacked -->
**Proof that conjugate elements fix equally many points.**

*Idea.* A point $y$ is fixed by $h g h^{-1}$ exactly when $h^{-1} \cdot y$ is fixed by $g$: undo $h$, apply $g$, redo $h$.

For $y \in X$,

$$y \in \mathrm{Fix}(hgh^{-1}) \iff h \cdot (g \cdot (h^{-1} \cdot y)) = y \iff g \cdot (h^{-1} \cdot y) = h^{-1} \cdot y \iff h^{-1} \cdot y \in \mathrm{Fix}(g) \iff y \in h \cdot \mathrm{Fix}(g) .$$

The first equivalence is the second axiom of an action, used twice. The second acts by $h^{-1}$ on both sides in one direction and by $h$ in the other. The last holds because $y = h \cdot x$ with $x = h^{-1} \cdot y$.

The map $x \mapsto h \cdot x$ is a bijection of $X$, with inverse $y \mapsto h^{-1} \cdot y$, so it carries $\mathrm{Fix}(g)$ bijectively onto $\mathrm{Fix}(hgh^{-1})$. If $X$ is finite the two sets have the same size. If $G$ is finite too, the conjugacy classes partition $G$ ([[grp.actions.conjugacy-class]]), so the sum in [[grp.actions.orbit-counting]] may be taken class by class; in the class $C_i$ every term equals $|\mathrm{Fix}(g_i)|$, and there are $|C_i|$ terms. $\blacksquare$

*Uses.* [[grp.actions.action]], [[grp.actions.conjugacy-class]], [[grp.actions.orbit-counting]]. The same computation is Exercise 15 of [[lesson.grp.actions.actions]] ([[x.grp.actions.actions.15]]).
*Packaging.* Direct; a chain of equivalences.

<!-- unit: kind=proof id=grp.actions.derangement-exists.proof-average-one-and-the-identity-fixes-more of=grp.actions.derangement-exists check=attacked -->
**Proof that a transitive action has an element with no fixed point.**

*Idea.* The average number of fixed points is $1$, and the identity fixes more than one point. So some element is below the average: it fixes no point.

Let $n = |X| \ge 2$. There is one orbit, so [[grp.actions.orbit-counting]] gives $\sum_{g \in G} |\mathrm{Fix}(g)| = |G|$. Suppose every element fixed at least one point. The identity fixes all $n$ points and each of the other $|G| - 1$ elements fixes at least one, so the sum would be at least $n + |G| - 1 \ge |G| + 1$. That contradicts the sum being $|G|$. $\blacksquare$

*Uses.* [[grp.actions.orbit-counting]], [[grp.actions.transitive-action]].
*Packaging.* Contradiction; equivalently, an element below the average.

<!-- unit: kind=proof id=grp.actions.orbits-on-pairs.proof-fixed-pairs-are-pairs-of-fixed-points of=grp.actions.orbits-on-pairs check=attacked -->
**Proof of the theorem on pairs.**

*Idea.* An element fixes a pair exactly when it fixes both entries, so it fixes $|\mathrm{Fix}(g)|^2$ pairs. And every orbit on pairs meets the pairs with first entry $x$ in one orbit of $G_x$.

*Part 1.* $g \cdot (x, y) = (x, y)$ exactly when $g \cdot x = x$ and $g \cdot y = y$. So the pairs fixed by $g$ are $\mathrm{Fix}(g) \times \mathrm{Fix}(g)$, of size $|\mathrm{Fix}(g)|^2$. Apply [[grp.actions.orbit-counting]] to the finite set $X \times X$.

*Part 2.* Let $G$ be transitive and fix $x \in X$. Send each orbit $Q$ of $G_x$ on $X$ to the orbit of $G$ on $X \times X$ that contains the pairs $(x, y)$ with $y \in Q$.

- *Well defined.* If $y, y' \in Q$ then $y' = k \cdot y$ for some $k \in G_x$, and $k \cdot (x, y) = (x, y')$; so all the pairs $(x, y)$ with $y \in Q$ lie in one orbit of $G$.
- *Injective.* If $(x, y)$ and $(x, y')$ lie in one orbit of $G$, say $(x, y') = g \cdot (x, y)$, then $g \cdot x = x$, so $g \in G_x$, and $y' = g \cdot y$ lies in the orbit of $y$ under $G_x$.
- *Surjective.* Let $(u, v)$ be any pair. By transitivity $u = g \cdot x$ for some $g$, and then $(u, v) = g \cdot (x, g^{-1} \cdot v)$; so the orbit of $(u, v)$ contains a pair with first entry $x$.

So the two sets of orbits are in bijection.

*Part 3.* Let $G$ be transitive and $|X| \ge 2$. The diagonal $\lbrace (y, y) : y \in X \rbrace$ is carried to itself, and it is one orbit, since $(y, y) = g \cdot (x, x)$ whenever $y = g \cdot x$. Its complement, the set of pairs of distinct points, is carried to itself as well, because $g \cdot y = g \cdot y'$ forces $y = y'$; it is not empty, because $|X| \ge 2$; so it is a union of at least one orbit. Hence there are at least $2$ orbits on pairs, and exactly $2$ when the pairs of distinct points form one orbit. $\blacksquare$

*Uses.* [[grp.actions.orbit-counting]], [[grp.actions.transitive-action]], [[grp.actions.stabiliser]].
*Packaging.* Direct; part 2 is an explicit bijection between two sets of orbits.

<!-- unit: kind=proof id=grp.actions.weighted-orbit-counting.proof-count-pairs-with-weights of=grp.actions.weighted-orbit-counting check=attacked -->
**Proof of the weighted form.**

*Idea.* The same double count of the fixing pairs, with the pair $(g, x)$ counted $w(x)$ times.

Let $F$ be the set of pairs $(g, x)$ with $g \cdot x = x$, and add up $w(x)$ over the pairs $(g, x) \in F$. Sorted by $g$ the total is the right-hand side, $\sum_g \sum_{x \in \mathrm{Fix}(g)} w(x)$. Sorted by $x$ it is $\sum_{x \in X} |G_x|\, w(x)$, since the pairs with second entry $x$ are the $|G_x|$ pairs $(g, x)$ with $g \in G_x$. Sort this second sum by orbits ([[grp.actions.orbits-partition]]). On an orbit $O$ the weight is the constant $w(O)$, and by [[grp.actions.orbit-stabiliser]] each point $x$ of $O$ has $|G_x| = |G| / |O|$; so $O$ contributes $|O| \cdot \frac{|G|}{|O|} \cdot w(O) = |G|\, w(O)$. Adding over the orbits gives the left-hand side. $\blacksquare$

*Uses.* [[grp.actions.fixing-pairs-count]] (the same sorting, with weights), [[grp.actions.orbits-partition]], [[grp.actions.orbit-stabiliser]].
*Packaging.* Direct: a weighted count of one set in two ways.

<!-- unit: kind=proof id=grp.actions.union-of-conjugates.proof-a-derangement-on-the-cosets of=grp.actions.union-of-conjugates check=attacked -->
**A second proof that a finite group is not the union of the conjugates of a proper subgroup.**

*Idea.* Let $G$ act on the cosets of $H$. An element fixes some coset exactly when it lies in some conjugate of $H$. In this transitive action the fixed points average $1$, while the identity fixes $[G:H]$ cosets; so few elements can fix a coset.

Let $G$ be finite, $H \le G$ with $H \ne G$, and $n = [G:H] \ge 2$. Let $G$ act on the set $G/H$ of left cosets by $g \cdot aH = gaH$; this action is transitive ([[grp.actions.coset-action]]).

*Fixed cosets.* $g \cdot aH = aH$ means $gaH = aH$, which holds exactly when $a^{-1} g a \in H$, that is when $g \in aHa^{-1}$. So $g$ fixes at least one coset exactly when $g$ lies in at least one conjugate of $H$. Let $U$ be the union of the conjugates of $H$; then $U$ is the set of elements with at least one fixed coset.

*Counting.* By [[grp.actions.orbit-counting]], $\sum_{g \in G} |\mathrm{Fix}(g)| = |G|$, since there is one orbit. The identity contributes $n$; each of the other $|U| - 1$ elements of $U$ contributes at least $1$; the elements outside $U$ contribute $0$. So $|G| \ge n + |U| - 1$, that is

$$|U| \le |G| - [G:H] + 1 .$$

Since $[G:H] \ge 2$, this is at most $|G| - 1$, so some element of $G$ lies in no conjugate of $H$. $\blacksquare$

*Uses.* [[grp.actions.coset-action]], [[grp.actions.orbit-counting]].
*Packaging.* Direct: an inequality read off an exact count.

This gives the same bound as the proof in [[lesson.grp.actions.subgroups-and-subsets]], [[grp.actions.union-of-conjugates.proof-count-non-identity-elements]], which counts the elements of at most $[G:H]$ conjugates of $H$, each with $|H| - 1$ elements other than $e$. That proof needs the number of conjugates of $H$; this one needs only the coset action and orbit counting, and it shows more: an element that lies in no conjugate of $H$ is a derangement of $G/H$, so the theorem is [[grp.actions.derangement-exists]] for the coset action.

<!-- unit: kind=proof id=grp.actions.commuting-pairs.proof-orbit-counting-for-conjugation of=grp.actions.commuting-pairs check=attacked -->
**Proof A of the count of commuting pairs: orbit counting for conjugation.**

*Idea.* Under conjugation, the points fixed by $x$ are the elements commuting with $x$, and the orbits are the classes.

Let $G$ act on itself by conjugation, $x \cdot y = x y x^{-1}$ ([[grp.actions.conjugation-action]]). The orbits are the conjugacy classes ([[grp.actions.conjugacy-class]]), so there are $k$ of them. An element $x$ fixes $y$ when $x y x^{-1} = y$, that is when $xy = yx$; so $\mathrm{Fix}(x) = C_G(x)$ ([[grp.cosets.centraliser]]). The number of commuting pairs is therefore $\sum_{x} |C_G(x)| = \sum_x |\mathrm{Fix}(x)|$, and by [[grp.actions.orbit-counting]] this is $k |G|$. $\blacksquare$

*Uses.* [[grp.actions.conjugation-action]], [[grp.actions.conjugacy-class]], [[grp.cosets.centraliser]], [[grp.actions.orbit-counting]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.actions.commuting-pairs.proof-add-centraliser-orders-class-by-class of=grp.actions.commuting-pairs check=attacked -->
**Proof B: add the centraliser orders class by class.**

*Idea.* Every class contributes exactly $|G|$ to the sum of the centraliser orders.

For a fixed $x$, the pairs $(x, y)$ with $xy = yx$ are the pairs with $y \in C_G(x)$, so the number of commuting pairs is $\sum_{x \in G} |C_G(x)|$. The classes partition $G$. For $x$ in a class $C$, [[grp.actions.class-size-is-centraliser-index]] gives $|C| \cdot |C_G(x)| = |G|$, so $|C_G(x)| = |G| / |C|$, and the $|C|$ elements of $C$ contribute $|G|$ in total. There are $k$ classes, so the sum is $k|G|$. $\blacksquare$

*Uses.* [[grp.actions.class-size-is-centraliser-index]], [[grp.actions.conjugacy-class]].
*Packaging.* Direct.

**Comparing the two proofs.** For conjugation the element fixing and the point fixed are both elements of $G$, and $\mathrm{Fix}(x)$ and the stabiliser $G_x$ are the same set $C_G(x)$. So the two halves of the double count in [[grp.actions.orbit-counting.proof-count-pairs-two-ways]] are the same sum, and Proof B is the "by points" half of Proof A of the theorem, done by hand. One idea, not two.

## Examples and false neighbours

<!-- unit: kind=example id=grp.actions.eg-s4-and-a4-class-by-class check=attacked,script -->
**Example ($S_4$ and $A_4$ on four points, class by class).** A permutation fixes exactly the points that do not appear in its cycles ([[grp.permutations.cycle-decomposition]]), and the classes of $S_4$ are its cycle types ([[grp.permutations.conjugacy-is-cycle-type]]).

| Cycle type | Example | Elements in $S_4$ | In $A_4$ | Points fixed | Square |
|---|---|---|---|---|---|
| identity | $e$ | $1$ | $1$ | $4$ | $16$ |
| one transposition | $(1\,2)$ | $6$ | $0$ | $2$ | $4$ |
| two transpositions | $(1\,2)(3\,4)$ | $3$ | $3$ | $0$ | $0$ |
| $3$-cycle | $(1\,2\,3)$ | $8$ | $8$ | $1$ | $1$ |
| $4$-cycle | $(1\,2\,3\,4)$ | $6$ | $0$ | $0$ | $0$ |

For $S_4$: $\sum f(g) = 1 \cdot 4 + 6 \cdot 2 + 3 \cdot 0 + 8 \cdot 1 + 6 \cdot 0 = 24$, so there is $24 / 24 = 1$ orbit, as there must be. $\sum f(g)^2 = 16 + 24 + 0 + 8 + 0 = 48$, so there are $48 / 24 = 2$ orbits on ordered pairs of points: the pairs $(i, i)$ and the pairs $(i, j)$ with $i \ne j$. The elements fixing no point are the $3 + 6 = 9$ elements with two transpositions or a $4$-cycle.

For $A_4$, which has the even cycle types only: $\sum f(g) = 4 + 0 + 8 = 12$, one orbit; $\sum f(g)^2 = 16 + 8 = 24$, so $2$ orbits on pairs; and $3$ of the $12$ elements, the products of two transpositions, fix no point. In both groups the elements fixing no point exist, as [[grp.actions.derangement-exists]] requires.

For $S_4$ each row of the table is one conjugacy class. For $A_4$ the rows are cycle types, not classes: the eight $3$-cycles form two classes of $A_4$, of four elements each, and every one of them fixes one point ([[grp.actions.eg-class-equation-of-a4]]). Since the sums only need the number of points fixed by each element, the rows by cycle type are enough.

<!-- unit: kind=example id=grp.actions.eg-symmetric-group-moments check=attacked -->
**Example (the fixed points of a random permutation).** Let $n \ge 2$ and let $S_n$ act on the set with elements $1, \dots, n$. The action is transitive, and it is transitive on ordered pairs of distinct points: given $(i, j)$ and $(k, l)$ with $i \ne j$ and $k \ne l$, any permutation sending $i \mapsto k$ and $j \mapsto l$ and the remaining $n - 2$ points bijectively onto the remaining $n - 2$ points sends one pair to the other. By [[grp.actions.orbit-counting]], and by parts 1 and 3 of [[grp.actions.orbits-on-pairs]] (part 3 gives $2$ orbits on ordered pairs, part 1 turns that number into the average of $f(g)^2$),

$$\frac{1}{n!} \sum_{g \in S_n} f(g) = 1, \qquad \frac{1}{n!} \sum_{g \in S_n} f(g)^2 = 2 .$$

So the number of fixed points of a permutation chosen uniformly at random has mean $1$ and variance $2 - 1^2 = 1$, whatever $n \ge 2$ is. The previous example shows both sums for $n = 4$. Exercise 12 continues with higher powers.

<!-- unit: kind=example id=grp.actions.eg-conjugation-in-s3 check=attacked,script -->
**Example (the classes of $S_3$, counted without finding them).** Let $S_3$ act on itself by conjugation. The element $x$ fixes the elements of its centraliser. The identity commutes with all $6$ elements. To find which elements commute with a transposition $t = (a\,b)$, note that $g$ commutes with $t$ exactly when $g t g^{-1} = t$, and that $g t g^{-1}$ swaps $g(a)$ and $g(b)$ and fixes the third point (it sends $g(a)$ to $g(t(a)) = g(b)$, and so on). So $g$ commutes with $(a\,b)$ exactly when $g$ carries the set $\lbrace a, b \rbrace$ to itself, that is, when $g$ fixes the third point. In $S_3$ the elements fixing a given point are $e$ and one transposition. So a transposition $t$ commutes with $e$ and $t$ only; for example $(1\,2)(1\,3) = (1\,3\,2)$ while $(1\,3)(1\,2) = (1\,2\,3)$. A $3$-cycle fixes no point, so it commutes with no transposition (for example $(1\,2\,3)(1\,2) = (1\,3)$ while $(1\,2)(1\,2\,3) = (2\,3)$); it commutes with the three elements $e$, $(1\,2\,3)$, $(1\,3\,2)$ of $A_3$, which are its powers. So the centralisers have orders $6$, $2$ and $3$, found without listing the classes, and

$$k = \frac{1}{6} \big( 6 + 3 \cdot 2 + 2 \cdot 3 \big) = 3 ,$$

the classes being $\lbrace e \rbrace$, the transpositions and the $3$-cycles; and $S_3$ has $3 \cdot 6 = 18$ commuting pairs ([[grp.actions.commuting-pairs]]).

<!-- unit: kind=example id=grp.actions.eg-graphs-on-four-vertices check=attacked,script -->
**Example (graphs on four vertices).** A graph on the vertex set with elements $1, 2, 3, 4$ is a set of edges, an edge being a two-element subset of the vertices. There are $6$ possible edges and $2^6 = 64$ graphs. A permutation $\sigma \in S_4$ permutes the edges, sending the edge with ends $a, b$ to the edge with ends $\sigma(a), \sigma(b)$, and so it permutes the graphs. Two graphs are isomorphic exactly when some permutation of the vertices carries the edges of one onto the edges of the other: so the isomorphism classes are the orbits of $S_4$ on the $64$ graphs.

*Which graphs does $\sigma$ fix?* A set $E$ of edges with $\sigma(E) = E$ contains, with each edge, its image, and so the whole cycle of $\sigma$ on edges through it; conversely a union of cycles of $\sigma$ on edges is carried to itself. So $\sigma$ fixes $2^c$ graphs, where $c$ is the number of cycles of $\sigma$ on the six edges, fixed edges counting as cycles of length $1$. Write $ab$ for the edge with ends $a$ and $b$.

| Type | Example | Elements | Its cycles on the edges | $c$ | Graphs fixed |
|---|---|---|---|---|---|
| identity | $e$ | $1$ | six fixed edges | $6$ | $64$ |
| transposition | $(1\,2)$ | $6$ | $12$; $34$; $13, 23$; $14, 24$ | $4$ | $16$ |
| two transpositions | $(1\,2)(3\,4)$ | $3$ | $12$; $34$; $13, 24$; $14, 23$ | $4$ | $16$ |
| $3$-cycle | $(1\,2\,3)$ | $8$ | $12, 23, 13$; $14, 24, 34$ | $2$ | $4$ |
| $4$-cycle | $(1\,2\,3\,4)$ | $6$ | $12, 23, 34, 14$; $13, 24$ | $2$ | $4$ |

By [[grp.actions.fixed-points-constant-on-classes]] and [[grp.actions.orbit-counting]], the number of graphs on four vertices up to isomorphism is

$$\frac{1}{24} \big( 64 + 6 \cdot 16 + 3 \cdot 16 + 8 \cdot 4 + 6 \cdot 4 \big) = \frac{264}{24} = 11 .$$

By number of edges they are: none ($1$), one ($1$), two meeting or disjoint ($2$), three forming a triangle, a path or a star ($3$), four forming a square or a triangle with a pendant edge ($2$), five ($1$) and six ($1$). Counting fixed colourings by cycles in this way is the subject of [[grp.actions.colouring-count]].

<!-- unit: kind=false-statement id=grp.actions.false-orbits-number-size-over-order check=attacked,script -->
**False: "the number of orbits is $|X| / |G|$."**

*Why it is tempting.* It holds for the action of $G$ on itself by left multiplication and for every other action in which only the identity fixes a point; and dividing the number of objects by the number of symmetries is the first count that comes to mind.

*Witness.* The group $\langle (1\,2) \rangle$ of order $2$ acting on the set with elements $1, 2, 3$ has the $2$ orbits with elements $1, 2$ and with the element $3$, while $3 / 2$ is not even a whole number. Orbit counting gives $(3 + 1)/2 = 2$.

*Where the argument fails.* It assumes that every orbit has $|G|$ points. By [[grp.actions.orbit-stabiliser]] an orbit has $|G| / |G_x|$ points, which is $|G|$ only when the stabiliser is trivial. The formula $|X| / |G|$ is correct exactly when every stabiliser is trivial, that is for free actions ([[grp.actions.free-action]]); then every element other than $e$ fixes nothing and orbit counting gives $|X| / |G|$ too. Exercise 5 locates the error in a written proof.

<!-- unit: kind=false-statement id=grp.actions.false-average-over-class-representatives check=attacked,script -->
**False: "the number of orbits is the average of $|\mathrm{Fix}(g)|$ over one element from each conjugacy class."**

*Why it is tempting.* Conjugate elements fix equally many points ([[grp.actions.fixed-points-constant-on-classes]]), so it seems that one element of each class carries all the information, and an average over classes looks like an average over the group.

*Witness.* $S_3$ on three points. The classes are $\lbrace e \rbrace$, the transpositions and the $3$-cycles, whose elements fix $3$, $1$ and $0$ points. The average over representatives is $(3 + 1 + 0)/3 = 4/3$, which is not a whole number. There is $1$ orbit, and the correct sum is $(1 \cdot 3 + 3 \cdot 1 + 2 \cdot 0)/6 = 1$.

*Where the argument fails.* The classes have different sizes. Each class must be counted as often as it has elements, as in the formula of [[grp.actions.fixed-points-constant-on-classes]]; the representatives carry the information, the class sizes the weights.

<!-- unit: kind=false-statement id=grp.actions.false-no-common-fixed-point-gives-a-derangement check=attacked,script -->
**False: "if no point is fixed by the whole of a finite group $G$, some element of $G$ fixes no point" (the hypothesis of transitivity in [[grp.actions.derangement-exists]], weakened).**

*Why it is tempting.* In a transitive action on at least two points no point is fixed by the whole group, and the theorem then gives an element with no fixed point. It seems that only the absence of a common fixed point was used.

*Witness.* $S_3$ acting on five points: the three points $1, 2, 3$ in the usual way, and the two left cosets of $A_3$ by left multiplication. Each orbit has more than one point, so no point is fixed by all of $S_3$. But each transposition fixes one of the points $1, 2, 3$, and each element of $A_3$ fixes both cosets of $A_3$, since $A_3$ is normal: $g a A_3 = a (a^{-1} g a) A_3 = a A_3$ for $g \in A_3$. So every element fixes a point. The Klein four-group gives another witness, on six points ([[grp.actions.false-equal-fixed-point-counts-isomorphic]]): $V_4 = \lbrace e, a, b, c \rbrace$ acting on the cosets of $\langle a \rangle$, of $\langle b \rangle$ and of $\langle c \rangle$, where each element fixes at least two points. Exercise 14 shows that five points is the least possible.

*Where the argument fails.* The proof of [[grp.actions.derangement-exists]] uses that the average number of fixed points is $1$, which is transitivity. With $N$ orbits the average is $N$; here it is $2$ for $S_3$ (the counts are $5$; $1$, $1$, $1$; $2$, $2$) and $3$ for $V_4$ (the counts are $6$; $2$, $2$, $2$), and there is room for every element to fix something.

<!-- unit: kind=false-statement id=grp.actions.false-derangement-in-infinite-groups check=attacked -->
**False: "a group acting transitively on a set with at least two elements contains an element that fixes no point" (the hypothesis that $G$ is finite, dropped).**

*Why it is tempting.* The statement of [[grp.actions.derangement-exists]] mentions finiteness only once, and many infinite transitive actions do have such elements: the integers acting on themselves by translation, for instance.

*Witness.* Let $G = GL_2(\mathbb{C})$, the invertible complex $2 \times 2$ matrices, act on the set of lines through $0$ in $\mathbb{C}^2$ by $g \cdot L = g(L)$. The action is transitive: a line spanned by a vector $v \ne 0$ is $g$ applied to the line spanned by $e_1 = (1, 0)$, for the matrix $g$ with first column $v$ and second column any vector not on that line. But every $g$ fixes a line: its characteristic polynomial has degree $2$ and so a complex root $\lambda$ (take as known that every non-constant complex polynomial has a root), and an eigenvector $v \ne 0$ with $gv = \lambda v$ spans a line that $g$ carries to itself.

*Where the argument fails.* The proof averages over $G$, which needs $G$ finite. A witness also needs $X$ infinite: if $X$ is finite, the elements fixing every point form the kernel of a homomorphism to the finite group $\mathrm{Sym}(X)$, the image is a finite group acting transitively on $X$ with the same fixed points, and the theorem applies to it. The same witness shows that [[grp.actions.union-of-conjugates]] fails for infinite groups ([[grp.actions.false-no-group-is-a-union-of-conjugates]]): the stabiliser of the line through $e_1$ is the group of invertible upper triangular matrices, and its conjugates cover $G$.

<!-- unit: kind=false-statement id=grp.actions.false-orbits-on-pairs-is-a-square check=attacked,script -->
**False: "the number of orbits on $X \times X$ is the square of the number of orbits on $X$."**

*Why it is tempting.* $|X \times X| = |X|^2$, an element fixes $|\mathrm{Fix}(g)|^2$ pairs, and for a trivial action the number of orbits on pairs is indeed the square.

*Witness.* $S_2$ acting on two points has $1$ orbit on points and $2$ on pairs: the pairs $(1, 1), (2, 2)$ and the pairs $(1, 2), (2, 1)$.

*Where the argument fails.* By [[grp.actions.orbits-on-pairs]] the number of orbits on pairs is the average of $f(g)^2$, and the average of the squares is not the square of the average $N$. The difference is the variance of $f$, which is never negative, so there are at least $N^2$ orbits on pairs, with equality only when $f$ is constant. Since $f(e) = |X|$, that means every element fixes every point: the action is trivial.

## Exercises

<!-- unit: kind=exercise id=x.grp.actions.orbit-counting.01 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 1.** Count the orbits of each action by averaging the numbers of fixed points, and then check the answer by finding the orbits.

(a) The cyclic group generated by $g = (1\,2\,3)(4\,5)$ in $S_6$, acting on the set with elements $1, \dots, 6$.
(b) The group $D_4$ of the eight symmetries of a square with corners $1, 2, 3, 4$ (anticlockwise), acting on the six two-element sets of corners.

<details>
<summary>Solution</summary>

**Answer.** (a) $3$. (b) $2$.

(a) The order of $g$ is $6$, the least common multiple of $3$ and $2$, so the group is $\lbrace e, g, \dots, g^5 \rbrace$. A power $g^j$ fixes a point of the $3$-cycle when $3$ divides $j$, a point of the $2$-cycle when $2$ divides $j$, and always fixes $6$. So the numbers fixed by $g^0, \dots, g^5$ are $6, 1, 3, 4, 3, 1$, with sum $18$, and there are $18 / 6 = 3$ orbits: the sets with elements $1, 2, 3$, with elements $4, 5$ and with element $6$.

(b) With $r = (1\,2\,3\,4)$ and $s = (2\,4)$, the eight symmetries are $e$, $r$, $r^2 = (1\,3)(2\,4)$, $r^3$, $s$, $r^2 s = (1\,3)$, $rs = (1\,2)(3\,4)$ and $r^3 s = (1\,4)(2\,3)$. A symmetry fixes the set with elements $a, b$ when it fixes both or swaps them. The identity fixes all $6$ sets. $r$ and $r^3$ move every corner to a neighbour, so they fix no set: a fixed set would consist of two corners swapped by a rotation through a quarter turn, which swaps no two corners. Each of the other five fixes exactly $2$: $r^2$, $s$ and $r^2 s$ fix the two diagonals; $rs$ fixes the sides $\lbrace 1, 2 \rbrace$ and $\lbrace 3, 4 \rbrace$; $r^3 s$ fixes the sides $\lbrace 1, 4 \rbrace$ and $\lbrace 2, 3 \rbrace$. The sum is $6 + 0 + 0 + 5 \cdot 2 = 16$, and there are $16 / 8 = 2$ orbits: the four sides and the two diagonals.

**Techniques.** [[tech.count-orbits-by-averaging]].

**Where else.** [[x.grp.actions.fixed-point-congruence.03]] finds orbits of a symmetry group of the square by listing; [[grp.actions.eg-pairs-of-corners]] finds the orbits of (b) by orbit and stabiliser.

</details>

<!-- unit: kind=exercise id=x.grp.actions.orbit-counting.02 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 2.** The alternating group $A_4$ acts on a set $X$ with $10$ points, with exactly $2$ orbits. Each of the three elements of order $2$ fixes exactly $2$ points.

(a) How many points does $(1\,2\,3)$ fix?
(b) What are the sizes of the two orbits?
(c) Give an action with all these properties.

<details>
<summary>Solution</summary>

**Answer.** (a) $1$. (b) $4$ and $6$. (c) $A_4$ acting on the disjoint union of the four points $1, 2, 3, 4$ and the six two-element subsets of them.

(a) The elements of $A_4$ are $e$, the three elements of order $2$ (products of two transpositions) and the eight $3$-cycles. The $3$-cycles fall into two conjugacy classes in $A_4$, but each $3$-cycle $g$ is the inverse of another, $g^{-1} = g^2$, and $\mathrm{Fix}(g^{-1}) = \mathrm{Fix}(g)$, since acting by $g^{-1}$ on both sides of $g \cdot x = x$ gives $x = g^{-1} \cdot x$, and acting by $g$ undoes this (this is part (a) of [[x.grp.actions.actions.15]]). The $3$-cycle $(1\,2\,3)$ and its inverse $(1\,3\,2)$ lie in different classes of $A_4$, as [[grp.actions.eg-class-equation-of-a4]] shows, so the two classes contain elements with equal fixed sets. So by [[grp.actions.fixed-points-constant-on-classes]] all eight $3$-cycles fix the same number $m$ of points. By [[grp.actions.orbit-counting]],

$$2 \cdot 12 = 10 + 3 \cdot 2 + 8m ,$$

so $8m = 8$ and $m = 1$.

(b) The orbit sizes divide $12$ ([[grp.actions.orbit-stabiliser]]) and add up to $10$. The divisors of $12$ are $1, 2, 3, 4, 6, 12$, and the only two of them, repetition allowed, with sum $10$ are $4$ and $6$.

(c) On the four points, an element of order $2$ fixes no point and a $3$-cycle fixes one. On the six two-element subsets, $(1\,2)(3\,4)$ fixes $\lbrace 1, 2 \rbrace$ and $\lbrace 3, 4 \rbrace$ and no other, while $(1\,2\,3)$ moves every two-element subset, since it moves at least one of the two points and does not swap two points. So in the union an element of order $2$ fixes $0 + 2 = 2$ points and a $3$-cycle fixes $1 + 0 = 1$. Both pieces are orbits: $A_4$ is transitive on the points, and on the two-element subsets because the number of orbits there is $(6 + 3 \cdot 2 + 8 \cdot 0)/12 = 1$.

**Techniques.** [[tech.count-orbits-by-averaging]].

**Where else.** Reading an unknown fixed-point count off a known number of orbits is how [[grp.actions.false-equal-fixed-point-counts-isomorphic]] is tested for small groups; the class structure of $A_4$ used in (a) is [[grp.actions.eg-class-equation-of-a4]].

</details>

<!-- unit: kind=exercise id=x.grp.actions.orbit-counting.03 form=order-lines marking=rule level=2 check=attacked -->
**Exercise 3.** A finite group $G$ acts on a finite set $X$ with $N$ orbits. The lines below, put in the right order, prove that $N$ is the average of $|\mathrm{Fix}(g)|$ over $G$. Two lines do not belong. Give the order, and name the lines that do not belong.

- **A.** Group the terms of this sum by orbits. For a point $x$ of an orbit $O$ we have $G \cdot x = O$, so the points of $O$ contribute $|O| \cdot |G| / |O| = |G|$ in total.
- **B.** Let $F$ be the set of pairs $(g, x) \in G \times X$ with $g \cdot x = x$. Sorting $F$ by first entries gives $|F| = \sum_{g \in G} |\mathrm{Fix}(g)|$.
- **C.** Each orbit has $|G|$ points, so $N = |X| / |G|$.
- **D.** Sorting the same set $F$ by second entries instead gives $|F| = \sum_{x \in X} |G_x|$.
- **E.** Setting the two expressions for $|F|$ equal and dividing by $|G|$ gives $N = \frac{1}{|G|} \sum_{g} |\mathrm{Fix}(g)|$.
- **F.** In this last sum replace each $|G_x|$ by $|G| / |G \cdot x|$, by the orbit–stabiliser theorem.
- **G.** There are $N$ orbits, and they partition $X$, so the whole sum is $N |G|$, which is therefore $|F|$.
- **H.** Conjugate elements fix equally many points, so the first sum may be taken over one element of each conjugacy class.

<details>
<summary>Solution</summary>

**Answer.** B, D, F, A, G, E. Lines C and H do not belong.

B comes first, since it defines $F$. D counts "the same set $F$" the other way, so it follows B. F rewrites "this last sum", the sum of the $|G_x|$ that D produced. A groups "this sum" of the terms $|G| / |G \cdot x|$ that F produced. G adds up the orbit contributions that A found. E compares the value of $|F|$ from G with the one from B.

Line C is false: an orbit has $|G| / |G_x|$ points, not $|G|$ ([[grp.actions.false-orbits-number-size-over-order]]). Line H is false as stated: a sum over $G$ may be taken class by class only with each class counted as often as it has elements ([[grp.actions.false-average-over-class-representatives]]).

**Techniques.** [[tech.count-two-ways]].

**Where else.** The same pairs are counted in [[x.grp.actions.orbit-stabiliser.07]], for a transitive action; the same lines with weights prove [[grp.actions.weighted-orbit-counting]].

</details>

<!-- unit: kind=exercise id=x.grp.actions.orbit-counting.04 form=fill-step marking=rule level=1 check=attacked -->
**Exercise 4.** Supply the missing expression in the middle of the following line, and the reason for each of the two equalities next to it. Here a finite group $G$ acts on a set $X$, $O$ is an orbit and $x$ is a point of $O$.

> $\displaystyle\sum_{y \in O} |G_y| \;=\; \underline{\qquad\qquad} \;=\; |G| .$

<details>
<summary>Solution</summary>

**Answer.** The missing expression is $|O| \cdot |G_x|$.

*First equality.* Every $y \in O$ is $g \cdot x$ for some $g \in G$, and $G_{g \cdot x} = g G_x g^{-1}$ ([[grp.actions.stabilisers-conjugate]]); conjugation by $g$ is a bijection from $G_x$ to $g G_x g^{-1}$, so $|G_y| = |G_x|$. The sum has $|O|$ terms, each equal to $|G_x|$.

*Second equality.* $O = G \cdot x$, and $|G \cdot x| \cdot |G_x| = |G|$ by [[grp.actions.orbit-stabiliser]].

The expression $|O| \cdot \frac{|G|}{|O|}$, obtained by applying the orbit–stabiliser theorem to each point of $O$ separately, is equally correct. Either way: along one orbit the orders of the stabilisers add up to the order of the group, whatever the size of the orbit.

**Techniques.** None from the registry. The step applies [[grp.actions.stabilisers-conjugate]] and [[grp.actions.orbit-stabiliser]] directly.

**Where else.** This is the step by which each orbit contributes $|G|$ in [[grp.actions.orbit-counting.proof-count-pairs-two-ways]], and in the second proof of [[grp.actions.commuting-pairs]], where the orbits are the classes and the stabilisers the centralisers.

</details>

<!-- unit: kind=exercise id=x.grp.actions.orbit-counting.05 form=find-flaw marking=rule level=2 check=attacked -->
**Exercise 5.** The following argument claims to show that a finite group $G$ acting on a finite set $X$ has exactly $|X| / |G|$ orbits. Exactly one step is wrong. Which, and why?

> Let $x \in X$.
> (1) The map $G \to G \cdot x$, $g \mapsto g \cdot x$, is surjective, by the definition of the orbit.
> (2) Suppose $g \cdot x = h \cdot x$. Acting by $h^{-1}$ on both sides gives $(h^{-1} g) \cdot x = x$.
> (3) So $h^{-1} g = e$, that is $g = h$.
> (4) So the map is injective, hence a bijection, and every orbit has $|G|$ points.
> (5) The orbits partition $X$, so $|X|$ is $|G|$ times the number of orbits.

<details>
<summary>Solution</summary>

**Answer.** Step (3).

From $(h^{-1} g) \cdot x = x$ one may conclude only that $h^{-1} g$ lies in the stabiliser $G_x$, not that it is the identity. Step (3) is correct exactly when $G_x = \lbrace e \rbrace$. Steps (1), (2), (4) and (5) are correct, given what precedes them: (2) uses both axioms of an action, and (5) uses that the orbits partition $X$ ([[grp.actions.orbits-partition]]).

The conclusion is false in general: $\langle (1\,2) \rangle$ acting on three points has $2$ orbits, not $3/2$ ([[grp.actions.false-orbits-number-size-over-order]]). Corrected, step (3) reads $h^{-1} g \in G_x$, step (4) becomes [[grp.actions.orbit-stabiliser]], and the orbits have sizes $|G| / |G_x|$ that differ from orbit to orbit; [[grp.actions.orbit-counting]] is the correct count. The argument is right for free actions.

**Techniques.** None from the registry. Each step is tested against the axioms of an action and the definition of the stabiliser.

**Where else.** The same slip, treating "fixes $x$" as "is the identity", is the false statement [[grp.actions.false-faithful-moves-every-point]]. In [[grp.actions.false-divide-by-the-order-of-the-group]] it appears in the count of colourings.

</details>

<!-- unit: kind=exercise id=x.grp.actions.orbit-counting.06 form=true-false marking=rule level=2 check=attacked,script -->
**Exercise 6.** A finite group $G$ acts on a finite set $X$ with $N$ orbits. True or false? Give a proof or a witness for each.

(a) The average over $G$ of the number of points fixed by an element is a whole number.
(b) Some element of $G$ fixes exactly $N$ points.
(c) If $|G|$ is a power of a prime $p$, then $N$ is congruent to $|X|$ modulo $p$.
(d) If $G$ is transitive on $X$ and $H$ is a subgroup of index $2$ in $G$, then $H$ has at most $2$ orbits on $X$.

<details>
<summary>Solution</summary>

**Answer.** (a) True. (b) False. (c) False. (d) True.

(a) By [[grp.actions.orbit-counting]] the average is $N$.

(b) Let $C_4 = \langle r \rangle$ act on the four corners of a square by rotation. There is $N = 1$ orbit, and the numbers of fixed corners are $4, 0, 0, 0$: no element fixes exactly one. The average is $1$ without any element taking the value $1$.

(c) Let $C_2$ act on two points by swapping them. Here $p = 2$, $N = 1$ and $|X| = 2$, and $1 \not\equiv 2 \pmod 2$. What is true for a $p$-group is [[grp.actions.fixed-point-congruence]], about the number of points fixed by the whole group, not about the number of orbits.

(d) Let $f(g)$ be the number of points fixed by $g$. By [[grp.actions.orbit-counting]], applied to $H$ and then to $G$, and since every $f(g) \ge 0$,

$$\#(\text{orbits of } H) = \frac{1}{|H|} \sum_{h \in H} f(h) \le \frac{1}{|H|} \sum_{g \in G} f(g) = \frac{|G|}{|H|} \cdot 1 = 2 .$$

The same argument shows that a subgroup of index $m$ in a group transitive on $X$ has at most $m$ orbits on $X$.

**Techniques.** [[tech.count-orbits-by-averaging]], [[tech.restrict-the-action-to-a-subgroup]].

**Where else.** Part (c) is the contrast drawn in [[grp.actions.fixed-point-congruence]] and [[x.grp.actions.fixed-point-congruence.03]]. Part (d) can also be proved by writing $G$ as a union of $m$ cosets $Hg_i$, so that $X = \bigcup_i H \cdot (g_i \cdot x)$; the orbits of a subgroup on a coset space are [[grp.actions.orbits-on-cosets-are-double-cosets]].

</details>

<!-- unit: kind=exercise id=x.grp.actions.orbit-counting.07 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 7.** For each transitive action below, compute the average of $|\mathrm{Fix}(g)|^2$ over the group, list the orbits of the stabiliser of the named point, and compare.

(a) $D_4$, the symmetries of a square, on its corners $1, 2, 3, 4$; the point $1$.
(b) $A_4$ on the points $1, 2, 3, 4$; the point $4$.
(c) The $20$ maps $x \mapsto ax + b$ of the field $\mathbb{F}_5$ of integers modulo $5$ to itself, with $a \in \lbrace 1, 2, 3, 4 \rbrace$ and $b \in \mathbb{F}_5$, acting on $\mathbb{F}_5$; the point $0$.

<details>
<summary>Solution</summary>

**Answer.** (a) $3$; the stabiliser $\lbrace e, (2\,4) \rbrace$ has orbits with elements $1$; $3$; $2, 4$. (b) $2$; the stabiliser $\langle (1\,2\,3) \rangle$ has orbits with elements $4$; $1, 2, 3$. (c) $2$; the stabiliser, the maps $x \mapsto ax$, has orbits with elements $0$; $1, 2, 3, 4$. In each case the two numbers agree, as part 2 of [[grp.actions.orbits-on-pairs]] says.

(a) Of the eight symmetries, $e$ fixes $4$ corners, the reflections $(2\,4)$ and $(1\,3)$ in the diagonals fix $2$ each, and the other five fix none. So $\sum f(g)^2 = 16 + 4 + 4 = 24$, and the average is $24 / 8 = 3$. The stabiliser of $1$ has order $8 / 4 = 2$ ([[grp.actions.orbit-stabiliser]]), so it is $\lbrace e, (2\,4) \rbrace$.

(b) $e$ fixes $4$ points, each of the eight $3$-cycles fixes $1$, and the three products of two transpositions fix none. So $\sum f(g)^2 = 16 + 8 = 24$, and the average is $24 / 12 = 2$. The stabiliser of $4$ has order $3$ and consists of $e$, $(1\,2\,3)$ and $(1\,3\,2)$.

(c) These maps form a group under composition: the composite of $x \mapsto ax + b$ and then $x \mapsto cx + d$ is $x \mapsto (ca)x + (cb + d)$, with $ca \ne 0$; the inverse of $x \mapsto ax + b$ is $x \mapsto a^{-1}x - a^{-1}b$. It acts transitively, since $x \mapsto x + b$ sends $0$ to $b$. The map with $a = 1$ and $b = 0$ is the identity and fixes $5$ points. The four maps with $a = 1$ and $b \ne 0$ fix none. If $a \ne 1$, then $ax + b = x$ has the single solution $x = b(1 - a)^{-1}$, so each of these $4 \cdot 5 - 5 = 15$ maps fixes exactly one point. So $\sum f(g) = 5 + 15 = 20$, confirming one orbit, and $\sum f(g)^2 = 25 + 15 = 40$, with average $40 / 20 = 2$. The stabiliser of $0$ consists of the maps with $b = 0$, and $x \mapsto ax$ carries $1$ to every non-zero element.

In (b) and (c) the average is $2$, so by part 3 of [[grp.actions.orbits-on-pairs]] the group is transitive on ordered pairs of distinct points; in (a) it is not: the corners $1, 2$ are neighbours and $1, 3$ are not.

**Techniques.** [[tech.count-orbits-by-averaging]], [[tech.restrict-the-action-to-a-subgroup]].

**Where else.** The group of (c) is [[grp.zoo.f20]]. A transitive action in which the average of $|\mathrm{Fix}(g)|^2$ is $2$ is transitive on ordered pairs of distinct points: $S_n$ is one ([[grp.actions.eg-symmetric-group-moments]]), and a general linear group acting on lines is another (Exercise 13).

</details>

<!-- unit: kind=exercise id=x.grp.actions.orbit-counting.08 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 8.** For each group, find the number of ordered pairs $(x, y)$ of elements with $xy = yx$, and the probability that two elements chosen independently and uniformly at random commute.

(a) $S_3$. (b) $D_4$, the eight symmetries of a square. (c) $A_4$. (d) $Q_8$.

<details>
<summary>Solution</summary>

**Answer.** (a) $18$, probability $1/2$. (b) $40$, probability $5/8$. (c) $48$, probability $1/3$. (d) $40$, probability $5/8$.

By [[grp.actions.commuting-pairs]] the number of commuting pairs is $|G|$ times the number of conjugacy classes, and the probability is that number divided by $|G|^2$, that is, the number of classes divided by $|G|$. So it is enough to count classes.

(a) $S_3$ has $3$ classes ([[grp.actions.eg-conjugation-in-s3]]): $3 \cdot 6 = 18$.

(b) With $r$ the quarter turn and $s$ a reflection, conjugation by $s$ inverts each rotation, and $r^2$ commutes with everything. The classes of $D_4$ are $\lbrace e \rbrace$, $\lbrace r^2 \rbrace$, $\lbrace r, r^3 \rbrace$, $\lbrace s, r^2 s \rbrace$ and $\lbrace rs, r^3 s \rbrace$: the class of $s$ contains $s$ and $r s r^{-1} = r^2 s$, so it has at least $2$ elements; and $s$ commutes with the four elements $e, r^2, s, r^2 s$, so its centraliser has at least $4$ elements. The class size times the order of the centraliser is $8$ ([[grp.actions.class-size-is-centraliser-index]]), so the class has exactly $2$ elements and the centraliser exactly $4$. Likewise for $rs$: its class contains $rs$ and $r (rs) r^{-1} = r^3 s$, and it commutes with $e, r^2, rs, r^3 s$. So there are $5$ classes and $5 \cdot 8 = 40$ pairs.

(c) $A_4$ has $4$ classes: $\lbrace e \rbrace$, the three products of two transpositions, and two classes of four $3$-cycles ([[grp.actions.eg-class-equation-of-a4]]). So there are $4 \cdot 12 = 48$ pairs.

(d) In $Q_8 = \lbrace \pm 1, \pm i, \pm j, \pm k \rbrace$, the elements $\pm 1$ are central, and $i$ is conjugate to $-i$, since $j i j^{-1} = -i$, so its class has at least $2$ elements; it commutes with the four elements $\pm 1, \pm i$, so its centraliser has at least $4$. As in (b), the product of the two is $8$, so the class of $i$ is $\lbrace \pm i \rbrace$. The same holds for $j$ and for the quaternion $k$. So the classes are $\lbrace 1 \rbrace$, $\lbrace -1 \rbrace$, $\lbrace \pm i \rbrace$, $\lbrace \pm j \rbrace$, $\lbrace \pm k \rbrace$: there are $5$ classes, and $5 \cdot 8 = 40$ pairs.

**Techniques.** [[tech.act-by-conjugation-on-elements]], [[tech.count-orbits-by-averaging]].

**Where else.** The value $5/8$ of (b) and (d) is the largest possible for a non-abelian group, as a later lesson of this cluster, on classes and subgroups, shows. Class counts of small groups are found in [[grp.actions.class-equation]] and [[x.grp.actions.orbit-stabiliser.16]].

</details>

<!-- unit: kind=exercise id=x.grp.actions.orbit-counting.09 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 9.** For subgroups $H$ and $K$ of a group $G$, a *double coset* is a set $HgK = \lbrace hgk : h \in H,\ k \in K \rbrace$. Find the number of double cosets and the size of each in the following cases.

(a) $G = S_3$ and $H = K = \langle (1\,2) \rangle$.
(b) $G = S_4$ and $H = K = D$, where $D$ is the set of the eight permutations $e$, $(1\,2)$, $(3\,4)$, $(1\,2)(3\,4)$, $(1\,3)(2\,4)$, $(1\,4)(2\,3)$, $(1\,3\,2\,4)$, $(1\,4\,2\,3)$, which is the subgroup of $S_4$ carrying the split of the points into the pairs $\lbrace 1, 2 \rbrace$, $\lbrace 3, 4 \rbrace$ to itself.

<details>
<summary>Solution</summary>

**Answer.** (a) $2$ double cosets, of sizes $2$ and $4$. (b) $2$ double cosets, of sizes $8$ and $16$.

By [[grp.actions.orbits-on-cosets-are-double-cosets]] the double cosets $HgK$ match the orbits of $H$ acting on $G/K$ by $h \cdot gK = hgK$, and $|HgK| = |H|\,|K| / |H \cap gKg^{-1}|$. An element $h$ fixes the coset $aK$ exactly when $haK = aK$, that is when $a^{-1} h a \in K$.

(a) $G/K$ has $3$ cosets. The identity fixes all $3$. The element $(1\,2)$ fixes $aK$ exactly when $a^{-1}(1\,2)a = (1\,2)$, that is when $a$ commutes with $(1\,2)$, that is $a \in K$; so it fixes $1$ coset. By [[grp.actions.orbit-counting]] there are $(3 + 1)/2 = 2$ orbits. The double coset of $e$ is $K$ itself, of size $2$; the other is the rest of $S_3$, of size $4$.

(b) $G/K$ has $24 / 8 = 3$ cosets. A coset $aK$ is fixed by $h$ when $a^{-1} h a \in D$. The three products of two transpositions form a normal subgroup $V$ of $S_4$ contained in $D$, so each of them fixes all $3$ cosets. The element $(1\,2)$ fixes $aK$ when $a^{-1} (1\,2) a$ is one of the two transpositions $(1\,2)$, $(3\,4)$ in $D$, that is, when $a^{-1}$ carries the pair $\lbrace 1, 2 \rbrace$ to $\lbrace 1, 2 \rbrace$ or $\lbrace 3, 4 \rbrace$; that happens for the $8$ elements of $D$, which form one coset, so $(1\,2)$ fixes $1$ coset, and so does $(3\,4)$. Similarly each $4$-cycle in $D$ fixes $aK$ when $a^{-1} h a$ is one of the two $4$-cycles of $D$; there are $6$ four-cycles in $S_4$, all conjugate, so $24/6 = 4$ elements $a$ give each value of $a^{-1} h a$, and $8$ elements $a$ in all. The set of such $a$ is a union of left cosets of $D$, since $a$ may be replaced by $ak$ with $k \in D$; having $8$ elements, it is one coset. The sum is $3 + 1 + 1 + 3 \cdot 3 + 1 + 1 = 16$, and there are $16 / 8 = 2$ orbits. The double coset of $e$ is $D$, of size $8$, and the other has the remaining $16$ elements; the formula agrees, since for $g = (2\,3)$ the conjugate $gDg^{-1}$ is the stabiliser of the split $\lbrace 1, 3 \rbrace$, $\lbrace 2, 4 \rbrace$, which meets $D$ in $V$, and $8 \cdot 8 / 4 = 16$.

**Techniques.** [[tech.restrict-the-action-to-a-subgroup]], [[tech.interpret-the-fixed-points]], [[tech.count-orbits-by-averaging]].

**Where else.** [[grp.actions.orbits-on-cosets-are-double-cosets]]; [[grp.actions.false-double-cosets-have-equal-size]], of which (a) is the witness; the double cosets of the upper triangular matrices in a general linear group are [[grp.linear.bruhat]].

</details>

<!-- unit: kind=exercise id=x.grp.actions.orbit-counting.10 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 10.** The group $S_5$ acts on the ten two-element subsets of the set with elements $1, \dots, 5$.

(a) Show, by averaging fixed points over the conjugacy classes of $S_5$, that this action is transitive.
(b) Find the number of orbits of $S_5$ on ordered pairs of two-element subsets, and describe the orbits.

<details>
<summary>Solution</summary>

**Answer.** (a) One orbit. (b) $3$ orbits: pairs of equal subsets, pairs of subsets with exactly one point in common, and pairs of disjoint subsets.

A permutation fixes the subset with elements $a, b$ exactly when it fixes both $a$ and $b$ or swaps them, that is, when $a$ and $b$ are both fixed points of it or form one of its $2$-cycles. So the number $f$ of fixed subsets is $\binom{p}{2} + t$, where $p$ is the number of fixed points and $t$ the number of $2$-cycles. The classes of $S_5$ are the cycle types ([[grp.permutations.conjugacy-is-cycle-type]]):

| Type | Elements | Fixed points | $2$-cycles | $f$ | $f^2$ |
|---|---|---|---|---|---|
| identity | $1$ | $5$ | $0$ | $10$ | $100$ |
| $(1\,2)$ | $10$ | $3$ | $1$ | $4$ | $16$ |
| $(1\,2)(3\,4)$ | $15$ | $1$ | $2$ | $2$ | $4$ |
| $(1\,2\,3)$ | $20$ | $2$ | $0$ | $1$ | $1$ |
| $(1\,2\,3)(4\,5)$ | $20$ | $0$ | $1$ | $1$ | $1$ |
| $(1\,2\,3\,4)$ | $30$ | $1$ | $0$ | $0$ | $0$ |
| $(1\,2\,3\,4\,5)$ | $24$ | $0$ | $0$ | $0$ | $0$ |

The class sizes add up to $120$.

(a) $\sum f = 10 + 40 + 30 + 20 + 20 + 0 + 0 = 120$, so there is $120 / 120 = 1$ orbit.

(b) By [[grp.actions.orbits-on-pairs]], $\sum f^2 = 100 + 160 + 60 + 20 + 20 = 360$ gives $360 / 120 = 3$ orbits. Two subsets can be equal, share one point, or be disjoint; a permutation preserves which of these holds, so each kind is a union of orbits, and each kind occurs, so with $3$ orbits each kind is one orbit. As a check by part 2 of the same theorem: the stabiliser of $\lbrace 1, 2 \rbrace$ has the $3$ orbits consisting of $\lbrace 1, 2 \rbrace$ itself, the $6$ subsets meeting it in one point, and the $3$ subsets disjoint from it.

**Techniques.** [[tech.count-orbits-by-averaging]], [[tech.build-a-set-to-act-on]].

**Where else.** Joining two of these ten subsets when they are disjoint gives the Petersen graph, on which $S_5$ acts with these three orbits on pairs. Class-by-class sums over $S_n$ are [[grp.actions.eg-s4-and-a4-class-by-class]] and [[grp.actions.eg-graphs-on-four-vertices]].

</details>

<!-- unit: kind=exercise id=x.grp.actions.orbit-counting.11 form=prove marking=judged level=3 check=attacked -->
**Exercise 11.** A finite group $G$ acts on finite sets $X$ and $Y$, and on $X \times Y$ by $g \cdot (x, y) = (g \cdot x, g \cdot y)$. For each orbit $O$ of $G$ on $X$ choose a point $x_O \in O$. Prove that the number of orbits of $G$ on $X \times Y$ is

$$\sum_{O} \big( \text{the number of orbits of } G_{x_O} \text{ on } Y \big),$$

the sum over the orbits of $G$ on $X$, and that the sum does not depend on the points chosen.

<details>
<summary>Solution</summary>

For $x \in X$ let $w(x)$ be the number of orbits of $G_x$ on $Y$.

*$w$ is constant on orbits.* Let $g \in G$. By [[grp.actions.stabilisers-conjugate]], $G_{g \cdot x} = g G_x g^{-1}$. The bijection $y \mapsto g \cdot y$ of $Y$ carries each orbit $G_x \cdot y$ of $G_x$ onto $\lbrace g k \cdot y : k \in G_x \rbrace = \lbrace (gkg^{-1}) g \cdot y : k \in G_x \rbrace = G_{g \cdot x} \cdot (g \cdot y)$, an orbit of $G_{g \cdot x}$; and $y \mapsto g^{-1} \cdot y$ carries orbits back in the same way. So $w(g \cdot x) = w(x)$, and the sum in the statement does not depend on the choice of the points $x_O$.

*The orbits on $X \times Y$.* An element $g$ fixes $(x, y)$ exactly when it fixes $x$ and $y$, so it fixes $|\mathrm{Fix}_X(g)| \cdot |\mathrm{Fix}_Y(g)|$ pairs, where $\mathrm{Fix}_X$ and $\mathrm{Fix}_Y$ are the fixed sets in $X$ and in $Y$. By [[grp.actions.orbit-counting]], the number of orbits on $X \times Y$ is

$$\frac{1}{|G|} \sum_{g \in G} |\mathrm{Fix}_X(g)|\,|\mathrm{Fix}_Y(g)| = \frac{1}{|G|} \sum_{g \in G} \ \sum_{x \in \mathrm{Fix}_X(g)} |\mathrm{Fix}_Y(g)| = \frac{1}{|G|} \sum_{x \in X} \ \sum_{g \in G_x} |\mathrm{Fix}_Y(g)| ,$$

where the last step sums over the same pairs $(g, x)$ with $g \cdot x = x$, sorted by $x$ instead of by $g$. By [[grp.actions.orbit-counting]] applied to the finite group $G_x$ acting on $Y$, the inner sum is $|G_x|\, w(x)$. So the number of orbits on $X \times Y$ is $\frac{1}{|G|} \sum_x |G_x|\, w(x)$.

*The sum over orbits.* By [[grp.actions.weighted-orbit-counting]] with the weight $w$, which is constant on orbits,

$$\sum_{O} w(O) = \frac{1}{|G|} \sum_{g \in G} \ \sum_{x \in \mathrm{Fix}_X(g)} w(x) = \frac{1}{|G|} \sum_{x \in X} |G_x|\, w(x) ,$$

sorting the same pairs by $x$ once more. The two results are equal, which proves the claim. $\blacksquare$

With $Y = X$ and $G$ transitive on $X$ there is one orbit $O$, and the claim is part 2 of [[grp.actions.orbits-on-pairs]]. A direct proof also exists: every orbit of $G$ on $X \times Y$ lies over one orbit $O$ of $X$, and it meets the pairs with first entry $x_O$ in exactly one orbit of $G_{x_O}$, as in the proof of part 2 of that theorem.

**Techniques.** [[tech.count-two-ways]], [[tech.count-orbits-by-averaging]].

**Where else.** [[grp.actions.orbits-on-pairs.proof-fixed-pairs-are-pairs-of-fixed-points]] is the case $Y = X$. With $X = G/H$ and $Y = G/K$ the claim counts the double cosets $HgK$, as in [[grp.actions.orbits-on-cosets-are-double-cosets]] and Exercise 9.

</details>

<!-- unit: kind=exercise id=x.grp.actions.orbit-counting.12 form=explore marking=judged level=3 check=attacked,script -->
**Exercise 12.** Let $S_n$ act on the set with elements $1, \dots, n$, and let $f(g)$ be the number of points fixed by $g$. For $k = 1, 2, 3, \dots$ let $m_k(n)$ be the average of $f(g)^k$ over $S_n$.

(a) Compute $m_1, m_2, m_3$ for $n = 4$, and $m_1, \dots, m_4$ for $n = 5$.
(b) Guess a rule for $m_k(n)$ when $k \le n$, and prove it.
(c) What happens when $k > n$?

<details>
<summary>Solution</summary>

(a) From the tables of [[grp.actions.eg-s4-and-a4-class-by-class]] and Exercise 10 (the fixed points by cycle type are $5, 3, 1, 2, 0, 1, 0$ for the seven types of $S_5$, with $1, 10, 15, 20, 20, 30, 24$ elements):

| $n$ | $m_1$ | $m_2$ | $m_3$ | $m_4$ |
|---|---|---|---|---|
| $4$ | $24/24 = 1$ | $48/24 = 2$ | $120/24 = 5$ | |
| $5$ | $120/120 = 1$ | $240/120 = 2$ | $600/120 = 5$ | $1800/120 = 15$ |

For example $\sum f^3$ over $S_4$ is $64 + 6 \cdot 8 + 8 \cdot 1 = 120$, and $\sum f^4$ over $S_5$ is $625 + 10 \cdot 81 + 15 \cdot 1 + 20 \cdot 16 + 30 \cdot 1 = 1800$.

(b) *Conjecture.* For $k \le n$, $m_k(n)$ is the number of ways to split a set of $k$ elements into non-empty blocks: $1, 2, 5, 15$ for $k = 1, 2, 3, 4$.

*Proof.* Let $S_n$ act on the set $X^k$ of $k$-tuples of points by $g \cdot (x_1, \dots, x_k) = (g \cdot x_1, \dots, g \cdot x_k)$; this is an action, as for pairs in [[grp.actions.orbits-on-pairs]]. A tuple is fixed by $g$ exactly when each entry is, so $g$ fixes $f(g)^k$ tuples, and by [[grp.actions.orbit-counting]] $m_k(n)$ is the number of orbits on $X^k$. To a tuple attach its *pattern*: the split of the positions $1, \dots, k$ into blocks, positions $i$ and $j$ lying in one block when $x_i = x_j$. A permutation does not change the pattern, since $g \cdot x_i = g \cdot x_j$ exactly when $x_i = x_j$. Conversely two tuples with the same pattern lie in one orbit: if the pattern has $b$ blocks, each tuple has $b$ distinct values, one per block; the map sending the value of the first tuple on each block to the value of the second on the same block is a bijection between two sets of $b$ points, and it extends to a permutation of all $n$ points, which carries the first tuple to the second. So the orbits match the patterns that occur, and a pattern with $b$ blocks occurs exactly when $b \le n$. For $k \le n$ every split of the $k$ positions has at most $k \le n$ blocks, so all of them occur.

(c) For $k > n$, $m_k(n)$ is the number of splits of a $k$-element set into at most $n$ blocks, which is smaller than the number of all splits. For example $m_2(1) = 1$ and $m_3(2) = 4$, since the split into three single positions cannot occur with two points.

*What else a reader might find.* The numbers $1, 2, 5, 15, 52, \dots$ are the Bell numbers. Since $m_1 = 1$ and $m_2 = 2$, the number of fixed points of a random permutation has mean $1$ and variance $1$ for $n \ge 2$ ([[grp.actions.eg-symmetric-group-moments]]); the moments agree with those of a Poisson distribution of mean $1$ up to the $n$-th, which is one way to see that the probability of no fixed point tends to $1/e$.

**Techniques.** [[tech.tabulate-and-guess]], [[tech.build-a-set-to-act-on]], [[tech.count-orbits-by-averaging]].

**Where else.** Acting on tuples to turn a power of $f(g)$ into a count of orbits is part 1 of [[grp.actions.orbits-on-pairs]]; acting on tuples with a different purpose proves [[grp.actions.cauchy]].

</details>

<!-- unit: kind=exercise id=x.grp.actions.orbit-counting.13 form=explore marking=judged level=3 check=attacked -->
**Exercise 13.** Let $p$ be a prime and $G = GL_2(\mathbb{F}_p)$, the invertible $2 \times 2$ matrices over the field $\mathbb{F}_p$ with $p$ elements, acting on column vectors. For $g \in G$ let $\ell(g)$ be the number of lines through $0$ (one-dimensional subspaces) that $g$ carries to themselves.

(a) Find the number of orbits of $G$ on the vectors of $\mathbb{F}_p^2$, on the lines, and on ordered pairs of lines.
(b) What do these numbers say about the averages over $G$ of the number of vectors fixed by $g$, of $\ell(g)$ and of $\ell(g)^2$?
(c) Show that $\ell(g)$ is $0$, $1$ or $2$ unless $g$ is a scalar matrix, and find how many elements of $G$ carry no line to itself, as a formula in $p$.

<details>
<summary>Solution</summary>

*Background.* $|G| = (p^2 - 1)(p^2 - p) = p(p - 1)^2 (p + 1)$, and $G$ is transitive on the non-zero vectors ([[x.grp.actions.orbit-stabiliser.14]], parts (a) and (c)). In brief: an invertible matrix is the same as an ordered basis, its two columns, and there are $p^2 - 1$ choices of a non-zero first column and then $p^2 - p$ of a second column off the line of the first; and any non-zero vector $v$ is the first column of an invertible matrix, which sends $e_1$ to $v$. There are $p + 1$ lines: each of the $p^2 - 1$ non-zero vectors spans one, and each line contains $p - 1$ of them.

(a) *Vectors:* $2$ orbits, the zero vector alone and the non-zero vectors. *Lines:* $1$ orbit, since $G$ carries any non-zero vector to any other. *Pairs of lines:* $2$ orbits. Pairs $(L, L)$ form one orbit, by the previous sentence. If $L \ne M$, choose $u$ spanning $L$ and $v$ spanning $M$; then $u, v$ is a basis, and the matrix with columns $u, v$ is invertible and carries the pair of coordinate lines to $(L, M)$. So the pairs of distinct lines form one orbit too.

(b) By [[grp.actions.orbit-counting]] and part 1 of [[grp.actions.orbits-on-pairs]]: the average number of vectors fixed by $g$ is $2$; the average of $\ell(g)$ is $1$; and the average of $\ell(g)^2$ is $2$. So $\sum_g \ell(g) = |G|$ and $\sum_g \ell(g)^2 = 2|G|$.

(c) A line spanned by $v$ is carried to itself by $g$ exactly when $gv = \lambda v$ for some $\lambda$, that is when $v$ is an eigenvector. If $g$ carries three distinct lines to themselves, two of them are spanned by a basis $u, v$ with $gu = \lambda u$, $gv = \mu v$, and the third by $u + cv$ with $c \ne 0$, after scaling. Then $g(u + cv) = \lambda u + c\mu v$ must be a multiple of $u + cv$, which forces $\lambda = \mu$; so $g = \lambda I$, a scalar matrix, and it carries all $p + 1$ lines to themselves. There are $p - 1$ scalar matrices.

Let $n_0, n_1, n_2$ be the numbers of non-scalar $g$ with $\ell(g) = 0, 1, 2$. Then

$$\begin{aligned} n_0 + n_1 + n_2 &= |G| - (p - 1), \\ n_1 + 2 n_2 &= |G| - (p - 1)(p + 1), \\ n_1 + 4 n_2 &= 2|G| - (p - 1)(p + 1)^2 . \end{aligned}$$

Subtracting the second line from the third: $2 n_2 = |G| - (p^2 - 1)p$, so $n_2 = \tfrac{1}{2} p (p^2 - 1)(p - 2)$. Then $n_1 = |G| - (p^2 - 1) - 2 n_2 = (p^2 - 1)(p - 1)$, and finally

$$n_0 = \frac{p^2 (p - 1)^2}{2} .$$

For $p = 2$ this is $2$: $GL_2(\mathbb{F}_2)$ permutes the $3$ lines as $S_3$ permutes three points, and the two elements of order $3$ fix no line. For $p = 3$ it is $18$ of the $48$ elements.

*What else a reader might find.* The elements with $\ell(g) = 0$ are those whose characteristic polynomial has no root in $\mathbb{F}_p$. (For this, take as known that the eigenvalues of $g$ in $\mathbb{F}_p$ are the roots of its characteristic polynomial.) Such a polynomial is monic, quadratic and irreducible, and there are $(p^2 - p)/2$ of them; so the count says that, on average, each is the characteristic polynomial of $p^2 - p$ elements of $G$. In fact each is the characteristic polynomial of exactly $p^2 - p$ elements, as a direct count for $p = 2, 3, 5, 7$ shows; proving that for every $p$ needs a separate argument, for instance that the elements with a given such polynomial form one conjugacy class, with a centraliser of order $p^2 - 1$. Counting $n_1$ and $n_2$ directly, by eigenvalues, gives the same numbers, which is a check.

**Techniques.** [[tech.act-on-lines]], [[tech.count-orbits-by-averaging]].

**Where else.** The action on lines is the subject of [[grp.linear.projective-groups]]; its being transitive on ordered pairs of distinct lines is what part 3 of [[grp.actions.orbits-on-pairs]] detects. The order of $G$ is [[grp.linear.order-of-gl]].

</details>

<!-- unit: kind=exercise id=x.grp.actions.orbit-counting.14 form=example-hunt marking=rule level=3 check=attacked,script -->
**Exercise 14.** Find a finite group $G$ and an action of $G$ on a finite set $X$ such that no point of $X$ is fixed by the whole of $G$ and yet every element of $G$ fixes at least one point, with $|X|$ as small as possible. Prove that no smaller $|X|$ is possible.

<details>
<summary>Solution</summary>

**Answer.** $|X| = 5$. One example: $S_3$ acting on the three points $1, 2, 3$ and, separately, on the two left cosets of $A_3$ by left multiplication.

*The example works.* Each orbit has more than one point, so no point is fixed by all of $S_3$. Each transposition fixes one of $1, 2, 3$. The identity fixes everything. A $3$-cycle $g$ lies in the normal subgroup $A_3$, so $g a A_3 = a (a^{-1} g a) A_3 = a A_3$ for every $a$: it fixes both cosets.

*No smaller set will do.* Suppose $G$ acts on $X$ with both properties. Then $X$ is not empty, since $e$ fixes a point. If the action were transitive, then $|X| \ge 2$ (a single point is fixed by the whole group) and [[grp.actions.derangement-exists]] would give an element with no fixed point. So there are at least two orbits, and none of them is a single point, else that point would be fixed by all of $G$. Hence $|X| \ge 4$, and if $|X| = 4$ there are exactly two orbits $O_1, O_2$, each with two points.

Suppose $|X| = 4$. For $i = 1, 2$ let $K_i$ be the set of elements that fix both points of $O_i$. Each element permutes $O_i$ ([[grp.actions.decomposition-into-transitive-actions]]), so it either fixes both its points or swaps them; and an element that fixes one point of $O_i$ fixes the other too. So $K_i$ is the kernel of the homomorphism from $G$ to the permutations of $O_i$, a subgroup, and $K_i \ne G$ because $O_i$ is an orbit with two points. Every element fixes some point, so $G = K_1 \cup K_2$. But a group is never the union of two proper subgroups: choose $a \in K_1$ outside $K_2$ and $b \in K_2$ outside $K_1$ (if $K_1 \subseteq K_2$, then $G = K_2$, which is false, and likewise the other way). If $ab \in K_1$ then $b = a^{-1}(ab) \in K_1$; if $ab \in K_2$ then $a = (ab) b^{-1} \in K_2$; both are false, so $ab$ lies in neither. This contradiction shows $|X| \ge 5$.

**Techniques.** None from the registry. The example is built from two coset actions, and the bound combines [[grp.actions.derangement-exists]] with the fact that a group is not the union of two proper subgroups.

**Where else.** [[grp.actions.false-no-common-fixed-point-gives-a-derangement]], where the Klein four-group needs six points ([[grp.actions.false-equal-fixed-point-counts-isomorphic]]); the cyclic case, where no such action exists because a generator fixing a point means the whole group fixes it.

</details>

<!-- unit: kind=exercise id=x.grp.actions.orbit-counting.15 form=prove marking=judged level=2 check=attacked,script -->
**Exercise 15.** A finite group $G$ acts transitively on a set $X$ with $n \ge 2$ points, and every element other than $e$ fixes at most one point. Prove that exactly $n - 1$ elements of $G$ fix no point. Check the statement for $A_4$ on four points and for the maps $x \mapsto ax + b$ of Exercise 7(c).

<details>
<summary>Solution</summary>

Let $D$ be the number of elements fixing no point. The identity fixes $n$ points; each of the other $|G| - 1$ elements fixes $0$ or $1$; so the elements other than $e$ that fix a point number $|G| - 1 - D$, and each fixes exactly one. By [[grp.actions.orbit-counting]], with one orbit,

$$|G| = \sum_{g \in G} |\mathrm{Fix}(g)| = n + (|G| - 1 - D) \cdot 1 ,$$

so $D = n - 1$. $\blacksquare$

*Checks.* In $A_4$ on four points every element other than $e$ is a $3$-cycle, fixing one point, or a product of two transpositions, fixing none; the elements fixing no point are the $3 = 4 - 1$ products of two transpositions. For the maps $x \mapsto ax + b$ on the $5$ points of $\mathbb{F}_5$, a map other than the identity fixes one point if $a \ne 1$ and none if $a = 1$ (Exercise 7(c)); the elements fixing no point are the $4 = 5 - 1$ translations $x \mapsto x + b$ with $b \ne 0$.

**Techniques.** [[tech.count-orbits-by-averaging]].

**Where else.** In both checks the $n - 1$ elements with no fixed point, together with $e$, form a normal subgroup; that this always happens is Frobenius's theorem, whose proof needs character theory. [[grp.actions.derangement-exists]] is the weaker statement $D \ge 1$, and Exercise 16 bounds $D$ from below in general.

</details>

<!-- unit: kind=exercise id=x.grp.actions.orbit-counting.16 form=prove marking=judged level=4 check=attacked,script -->
**Exercise 16.** A finite group $G$ acts transitively on a set $X$ with $n \ge 2$ points. Prove that at least $|G| / n$ elements of $G$ fix no point of $X$. When does equality hold?

<details>
<summary>Solution</summary>

Write $f(g)$ for the number of points fixed by $g$, and $r$ for the number of orbits of $G$ on $X \times X$. By [[grp.actions.orbit-counting]] and [[grp.actions.orbits-on-pairs]],

$$\sum_{g \in G} f(g) = |G|, \qquad \sum_{g \in G} f(g)^2 = r|G|, \qquad r \ge 2 .$$

Consider the sum

$$S = \sum_{g \in G} \big( f(g) - 1 \big) \big( f(g) - n \big) = \sum_g f(g)^2 - (n + 1) \sum_g f(g) + n |G| = |G| \big( r - (n + 1) + n \big) = (r - 1)|G| .$$

Now bound each term. If $g$ fixes at least one point, then $1 \le f(g) \le n$, so the first factor is at least $0$ and the second at most $0$: the term is at most $0$. If $g$ fixes no point, the term is $(-1)(-n) = n$. So, with $D$ the number of elements fixing no point,

$$(r - 1)|G| = S \le nD ,$$

and $D \ge (r - 1)|G| / n \ge |G| / n$, since $r \ge 2$. $\blacksquare$

*Equality.* $D = |G|/n$ holds exactly when both inequalities are equalities: $r = 2$, that is, $G$ is transitive on ordered pairs of distinct points; and every element with a fixed point fixes exactly $1$ or exactly $n$ points. $A_4$ on four points is an example: $r = 2$ (Exercise 7(b)), every element other than $e$ fixes $0$ or $1$ point, and $D = 3 = 12 / 4$. So is the group of maps $x \mapsto ax + b$ on $\mathbb{F}_5$, with $D = 4 = 20/5$. For $S_4$ on four points the bound is $24/4 = 6$, while $D = 9$ ([[grp.actions.eg-s4-and-a4-class-by-class]]).

**Techniques.** [[tech.count-orbits-by-averaging]].

**Where else.** Combining the first two moments of $f$ in one sum with a known sign is the method of [[grp.actions.false-orbits-on-pairs-is-a-square]], where the sign of a variance gives a bound; Exercise 15 finds $D$ exactly under a stronger hypothesis; [[grp.actions.derangement-exists]] is the case $D \ge 1$.

</details>

## Techniques in this lesson

**[[tech.count-two-ways]]: count one finite set in two ways.** Here the set is always the set of pairs $(g, x)$ with $g \cdot x = x$, sorted by elements and by points: in the lemma [[grp.actions.fixing-pairs-count]], in Proofs A and B of [[grp.actions.orbit-counting]], with weights in [[grp.actions.weighted-orbit-counting.proof-count-pairs-with-weights]], and in Exercises 3 and 11. Where else: [[x.grp.actions.orbit-stabiliser.07]], the transitive case; [[grp.actions.orbit-stabiliser.proof-count-fibres]]; [[grp.cosets.product-formula]].

**[[tech.count-orbits-by-averaging]]: count orbits as the average number of fixed points.** The theorem of this lesson, used as a tool: for elements without fixed points ([[grp.actions.derangement-exists]], Exercises 15 and 16), for the union of conjugates ([[grp.actions.union-of-conjugates.proof-a-derangement-on-the-cosets]]), for conjugacy classes ([[grp.actions.commuting-pairs.proof-orbit-counting-for-conjugation]], Exercise 8), for orbits on pairs and tuples ([[grp.actions.orbits-on-pairs]], Exercises 7, 10 and 12), for double cosets (Exercise 9), for linear groups (Exercise 13), for orbits on a product $X \times Y$ (Exercise 11), for small actions directly (Exercise 1), for a general fact about the average (Exercise 6(a)), for a subgroup, whose orbits are bounded by restricting the sum (Exercise 6(d)), and run backwards, from a known number of orbits to an unknown fixed-point count (Exercise 2). Where else: [[grp.actions.colouring-count]] and the rest of the lesson on colourings; [[x.grp.actions.fixed-point-congruence.03]], where the same orbits are found by listing.

**[[tech.average-over-the-group]]: average over a finite group to make something invariant.** Used in [[grp.actions.orbit-counting.proof-trace-of-the-averaging-operator]]: the average $P$ of the permutation matrices is absorbed by every $\rho(h)$, which makes it a projection onto the invariant vectors. Where else: [[grp.extensions.maschke]], where the same average turns any projection into an invariant one; [[grp.extensions.transfer]].

**[[tech.build-a-set-to-act-on]]: build the set whose orbits are the objects sought.** Used for pairs of points ([[grp.actions.orbits-on-pairs]]), tuples of points (Exercise 12), pairs of two-element subsets (Exercise 10), and sets of edges ([[grp.actions.eg-graphs-on-four-vertices]]). Where else: [[grp.actions.cauchy]], with tuples whose product is $e$; [[grp.sylow.existence]].

**[[tech.act-by-conjugation-on-elements]]: let the group act on itself by conjugation.** Used in [[grp.actions.commuting-pairs]], in [[grp.actions.eg-conjugation-in-s3]] and in Exercise 8, where the fixed points of an element are its centraliser. Where else: [[grp.actions.class-equation]]; [[x.grp.actions.orbit-stabiliser.16]].

**[[tech.act-on-cosets]]: let the group act on the cosets of a subgroup.** Used in [[grp.actions.union-of-conjugates.proof-a-derangement-on-the-cosets]], where it makes any proper subgroup the stabiliser in a transitive action. Where else: [[grp.actions.n-factorial]]; [[grp.actions.transitive-is-coset-action]].

**[[tech.interpret-the-fixed-points]]: say what a fixed point means in the group.** A coset $aH$ is fixed by $g$ exactly when $g \in aHa^{-1}$: used in [[grp.actions.union-of-conjugates.proof-a-derangement-on-the-cosets]] and Exercise 9. Where else: [[grp.sylow.conjugacy]]; [[grp.pgroups.normalisers-grow]].

**[[tech.restrict-the-action-to-a-subgroup]]: let only a subgroup act.** Used in Exercise 6(d) (a subgroup of index $2$), Exercise 7 (a point stabiliser acting on $X$) and Exercise 9 (a subgroup acting on a coset space). Where else: [[grp.sylow.conjugacy]]; [[grp.permutations.class-splitting-in-an]].

**[[tech.tabulate-and-guess]]: compute small cases, tabulate, guess.** Used in Exercise 12, where the table of $m_k(n)$ suggests the Bell numbers. Where else: [[grp.foundations.totient-sum]]; [[grp.pgroups.counting-subgroups]].

**[[tech.act-on-lines]]: let a linear group act on lines.** Used in Exercise 13, where transitivity on ordered pairs of distinct lines gives the second moment of the number of eigenlines. Where else: [[grp.linear.projective-groups]]; [[grp.zoo.gl2-f3]].

Exercises 4, 5 and 14 use none of these techniques; each says so in its solution, with what it uses instead.

## Connections

- **What the theorem uses.** The count of the fixing pairs and the orbit–stabiliser theorem ([[grp.actions.orbit-stabiliser]]): along one orbit the stabiliser orders add up to $|G|$. Proof C replaces the stabilisers by linear algebra over $\mathbb{Q}$: the trace of a projection is its rank.
- **What it specialises to.** For conjugation it says that the number of classes is the average order of a centraliser, and that there are $k|G|$ commuting pairs ([[grp.actions.commuting-pairs]]). For a transitive action it says that the average number of fixed points is $1$, which gives an element with no fixed point ([[grp.actions.derangement-exists]]); for the action on the cosets of a proper subgroup that is [[grp.actions.union-of-conjugates]] again, and the two statements are equivalent, since every transitive action is an action on the cosets of a stabiliser ([[grp.actions.transitive-is-coset-action]]).
- **What generalises it.** The weighted form ([[grp.actions.weighted-orbit-counting]]), which adds a weight over the orbits instead of counting them; applied to $G$ acting on $X$, with the weight at $x$ the number of orbits of $G_x$ on $Y$, and compared with orbit counting on $X \times Y$, it gives Exercise 11, of which part 2 of [[grp.actions.orbits-on-pairs]] is the case $Y = X$ with $G$ transitive. Proof C generalises to linear actions over a field of characteristic $0$, where the dimension of the fixed subspace is the average trace.
- **What uses it.** The next lesson counts colourings up to symmetry ([[grp.actions.colouring-count]]), where the fixed colourings of $g$ are counted by its cycles; the example of graphs on four vertices is one case. The bound $5/8$ on the probability that two elements of a non-abelian group commute, in a later lesson of this cluster, starts from [[grp.actions.commuting-pairs]].
- **What it is easily confused with.** The class equation ([[grp.actions.class-equation]]) adds up the sizes of the orbits of conjugation, and orbit counting counts them. The fixed-point congruence ([[grp.actions.fixed-point-congruence]]) is about the points fixed by the whole of a $p$-group, modulo $p$; orbit counting is about the points fixed by each element, exactly; and the number of orbits of a $p$-group need not be congruent to $|X|$ modulo $p$ (Exercise 6(c)). The numbers $|\mathrm{Fix}(g)|$ determine the number of orbits but not the action ([[grp.actions.false-equal-fixed-point-counts-isomorphic]]). Dividing $|X|$ by $|G|$ and averaging over class representatives are the two wrong formulas, each a false statement above with a witness.

## Check record

**Attack, round 1.** On 5 December 2026 one attacker, given only this file, read the whole lesson and examined every unit. It recomputed by brute force: the pair (the fixed colourings $16, 2, 4, 2$, the orbit sizes and the stabiliser orders adding up to $24$); the sums $24$, $48$, $12$, $24$ and the $9$ and $3$ elements without fixed points for $S_4$ and $A_4$; the cycles on edges, the sum $264$ and the $11$ graphs on four vertices by number of edges; the fixed-point counts of $S_3$ on five points and of $V_4$ on six, and that six points is least for $V_4$; and the answers to Exercises 1, 2(c), 7, 8, 9(b), 10, 12, 13 (for $p = 2, 3, 5$, and the formula for $n_0$ symbolically), 14, 15 and 16. All were correct. It re-derived line by line, and found sound, the lemma, Proofs A, B and C (apart from objection 1), the theorem on pairs, the weighted form, the second proof on unions of conjugates, both proofs on commuting pairs, and Exercises 3 (the order B, D, F, A, G, E is the only one), 5, 11, 14 and 16 with its case of equality. It raised 16 objections: 1 error, 4 gaps, 3 unclear, 8 nits. The writer checked each, recomputing where it made a concrete claim (a scratch script found the centralisers of $s$ and $rs$ in $D_4$, the products of transpositions and $3$-cycles in $S_3$, and, for $p = 2, 3, 5, 7$, the number of elements of $GL_2(\mathbb{F}_p)$ with each irreducible characteristic polynomial). All 16 were accepted: 15 were fixed in the text, and 1 (objection 16, on the mark of Exercises 15 and 16) is answered in this record. None is open and no unit is disputed.

**The objections, and what was done about each.**

1. [[grp.actions.orbit-counting.proof-trace-of-the-averaging-operator]], the paragraph comparing the three proofs, error. It said that Proof C works over $\mathbb{Q}$ "or over any field whose characteristic does not divide $|G|$". As a proof of the theorem that is false: over a field of characteristic $p > 0$ the two computations of the trace give only $|G| N \equiv \sum_g |\mathrm{Fix}(g)| \pmod p$; for the trivial group on $p$ points both sides are $0$ while $N = p$. The objection is right in this sense: no single field of characteristic $p > 0$ gives the theorem for every action. Accepted and fixed in round 1: the paragraph said that the projection exists whenever the characteristic does not divide $|G|$, that reading off the whole number $N$ needs characteristic $0$, and gave the congruence and the witness; the sentence on linear actions now says "over a field of characteristic $0$", and so does the clause on Proof C in Connections. The middle claim of that fix was itself wrong, as round 2 found (round 2, objection 1): for one given action, characteristic $p$ is enough when $p > |X|$ (to determine $N$) or $p > |G| \cdot |X|$ (to give the theorem). The paragraph now says that, with the example of $C_2$ on two points over the field with $5$ elements, and keeps the witness as the reason that no single $p$ serves every action.
2. [[x.grp.actions.orbit-counting.13]], "What else a reader might find", gap. From $n_0$ and the number $(p^2 - p)/2$ of irreducible monic quadratics it concluded that each is the characteristic polynomial of $p^2 - p$ elements; the count gives only the average. Accepted and fixed: the text now says "on average", adds that a direct count for $p = 2, 3, 5, 7$ finds exactly $p^2 - p$ for each, and says that the general case needs a separate argument (one conjugacy class, with a centraliser of order $p^2 - 1$), which is not given. It also now states the fact it takes as known, that the eigenvalues in $\mathbb{F}_p$ are the roots of the characteristic polynomial. The script asserts the count for each polynomial, for $p = 2, 3, 5, 7$.
3. [[x.grp.actions.orbit-counting.02]] and [[x.grp.actions.orbit-counting.08]], the front matter, gap. Both rely on the class structure of $A_4$ (two classes of four $3$-cycles, each the inverses of the other; exactly $4$ classes), taken from [[grp.actions.eg-class-equation-of-a4]], which was not in `assumes`. Accepted and fixed: `assumes` now lists it, with a reason naming Exercise 2(a) and Exercise 8(c). It is a unit of an earlier lesson of this cluster. The script already asserted that $(1\,3\,2)$ is not conjugate to $(1\,2\,3)$ in $A_4$ and that $A_4$ has $4$ classes; it now also asserts the class sizes $1, 3, 4, 4$.
4. [[x.grp.actions.orbit-counting.13]], the front matter, gap. The background used $|GL_2(\mathbb{F}_p)| = (p^2 - 1)(p^2 - p)$ and the transitivity on non-zero vectors without listing their source in `assumes`; part (c) uses eigenvectors. Accepted and fixed: `assumes` now lists [[x.grp.actions.orbit-stabiliser.14]], an exercise of an earlier lesson of this cluster whose parts (a) and (c) prove both facts, and the background gives the one-line reason for each. [[grp.linear.order-of-gl]] is not assumed, because the linear cluster depends on this one; it stays a pointer under "Where else". Part (c) uses eigenvectors only through the definition (a line is carried to itself exactly when a vector spanning it is an eigenvector), and the characteristic polynomial enters only in "What else", where the fact used is now stated (objection 2).
5. [[x.grp.actions.orbit-counting.08]], parts (b) and (d), gap. "$s$ commutes with $e, r^2, s, r^2 s$, so its centraliser has order $4$" shows only "at least $4$"; part (d) asserted "commutes with exactly $\pm 1, \pm i$" with no reason. Accepted and fixed: each part now says the class has at least $2$ elements and the centraliser at least $4$, and since their product is the order $8$ ([[grp.actions.class-size-is-centraliser-index]], already assumed), both bounds are exact; part (b) now does the same for $rs$. The script asserts that the centralisers of $s$, $rs$ and $i$ are exactly the four elements named, and the conjugates $r s r^{-1} = r^2 s$ and $r (rs) r^{-1} = r^3 s$.
6. [[grp.actions.eg-conjugation-in-s3]], unclear. An example of counting classes "without finding them" found the centraliser of a transposition from its class, and asserted without check that a $3$-cycle commutes with no transposition. Accepted and fixed: the example now finds the centralisers directly. $g$ commutes with $(a\,b)$ exactly when $g$ carries $\lbrace a, b \rbrace$ to itself, that is, fixes the third point; this gives the centraliser $\lbrace e, t \rbrace$ of a transposition $t$ and shows that a $3$-cycle, which fixes no point, commutes with no transposition. Products in both orders are given as examples. The script asserts the products and the centralisers.
7. [[x.grp.actions.orbit-counting.08]], part (d), unclear. The letter $k$ stood both for a quaternion and for the number of classes. Accepted and fixed: the part now says "the quaternion $k$" and "there are $5$ classes". Round 2 (objection 5) found the letter still used for the number of classes in the opening paragraph and in part (b); it is now used there for no number.
8. [[grp.actions.eg-symmetric-group-moments]], nit. Turning "$2$ orbits on pairs" into the average of $f^2$ also needs part 1 of [[grp.actions.orbits-on-pairs]]. Accepted and fixed: the example now cites parts 1 and 3 and says what each gives.
9. [[grp.actions.eg-s4-and-a4-class-by-class]], nit. For $A_4$ the rows are cycle types, not classes. Accepted and fixed: a paragraph now says so, that the $3$-cycles form two classes of four each fixing one point, and that rows by cycle type suffice for the sums. The script asserts the classes of $A_4$ and the fixed points of the $3$-cycles in each.
10. Connections, "What generalises it", unclear. It said that the weighted form gives [[grp.actions.orbits-on-pairs]], whose proof does not use it. Accepted and fixed: it now says that the weighted form gives Exercise 11, of which part 2 of [[grp.actions.orbits-on-pairs]] is the case $Y = X$ with $G$ transitive. Round 2 (objection 2) found that it misdescribed how; corrected there.
11. The `contrasts-with` connection to [[grp.actions.fixed-point-congruence]] and Connections, "What it is easily confused with", nit. "Obeys no congruence of that kind" overstated what one witness refutes. Accepted and fixed: both now say that the number of orbits of a $p$-group need not be congruent to $|X|$ modulo $p$.
12. The front matter, the reason for [[grp.actions.fixed-points]], nit. "Its Exercise 15(a)" pointed to the wrong lesson. Accepted and fixed: Exercise 2(a) now proves $\mathrm{Fix}(g^{-1}) = \mathrm{Fix}(g)$ in one line and names [[x.grp.actions.actions.15]] as the place it is also proved, and the reason says so.
13. The front matter, the reason for [[grp.actions.orbit-stabiliser]], nit. It named Exercise 10, which does not use the theorem, and left out units that do. Accepted and fixed: it now names part 3 of the lemma, Proof B, the proof of the weighted form, the false statement on $|X| / |G|$, and Exercises 2(b), 4, 5 and 7(a) and (b). The record said this was done "after reading every use in the final text"; round 2 (objection 3) found uses still missing, now added. The example of conjugation in $S_3$ no longer uses it (objection 6).
14. Units cited but not assumed, nit. [[grp.actions.free-action]], [[grp.actions.transitive-is-coset-action]] and the homomorphism to $\mathrm{Sym}(X)$ with its kernel were used and not listed; Proof C used facts about bases not stated. Accepted and fixed: `assumes` now lists [[grp.actions.free-action]], [[grp.actions.transitive-is-coset-action]] and [[grp.actions.permutation-representation]], each with the units that use it, and the paragraph "What is assumed" of Proof C now states that subspaces have bases and that bases of two complementary subspaces together form a basis.
15. "Techniques in this lesson", [[tech.count-orbits-by-averaging]], nit. Exercise 11 was listed under small actions, and Exercise 6 under the backward use, which none of its parts makes. Accepted and fixed: Exercise 11 is now listed for orbits on a product, Exercise 6(a) for a general fact about the average, Exercise 6(d) for bounding the orbits of a subgroup, and only Exercise 2 for the backward use.
16. This record, the paragraph on the script, nit. Exercise 6(d) was said to be checked for $A_4$, which has no subgroup of index $2$; Exercise 14 was said to be checked over the subgroups of $S_4$, while the check runs over the subgroups of $S_m$ for every $m \le 4$; and Exercises 15 and 16, proofs, carry the mark `script`. Accepted. The first two are fixed below, and $A_4$ is dropped from the check of 6(d), which now also asserts that each of the other groups has a subgroup of index $2$. On the third, answered with no change of mark: as in the rest of this cluster, `script` is defined by the concrete claims of a unit, and every concrete claim of Exercises 15 and 16 (the checks on $A_4$ and the maps $x \mapsto ax + b$, and the example of $S_4$) is asserted. Their proofs are general and were checked by reading only, and the paragraph "Not checked by script" below now says so.

**Changed after round 1.** The text of these units changed: [[grp.actions.orbit-counting.proof-trace-of-the-averaging-operator]] (its paragraph "What is assumed" and the comparison of the three proofs), [[grp.actions.eg-s4-and-a4-class-by-class]], [[grp.actions.eg-symmetric-group-moments]], [[grp.actions.eg-conjugation-in-s3]], [[x.grp.actions.orbit-counting.02]], [[x.grp.actions.orbit-counting.08]] and [[x.grp.actions.orbit-counting.13]]; so did the front matter (five new entries in `assumes`, two corrected reasons, and one connection's reason), the sections "Techniques in this lesson" and "Connections", this record and the script. Round 2 examined all of this except the script, whose claims it did not verify.

**Attack, round 2.** On 5 December 2026 a second attacker, given only this file and not the script, examined the units changed after round 1, the front matter, the sections "Techniques in this lesson" and "Connections", and this record's answers to round 1. It recomputed independently, and found correct: the sums for $S_4$ and $A_4$; the classes of $A_4$; the products, centraliser orders and $k = 3$ for $S_3$; Exercise 2(a), (b) and (c); the conjugates and centralisers in $D_4$ and its $5$ classes; the $5$ classes of $Q_8$; and for Exercise 13 the formulas for $n_0, n_1, n_2$ symbolically, with a brute-force count over $GL_2(\mathbb{F}_p)$ for $p = 2, 3, 5, 7$, including $p^2 - p$ elements for each irreducible monic quadratic. It re-derived Proof C's linear algebra line by line and found it sound. It found every fix described for round 1 present in the text, and raised 5 objections: 1 error, 1 unclear, 3 nits. The writer checked each. All 5 were accepted and fixed in the text. None is open and no unit is disputed.

**The objections of round 2, and what was done about each.**

1. [[grp.actions.orbit-counting.proof-trace-of-the-averaging-operator]], the paragraph comparing the three proofs, error. The round-1 fix said that reading off the whole number $N$ from the trace needs characteristic $0$. For one given action that is false. Over a field of characteristic $p$, $p$ not dividing $|G|$, the trace gives $|G| N \equiv \sum_g |\mathrm{Fix}(g)| \pmod p$; both sides are whole numbers from $0$ to $|G| \cdot |X|$, so a prime $p > |G| \cdot |X|$ forces equality, and even $p > |X|$ fixes $N$, since the congruence gives $N$ modulo $p$. Instance: $C_2$ swapping two points, over the field with $5$ elements. The witness shows only that no single $p$ serves every action. Accepted. The writer worked it out again: every step of Proof C holds over such a field (the basis $s_O$ of the fixed vectors, so the rank of $P$ is still exactly $N$), but the trace of $P$ is $N$ only as an element of the field, that is, modulo $p$. Fixed: the paragraph now says that for one action the congruence determines $N$ when $p > |X|$ and gives the theorem when $p > |G| \cdot |X|$, gives the example of $C_2$ over the field with $5$ elements ($2N \equiv 2$, so $N = 1$), says that no single $p$ serves every action, with the trivial group on $p$ points as witness, and that over a field of characteristic $0$ the trace is $N$ for every action. The account of round-1 objection 1 above is corrected to match. The script now computes $P$ over $\mathbb{F}_p$ and asserts, for every subgroup of $S_m$ on $m$ points with $m \le 4$ and every prime $p < 110$ not dividing its order, that $P^2 = P$, that its rank is $N$, that its trace is $N$ modulo $p$, that for $p > |X|$ the residue leaves only $N$ among $0, \dots, |X|$, and that for $p > |G| \cdot |X|$ the congruence leaves only $N$; it asserts the example over $\mathbb{F}_5$, and for the witness that both $0$ and $p$ fit the residue.
2. Connections, "What generalises it" (the round-1 fix of objection 10), unclear. It said that the weighted form, "applied to the action on $X \times Y$", gives Exercise 11; but the solution of Exercise 11 applies it to $G$ acting on $X$, with weight the number of orbits of $G_x$ on $Y$, and counts the orbits on $X \times Y$ by the unweighted lemma. Accepted and fixed, as the attacker proposed: the sentence now says that the weighted form, applied to $G$ on $X$ with that weight and compared with orbit counting on $X \times Y$, gives Exercise 11.
3. The front matter, the reasons in `assumes` (round-1 objections 5, 9 and 13), nit. Uses were missing from the reasons: of [[grp.actions.orbit-stabiliser]], line F of Exercise 3 and the answer to the prompt of the pair ("an orbit with $m$ points has stabilisers of order $4/m$"); of [[grp.actions.class-size-is-centraliser-index]], Exercise 8(b) and (d); of [[grp.actions.eg-class-equation-of-a4]], the example of $S_4$ and $A_4$ class by class; of [[grp.actions.decomposition-into-transitive-actions]], Exercise 14; and in Exercise 9(b), "the $6$ four-cycles are all conjugate, so $24/6 = 4$ elements $a$ give each value", the fact that cycle type decides conjugacy and a count by the centraliser. Accepted and fixed: each reason now names these uses. The count of Exercise 9(b) is listed under [[grp.actions.class-size-is-centraliser-index]] (the elements $a$ with $a^{-1} h a$ equal to a given conjugate form a coset of the centraliser of $h$), and "all conjugate" under [[grp.permutations.conjugacy-is-cycle-type]]; the reason for [[grp.actions.orbit-stabiliser]] also now says that Proof A uses it through part 3 of the lemma. The writer then searched the text for each assumed unit and for the words "orbit–stabiliser" and found no further unnamed use; this record no longer claims that "every use" was read in round 1.
4. [[x.grp.actions.orbit-counting.02]], part (a), nit. The solution said in general that "the inverse of a $3$-cycle lies in the other class" and showed one instance. Accepted and fixed: it now says only that $(1\,2\,3)$ and its inverse $(1\,3\,2)$ lie in different classes of $A_4$, so the two classes contain elements with equal fixed sets, which is all the argument needs.
5. [[x.grp.actions.orbit-counting.08]], part (b), nit. The opening paragraph used $k$ for the number of classes and part (b) ended "So $k = 5$", while part (d) uses $k$ for a quaternion. Accepted and fixed: the opening paragraph now says "$|G|$ times the number of conjugacy classes" and part (b) "there are $5$ classes", so within this solution $k$ is only the quaternion.

**Changed after round 2.** The text of these units changed: [[grp.actions.orbit-counting.proof-trace-of-the-averaging-operator]] (the comparison of the three proofs), [[x.grp.actions.orbit-counting.02]] (part (a)) and [[x.grp.actions.orbit-counting.08]] (the opening paragraph and part (b)); so did five reasons in `assumes`, the section "Connections", this record and the script. No attacker has read the text changed after round 2.

**Script.** `checks/orbit_counting.py` asserts the concrete claims of the pair (the fixed colourings of each rotation, the six orbits and their sizes, and the stabiliser orders that add up to $24$; the counts for $S_3$ on three points); of the example of $S_4$ and $A_4$ (the cycle types, their sizes, fixed points, the sums $24$, $48$, $12$, $24$, the elements without fixed points, the classes of $S_4$, and the classes $1, 3, 4, 4$ of $A_4$ with one fixed point for each $3$-cycle); of conjugation in $S_3$ (the products quoted, the centralisers of each transposition and $3$-cycle, the $3$ classes and $18$ commuting pairs); of graphs on four vertices (the cycles of each type on edges, the sum $264$, the $11$ orbits and their distribution by number of edges); of the witnesses to the false statements about $|X|/|G|$, class representatives, actions without a common fixed point (both $S_3$ on five points and $V_4$ on six) and pairs for $S_2$; and the answers to Exercises 1, 2 (with $(1\,3\,2)$ not conjugate to $(1\,2\,3)$ in $A_4$, and the $4$ classes of $A_4$), 6 (the witnesses of (b) and (c), and (d) for every subgroup of index $2$ in $S_3$, $D_4$ and $S_4$ acting on their natural sets), 7, 8 (the numbers of classes and of commuting pairs, the classes of $D_4$, and the centralisers of $s$, $rs$ and $i$), 9, 10, 12 (the tables, $m_2(1) = 1$ and $m_3(2) = 4$, and the count of patterns against the Bell numbers for $n \le 6$, $k \le 5$), 14 (the example, and that no action on at most four points has both properties, checked over every subgroup of $S_m$ acting on its $m$ points, for $m = 1, 2, 3, 4$, which covers every action on at most four points up to its image in $\mathrm{Sym}(X)$), 15 (the checks on $A_4$ and on the maps $x \mapsto ax + b$) and 16 (those two examples of equality, with $r = 2$ for $A_4$ from Exercise 7(b), and the example of $S_4$). It also asserts instances only, which do not earn the mark `script`: the moments of [[grp.actions.eg-symmetric-group-moments]] for $n = 2, \dots, 6$; the formulas of Exercise 13 for $p = 2, 3, 5$, and the count of elements with each irreducible characteristic polynomial for $p = 2, 3, 5, 7$; the claim of Exercise 11 for several pairs of actions of $S_3$ and $D_4$; the bound of Exercise 16 and the identity $S = (r - 1)|G|$ for every transitive subgroup of $S_4$ and $S_5$; for the remark on characteristic $p$ after Proof C, the computation of $P$ over $\mathbb{F}_p$ for every subgroup of $S_m$ on $m$ points ($m \le 4$) and every prime $p < 110$ not dividing its order, the example of $C_2$ on two points over $\mathbb{F}_5$, and the witness (round 2, objection 1); and the orbit-counting lemma itself, with the three expressions of [[grp.actions.fixing-pairs-count]], for every subgroup of $S_4$ on four points and on its two-element subsets.

**Not checked by script.** The statements and proofs of the Statements and Proofs sections, checked by reading only; the false statement on infinite groups; Exercises 3, 4, 5 and 11, and the formulas of Exercise 13 for general $p$; and the general parts of the units marked `script`, which were checked by reading only: the proof in Exercise 12(b), the argument in Exercise 14 that no smaller set will do, the proof in Exercise 15, and the proof and the case of equality in Exercise 16.
