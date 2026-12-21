# A map of the inquiry "orbit sums"

**Status: 21 December 2026. A proposal, written by Fable for issue 581 under the common brief of issue 580, as planning for level 2 and as a commission to level 0. Nothing here has been reviewed by another agent, and the owner has ruled on none of it.** It follows the form of [the map of the first inquiry](../level-2-map.md), which is the model, and uses the capabilities defined in [the gluing trial](../gluing-trial.md#the-capabilities-defined). No atom, development or ticket was written for this map.

Each development has a short handle in bold (**equation**, **congruence**, and so on) used throughout. The handles are for this document only. Handles of the first inquiry ("uniform fibres") are written in italics with its name, as in *burnside* of uniform fibres.

## 1. What the inquiry is about

**The question.** Cauchy's theorem, the centre of a $p$-group and the three theorems of Sylow each say that something exists, and each is proved by counting a set on which a group acts. A count gives a number. When, and why, does a number prove that a thing is there?

**The answer the unit teaches.** A finite set on which a group acts is the disjoint union of its orbits, so its size is a sum of orbit sizes, and each orbit size is an index. Read modulo a prime $p$, that sum leaves very little. If the group is a $p$-group, an orbit is either one fixed point or has a multiple of $p$ points, so the fixed points alone survive: $|X^G| \equiv |X| \pmod p$. An existence proof of this kind is then a choice of a group and a set, made so that a fixed point *is* the thing sought, and the congruence is read in one of three directions:

1. *The size is known and is not a multiple of $p$.* Then the number of fixed points is not zero. (A $p$-subgroup acting on the cosets of a subgroup of index prime to $p$: conjugacy and containment of Sylow subgroups.)
2. *The size is a multiple of $p$ and one fixed point is known.* Then there are at least $p$. (A $p$-group conjugating itself: the centre. A group of order $p$ rotating the tuples with product $e$: Cauchy.)
3. *The fixed points are known.* Then the size is known modulo $p$. (One Sylow subgroup conjugating all of them: $n_p \equiv 1$. Rotating words or columns: Fermat's and Lucas's congruences.)

There is a fourth reading, which needs no $p$-group at all: if $p$ does not divide $|X|$, it cannot divide every orbit size, so some orbit has size prime to $p$ and the stabiliser of a point in it holds the whole power of $p$ in $|G|$. That is the existence of Sylow subgroups. So the answer has a limit that the unit also teaches: the count proves existence only because a residue separates "none" from "some", and a congruence that reads $0 \equiv 0$ proves nothing (`grp.actions.false-elementwise-fixed-points-give-common-one`).

**A test for membership.** A development belongs if its subject is the sum of the orbit sizes of one action, read modulo a number, with a conclusion about existence or about a count drawn from the residue; or if its subject is the making of the set and the group so that the residue can be read.

By that test the following are outside, each as a neighbour and not a part:

- counting the *orbits* by averaging fixed points of elements (*burnside* of uniform fibres, which exists as `dev.grp.actions.burnside.counting-orbits`). It sums $|\mathrm{Fix}(g)|$ over the group; this inquiry sums orbit sizes over the set and keeps $X^G$. The two are told apart in section 4;
- what is done with the Sylow counts once they are known: groups of order $pq$, forcing a normal Sylow subgroup, counting elements, no simple group below 60 (lessons 5 to 10 of `sylow`). Their question is about the arithmetic of $n_p$, not about why a count proves existence;
- the structure of $p$-groups beyond the centre: order $p^2$, maximal subgroups, the Frattini subgroup, extraspecial groups (lessons 2 and 6 to 14 of `pgroups`);
- quotient groups and the correspondence theorem as a subject (issue 582). One connection, **induction**, and two proofs on the spine's edge assume them;
- the action on cosets as a subject (issue 583). The spine uses two facts about it;
- a $p$-group of matrices over $\mathbb{F}_p$ fixing a vector (`grp.linear.p-subgroups-fix-a-vector`). It is the same count, and it is linear algebra, which is out of scope.

**The boundary against the ticket's expected spine.** The ticket expected: the class equation; the fixed-point congruence; the centre; Cauchy; existence, conjugacy and number of Sylow subgroups "each as an action with its fixed points counted". The map keeps all of these and redraws three things.

- *The orbit equation is put first, before the class equation.* The class equation is one instance of it, and the congruence is proved from it and not from the class equation. A reader who meets the class equation first tends to think that conjugation is the point.
- *Existence of Sylow subgroups is not a count of fixed points.* The proof that needs nothing but actions (Wielandt's) counts orbits modulo $p$ with the whole group acting, which is the fourth reading above. The proof that does count fixed points (a $p$-subgroup acting on its own cosets, then Cauchy in $N_G(H)/H$) needs quotient groups and the correspondence theorem. The first is on the spine as **sylow-exists**; the second is the tangent **normaliser**.
- *Conjugacy and number are one development.* The number is the size of the orbit that conjugacy shows to be everything, and its congruence is one more fixed-point count on the same set.

## 2. The developments

Eleven: seven on the spine, one that exists only for a connection, three tangents. An atom numbered W01 to W04 does not exist yet and is specified in section 5.

### Spine

**equation. What does the size of a set say about the orbits in it?**

- *Purpose.* The orbits partition a finite set, so $|X| = \sum [G : G_x]$ over representatives, and the orbits of one point, the fixed points, can be counted apart: $|X| = |X^G| + \sum_{x \in R'} [G : G_x]$. Then the equation is read modulo a number $k$: if $k$ divides every index greater than $1$, the fixed points are congruent to $|X|$; if a prime does not divide $|X|$, some orbit has size prime to it. No group is yet a $p$-group.
- *Assumes.* `apply` on `grp.actions.orbits-partition` and `grp.actions.orbit-stabiliser-index`; `state` on `grp.actions.orbit-stabiliser-finite-count`; `read` on `grp.actions.fixed-points`.
- *Leaves the reader able to.* `state` and `reconstruct` `grp.actions.orbit-equation`; `apply` `grp.actions.fixed-points-divisibility` and W01; `recognise` a fixed point as an orbit of size one; `explain` why nothing here needs the group to be finite.
- *Why it belongs.* It is the sum that every later development reduces modulo $p$, stated before any hypothesis makes it useful.

**classes. What does a group learn by conjugating itself?**

- *Purpose.* The orbit equation for $G$ acting on $G$ by conjugation: orbits are conjugacy classes, stabilisers are centralisers, fixed points are the centre, and $|G| = |Z(G)| + \sum [G : C_G(a_i)]$. Class equations are computed for small groups, and the reader sees which sums of divisors cannot be class equations and that the equation does not determine the group.
- *Assumes.* `reconstruct` on `grp.actions.orbit-equation`; `apply` on `grp.actions.orbit-stabiliser-index`; `read` on `grp.cosets.centraliser` and `grp.foundations.subgroup`.
- *Leaves the reader able to.* `state`, `apply` and `reconstruct` `grp.actions.class-equation`; `apply` `grp.actions.class-size-is-centraliser-index`; `recognise` a normal subgroup as a union of classes (`grp.actions.normal-subgroup-is-union-of-classes`); `explain` why the number of classes need not divide $|G|$ while each class size does.
- *Why it belongs.* It is the first orbit sum in which the fixed points are something a group theorist already wanted, and the one the literature names.

**congruence. Why does a $p$-group fix as many points as there are, modulo $p$?**

- *Purpose.* If $|G| = p^n$, an orbit size divides $p^n$, so it is $1$ or a multiple of $p$, and the orbit equation collapses to $|X^G| \equiv |X| \pmod p$. The three readings of section 1 are set out with one small example each, and the hypotheses are broken one at a time: $p$ only dividing $|G|$; the modulus $|G|$ in place of $p$; each element fixing a point but the group fixing none.
- *Assumes.* `reconstruct` on `grp.actions.orbit-equation`; `apply` on `grp.actions.orbit-size-divides-group-order`; `read` on `grp.pgroups.p-group`.
- *Leaves the reader able to.* `state`, `reconstruct` and `explain` `grp.actions.fixed-point-congruence`; `apply` `grp.actions.fixed-point-exists`; `select` among the three readings in a problem that names none; `explain` each of `grp.actions.false-congruence-for-any-group`, `grp.actions.false-congruence-modulo-group-order` and `grp.actions.false-elementwise-fixed-points-give-common-one` by its witness.
- *Why it belongs.* It is the centre of the unit. Every later development is this congruence with a set and a group chosen.

**centre. Why must a group of prime power order have a centre?**

- *Purpose.* The congruence for a $p$-group conjugating itself: the fixed points are $Z(G)$, the set has $p^n$ points, the identity is one fixed point, so there are at least $p$. The same argument on a normal subgroup in place of the whole group shows that it meets the centre. The proof by the class equation is shown to be the same proof with the count left visible. The theorem fails for an infinite $p$-group and for a group of two primes.
- *Assumes.* `apply` on `grp.actions.fixed-point-exists`; `state` on `grp.actions.class-equation`; `read` on `grp.pgroups.p-group`.
- *Leaves the reader able to.* `reconstruct` `grp.pgroups.centre-nontrivial` in both forms and `explain` why they are one proof; `apply` `grp.pgroups.normal-meets-centre`; `explain` where finiteness is used (`grp.pgroups.false-infinite-p-group-has-centre`).
- *Why it belongs.* It is the second reading in its plainest case: the set and the group are given, and only the fixed points need naming.

**cauchy. Why does a prime that divides the order give an element of that order?**

- *Purpose.* Here the set has to be made. A group of order $p$ rotates the $p$-tuples of elements of $G$ with product $e$; there are $|G|^{p-1}$ of them; the fixed tuples are the constant ones $(a, \dots, a)$ with $a^p = e$; and $(e, \dots, e)$ is one. So the solutions of $x^p = e$ are a multiple of $p$ in number, which gives an element of order $p$ and also counts them. For $p = 2$ this is the pairing of each element with its inverse.
- *Assumes.* `apply` on `grp.actions.fixed-point-exists`; `read` on `grp.foundations.order-of-element`; `state` on `grp.cosets.lagrange`.
- *Leaves the reader able to.* `state` and `reconstruct` `grp.actions.cauchy`; `apply` `grp.actions.solutions-of-x-to-the-p`; `state` W03; `explain` why a composite divisor fails (`grp.actions.false-element-of-every-divisor-order`).
- *Why it belongs.* It is the first place where the acting group is not the group the theorem is about, and the set is built for the purpose. That is the skill the Sylow theorems need.

**sylow-exists. Why is there a subgroup of the full power of $p$?**

- *Purpose.* Write $|G| = p^n m$ with $p \nmid m$. $G$ translates its subsets of size $p^n$. Their number is $\binom{p^n m}{p^n} \equiv m \pmod p$, so it is prime to $p$, so some orbit has size prime to $p$ (W01), so the stabiliser of a subset in it has order divisible by $p^n$. The stabiliser of a subset under translation has order dividing the size of the subset. So it has order exactly $p^n$. No $p$-group acts and no fixed point is counted.
- *Assumes.* `apply` on W01 and `grp.actions.orbit-stabiliser-finite-count`; `read` on `grp.actions.induced-actions`; `state` on `grp.actions.cauchy` (for contrast only).
- *Leaves the reader able to.* `state` `grp.sylow.existence` and `reconstruct` `grp.sylow.existence.proof-wielandt-subsets`; `apply` `grp.actions.stabiliser-of-subset-under-translation` and `grp.sylow.binomial-congruence`; `explain` why the theorem gives a subgroup and not an element (`grp.sylow.false-element-of-full-p-power-order`).
- *Why it belongs.* It is the orbit sum used without the congruence, and it shows the reader that "count the fixed points" was one reading of the equation and not the whole of it.

**sylow-conjugate. Why are any two Sylow subgroups conjugate, and how many are there?**

- *Purpose.* Let $P$ have order $p^n$ and let any $p$-subgroup $H$ act on the cosets of $P$. There are $m$ cosets and $p \nmid m$, so $H$ fixes one (first reading), and $H$ fixes $gP$ exactly when $H \le gPg^{-1}$. Hence every $p$-subgroup lies in a conjugate of $P$, the maximal $p$-subgroups are exactly the subgroups of order $p^n$, and they form one orbit under conjugation, of size $n_p = [G : N_G(P)]$, which divides $m$. Then $P$ alone acts on that orbit: it fixes only itself, so $n_p \equiv 1 \pmod p$ (third reading).
- *Assumes.* `state` on `grp.sylow.existence`; `apply` on `grp.actions.fixed-point-exists`, `grp.actions.cosets-fixed-by-a-subgroup` and `grp.actions.number-of-conjugates`; `state` on `grp.cosets.product-formula` and `grp.cosets.product-is-subgroup`; `read` on `grp.cosets.normaliser`.
- *Leaves the reader able to.* `reconstruct` `grp.sylow.conjugacy.proof-fixed-coset`; `state` and `apply` `grp.sylow.containment`, `grp.sylow.counting` and W02; `explain` which part of the count needs conjugacy and which does not; `explain` why two $p$-subgroups of one order need not be conjugate (`grp.sylow.false-same-order-means-conjugate`).
- *Why it belongs.* It uses the first and third readings on two actions of the same group, and it is where the unit's method reaches the theorem it is usually learned for.

### Connection (exists only for a relation between other things)

**induction. What does the class equation prove that the congruence does not?** *Connection only; assumes quotient groups.*

- *Purpose.* Cauchy's theorem and the existence of Sylow subgroups each have a second proof: induct on $|G|$, and read the class equation to find either a proper centraliser whose index is prime to $p$, or a centre whose order $p$ divides. The first case passes to a subgroup; the second needs Cauchy's theorem for abelian groups and a quotient by a central subgroup. Set beside the proofs on the spine, the same equation is seen used in two ways: as a congruence read once, and as a dichotomy that drives an induction.
- *Assumes.* `reconstruct` on `grp.actions.class-equation`; `reconstruct` on `grp.actions.cauchy.proof-rotate-tuples-with-product-e` and `grp.sylow.existence.proof-wielandt-subsets`; `apply` on `grp.cosets.quotient-group` and `grp.homs.correspondence` (issue 582).
- *Leaves the reader able to.* `reconstruct` `grp.actions.cauchy.proof-induction-with-the-class-equation` and `grp.sylow.existence.proof-class-equation-induction`; `explain` what each proof of Cauchy's theorem gives that the others do not (a count; a pattern for induction).
- *Why it belongs.* The class equation is most often met as the engine of these two inductions. Without this development the unit would teach the equation and never show that use, and the reader would not know that the proofs on the spine were a choice.

### Tangents

**normaliser. Why is a $p$-subgroup smaller than its normaliser?** *Tangent; branches from **sylow-conjugate**, at the action of a $p$-subgroup on cosets.*

- *Purpose.* Let a $p$-subgroup $H$ act on its own cosets. The fixed cosets are those in $N_G(H)$, so $[N_G(H) : H] \equiv [G : H] \pmod p$ (third reading). If $p$ divides the index, the normaliser is strictly larger. In a $p$-group that is "normalisers grow"; in any finite group it gives a chain of $p$-subgroups up to one of index prime to $p$, a second proof of existence that counts fixed points and pays for it with Cauchy's theorem in a quotient.
- *Assumes.* `apply` on `grp.actions.cosets-fixed-by-a-subgroup` and `grp.actions.fixed-point-congruence`; `state` on `grp.actions.cauchy`; `apply` on `grp.homs.correspondence` for the last step.
- *Leaves the reader able to.* `state` and `reconstruct` `grp.actions.p-subgroup-normaliser-congruence`; `apply` `grp.pgroups.normalisers-grow`; `explain` how `grp.sylow.existence.proof-maximal-subgroup-index` differs from Wielandt's proof in what it assumes.
- *Why it belongs.* It is the proof of existence the ticket expected on the spine, kept where its prerequisites can be met.

**numbers. What does a group action prove about whole numbers?** *Tangent; branches from **cauchy**, at the rotation of tuples.*

- *Purpose.* The third reading with nothing to find: rotate the words of length $p$ over $a$ letters and get $a^p \equiv a$; rotate the columns of a $p \times a$ array and get $\binom{pa}{pb} \equiv \binom{a}{b}$; let a cyclic group translate its subsets and get $\binom{p^n m}{p^n} \equiv m$, the number **sylow-exists** needs; conjugate the $p$-cycles of $S_p$ and get Wilson's theorem.
- *Assumes.* `apply` on `grp.actions.fixed-point-congruence`; `state` on W03.
- *Leaves the reader able to.* `reconstruct` `grp.actions.lucas-congruence.proof-rotate-the-columns`; `apply` `grp.sylow.binomial-congruence`; `recognise` a congruence modulo $p$ as a count of fixed points.
- *Why it belongs.* It supplies the one arithmetic fact the spine borrows, by the spine's own method, and shows the method working where nothing is hidden.

**other-moduli. What is left of the congruence when the group is not a $p$-group?** *Tangent; branches from **congruence**, at the first broken hypothesis.*

- *Purpose.* The divisibility statement with any $k$ dividing every non-trivial orbit size; the smallest prime $p$ dividing $|G|$, below which no non-trivial orbit can be, so that a normal subgroup of order $p$ is central and a subgroup of index $p$ is normal; and the failures: no common fixed point need not give an element without fixed points.
- *Assumes.* `apply` on `grp.actions.fixed-points-divisibility`; `explain` on `grp.actions.false-congruence-for-any-group`.
- *Leaves the reader able to.* `apply` `grp.actions.normal-of-smallest-prime-order-is-central` and `grp.actions.smallest-prime-index`; `explain` what replaces "every orbit size is a power of $p$" in each.
- *Why it belongs.* It shows which part of the $p$-group hypothesis the count used, by keeping only that part.

## 3. The partial order

### Edges

| From | To | Reason |
|---|---|---|
| equation | classes | The class equation is the orbit equation for conjugation. |
| equation | congruence | The congruence is the orbit equation with every non-trivial term a multiple of $p$. |
| congruence | centre | The centre is the fixed set of a $p$-group acting on itself. |
| classes | centre | The second proof reads the class equation; the two are compared. |
| congruence | cauchy | The count of fixed tuples is the congruence for a group of order $p$. |
| equation | sylow-exists | Needs the orbit of size prime to $p$ (W01), and not the congruence. |
| cauchy | sylow-exists | Optional. Existence generalises Cauchy's theorem, and the building of a set is learned there. |
| sylow-exists | sylow-conjugate | The cosets acted on are those of a subgroup of order $p^n$. |
| congruence | sylow-conjugate | Two fixed-point counts. |
| classes | induction | The induction reads the class equation. |
| cauchy | induction | Compares its proof with the one on the spine. |
| sylow-exists | induction | The same, for existence. |
| sylow-conjugate | normaliser | Branches from the action on cosets. |
| cauchy | normaliser | The chain of $p$-subgroups uses Cauchy's theorem in a quotient. |
| cauchy | numbers | Branches from the rotation of tuples. |
| numbers | sylow-exists | Optional. Supplies the binomial congruence, which **sylow-exists** may also quote. |
| congruence | other-moduli | Branches from the first broken hypothesis. |

From outside the unit: **equation** needs *orbit* of uniform fibres (orbit and stabiliser, orbits partition); **sylow-conjugate** needs the product formula from *hk-size* of uniform fibres and two facts about the action on cosets; **induction** and **normaliser** need quotient groups and the correspondence theorem.

### Diagram

Solid boxes and thick arrows are the spine. Rounded boxes are tangents; a double border marks the development that exists only for a connection. Dotted arrows leave the spine or are optional.

```mermaid
flowchart TD
    classDef spine fill:#1f3a5f,stroke:#1f3a5f,color:#ffffff;
    classDef tangent fill:#ffffff,stroke:#6b7280,color:#111827,stroke-dasharray: 4 3;
    classDef conn fill:#f3f4f6,stroke:#6b7280,color:#111827;

    E["equation<br/>What does the size of a set say about its orbits?"]:::spine
    K["classes<br/>What does a group learn by conjugating itself?"]:::spine
    C["congruence<br/>Why does a p-group fix |X| points modulo p?"]:::spine
    Z["centre<br/>Why must a p-group have a centre?"]:::spine
    Y["cauchy<br/>Why an element of order p?"]:::spine
    S["sylow-exists<br/>Why a subgroup of the full power of p?"]:::spine
    T["sylow-conjugate<br/>Why conjugate, and how many?"]:::spine

    I(["induction<br/>What does the class equation prove that the congruence does not?"]):::conn

    N("normaliser<br/>Why is a p-subgroup smaller than its normaliser?"):::tangent
    A("numbers<br/>What does an action prove about whole numbers?"):::tangent
    M("other-moduli<br/>What is left without a p-group?"):::tangent

    E ==> K
    E ==> C
    C ==> Z
    K ==> Z
    C ==> Y
    E ==> S
    S ==> T
    C ==> T

    Y -.-> S
    K -.-> I
    Y -.-> I
    S -.-> I
    T -.-> N
    Y -.-> N
    Y -.-> A
    A -.-> S
    C -.-> M
```

### What the spine gives, and what each tangent adds

A reader who takes only the spine gets one sum and four ways to read it modulo $p$, and can say for each of five theorems which group acts on which set, what a fixed point or a small orbit is, and which side of the congruence was known beforehand. That reader can prove Cauchy's theorem, the centre theorem and all three Sylow theorems with actions, Lagrange's theorem and the product formula, and without a quotient group.

- **induction** adds the other use of the class equation, as the engine of an induction, and the reason the abelian case of Cauchy's theorem is often proved first.
- **normaliser** adds the congruence for normalisers, the growth of normalisers in a $p$-group, and a proof of existence that climbs one factor of $p$ at a time.
- **numbers** adds the arithmetic the spine borrows, and Fermat's, Lucas's and Wilson's congruences as counts of fixed points.
- **other-moduli** adds what the count still gives for a group that is not a $p$-group, by way of its smallest prime.

## 4. The interconnections to be told at level 2

Each is a statement to be made to the reader, with the place it would be told. None is a development.

1. **One congruence, read three ways.** Size known, fixed point found (**sylow-conjugate**); one fixed point known, more found (**centre**, **cauchy**); fixed points known, size found ($n_p \equiv 1$ in **sylow-conjugate**, **normaliser**, **numbers**). Stated in **congruence**, cited by name at the corresponding line of each later development, and gathered in a closing retrospect. Needs W04.
2. **The set is given, then chosen, then built.** In **classes** and **centre** the group acts on itself; in **sylow-conjugate** it acts on cosets and on subgroups that were already there; in **cauchy** and **sylow-exists** the set is made for the theorem (tuples with product $e$, subsets of size $p^n$). Told at the opening of **cauchy**, pointing back to **centre** and forward to **sylow-exists**.
3. **The acting group is not always the group of the theorem.** $G$ in **classes** and **centre**; a group of order $p$ that is no subgroup of $G$ in **cauchy**; all of $G$, which is no $p$-group, in **sylow-exists**; a $p$-subgroup in **sylow-conjugate**. Told where **sylow-exists** turns to **sylow-conjugate**.
4. **Two proofs that are one, and two that are not.** The class-equation proof and the fixed-point proof of the centre theorem are the same count (`grp.pgroups.centre-nontrivial.proof-fixed-points-of-conjugation.comparison`). The rotation proof and the class-equation proof of Cauchy's theorem are different ideas (`grp.actions.cauchy.proof-stabiliser-of-a-subset-of-prime-power-size.comparison`). Told in **induction**, with a pointer from **centre**.
5. **A circle to avoid.** The congruence has a second proof that peels off a central subgroup of order $p$ (`grp.actions.fixed-point-congruence.proof-one-central-step-at-a-time`), which uses the centre theorem; the centre theorem's fixed-point proof uses the congruence. The spine proves the congruence from the orbit equation and the centre from the congruence. Told in **centre**, in one sentence, and in the remarks of the edited proof.
6. **Existence generalises Cauchy, and one proof serves both.** Translating subsets of size $p^k$ gives a subgroup of order $p^k$ for every $k \le n$; at $k = 1$ it is a third proof of Cauchy's theorem (`grp.actions.cauchy.proof-stabiliser-of-a-subset-of-prime-power-size`). Told at the end of **sylow-exists**.
7. **Fixed by each element, fixed by the group.** *burnside* of uniform fibres adds up $|\mathrm{Fix}(g)|$ over the group and gets the number of orbits; this unit keeps $X^G$, the points fixed by all of $G$ at once, and gets a residue. Each element having a fixed point does not give a common one, and no common one does not give an element with none. Told in **congruence**, pointing to `dev.grp.actions.burnside.counting-orbits`.
8. **Where the count stops being uniform, again.** Uniform fibres ends with orbits of unequal size and a sum in place of a quotient (*double*, *burnside*). This unit begins there: it asks what the unequal sizes still have in common, and the answer is a divisor. Told at the opening of **equation**.
9. **What the spine never needed.** No quotient group, no homomorphism theorem, no induction on the order of the group. Told in the closing retrospect, and it is the reason **induction** and **normaliser** are off the spine.

## 5. The level-0 commission

### How the lists were made

- Every atom file at the base commit was loaded (21,669) into one index of ID, kind, title, body, targets and relations, and searched by ID and by body with regular expressions. The sources `lessons/groups/actions/06`, `08` and `09`, `pgroups/01`, `03` and `05`, `sylow/01` to `03`, the cluster `fixed-points`, and the atoms written for the first inquiry's second commission were listed whole (problems and solutions excluded) and read by first line with a pattern check. No subagent was used: the searching and the classification are one session's.
- The pattern check has two grades. *Strong* flags were taken as defects without reading: "Proof A" to "Proof D", "Exercise n", "Problem n", "this lesson", "next lesson", "previous lesson", "the pair", "Case n of", "(F1)" to "(F4)". *Weak* flags ("above", "below", "part n", "the lemma", "statement n", "item n") were printed with forty characters of context and read. A reference of the form "statement 2 of `[[atom]]`" was not counted as a defect where the atom is linked, though it will break when that atom is divided, and the edit that divides it must follow its citations.
- **"Usable as it stands" means only what it meant in the model:** the body can be shown in a development today without rewording, it is one thing, and it is filed under the right kind. It does not mean contract form. Of the atoms listed here only `grp.actions.orbit-equation`, `grp.actions.sum-of-stabilisers-on-an-orbit` with its proof, `tech.sum-over-orbits` and `tech.reduce-an-additive-identity-to-one-orbit` have a `title`, and six proofs record steps. The backfill of titles, gists and steps applies to nearly every atom and is not counted as an edit. Stage 2 will make it for every atom a spine development shows, usable or not.
- **Opened and read in full** (the whole body): `grp.actions.class-equation`, `grp.actions.class-equation.proof-orbit-equation-for-conjugation`, `grp.actions.orbit-equation`, `grp.actions.orbit-equation.proof-sum-over-orbits`, `grp.actions.sum-of-stabilisers-on-an-orbit`, `tech.sum-over-orbits`, `tech.class-equation`, `tech.count-fixed-points-mod-p`, `grp.actions.fixed-points`, `grp.actions.fixed-points-divisibility`, `grp.actions.fixed-point-congruence`, `grp.actions.fixed-point-congruence.proof-orbit-sizes-are-powers-of-p`, `grp.actions.p-group-fixed-point-congruence`, `grp.actions.p-group-fixed-point-count-congruence`, `grp.actions.fixed-point-exists`, `grp.actions.fixed-point-exists.proof-read-the-congruence`, `grp.actions.false-congruence-for-any-group` and its witness, `grp.actions.false-congruence-modulo-group-order.witness`, `grp.actions.false-elementwise-fixed-points-give-common-one.witness`, `grp.actions.eg-centre-of-a-p-group`, `grp.actions.eg-scalars-on-vectors`, `grp.actions.cauchy`, `grp.actions.solutions-of-x-to-the-p`, `grp.pgroups.p-group`, `grp.pgroups.centre-nontrivial`, `grp.pgroups.centre-nontrivial.proof-fixed-points-of-conjugation`, `grp.sylow.sylow-subgroup`, `grp.sylow.existence`, `grp.sylow.existence.proof-wielandt-subsets`, `grp.sylow.conjugacy`, `grp.sylow.conjugacy.proof-fixed-coset`, `grp.sylow.containment`, `grp.sylow.containment.proof-fixed-coset`, `grp.sylow.counting`, `grp.sylow.counting.proof-fixed-cosets-of-the-sylow`, `grp.sylow.stabiliser-of-a-subset`, `grp.sylow.binomial-congruence`, `grp.sylow.first-facts`, `grp.sylow.maximal-has-full-order`, `grp.sylow.normaliser-p-elements`, `grp.sylow.product-with-normal-p-subgroup`, `grp.actions.p-subgroup-normaliser-congruence`, `grp.actions.cosets-fixed-by-a-subgroup`, `grp.actions.stabiliser-of-subset-under-translation`, `grp.actions.lucas-congruence`, `grp.actions.class-size-is-centraliser-index`, `grp.cosets.class-size-is-index`, `grp.actions.conjugacy-class`, `grp.fixed.sylow` with its proof, `grp.fixed.all`, `grp.fixed.centre`, `tech.cyclic-shift-on-tuples`, `tech.build-a-set-to-act-on`, `tech.interpret-the-fixed-points`, `tech.act-on-subsets-of-fixed-size`, `tech.count-fixed-points-mod-p.eg-fixed-coset-of-a-sylow`.
- **Opened in part** (the first 900 to 2,500 characters): `grp.actions.cauchy.proof-rotate-tuples-with-product-e`, `grp.actions.fixed-point-congruence.proof-one-central-step-at-a-time` and its comparison, `grp.actions.p-group-fixed-point-congruence.proof-pass-to-the-quotient-by-the-kernel`, `grp.sylow.counting.proof-orbit-stabiliser-on-sylows`, `grp.sylow.conjugacy.proof-fixed-point-among-conjugates`, `grp.sylow.normaliser-p-elements.proof-absorb-then-cauchy`, `grp.sylow.existence.proof-maximal-subgroup-index`, `grp.sylow.sylow-theorems`, `grp.sylow.binomial-congruence.proof-count-in-a-cyclic-group`, `grp.actions.number-of-conjugates`, `grp.actions.pair-triangle-colourings-and-square-conjugation`, `grp.actions.cauchy.proof-stabiliser-of-a-subset-of-prime-power-size.comparison`, `grp.pgroups.centre-nontrivial.proof-fixed-points-of-conjugation.comparison`.
- **A sample of the usable lists, opened in full after the lists were drawn** to test the label: fourteen drawn at random from the union of the usable lists as first drafted. Twelve held: `grp.actions.class-equation.proof-orbit-equation-for-conjugation`, `grp.actions.false-solutions-of-x-to-the-p-form-a-subgroup`, `grp.actions.smallest-prime-index`, `grp.actions.stabiliser-of-subset-under-translation.proof-free-action-of-the-stabiliser.comparison`, `grp.sylow.conjugacy`, `grp.sylow.false-element-of-full-p-power-order`, `tech.act-on-subsets-of-fixed-size`, `grp.actions.conjugation-action-properties`, `grp.actions.number-of-conjugates.proof-orbit-stabiliser-on-subgroups`, `grp.actions.count-of-elements-of-order-p`, `grp.sylow.prime-power-subgroups`, `grp.actions.p-subgroup-normaliser-congruence`. Two did not: `grp.actions.stabiliser-of-subset-under-translation.proof-free-action-of-the-stabiliser` proves a statement other than the one its ID names, and `grp.cosets.conjugate-subgroup` is a theorem in four numbered parts. Both were moved to the edit lists, and following them moved three more (`grp.actions.coset-action`, `grp.actions.conjugation-on-subgroups` and its proof). Two failures in fourteen is the best estimate this map has of how many of the unread usable atoms will not hold. A second pass over the weak flags of every usable atom moved five more between lists (three witnesses whose "below" was arithmetic, into usable; `grp.pgroups.false-centre-of-order-p.witness` and `grp.actions.normal-of-smallest-prime-order-is-central`, out).
- Everything else in the usable lists was judged by kind, first line and the pattern check alone.
- Problems were not surveyed. The pools are `x.grp.actions.class-equation.*` (16), `x.grp.actions.fixed-point-congruence.*` (16), `x.grp.actions.cauchy.*` (23), `x.grp.pgroups.centre.*` (17), `x.grp.pgroups.normal-meets-centre.*` (18), `x.grp.pgroups.normalisers-grow.*` (17), `x.grp.sylow.sylow-subgroups.*` (19), `x.grp.sylow.existence.*` (20) and `x.grp.sylow.conjugacy-and-counting.*` (19). Several edit entries below exist because an atom points into these pools by number.
- Atoms of the first inquiry that this one assumes (`grp.actions.orbits-partition`, `grp.actions.orbit-stabiliser-index`, `grp.actions.orbit-stabiliser-finite-count`, `grp.actions.orbit-size-divides-group-order`, `grp.cosets.lagrange`, `grp.cosets.product-formula`, `grp.cosets.product-is-subgroup`) are named under "Assumes" and are not listed again here. They are that inquiry's to edit.

### equation

**Usable as they stand (13).** `grp.actions.fixed-points`, `grp.actions.orbit-equation`, `grp.actions.orbit-equation.proof-sum-over-orbits`, `grp.actions.orbit-representatives`, `grp.actions.fixed-points-divisibility`, `grp.actions.fixed-points-divisibility.proof-orbit-equation`, `grp.actions.sum-of-stabilisers-on-an-orbit`, `grp.actions.sum-of-stabilisers-on-an-orbit.proof-equal-stabiliser-orders`, `grp.actions.eg-scalars-on-vectors`, `grp.actions.false-all-orbits-same-size`, `grp.actions.false-all-orbits-same-size.witness`, `tech.sum-over-orbits`, `tech.reduce-an-additive-identity-to-one-orbit`.

**To edit (2).**

- `grp.actions.stabiliser-fixed-point`. Duplicate: a one-sentence second definition of a fixed point, with no relation to `grp.actions.fixed-points`. Make it point there, by the rule for a definition whose content has moved.
- `tech.orbit-sizes-divide-the-order`. One sentence, no `grain`, and listed as confusable with `tech.sum-over-orbits` and `tech.count-fixed-points-mod-p` without saying how they differ.

**To write (1).** W01

### classes

**Usable as they stand (19).** `grp.actions.class-equation.proof-orbit-equation-for-conjugation`, `grp.actions.class-size-is-centraliser-index`, `grp.actions.class-size-finite-order`, `grp.actions.class-size-finite-order.proof-count-cosets-by-lagrange`, `grp.actions.class-size-finite-order.proof-count-the-conjugation-orbit`, `grp.actions.conjugacy-class-properties`, `grp.actions.conjugation-action-properties`, `grp.actions.conjugacy-class.proof-orbits-of-conjugation`, `grp.actions.conjugation-action.proof-check-the-axioms`, `grp.actions.normal-subgroup-is-union-of-classes`, `grp.actions.normal-subgroup-is-union-of-classes.proof-closed-under-conjugation`, `grp.actions.false-any-sum-of-divisors-is-a-class-equation`, `grp.actions.false-any-sum-of-divisors-is-a-class-equation.witness`, `grp.actions.false-class-equation-determines-group`, `grp.actions.false-number-of-classes-divides-order`, `grp.actions.false-same-order-means-conjugate`, `grp.actions.false-same-order-means-conjugate.witness`, `grp.pgroups.eg-two-primes-centreless`, `tech.act-by-conjugation-on-elements`.

**To edit (15).**

- `grp.actions.class-equation`. Positional ("This lesson uses both"), and two forms of the equation in one body with a worked case of $D_4$ between them. Keep the statement; set the second form as a part.
- `grp.actions.conjugacy-class`, `grp.actions.conjugation-action`, `grp.cosets.centraliser`. Bundled: each is headed "Definition and proposition". The propositions of the first two already stand alone as `grp.actions.conjugacy-class-properties` and `grp.actions.conjugation-action-properties`, and other atoms cite "item 3 of" the bundled definition.
- `grp.cosets.class-size-is-index`. Duplicate of `grp.actions.class-size-is-centraliser-index`, letter for letter but for the name of the element. The two are related as `equivalent-to`; one should become the statement and the other point to it.
- `grp.actions.class-size-is-centraliser-index.proof-orbit-stabiliser-for-conjugation`, `grp.actions.class-size-is-centraliser-index.proof-cosets-of-the-centraliser-directly`, `grp.actions.class-size-is-centraliser-index.proof-cosets-of-the-centraliser-directly.comparison`, `grp.actions.eg-class-equation-of-a4`, `grp.actions.false-class-equation-determines-group.witness`, `grp.actions.false-number-of-classes-divides-order.witness`. Positional references: "Proof A", "Proof B", "the lemma", "the pair", "Exercise 1", "above".
- `grp.classification.false-class-equation-complete`, `grp.zoo.false-class-equation-determines-the-group`. Duplicates: the claim refuted by `grp.actions.false-class-equation-determines-group`, stated twice more in other clusters with no relation among the three.
- `grp.actions.pair-s3-and-d4-under-conjugation`. Wrong kind: a guided activity in two cases, filed as a comparison.
- `tech.class-equation`. One sentence, no `grain`; its instances are three proofs and four problems, the two inductive proofs that **induction** treats are not among them, and it names neither `grp.actions.class-equation` nor the orbit equation it is a case of.

**To write (0).** None found.

### congruence

**Usable as they stand (11).** `grp.actions.fixed-point-exists`, `grp.actions.fixed-point-exists.proof-read-the-congruence`, `grp.actions.false-congruence-for-any-group`, `grp.actions.false-congruence-for-any-group.witness`, `grp.actions.false-congruence-modulo-group-order`, `grp.actions.false-congruence-modulo-group-order.witness`, `grp.actions.false-elementwise-fixed-points-give-common-one`, `grp.actions.false-elementwise-fixed-points-give-common-one.witness`, `grp.actions.p-group-fixed-point-congruence.proof-pass-to-the-quotient-by-the-kernel`, `grp.pgroups.p-group`, `tech.count-fixed-points-mod-p.eg-three-pairings`.

**To edit (14).**

- `grp.actions.fixed-point-congruence`, `grp.actions.p-group-fixed-point-count-congruence`, `grp.actions.p-group-fixed-point-congruence`. One congruence in three statements. The first bundles "every orbit has size $p^t$" with the congruence and explains its own hypotheses in a closing paragraph; the second is the congruence alone in one line, written so that a proof could target it; the third is the form for a $p$-group that need not be finite. Proposed: the first keeps its ID and states the congruence for a group of order $p^n$, with the orbit sizes as a named part; the second points to it; the third stays as the generalisation it already claims to be. Nineteen atoms on these lists cite the first in their bodies, one of them as "statement 1 of", and must be read after the change.
- `grp.actions.fixed-point-congruence.proof-orbit-sizes-are-powers-of-p`. Positional ("Proof A"), headed by statement number.
- `grp.actions.fixed-point-congruence.proof-one-central-step-at-a-time`. Positional ("Proof B of statement 2"). Its ID sits under one statement and its `proves` names another. It uses `grp.pgroups.centre-nontrivial`, and its remarks should say that the centre theorem must then be proved without the congruence (interconnection 5).
- `grp.actions.fixed-point-congruence.proof-one-central-step-at-a-time.comparison`. Positional: "Proof A", "Proof B", "Exercise 8", "Exercise 11".
- `tech.count-fixed-points-mod-p`. One sentence, no `grain`; its instances are six statements and no proof; it does not separate the three readings.
- `tech.count-fixed-points-mod-p.false-any-prime-divisor`, `tech.count-fixed-points-mod-p.false-any-prime-divisor.witness`, `grp.fixed.even`, `grp.fixed.even.witness`. Duplicates of `grp.actions.false-congruence-for-any-group` and its witness: the same weakened hypothesis, and for `grp.fixed.even` the same witness, $S_3$ on three points. No relation joins them.
- `tech.count-fixed-points-mod-p.false-a-fixed-point-for-free`, `tech.count-fixed-points-mod-p.false-a-fixed-point-for-free.witness`. Positional ("In Problems 1 and 3, and in the instances above"), and the claim is the one `grp.actions.false-elementwise-fixed-points-give-common-one.witness` answers in its last paragraph.
- `grp.actions.pair-triangle-colourings-and-square-conjugation`. Wrong kind: a guided activity in two cases, filed as a comparison. Its two cases are the opening examples the development wants.

**To write (1).** W04

### centre

**Usable as they stand (8).** `grp.pgroups.normal-meets-centre.proof-fixed-points-of-conjugation`, `grp.pgroups.false-infinite-p-group-has-centre`, `grp.pgroups.eg-two-primes-centreless`, `grp.pgroups.class-sizes-powers-of-p`, `grp.pgroups.false-prime-power-class-sizes`, `grp.pgroups.false-prime-power-class-sizes.witness`, `tech.interpret-the-fixed-points`, `tech.act-by-conjugation-on-elements`.

**To edit (17).**

- `grp.pgroups.centre-nontrivial`. Positional: "The section 'Examples and false neighbours' drops each in turn." Replace with the three atoms that do it.
- `grp.pgroups.centre-nontrivial.proof-class-equation`, `grp.pgroups.centre-nontrivial.proof-fixed-points-of-conjugation`, `grp.pgroups.centre-nontrivial.proof-fixed-points-of-conjugation.comparison`, `grp.pgroups.centre-nontrivial.proof-induct-through-a-maximal-subgroup`. Positional: "Proof A", "Proof B", "Proof C", "As in Proof A", "Exercise 9", "this lesson", "below".
- `grp.actions.eg-centre-of-a-p-group`, `grp.fixed.centre`. Duplicates and wrong kind: each is a full proof of `grp.pgroups.centre-nontrivial`, filed as an example, the first ending in a square. The first is `grp.pgroups.centre-nontrivial.proof-class-equation` again and the second is the fixed-point proof again, in Unicode notation.
- `grp.pgroups.normal-meets-centre`, `grp.pgroups.normal-meets-centre.proof-union-of-classes`, `grp.pgroups.false-infinite-p-group-has-centre.witness`, `grp.pgroups.class-sizes-powers-of-p.proof-centraliser-index`, `grp.pgroups.eg-heisenberg-class-equation`, `grp.pgroups.eg-infinite-p-groups`, `grp.pgroups.false-centre-of-order-p`, `grp.pgroups.false-centre-of-order-p.witness`, `tech.count-fixed-points-mod-p.eg-normal-subgroup-meets-centre`. Positional references: "the false statements below", "Proof A", "Proof B", "above", "Case 2 of the pair", "Exercise 14", "Problem 1".
- `grp.pgroups.pair-dihedral-and-heisenberg`. Wrong kind: a guided activity, filed as a comparison.

**To write (1).** W04

### cauchy

**Usable as they stand (17).** `grp.actions.solutions-of-x-to-the-p`, `grp.actions.count-of-elements-of-order-p`, `grp.actions.count-of-elements-of-order-p.proof-partition-by-generated-subgroup`, `grp.actions.eg-elements-of-order-p-in-small-groups`, `grp.actions.eg-order-six`, `grp.actions.false-element-of-every-divisor-order`, `grp.actions.false-elements-of-order-d-congruence`, `grp.actions.false-elements-of-order-d-congruence.witness`, `grp.actions.false-solutions-of-x-to-the-p-form-a-subgroup`, `grp.actions.false-solutions-of-x-to-the-p-form-a-subgroup.witness`, `grp.actions.prime-power-order-by-elements.proof-lagrange-one-way-cauchy-the-other`, `grp.foundations.even-order-has-involution`, `grp.foundations.even-order-has-involution.proof-pair-each-element-with-its-inverse`, `tech.cyclic-shift-on-tuples`, `tech.build-a-set-to-act-on`, `tech.pair-off-with-an-involution`, `tech.let-the-group-act`.

**To edit (14).**

- `grp.actions.cauchy`. Positional: "Exercise 22 looks at infinite groups."
- `grp.actions.cauchy.proof-rotate-tuples-with-product-e`. Positional ("Proof A"). It carries the whole construction of the set of tuples inside it; once W03 exists, its first three paragraphs cite W03 and keep their prose.
- `grp.actions.solutions-of-x-to-the-p.proof-read-off-the-fixed-tuples`. Positional ("Proof A", "Exercise 23", "this lesson"): it continues another atom's proof from the middle and cannot be shown without it. To cite W03.
- `grp.actions.cauchy.proof-stabiliser-of-a-subset-of-prime-power-size.comparison`. Positional ("Proof A", "Proof B", "Proof C", "Exercise 21"). It compares three proofs and is filed under one of them.
- `grp.actions.eg-rotation-proof-in-s3`, `grp.actions.eg-p-equals-two-by-inverses`, `grp.actions.false-element-of-every-divisor-order.witness`, `grp.actions.false-unique-subgroup-of-order-p`, `grp.actions.false-unique-subgroup-of-order-p.witness`, `grp.actions.prime-power-order-by-elements`. Positional references: "Proof A", "this lesson", "the lemma", "Exercise 16", "Exercise 22".
- `grp.pgroups.p-group-iff-prime-power-order`, `grp.pgroups.p-group-iff-prime-power-order.proof-lagrange-and-cauchy`. Duplicates of `grp.actions.prime-power-order-by-elements` and its proof, with "Proof A" and "Proof B" in the statement itself.
- `grp.actions.pair-element-orders-in-s3-and-a4`. Wrong kind: a guided activity, filed as a comparison; "this lesson", "below".
- `grp.foundations.even-order-has-involution.proof-pair-x-with-ax`. Positional ("Proof B").

**To write (2).** W03, W04

### sylow-exists

**Usable as they stand (18).** `grp.sylow.existence`, `grp.sylow.binomial-congruence`, `grp.actions.stabiliser-of-subset-under-translation`, `grp.actions.stabiliser-of-subset-under-translation.proof-union-of-cosets`, `grp.actions.stabiliser-of-subset-under-translation.proof-free-action-of-the-stabiliser.comparison`, `grp.actions.induced-actions`, `grp.actions.induced-actions.proof-compose-the-induced-permutations`, `grp.actions.false-stabiliser-of-a-subset-has-its-size`, `grp.actions.false-stabiliser-of-a-subset-has-its-size.witness`, `grp.actions.false-conjugation-stabiliser-divides-size`, `grp.actions.false-conjugation-stabiliser-divides-size.witness`, `grp.sylow.false-element-of-full-p-power-order`, `grp.sylow.false-stabilised-subset-is-a-subgroup`, `grp.sylow.false-prime-power-in-place-of-prime`, `grp.sylow.false-maximal-means-largest`, `grp.sylow.false-element-of-full-p-power-order.witness`, `grp.sylow.false-prime-power-in-place-of-prime.witness`, `tech.act-on-subsets-of-fixed-size`.

**To edit (21).**

- `grp.sylow.sylow-subgroup`. Bundled and positional: two formulations, the notation $\mathrm{Syl}_p(G)$ and $n_p$, a paragraph on which theorem identifies the formulations ("In this lesson", "the lesson on conjugacy and counting"), and "three remarks used throughout". Proposed division: the definition (maximal $p$-subgroup, with the notation); the three remarks as a statement of their own.
- `grp.sylow.first-facts`. Positional ("the theorem of the next lesson"), and a clash of labels: its parts are (a) to (d) here and are cited across the cluster as (F1) to (F4).
- `grp.sylow.existence.proof-wielandt-subsets`. Positional ("Proof A", "the lemma", "part 2", "part 3 of the lemma"); a paragraph follows the square without a `remarks` part. Its third sentence is W01 and should cite it.
- `grp.sylow.stabiliser-of-a-subset`, `grp.sylow.stabiliser-of-a-subset.proof-free-on-the-subset`, `grp.actions.translation-stabiliser-size-divides-subset-size`, `grp.actions.stabiliser-of-subset-under-translation.proof-free-action-of-the-stabiliser`. Duplicates: one lemma in three statements. Parts 1 and 2 of the first are `grp.actions.stabiliser-of-subset-under-translation`, with no relation between the two; the third is part 3 of that statement again in one line; and the last, a proof whose ID sits under the three-part statement, has the one-line statement as its `proves`. Only part 3 of `grp.sylow.stabiliser-of-a-subset` (when the stabiliser has the size of the subset) is new; it should stand as its own statement and cite the others.
- `grp.actions.action-on-subsets`. Bundled: "Definition and proposition".
- `grp.sylow.binomial-congruence.proof-count-in-a-cyclic-group`, `grp.sylow.binomial-congruence.proof-freshman-power`, `grp.sylow.binomial-congruence.proof-freshman-power.comparison`, `grp.sylow.existence.proof-embed-in-gl.comparison`, `grp.sylow.eg-subsets-of-s4`, `grp.sylow.false-one-orbit-of-size-prime-to-p`, `grp.sylow.false-one-orbit-of-size-prime-to-p.witness`, `grp.sylow.false-stabilised-subset-is-a-subgroup.witness`, `grp.sylow.false-maximal-means-largest.witness`, `grp.actions.eg-subset-proof-on-s3`, `grp.actions.cauchy.proof-stabiliser-of-a-subset-of-prime-power-size`. Positional references: "Proof A", "Proof B", "Proof C", "part 2", "part 3", "the lemma", "Exercise 2", "Exercise 15", "Exercise 17", "Exercise 18", "Exercise 19", "the pair", "below", "above", "this lesson".
- `grp.sylow.binomial-full-prime-power-mod-prime`. Duplicate: the case $k = n$ of `grp.sylow.binomial-congruence`, which states that case itself, and the consequence drawn in `grp.actions.lucas-congruence`. One number, $\binom{p^n m}{p^n} \bmod p$, in three statements with one relation among them.
- `grp.sylow.pair-subsets-of-s3-and-c6`. Wrong kind: a guided activity, filed as a comparison.

**To write (1).** W01

### sylow-conjugate

**Usable as they stand (17).** `grp.sylow.conjugacy`, `grp.sylow.normal-iff-unique`, `grp.sylow.normal-iff-unique.proof-absorb-into-the-normal-one`, `grp.sylow.product-with-normal-p-subgroup`, `grp.sylow.false-conjugate-count-of-any-p-subgroup`, `grp.sylow.false-same-order-means-conjugate`, `grp.sylow.false-every-allowed-count-occurs`, `grp.sylow.false-every-allowed-count-occurs.witness`, `grp.actions.cosets-fixed-by-a-subgroup`, `grp.actions.cosets-fixed-by-a-subgroup.proof-unwind-the-fixing-condition`, `grp.actions.number-of-conjugates`, `grp.actions.number-of-conjugates.proof-orbit-stabiliser-on-subgroups`, `grp.cosets.normaliser`, `grp.fixed.all`, `tech.count-fixed-points-mod-p.eg-fixed-coset-of-a-sylow`, `tech.act-by-conjugation-on-subgroups`, `tech.restrict-the-action-to-a-subgroup`.

**To edit (37).**

- `grp.sylow.conjugacy.proof-fixed-coset`. Positional ("Proof B", "the previous lesson"). It proves more than its target and labels the surplus $(\ast)$: every $p$-subgroup lies in a conjugate of a subgroup of order $p^n$. That is W02; the proof should cite it and keep its last paragraph.
- `grp.sylow.counting`. Bundled: three parts with different hypotheses ("Part 2 does not need the conjugacy theorem; parts 1 and 3 do") and a forward reference ("the next theorem"). Proposed division: $n_p = [G : N_G(S)]$ and $n_p \mid m$ as one statement; $n_p \equiv 1 \pmod p$ as another.
- `grp.sylow.normaliser-p-elements`. Bundled: four parts. Part 1 (a $p$-subgroup that normalises a maximal $p$-subgroup lies in it) needs only the product formula and is all that conjugacy and the congruence for $n_p$ use. Parts 2 to 4 need Cauchy's theorem in a quotient. Divide along that line, so that the spine can cite part 1 without assuming quotient groups.
- `grp.sylow.normaliser-p-elements.proof-absorb-then-cauchy`, `grp.sylow.normaliser-p-elements.proof-no-p-part-in-the-quotient`, `grp.sylow.normaliser-p-elements.proof-no-p-part-in-the-quotient.comparison`. Follow the division; "Proof A", "Proof B", "Part 1" to "Part 4", "Exercise 19".
- `grp.fixed.sylow`, `grp.fixed.sylow.proof`. Duplicate of the congruence in `grp.sylow.counting`; Unicode notation; "The normaliser lemma" with no link. After the division of `grp.sylow.counting` it should point to the new statement.
- `grp.sylow.sylow-theorems`, `grp.sylow.sylow-theorems.proof-assemble`. A collected statement of four parts with a table of what each "rests on, in this lesson's order of proof"; "Proof A", "above", "the lemma", "previous lesson". The table is an explanation and wants its own atom.
- `grp.sylow.conjugacy.proof-fixed-point-among-conjugates`, `grp.sylow.conjugacy.proof-fixed-coset.comparison`, `grp.sylow.containment`, `grp.sylow.containment.proof-fixed-coset`, `grp.sylow.containment.proof-enlarge-then-conjugate`, `grp.sylow.containment.proof-fixed-coset.comparison`, `grp.sylow.counting.proof-orbit-stabiliser-on-sylows`, `grp.sylow.counting.proof-fixed-cosets-of-the-sylow`, `grp.sylow.counting.proof-fixed-cosets-of-the-sylow.comparison`, `grp.sylow.maximal-has-full-order`, `grp.sylow.maximal-has-full-order.proof-index-factorisation`, `grp.sylow.maximal-has-full-order.proof-conjugate-to-one-of-full-order`, `grp.sylow.maximal-has-full-order.proof-conjugate-to-one-of-full-order.comparison`, `grp.sylow.normal-iff-unique.proof-conjugacy`, `grp.sylow.product-with-normal-p-subgroup.proof-product-formula`, `grp.sylow.false-conjugacy-in-infinite-groups`, `grp.sylow.false-conjugacy-in-infinite-groups.witness`, `grp.sylow.false-same-order-means-conjugate.witness`, `grp.sylow.false-conjugate-count-of-any-p-subgroup.witness`, `grp.sylow.eg-sylow-subgroups-of-s4`, `tech.count-fixed-points-mod-p.false-only-itself-is-fixed`, `tech.count-fixed-points-mod-p.false-only-itself-is-fixed.witness`. Positional references: "Proof A", "Proof B", "(F1)", "(F2)", "(F3)", "the lemma", "part 1", "part 3", "below", "above", "the previous lesson", "Exercise 14", "Exercise 19", "Problem 2".
- `grp.sylow.pair-one-sylow-conjugating-the-others`. Wrong kind: a guided activity, filed as a comparison.
- `grp.actions.coset-action`, `grp.actions.conjugation-on-subgroups`, `grp.actions.conjugation-on-subgroups.proof-check-the-action-and-read-off`, `grp.cosets.conjugate-subgroup`. Bundled: statements of five, five and four numbered parts, of which this development uses one each (the action on cosets exists; the stabiliser of a subgroup under conjugation is its normaliser; a conjugate has the same order). They were first listed as usable and were moved after the sample. How they are divided is the subject of issue 583; see section 7, item 10.

**To write (2).** W02, W04

### induction

**Usable as they stand (3).** `grp.sylow.eg-class-equation-steps`, `grp.actions.false-lift-has-order-p`, `grp.actions.class-equation.proof-orbit-equation-for-conjugation`.

**To edit (15).**

- `grp.actions.cauchy-abelian`, `grp.abelian.cauchy-abelian`, `grp.actions.cauchy-abelian.proof-quotient-by-a-cyclic-subgroup`, `grp.abelian.cauchy-abelian.proof-induct-through-a-quotient`, `grp.actions.cauchy-abelian.proof-order-divides-the-product-of-element-orders`, `grp.abelian.cauchy-abelian.proof-product-of-orders`, `grp.actions.cauchy-abelian.proof-order-divides-the-product-of-element-orders.comparison`, `grp.abelian.cauchy-abelian.proof-product-of-orders.comparison`. Duplicates: one theorem, two proofs and one comparison, each present in `actions` and again in `abelian`, with "Proof A" and "Proof B" throughout and no relation between the copies.
- `grp.actions.cauchy.proof-induction-with-the-class-equation`, `grp.sylow.existence.proof-class-equation-induction`, `grp.actions.eg-class-equation-proof-on-small-groups`, `grp.actions.false-lift-has-order-p.witness`, `grp.pgroups.p-group-iff-prime-power-order.proof-minimal-counterexample`, `grp.pgroups.p-group-iff-prime-power-order.proof-minimal-counterexample.comparison`. Positional references: "Proof A", "Proof B", "Exercise 21".
- `tech.class-equation`. As under **classes**.

**To write (0).** None found.

### normaliser

**Usable as they stand (13).** `grp.actions.p-subgroup-normaliser-congruence`, `grp.actions.p-subgroup-normaliser-congruence.proof-fixed-cosets`, `grp.pgroups.normalisers-grow`, `grp.pgroups.normalisers-grow.proof-fixed-cosets`, `grp.actions.cosets-fixed-by-a-subgroup`, `grp.actions.false-conjugate-inside-means-normalises`, `grp.actions.false-conjugate-inside-means-normalises.witness`, `grp.actions.eg-normalisers-in-s4`, `grp.pgroups.eg-normaliser-chain-in-heisenberg`, `grp.pgroups.subgroups-subnormal`, `grp.sylow.prime-power-subgroups`, `tech.count-fixed-points-mod-p.eg-normaliser-grows`, `tech.interpret-the-fixed-points`.

**To edit (11).**

- `grp.pgroups.normalisers-grow.proof-h-acts-on-its-own-cosets`, `grp.pgroups.normalisers-grow.proof-h-acts-on-its-own-cosets.comparison`. Duplicate: the argument of `grp.pgroups.normalisers-grow.proof-fixed-cosets`, as "Proof B"; the comparison speaks of "Proof A", "Proof B" and "Proof C".
- `grp.pgroups.normalisers-grow.proof-centre-induction`, `grp.sylow.existence.proof-maximal-subgroup-index`, `grp.sylow.maximal-has-full-order.proof-index-factorisation`, `grp.sylow.prime-power-subgroups.proof-inside-a-full-p-power-subgroup`, `grp.sylow.prime-power-subgroups.proof-inside-a-full-p-power-subgroup.comparison`, `grp.sylow.prime-power-subgroups.proof-translate-subsets-of-size-p-power`, `grp.pgroups.subgroups-subnormal.proof-climb-inside-the-normaliser`. Positional references: "Proof A", "Proof B", "Exercise 14", "above", "the previous lesson", "the lemma", "part 2", "part 3".
- `grp.pgroups.pair-dihedral-normaliser-chains`. Wrong kind: a guided activity, filed as a comparison.
- `grp.sylow.normaliser-p-elements`. As under **sylow-conjugate**.

**To write (1).** W02

### numbers

**Usable as they stand (5).** `grp.actions.lucas-congruence`, `grp.actions.lucas-congruence.proof-rotate-the-columns`, `grp.sylow.binomial-congruence`, `grp.foundations.wilson-theorem.proof-conjugate-p-cycles`, `tech.cyclic-shift-on-tuples`.

**To edit (9).**

- `grp.actions.fermat-congruence-by-rotating-words`, `grp.actions.fermat-congruence-by-rotating-words.proof-rotate-length-p-words`. One line each in Unicode notation; the statement's ID names a proof method.
- `grp.foundations.wilson-theorem`, `grp.sylow.false-binomial-congruence-for-any-modulus`, `grp.sylow.binomial-congruence.proof-count-in-a-cyclic-group`, `grp.sylow.binomial-congruence.proof-freshman-power`, `grp.sylow.binomial-congruence.proof-freshman-power.comparison`, `grp.sylow.false-binomial-congruence-for-any-modulus.witness`. Positional references: "Proof A", "Proof B", "part 2", "part 3", "the lemma", "Exercise 17".
- `grp.sylow.binomial-full-prime-power-mod-prime`. As under **sylow-exists**.

**To write (1).** W03

### other-moduli

**Usable as they stand (13).** `grp.actions.fixed-points-divisibility`, `grp.actions.fixed-points-divisibility.proof-orbit-equation`, `grp.actions.eg-scalars-on-vectors`, `grp.actions.false-congruence-for-any-group`, `grp.actions.false-congruence-for-any-group.witness`, `grp.actions.smallest-prime-index`, `grp.actions.false-no-common-fixed-point-gives-a-derangement`, `grp.actions.false-no-common-fixed-point-gives-a-derangement.witness`, `grp.actions.false-subgroup-of-smallest-prime-order-is-central`, `grp.actions.false-subgroup-of-smallest-prime-order-is-central.witness`, `grp.actions.false-normal-of-prime-order-is-central`, `tech.use-the-smallest-prime-divisor`, `tech.sum-over-orbits`.

**To edit (7).**

- `grp.actions.normal-of-smallest-prime-order-is-central`, `grp.actions.normal-of-smallest-prime-order-is-central.proof-classes-too-small-to-be-proper`, `grp.actions.normal-of-smallest-prime-order-is-central.proof-map-to-the-automorphism-group`, `grp.actions.normal-of-smallest-prime-order-is-central.proof-map-to-the-automorphism-group.comparison`, `grp.actions.false-normal-of-prime-order-is-central.witness`. Positional references: "the two false statements at the end of the section on examples", "Proof A", "Proof B", "Exercise 16".
- `grp.fixed.even`, `grp.fixed.even.witness`. As under **congruence**.

**To write (1).** W01

### Atoms that do not exist

Kinds are those of the schema. Working titles are for the ticket and are not IDs.

- **W01 (statement). An orbit of size prime to $p$.** Let a finite group $G$ act on a finite set $X$, let $p$ be a prime and let $p^n$ be the exact power of $p$ dividing $|G|$. If $p$ does not divide $|X|$, then some point $x$ has an orbit of size not divisible by $p$, and for every such point $p^n$ divides $|G_x|$. In graded form: if $p^{k+1}$ does not divide $|X|$, with $0 \le k \le n$, then some point has $p^{n-k}$ dividing $|G_x|$.
  *Wanted by:* equation, sylow-exists, other-moduli.
  *Checked:* Body search over statements, definitions, examples, explanations, techniques and comparisons for "some orbit" or "an orbit" within eighty characters of "not divisible by", "prime to" or "coprime": 2 hits, `grp.sylow.conjugacy.proof-fixed-coset.comparison` and `grp.sylow.pair-subsets-of-s3-and-c6`, neither a statement. The step is the third sentence of `grp.sylow.existence.proof-wielandt-subsets` and, in graded form, part of `grp.sylow.prime-power-subgroups.proof-translate-subsets-of-size-p-power`. Nearest: `grp.actions.fixed-points-divisibility` (the other reading of the same sum) and `tech.act-on-subsets-of-fixed-size`.
- **W02 (statement). A $p$-subgroup fixes a coset of a subgroup of index prime to $p$.** Let $P$ be a subgroup of a group $G$ with $[G : P]$ finite and not divisible by the prime $p$, and let $H$ be a subgroup of $G$ of order $p^k$. Then $H \le gPg^{-1}$ for some $g \in G$; indeed the number of cosets $gP$ with $H \le gPg^{-1}$ is congruent to $[G : P]$ modulo $p$. $G$ is not assumed finite and $P$ is not assumed to be a $p$-group.
  *Wanted by:* sylow-conjugate, normaliser.
  *Checked:* Body search for "index" within forty characters of "prime to $p$", "not divisible by $p$" or "coprime to $p$" and then "conjugate", over statements, examples, techniques and explanations: 0 hits. The content is the line labelled $(\ast)$ inside `grp.sylow.conjugacy.proof-fixed-coset`, an example under a technique (`tech.count-fixed-points-mod-p.eg-fixed-coset-of-a-sylow`), and `grp.sylow.containment`, which states it only for $P$ a Sylow subgroup of a finite group. `grp.actions.cosets-fixed-by-a-subgroup` gives the meaning of a fixed coset and no count.
- **W03 (construction). The rotation action on tuples with product $e$.** For a group $G$ and $n \ge 1$, the set $X_n = \lbrace (x_1, \dots, x_n) \in G^n : x_1 \cdots x_n = e \rbrace$; forgetting the last entry is a bijection $X_n \to G^{n-1}$, so $|X_n| = |G|^{n-1}$ when $G$ is finite; rotation by one place maps $X_n$ to itself and has $n$-th power the identity, so a cyclic group of order $n$ acts; a tuple is fixed by the whole group exactly when it is $(a, \dots, a)$ with $a^n = e$.
  *Wanted by:* cauchy, numbers.
  *Checked:* Body search for "McKay": 0 hits. The 32 atoms of kind `construction` were not searched separately; the ID search for `tuple`, `rotate` and `cyclic-shift` gave `tech.cyclic-shift-on-tuples` (a technique, for any rotation-invariant set, with no count of this one) and the proofs `grp.actions.cauchy.proof-rotate-tuples-with-product-e` and `grp.actions.solutions-of-x-to-the-p.proof-read-off-the-fixed-tuples`, the second of which can only refer to the first as "Proof A" because the set has no atom.
- **W04 (comparison). The fixed-point counts of the unit, side by side.** Names seven proofs: `grp.pgroups.centre-nontrivial.proof-fixed-points-of-conjugation`, `grp.pgroups.normal-meets-centre.proof-fixed-points-of-conjugation`, `grp.actions.cauchy.proof-rotate-tuples-with-product-e`, `grp.sylow.conjugacy.proof-fixed-coset`, `grp.sylow.counting.proof-orbit-stabiliser-on-sylows`, `grp.sylow.counting.proof-fixed-cosets-of-the-sylow` and `grp.actions.p-subgroup-normaliser-congruence.proof-fixed-cosets`. For each: the group that acts, the set, what a fixed point is in the language of the group, and which side of $|X^G| \equiv |X|$ was known beforehand. States the three readings, and that `grp.sylow.existence.proof-wielandt-subsets` is not one of them.
  *Wanted by:* congruence, centre, cauchy, sylow-conjugate.
  *Checked:* Body search of comparisons, explanations and techniques for "fixed-point congruence" or "fixed point congruence": 9 comparisons, each comparing the proofs of one theorem. `tech.count-fixed-points-mod-p` lists six statements as instances in one sentence, and `tech.interpret-the-fixed-points` gives three of the translations without the sets or the residues.

### Summary

| Development | Usable | To edit | To write |
|---|---|---|---|
| equation | 13 | 2 | 1 |
| classes | 19 | 15 | 0 |
| congruence | 11 | 14 | 1 |
| centre | 8 | 17 | 1 |
| cauchy | 17 | 14 | 2 |
| sylow-exists | 18 | 21 | 1 |
| sylow-conjugate | 17 | 37 | 2 |
| induction | 3 | 15 | 0 |
| normaliser | 13 | 11 | 1 |
| numbers | 5 | 9 | 1 |
| other-moduli | 13 | 7 | 1 |
| **Distinct atoms across the unit** | **124** | **153** | **4** |

Rows overlap, since one atom serves several developments; the last row counts each atom once. An atom is never "usable" in one row and "to edit" in another.

Four patterns account for most of the edits:

1. **Proof labels and exercise numbers.** "Proof A", "Proof B", "Exercise n", "the lemma", "this lesson". The larger share of every edit list.
2. **One conclusion in several atoms.** The fixed-point congruence (3 statements); the false congruence for any group (3 claims, two with the same witness); the centre theorem's two proofs (each present again as an example); Cauchy's theorem for abelian groups (the statement, two proofs and the comparison, twice each); the stabiliser of a subset under translation (2); the class-size theorem (2); "the class equation determines the group" (3); $\binom{p^n m}{p^n} \bmod p$ (3); $p$-groups recognised by element orders (2).
3. **Bundles that hide a dependence.** `grp.sylow.normaliser-p-elements` and `grp.sylow.counting` each join a part that needs only actions and the product formula to parts that need quotient groups or conjugacy. Until they are divided, the spine cannot cite them without assuming more than it uses.
4. **`pair-*` atoms.** All seven met here have kind `comparison` and are guided activities.

### Missing atoms that several developments share

- **W04**, the fixed-point counts side by side: congruence, centre, cauchy, sylow-conjugate.
- **W01**, an orbit of size prime to $p$: equation, sylow-exists, other-moduli.
- **W02**, a $p$-subgroup fixes a coset of a subgroup of index prime to $p$: sylow-conjugate, normaliser.
- **W03**, the rotation action on tuples with product $e$: cauchy, numbers.

W01, W02 and W03 are each a step that the catalogue holds inside a proof. Writing them changes no mathematics; it lets two proofs cite one statement. Each will want a Lean certificate with its proof.

## 6. Where the inquiry meets the others

### Uniform fibres (the first inquiry)

| Development here | Meets | How |
|---|---|---|
| equation | *burnside* (`dev.grp.actions.burnside.counting-orbits`) | That development shows `grp.actions.orbit-equation` and `grp.actions.fixed-points`, and `dev.grp.cosets.double-cosets.count` cites the first as well. **equation** assumes neither development; it begins from the same atom and reads it modulo a number. An edit to `grp.actions.orbit-equation` must be read in both. |
| equation | *orbit* (`dev.grp.actions.orbit-map.fibres-are-cosets`) | Each term of the sum is an index because the fibres of the orbit map are cosets of the stabiliser; "orbit sizes divide the order" (`grp.actions.orbit-size-divides-group-order`) is assumed from there. |
| equation | *double* (`dev.grp.cosets.double-cosets.count`) | `grp.actions.orbit-equation` generalises `grp.cosets.double-coset-counting`; interconnection 8. |
| congruence | *burnside* | Interconnection 7: $\mathrm{Fix}(g)$ summed over the group, against $X^G$. `grp.actions.fixed-point-congruence` already carries `contrasts-with` `grp.actions.orbit-counting`. |
| sylow-conjugate | *hk-size* and *ambiguity* | That $SR$ is a subgroup of $p$-power order when $S$ normalises $R$ uses `grp.cosets.product-is-subgroup` and `grp.cosets.product-formula`. It is the only use of the product formula on the spine. |
| sylow-exists | *lagrange* | The stabiliser of a subset under translation acts freely on it, so its order divides the size: the argument of `grp.cosets.lagrange.proof-free-action`. |

### Quotients (issue 582)

| Development here | Meets | How |
|---|---|---|
| induction | the quotient group; the correspondence theorem | Both inductive proofs pass to $G/Z$ for a central subgroup $Z$ and pull a subgroup back. The whole development waits on 582's atoms. |
| normaliser | the correspondence theorem | A subgroup of order $p$ in $N_G(H)/H$ is pulled back to a subgroup of order $p \cdot \lvert H \rvert$. |
| congruence | the quotient by the kernel of an action | `grp.actions.p-group-fixed-point-congruence.proof-pass-to-the-quotient-by-the-kernel` and `grp.actions.fixed-point-congruence.proof-one-central-step-at-a-time` both let a quotient act. The spine shows neither; it mentions the first. |
| sylow-conjugate | Cauchy's theorem in a quotient | Parts 2 to 4 of `grp.sylow.normaliser-p-elements`. The proposed division of that atom keeps the spine clear of it. |

Which atoms are on both this map's lists and 582's cannot be told from here; the likeliest are `grp.actions.cauchy-abelian` and its copies in `abelian`. Where one is found, this ticket has the lower number and edits first.

### Coset actions (issue 583)

| Development here | Meets | How |
|---|---|---|
| sylow-conjugate | the action of a subgroup on $G/P$ and its fixed points | `grp.actions.coset-action`, `grp.actions.cosets-fixed-by-a-subgroup` and its proof are shown here and are surely on 583's lists. This ticket edits them first. |
| sylow-conjugate | conjugation on subgroups | `grp.actions.number-of-conjugates`, `grp.actions.conjugation-on-subgroups`, `grp.cosets.normaliser`. The same. |
| normaliser | $H$ acting on $G/H$ | $N_G(H)/H$ as the fixed cosets, which is also the group of equivariant self-maps of $G/H$ (`grp.actions.automorphisms-of-a-coset-space`). This inquiry counts it; 583 would say what it is. |
| other-moduli | the smallest prime index | `grp.actions.smallest-prime-index` is proved by the action on cosets and the kernel of that action; it may belong to 583's spine and be only cited here. |

### Complements (issue 584)

Nothing on the spine. The door is at the end of **sylow-conjugate**: a normal Sylow subgroup (`grp.sylow.normal-iff-unique`) is the first normal subgroup for which a complement is always found, and that is 584's subject, not this one's.

## 7. What I am unsure of

**Boundary and shape**

1. *Whether **equation** is a development or the opening section of **congruence**.* It is short, and its central atom is already shown in *burnside* of uniform fibres. It is separate here because **sylow-exists** needs it without the congruence, and because the divisibility form (`grp.actions.fixed-points-divisibility`) is otherwise never taught.
2. *Whether **classes** is spine.* The spine's proofs go through **congruence** and never need the class equation. It is on the spine because the ticket puts it first, because **centre** compares its two proofs, and because a reader will meet every one of these theorems elsewhere proved from it. A stricter spine would make it a connection beside **induction**.
3. *Whether existence belongs on the spine in Wielandt's form.* It is the proof that fits the test for membership and needs no quotient. It is also the least "inevitable" proof in the unit: the set of all subsets of size $p^n$ is hard to motivate. The owner may prefer the climb through normalisers (**normaliser**) as spine once quotients are in the library.
4. *One development or two for conjugacy and number.* Kept as one. If it proves too long at level 1, the cut is after containment.
5. *Whether **numbers** and **other-moduli** earn a place.* Both are small. **numbers** could be a section of **cauchy**.
6. *Whether "orbit sums" is the right name.* The unit is at least as much about fixed points modulo $p$. The working name is kept because the fourth reading, which has no fixed points, is the one that proves existence of Sylow subgroups.

**Where the search was not strong enough**

7. The search finds phrases. W01 and W02 are each a single sentence of mathematics and may exist as a problem or inside a solution; problems and solutions were excluded from every body search.
8. The division of the lists into usable and to edit rests, outside the atoms named as opened, on a pattern check and first lines. The weak flags were read in context only for the atoms of `actions`, `pgroups/01` and `fixed-points`; for `sylow` an atom with any strong flag went to the edit list and an atom with none was called usable if its first line read as one thing. The sample named in section 5 is the only test of this.
9. The duplicates listed are those met while mapping. The cluster `fixed-points` (14 atoms) and the technique examples under `tech.count-fixed-points-mod-p.*` restate lesson content throughout; only those that touch a development are listed.
10. I could not read the maps of issues 582, 583 and 584, which were being written at the same time. Section 6 states overlaps from this side only. In particular `grp.actions.coset-action`, `grp.actions.conjugation-on-subgroups` and `grp.cosets.conjugate-subgroup` are many-part statements that 583's map will want divided along its own lines. By the rule of the common brief this ticket edits them first; I think stage 2 here should give them only titles, gists and a tagged reference for each part, and leave the division to 583.
11. `grp.cosets.quotient-group` and `grp.homs.correspondence`, under "Assumes" in **induction** and **normaliser**, were found by ID and their first lines read; both carry defects (the first is headed "Theorem and definition") and both are 582's to edit. No other atom about quotients was looked at.

**Mathematics a second agent should check**

12. W01 in graded form: that $p^{k+1} \nmid |X|$ gives a point with $p^{n-k}$ dividing $|G_x|$. I argued it from $|G \cdot x| = |G| / |G_x|$ and did not test it on an example.
13. W02 without finiteness of $G$: the congruence is `grp.actions.fixed-point-congruence` for the finite group $H$ on the finite set $G/P$, and a fixed coset $gP$ means $g^{-1}Hg \le P$. I believe nothing else is used.
14. The claim in **sylow-conjugate** and in section 6 that the spine needs only part 1 of `grp.sylow.normaliser-p-elements`, and so no quotient. I read the opening of `grp.sylow.normaliser-p-elements.proof-absorb-then-cauchy` (part 1 uses the product formula) and the two proofs of `grp.sylow.counting`. The second of those, by cosets, cites part 3; the development should therefore show the first, by conjugation on the Sylow subgroups, or prove $p \nmid [N_G(S) : S]$ from $[G : S] = m$ once maximal $p$-subgroups are known to have order $p^n$.
15. The statement in section 1 that Wielandt's proof is "a fourth reading, which needs no $p$-group". The binomial congruence it rests on is itself proved by an action of a cyclic group in `grp.sylow.binomial-congruence.proof-count-in-a-cyclic-group`, which I opened only in part.
16. Interconnection 5: that the only route by which `grp.actions.fixed-point-congruence.proof-one-central-step-at-a-time` could close a circle is through the fixed-point proof of the centre theorem. The class-equation proof of the centre theorem does not use the congruence, so the peeling proof is sound if that one is taken; the edited atoms should say so.
