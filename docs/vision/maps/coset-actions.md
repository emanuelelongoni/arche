# A map of the inquiry "coset actions"

> **Replaced on 24 December 2026.** The plan of the readings is now [docs/proposals/levels](../../proposals/levels/README.md). This map is kept for its reasoning and is no longer updated; the site does not read it.

**Status: 21 December 2026. A proposal, written by Fable as stage 1 of issue 583 under the common brief of issue 580: planning for level 2 and a commission to level 0. Nothing here has been reviewed by another agent, and the owner has ruled on none of it.** It follows the form of [the first map](../level-2-map.md), [the gluing trial](../gluing-trial.md) and [the contract](../../../library/CONTRACT.md). The catalogue was read at commit `b6e5a5db` of `claude/inquiry-uniform-fibres`. No atom, development or ticket was written for this map.

Each development has a short handle in bold (**transitive**, **kernel**, and so on) used throughout. The handles are for this document only. Handles of the first inquiry ("uniform fibres") are written with its name: **orbit** of uniform fibres, **double** of uniform fibres.

## 1. What the inquiry is about

**The question.** A subgroup $H$ of a group $G$ gives a set, the left cosets $G/H$, and $G$ moves that set by left multiplication. The first inquiry used this action in almost every development and never looked at it. What does $G$ look like through it: which actions of $G$ arise this way, when do two subgroups give the same one, what of $G$ does the action show and what does it hide, and what follows from the mere fact that it exists?

**The answer the unit teaches.** Three things, in order.

1. *Nothing else is transitive.* For any action and any point $x$, the bijection $gG_x \mapsto g \cdot x$ of orbit and stabiliser carries the action of $G$ on $G/G_x$ to the action on the orbit. So every transitive action is the action on the cosets of a point stabiliser, two subgroups give the same action exactly when they are conjugate, and the transitive actions of $G$ are its subgroups up to conjugacy.
2. *The action shows $G$ modulo the core.* The elements that move no coset are those in every conjugate of $H$: the core, the largest normal subgroup of $G$ inside $H$. With $H$ trivial nothing is hidden, which is Cayley's theorem. With $H$ normal all of $H$ is hidden and what is left is the quotient acting on itself.
3. *Existence alone has consequences.* If $H$ has finite index $n$, the action is a homomorphism to a group of order $n!$, and arithmetic does the rest: a group too large for $S_n$ has a proper normal subgroup inside $H$, and a subgroup whose index is the smallest prime dividing $|G|$ is normal.

**The test for membership.** A development belongs if its subject is the action of $G$ on $G/H$ itself: what it is, when two are the same, what its kernel is, what maps go between two of them, or what its being a homomorphism into a symmetric group forces. A development that uses some other action (conjugation on elements or on subgroups, the action on Sylow subgroups) is outside, although each orbit of such an action is a coset space in disguise.

By that test the following are outside, each as a neighbour:

- the class equation, the fixed-point congruence, Cauchy and Sylow (orbit sums, issue 581; **smallest-prime** and **simple** point there);
- quotient groups and the isomorphism theorems as a subject (issue 582; **kernel** and **factorial** assume the first isomorphism theorem and use the quotient $G/N$ only as a name for the image);
- complements, semidirect products and the holomorph (issue 584; **factorise** and **regular** stop at their door);
- the rest of the cluster `permutations` (cycles, cycle type, sign, the alternating groups and their simplicity). The ticket names the cluster as a starting point. Only its lesson on Cayley's theorem is about a group acting on cosets; the others are about what a single permutation is, which is another inquiry;
- multiple transitivity and the linear groups (**blocks** stops at "primitive if and only if the stabiliser is maximal");
- the transfer and the coset graphs of free groups, which use the coset action as a tool.

**Where the expected spine is redrawn, and why.** The ticket expected six items. Five developments carry them.

- *"Every transitive action is an action on cosets"* and *"conjugate subgroups give the same action"* stay two developments, **transitive** and **conjugate**. The first needs the construction of the action and the definition of an equivariant map before its theorem can be stated, which is a development's worth.
- *"The kernel is the core"* and *"Cayley's theorem as the case $H = 1$"* are one development, **kernel**. Cayley's theorem read as a case has no question of its own: it is the faithful end of the question "what does the action forget?", and the normal subgroups are the other end. What Cayley's theorem has beyond that (the left and right translations inside $\mathrm{Sym}(G)$) is the tangent **regular**.
- *"A subgroup of small index forces a normal subgroup"* and *"the subgroup of smallest prime index is normal"* stay two, **factorial** and **smallest-prime**. The second has two proofs that measure different things, and their comparison is the best single piece of exposition in the neighbourhood.

## 2. The developments

Eleven: five on the spine, three that exist for a connection, three tangents. Capabilities are the seven words defined in [the gluing trial](../gluing-trial.md#the-capabilities-defined). An atom numbered N01 to N08 does not exist yet and is specified in section 6.

### Spine

**transitive. Is every transitive action an action on cosets?**

- *Purpose.* The set $G/H$ with $G$ acting by $a \cdot xH = axH$: why the rule does not depend on the name of the coset, that it is a transitive action, and that the stabiliser of $aH$ is $aHa^{-1}$. Then the converse. The bijection of orbit and stabiliser was a bijection of sets; here it is shown to respect the action, so a transitive action is known completely as soon as one stabiliser is known. The right cosets are the test of understanding: left multiplication on them is not an action unless $H$ is normal.
- *Assumes.* `apply` on `grp.cosets.coset-equality` and `grp.actions.transporter-is-coset`; `state` on `grp.actions.orbit-stabiliser-bijection`; `read` on `grp.actions.action`, `grp.actions.orbit`, `grp.actions.stabiliser` and `grp.cosets.coset-space`.
- *Leaves the reader able to.* `state` and `apply` `grp.actions.coset-action`; `reconstruct` `grp.actions.coset-action.proof-well-defined-then-axioms`; `state` `grp.actions.equivariant-map`; `reconstruct` `grp.actions.transitive-is-coset-action.proof-orbit-map-is-equivariant`; `recognise` a familiar action as a coset space (`grp.actions.eg-lines-in-the-plane`, `grp.actions.eg-conjugacy-class-as-coset-space`); `explain` `grp.actions.right-cosets-need-the-inverse`.
- *Why it belongs.* It is the object of the inquiry and the theorem that says the object is general.

**conjugate. When do two subgroups give the same action?**

- *Purpose.* The isomorphism $X \cong G/G_x$ depended on the point $x$, and another point gives a conjugate stabiliser. So the right question is when $G/H \cong G/K$, and the answer is: exactly when $H$ and $K$ are conjugate. The transitive actions of $G$ are then listed by listing subgroups up to conjugacy, which is done for $S_3$. Isomorphic subgroups are not enough.
- *Assumes.* `state` on `grp.actions.transitive-is-coset-action`; `apply` on `grp.actions.stabilisers-conjugate` and `grp.actions.stabilisers-under-equivariant-maps`; `read` on `grp.cosets.conjugate-subgroup`.
- *Leaves the reader able to.* `state` and `apply` `grp.actions.coset-actions-isomorphic-iff-conjugate`; `reconstruct` `grp.actions.coset-actions-isomorphic-iff-conjugate.proof-compare-stabilisers`; `apply` it to list the transitive actions of a small group (`grp.actions.eg-transitive-actions-of-s3`); `explain` `grp.actions.false-isomorphic-stabilisers-isomorphic-actions`.
- *Why it belongs.* It turns the theorem of **transitive** into a classification: without it the coset space depends on a choice.

**kernel. What does the action on cosets forget?**

- *Purpose.* The action is a homomorphism $G \to \mathrm{Sym}(G/H)$, and the elements it sends to the identity are those lying in every conjugate of $H$. That intersection is the core, the largest normal subgroup of $G$ inside $H$, found once by intersecting stabilisers and once without computing any stabiliser but that of $H$. The two extremes are then read: $H = \lbrace e \rbrace$ gives a faithful action of $G$ on itself, which is Cayley's theorem, and a normal $H$ gives kernel $H$. In between, $G$ modulo the core is seen faithfully on $[G:H]$ points, so a faithful transitive action on few points is the same thing as a subgroup of small index with trivial core.
- *Assumes.* `state` on `grp.actions.coset-action`; `read` on `grp.cosets.normal-subgroup` and `grp.homs.homomorphism`; `state` on `grp.homs.kernel-normal`; `state` on `grp.homs.first-isomorphism` (for `grp.actions.quotient-acts-faithfully` only).
- *Leaves the reader able to.* `state` `grp.cosets.core`; `state` and `apply` `grp.actions.kernel-of-left-coset-action`; `reconstruct` its two proofs; `reconstruct` `grp.permutations.cayley.proof-left-multiplication` and `explain` Cayley's theorem as the case of trivial $H$; `recognise` normality of $H$ from the action (N03); `apply` N01 and N05.
- *Why it belongs.* It says what the picture of $G$ on $G/H$ leaves out, which is the second half of the inquiry's question.

**factorial. Why does a subgroup of small index force a normal subgroup?**

- *Purpose.* When $[G:H] = n$ is finite the image of the action is a transitive subgroup of a group of order $n!$. So with $N$ the core, $[G:N]$ is a multiple of $n$ that divides $n!$, and $[H:N]$ divides $(n-1)!$. A group that does not embed in $S_n$ (too large, or infinite) therefore has a normal subgroup inside $H$ other than $\lbrace e \rbrace$. The theorem is used at once: $S_4$ on the cosets of a subgroup of order $8$, index three, and the cases in which each bound is attained. Only the index of $H$ need be finite.
- *Assumes.* `state` on `grp.actions.kernel-of-left-coset-action`; `apply` on `grp.homs.first-isomorphism`, `grp.cosets.lagrange` and `grp.cosets.index-multiplicative`; `read` on `grp.permutations.symmetric-group`.
- *Leaves the reader able to.* `state`, `apply` and `reconstruct` `grp.actions.n-factorial`; `apply` `grp.actions.core-nontrivial-criterion`; `select` the coset action as the way to produce a normal subgroup (`tech.compare-the-order-with-n-factorial`); `explain` what each hypothesis does (`grp.actions.eg-bounds-and-hypotheses`) and why index $n$ does not give all of $S_n$ (`grp.actions.false-non-normal-index-n-gives-all-of-sn`).
- *Why it belongs.* It is the first place where the existence of the action, and nothing finer, proves something about $G$.

**smallest-prime. Why is a subgroup of smallest prime index normal?**

- *Purpose.* A subgroup of index $2$ is normal. The general fact is that a subgroup whose index is the smallest prime dividing $|G|$ is normal, and it has two proofs on the one action. The first looks at the group of permutations that $H$ produces, whose order divides $(p-1)!$. The second looks at the orbits of $H$ on the cosets, whose sizes divide $|H|$. Each proof is then run where a hypothesis fails, and the method is used for a composite index.
- *Assumes.* `state` on `grp.actions.n-factorial`; `apply` on `grp.cosets.lagrange`, `grp.actions.orbit-stabiliser-finite-count` and `grp.actions.orbits-partition`; `state` on `grp.cosets.index-two-normal`.
- *Leaves the reader able to.* `state` and `apply` `grp.actions.smallest-prime-index`; `reconstruct` both proofs and `explain` their difference (`grp.actions.smallest-prime-index.proof-orbits-of-h-on-cosets-are-points.comparison`); `explain` why "smallest" cannot be dropped (`grp.actions.false-prime-index-is-normal`); `apply` the method of `grp.actions.eg-normal-by-core-arithmetic`; `recognise` N03 as the last step of the second proof.
- *Why it belongs.* It is the sharpest consequence of the action, and its second proof is the first orbit count on a coset space, which is the way out toward issue 581.

### Connections (each exists for a relation between other things)

**maps. What are the maps from one coset space to another?** *Connection: between **conjugate** and the fixed points of issue 581, and between this inquiry and **torsor** of uniform fibres.*

- *Purpose.* An equivariant map out of $G/H$ is the same thing as a point fixed by $H$. So maps $G/H \to G/K$ exist exactly when $H$ lies in a conjugate of $K$, an isomorphism is a map each way, and the automorphisms of $G/H$ form $N_G(H)/H$. Every such map has fibres of one size (N07).
- *Assumes.* `state` on `grp.actions.transitive-is-coset-action` and `grp.actions.coset-actions-isomorphic-iff-conjugate`; `apply` on `grp.actions.stabilisers-under-equivariant-maps`; `read` on `grp.cosets.normaliser` and `grp.actions.fixed-points`.
- *Leaves the reader able to.* `state` and `apply` `grp.actions.maps-between-coset-spaces`; `reconstruct` the second proofs of the two theorems of **transitive** and **conjugate**; `apply` `grp.actions.automorphisms-of-a-coset-space` and `grp.actions.cosets-fixed-by-a-subgroup`; `state` N07.
- *Why it belongs.* It shows that the isomorphism of **transitive** is the only equivariant map with its value at the base coset, and it is where the fixed cosets $N_G(H)/H$ are first counted.

**pieces. What is an arbitrary action made of?** *Connection: between this inquiry and **burnside** of uniform fibres.*

- *Purpose.* Every action is a disjoint union of coset spaces, one for each orbit, and two actions are isomorphic exactly when they have the same number of orbits of each type. The orbit equation is this decomposition counted. Equal numbers of fixed points for every element do not make two actions isomorphic.
- *Assumes.* `state` on `grp.actions.coset-actions-isomorphic-iff-conjugate`; `apply` on `grp.actions.orbits-partition`; `read` on `grp.actions.orbit-equation`.
- *Leaves the reader able to.* `state` and `apply` `grp.actions.decomposition-into-orbits`; count the actions of a small group on $n$ points; `explain` `grp.actions.false-equal-fixed-point-counts-isomorphic`.
- *Why it belongs.* It is what makes the transitive case enough.

**factorise. When is a subgroup already transitive?** *Connection: between this inquiry, **hk-size** of uniform fibres and issue 584.*

- *Purpose.* A subgroup $H$ is transitive on $G/K$ exactly when $G = HK$. So a factorisation of $G$ is a transitive subgroup, and a count with the product formula decides it in a finite group.
- *Assumes.* `state` on `grp.actions.coset-action`; `apply` on `grp.cosets.factorisation-iff-count`; `read` on `grp.cosets.factorisation`.
- *Leaves the reader able to.* `state`, `apply` and `reconstruct` `grp.actions.transitive-subgroup-factorisation`; `explain` `grp.actions.false-large-subgroup-is-transitive`.
- *Why it belongs.* It translates a statement about product sets into one about the coset action, in both directions.

### Tangents

**regular. What does Cayley's embedding look like inside $\mathrm{Sym}(G)$?** *Tangent; branches from **kernel**, at Cayley's theorem.*

- *Purpose.* The left and the right translations are two copies of $G$ in $\mathrm{Sym}(G)$, each the centraliser of the other. A translation by an element of order $m$ is a product of $|G|/m$ cycles of length $m$, and from that a group of order twice an odd number has a subgroup of index $2$. The degree $|G|$ is rarely the least.
- *Assumes.* `reconstruct` on `grp.permutations.cayley.proof-left-multiplication`; `read` on `grp.permutations.cycle-type` and `grp.permutations.sign`.
- *Leaves the reader able to.* `state` `grp.permutations.regular-representations-centralise`; `apply` `grp.permutations.cycle-type-of-a-translation` and `grp.permutations.order-twice-odd`; `explain` `grp.permutations.false-cayley-degree-is-least`.
- *Why it belongs.* It is the coset action for the trivial subgroup studied as an object.

**blocks. Which coarser actions does a coset space cover?** *Tangent; branches from **maps**.*

- *Purpose.* For $H \le K \le G$ the projection $G/H \to G/K$ cuts $G/H$ into equal parts that $G$ permutes. These are the blocks, they correspond to the subgroups between $H$ and $G$, and the action is primitive exactly when $H$ is a maximal subgroup.
- *Assumes.* `state` on N07 and on `grp.actions.transitive-is-coset-action`; `apply` on `grp.cosets.index-multiplicative`.
- *Leaves the reader able to.* `state` `grp.permutations.block`; `state` and `apply` `grp.linear.primitive-iff-maximal-stabiliser`; `recognise` an imprimitive action (`grp.permutations.false-transitive-is-primitive`).
- *Why it belongs.* It reads the subgroups above $H$ off the action, as **conjugate** read the conjugates of $H$ off it.

**simple. What does a subgroup of small index say about a simple group?** *Tangent; branches from **factorial**.*

- *Purpose.* In a simple group the core of a proper subgroup is trivial, so a subgroup of index $n > 1$ puts the group inside $A_n$. Hence $A_n$, for $n \ge 5$, has no proper subgroup of index less than $n$.
- *Assumes.* `apply` on `grp.actions.core-nontrivial-criterion`; `read` on `grp.homs.simple-group`, `grp.permutations.sign` and `grp.permutations.alternating-group`; `state` on `grp.permutations.an-simple`.
- *Leaves the reader able to.* `state` and `apply` `grp.actions.simple-group-embeds-in-an`; `apply` `grp.permutations.small-index-in-an`.
- *Why it belongs.* It is **factorial** read from the other side, and it leads out to the counting arguments with Sylow subgroups.

## 3. The partial order

### Edges

| From | To | Reason |
|---|---|---|
| transitive | conjugate | The classification needs the theorem that every transitive action is a coset space. |
| transitive | kernel | The kernel is computed from the stabilisers $aHa^{-1}$. |
| kernel | factorial | The $n!$ theorem is "the kernel is the core" followed by the first isomorphism theorem. |
| factorial | smallest-prime | The first proof is a squeeze on $[H:N]$, which divides $(p-1)!$. |
| conjugate | maps | The second proof of the conjugacy theorem is a map each way. |
| transitive | maps | Maps out of $G/H$ generalise the isomorphism onto an orbit. |
| conjugate | pieces | Orbits are sorted into types by the conjugacy class of a stabiliser. |
| transitive | factorise | The statement is read on a coset space. |
| kernel | regular | It starts from Cayley's theorem. |
| maps | blocks | A block system is the set of fibres of a map of coset spaces. |
| factorial | simple | It applies the criterion for a non-trivial core. |

**conjugate** and **kernel** do not depend on each other. Three developments need atoms from outside the unit: **kernel** and **factorial** the first isomorphism theorem (issue 582), **regular** cycle type and sign, **simple** the simplicity of $A_n$.

### Diagram

Solid boxes and thick arrows are the spine; the others are connections and tangents.

```mermaid
flowchart TD
    classDef spine fill:#1f3a5f,stroke:#1f3a5f,color:#ffffff;
    classDef tangent fill:#ffffff,stroke:#6b7280,color:#111827,stroke-dasharray: 4 3;
    classDef conn fill:#f3f4f6,stroke:#6b7280,color:#111827;

    T["transitive<br/>Is every transitive action an action on cosets?"]:::spine
    C["conjugate<br/>When do two subgroups give the same action?"]:::spine
    K["kernel<br/>What does the action on cosets forget?"]:::spine
    F["factorial<br/>Why does small index force a normal subgroup?"]:::spine
    S["smallest-prime<br/>Why is smallest prime index normal?"]:::spine

    M(["maps<br/>What are the maps between coset spaces?"]):::conn
    P(["pieces<br/>What is an arbitrary action made of?"]):::conn
    Z(["factorise<br/>When is a subgroup already transitive?"]):::conn

    R("regular<br/>Cayley's embedding inside Sym(G)"):::tangent
    B("blocks<br/>Which coarser actions does a coset space cover?"):::tangent
    A("simple<br/>A simple group and a subgroup of small index"):::tangent

    T ==> C
    T ==> K
    K ==> F
    F ==> S

    C -.-> M
    T -.-> M
    C -.-> P
    T -.-> Z
    K -.-> R
    M -.-> B
    F -.-> A
```

### What the spine gives, and what each of the others adds

A reader who takes only the spine can replace any transitive action by a subgroup and any subgroup by an action, knows that the replacement is exact up to conjugacy, knows what the action hides, and can use it to find a normal subgroup from an index. That reader has Cayley's theorem as one case of a general construction and has seen one theorem proved by two measurements on one action.

**maps** adds the maps that are not isomorphisms, the automorphism group $N_G(H)/H$ and the fixed cosets; **pieces** the actions that are not transitive; **factorise** the dictionary between transitive subgroups and factorisations; **regular** the regular representation as an object; **blocks** the subgroups above $H$; **simple** what the spine says about simple groups.

## 4. The interconnections to be written at level 2

Each is a statement to be made to the reader, with the place it would be told. None is a development.

1. **One map, three strengths.** $gG_x \mapsto g \cdot x$ gives a count ($|G \cdot x| = [G:G_x]$), a bijection of sets, and an isomorphism of actions. **orbit** of uniform fibres proves the first two; **transitive** adds the third and says what it buys. Told at the opening of **transitive**.
2. **A dictionary.** Points are cosets; stabilisers are conjugates; isomorphic actions are conjugate subgroups; maps are containments up to conjugacy; the kernel is the core; automorphisms are $N_G(H)/H$; blocks are intermediate subgroups; a transitive subgroup is a factorisation; the orbits of $K$ on $G/H$ are double cosets. Told as a table in the closing retrospect, one row from each development and the last from **double** of uniform fibres.
3. **A coset space has no origin either.** A transitive action is $G/H$ only after a point is chosen, and another point gives a conjugate. The isomorphisms $G/H \to X$ correspond to the points of $X$ whose stabiliser is exactly $H$, and $N_G(H)/H$ permutes them freely and transitively. For $H$ trivial this is the choice of origin in a torsor. Told in **maps**, pointing back to **conjugate** and across to **torsor** of uniform fibres.
4. **Normality, three ways.** $H$ is normal when the kernel of the action is $H$, when $H$ fixes every coset, and when the quotient group exists and acts on itself. Told in **kernel** (N03), used at the last step of the second proof in **smallest-prime**, and the door to issue 582.
5. **Degree against kernel.** Cayley's theorem and the $n!$ theorem are one homomorphism at two subgroups. A smaller index gives a smaller symmetric group; passing from $H$ to a larger subgroup $K$ also gives a kernel at least as large, since $\operatorname{core}_G(H) \le \operatorname{core}_G(K)$. Between subgroups neither of which contains the other the second half can fail: in $D_6$ the subgroup $\lbrace e, r^3, s, r^3 s \rbrace$ has index $3$ and core of order $2$, while $\langle r^2 \rangle$ has index $4$ and core of order $3$. Told at the turn from **kernel** to **factorial**, with `grp.permutations.minimal-degree` as the question it raises.
6. **Two measurements on one action.** The first proof in **smallest-prime** measures the order of an image; the second measures orbits. The second is a sum over orbits of $H$ on $G/H$, which are the double cosets $HaH$. Told in **smallest-prime**, pointing to **double** of uniform fibres and to issue 581.
7. **Lagrange, again.** The index is the number of points; orbit and stabiliser on $G/H$ is Lagrange's theorem; and the tower law is the statement that $G/H \to G/K$ has uniform fibres (N07, an instance of `grp.order.uniform-fibres`). Told in **maps**, pointing to **lagrange** of uniform fibres.
8. **Conjugation hidden in translation.** The stabilisers in $G/H$ are the conjugates of $H$; the set of those conjugates is itself the coset space $G/N_G(H)$ (`grp.actions.conjugates-count-by-normaliser-index`); a conjugacy class of elements is $G/C_G(x)$ (`grp.actions.eg-conjugacy-class-as-coset-space`). Told in **conjugate**, as the way out to the class equation.
9. **One check, made once or avoided.** Every rule given on a representative ($axH$, $Hag^{-1}$, $gaK$, $gn^{-1}H$) needs the same check; `grp.actions.coset-action.proof-orbit-of-the-translation-action` needs none. Told in **transitive**.

## 5. Where the inquiry meets the others

By development. "UF" is the first inquiry, uniform fibres; the numbers are the tickets of the other three (581 orbit sums, 582 quotients, 584 complements). The other three maps were pushed while this one was being finished and were read then as drafts on their branches (`docs/vision/maps/orbit-sums.md` at `fa8488df`, `docs/vision/maps/quotients.md` at `e76ba5e3`, `docs/vision/maps/complements.md` at `523b4bd0`), by intersecting the atom IDs they name with those named here. Handles repeat across maps (582 also has a **kernel**, a **blocks** and a **simple**); in this table an unmarked handle is this map's.

| Development | Meets | Where |
|---|---|---|
| transitive | UF **orbit** | The same bijection, now equivariant. It shows `grp.actions.orbit-map`, `grp.actions.transporter-is-coset` and `grp.actions.orbit-stabiliser-bijection`, which **orbit** also shows. |
| transitive | UF **lagrange** | $G/H$ as a set and the index as its size (`grp.cosets.coset-space`); `grp.cosets.lagrange.proof-action-on-the-coset-space` is Lagrange from this action. |
| transitive | UF **double** | **double** assumes `grp.actions.coset-action` at `read`; the orbits of a second subgroup on $G/H$ are its subject. |
| transitive | 581 | Each term of an orbit sum is the size of a coset space. |
| conjugate | UF **orbit** | `grp.actions.stabilisers-conjugate` is shown there. |
| conjugate | 581 | The number of conjugates of $H$ is $[G:N_G(H)]$; a class is $G/C_G(x)$. |
| kernel | 582 | A kernel is a normal subgroup (`grp.homs.kernel-normal`), the core is the largest one inside $H$, and for normal $H$ the coset space is the quotient group acting on itself: N03 here is Q05 of that map read on $G/H$. `grp.actions.quotient-acts-faithfully` is the first isomorphism theorem for an action. |
| kernel | UF **torsor** | The action for trivial $H$ is the regular action (`grp.actions.regular-is-the-group-itself`). |
| factorial | 582 | The proof is the first isomorphism theorem applied to the action. |
| factorial | UF **index** | A subgroup of finite index contains a normal subgroup of finite index: `grp.actions.n-factorial` is related to `grp.cosets.poincare` and `grp.order.finite-index-sublattice`. |
| smallest-prime | 581 | The second proof is an orbit count for $H$ on $G/H$; the same action proves that normalisers grow in a $p$-group (`grp.pgroups.normalisers-grow.proof-h-acts-on-its-own-cosets`, in that map's **normaliser**). That map cites `grp.actions.smallest-prime-index` in its tangent **other-moduli**. |
| smallest-prime | UF **double** | The orbits of $H$ on $G/H$ are the double cosets $HaH$. |
| smallest-prime | 582 | Index $2$: that map's tangent **index-two** shows `grp.cosets.index-two-normal.proof-action-on-the-two-cosets`, the smallest coset action. |
| maps | UF **torsor** | $\mathrm{Aut}_G(G/H) \cong N_G(H)/H$ becomes `grp.actions.equivariant-automorphisms-act-regularly` for trivial $H$. |
| maps | 581 | Maps out of $G/H$ are the fixed points of $H$; `grp.actions.cosets-fixed-by-a-subgroup` is shown in that map's **sylow-conjugate** and **normaliser**, which count $N_G(H)/H$ where **maps** says what it is. |
| maps | UF **lagrange** | N07 is the tower law as a statement about fibres. |
| pieces | UF **burnside** | `grp.actions.orbit-equation` is the decomposition counted; fixed-point counts do not determine an action. |
| factorise | UF **hk-size** | `grp.cosets.factorisation` and `grp.cosets.factorisation-iff-count`. |
| factorise | UF **double** | $H$ is transitive on $G/K$ exactly when there is one double coset. |
| factorise | 584 | A regular normal subgroup is a complement of a point stabiliser (`grp.products.regular-normal-subgroup-stabiliser-action`); the Frattini argument (`tech.frattini-argument`). |
| regular | UF **torsor** | The left and right translations are the two regular actions on a torsor. |
| regular | 584 | The normaliser of the translations is the holomorph (`grp.products.holomorph-as-normaliser`). |
| blocks | 582 | The subgroups between $H$ and $G$; for normal $H$ they are the subgroups of the quotient. |
| simple | 581 | The same argument with $G$ acting on its Sylow subgroups (`grp.sylow.simple-embeds-in-alternating`). |

**Atoms that another inquiry lists.** By the rule of issue 580 the lower ticket edits a shared atom and the other waits. The edit lists of section 6 were compared by ID with the two maps named above.

- *On the lists of 581, which edits first:* `grp.actions.coset-action`, `grp.actions.cosets-fixed-by-a-subgroup`, `grp.actions.cosets-fixed-by-a-subgroup.proof-unwind-the-fixing-condition`, `grp.actions.false-conjugate-inside-means-normalises`, `grp.actions.false-conjugate-inside-means-normalises.witness`, `grp.actions.orbit-equation.proof-sum-over-orbits`, `grp.actions.orbit-representatives`, `grp.actions.smallest-prime-index`, `tech.use-the-smallest-prime-divisor`. For `grp.actions.coset-action` that map proposes to give it a title, a gist and tagged parts and to leave the rest to this one; the part ids proposed in section 6 are offered for that edit. That map counts an atom without a title as usable, as the first map did, so several of these are on its usable lists; if its stage 2 leaves one untouched, the atom falls to this inquiry. `grp.actions.smallest-prime-index` is on this spine and only in a tangent there (which says it "may belong to 583's spine"), so I propose that this inquiry edits it; that is an exception for the owner to rule on.
- *On the lists of 582, which edits first:* `grp.cosets.index-two-normal`, `grp.cosets.normality-at-index-two`, `grp.cosets.index-two-normal.proof-action-on-the-two-cosets`, `tech.check-well-definedness`. That map leaves `tech.act-on-cosets` to this one.
- *A new atom of 582 that overlaps one here.* Its Q05 states, for any action and point, that the stabiliser is normal exactly when every point of the orbit has that stabiliser, exactly when it is the kernel of the action on the orbit, and that the quotient then acts freely and transitively. N03 below is that statement read on $G/H$, with one more condition (every element of $H$ fixes every coset). N03 and N04 wait for Q05 and Q06 and are then written as the special case, citing them; if Q05 takes the extra condition, N03 and N04 are dropped.
- *Expected on one of those maps and found on neither, so this inquiry edits them:* `grp.cosets.core`, `grp.cosets.core.proof-conjugate-family`, `grp.actions.quotient-acts-faithfully`, `grp.actions.permutation-representation`, `grp.actions.kernel-is-intersection-of-stabilisers`, `grp.actions.stabilisers-conjugate`, `grp.sylow.simple-embeds-in-alternating`, `grp.sylow.false-index-a-prime-not-smallest`.
- *On the lists of 584, where this inquiry edits first:* `grp.actions.left-coset-action-transitive`, `grp.products.regular-normal-subgroup-stabiliser-action`, `grp.products.regular-normal-subgroup-stabiliser-action.proof-identify-points-with-the-regular-subgroup`; that map says the same, and offers its development **stabiliser** to this inquiry if the owner wants one development and not two. It does not list `grp.actions.automorphisms-of-a-coset-space`, `grp.actions.transitive-subgroup-factorisation` or `tech.frattini-argument`.
- *Assumed here and not commissioned.* On the lists of 582: `grp.cosets.normal-subgroup`, `grp.cosets.quotient-group`, `grp.cosets.normaliser`, `grp.homs.homomorphism`, `grp.homs.kernel-normal`, `grp.homs.first-isomorphism`, `grp.homs.simple-group`. On the lists of 581: `grp.actions.fixed-points`, `grp.cosets.conjugate-subgroup`. On no map: `grp.actions.action`, `grp.actions.orbit`, `grp.actions.stabiliser`, `grp.permutations.symmetric-group`, `grp.permutations.sym-depends-only-on-cardinality`, `grp.permutations.sign`, `grp.permutations.alternating-group`, `grp.permutations.cycle-type`, `grp.permutations.an-simple`. None of the eighteen has a title. The spine developments cite them, and the last nine are in nobody's commission.

**Developments of the first inquiry that an edit here touches.** `grp.actions.coset-action` is assumed by `dev.grp.cosets.double-cosets.count`; `grp.actions.equivariant-map` is assumed by `dev.grp.actions.torsors.fibre-of-multiplication`; `grp.actions.stabilisers-conjugate` is shown in `dev.grp.actions.orbit-map.fibres-are-cosets` and in `dev.grp.cosets.double-cosets.count`; `grp.actions.orbits-partition` is assumed by two developments. Each is read after the edit, as the contract's rule 6 requires. The first map listed the two proofs of `grp.actions.transitive-is-coset-action`, their comparison, `grp.actions.regular-criteria` and `grp.actions.eg-left-regular-action` for editing; none has been edited, and all but `grp.actions.regular-criteria` are commissioned below.

## 6. The level-0 commission

### How the lists were made

- Every atom file was loaded (21,669 at this commit) into one table of ID, kind, cluster, title, gist, body and source. The clusters `actions` (947 atoms) and `permutations` (861) were listed whole by ID and by source lesson. The lessons that hold this inquiry are `actions/03-transitive-and-regular`, `actions/04-actions-on-cosets`, `actions/05-n-factorial` and `permutations/07-cayley`; every atom of those four that is not a problem or a solution was listed with its first line, its length and its flags.
- Outside those lessons the catalogue was searched by ID across all group theory clusters for `core`, `cayley`, `primitiv`, `block`, `transitiv`, `normaliser`, `index-two`, `finite-index`, `regular-normal`, `holomorph`, `frattini`, `embeds`, and by body, over every kind including problems and solutions, for the phrases behind each atom proposed in "Atoms that do not exist". Those searches are recorded there.
- The pattern check flags positional phrases ("Proof A", "Exercise 7", "part 3", "this lesson", "above", "below", "the pair", "the lemma"), headings of the form "Definition and …", a missing `title` or `gist`, and a proof without `steps`.
- **"Usable as it stands" means the atom is already in contract form**: it has a `title` and a `gist` and no flag. The first map did not count the missing title and gist as an edit. Here it is counted, because bringing an atom to contract form is what stage 2 does. So the usable lists are short: 104 atoms of `actions` and none of `permutations` have a title, nearly all of them written or edited for the first inquiry.
- **To edit** is given in two tiers. *Contract form only*: no flag but the missing fields; the atom needs a title, a gist, its opening heading removed, parts where it is long and, for a proof, steps and hypotheses. *With a defect*: one of the reasons named, with the line along which a bundle is to be divided.
- **What was opened.** Read in full, from the edit lists and their neighbours (80): `grp.actions.coset-action`, `grp.actions.coset-action.proof-well-defined-then-axioms`, `grp.actions.coset-action.proof-orbit-of-the-translation-action`, `grp.actions.coset-action.proof-kernel-is-largest-normal-subgroup-inside`, `grp.actions.coset-action.proof-kernel-is-largest-normal-subgroup-inside.comparison`, `grp.actions.left-coset-action-transitive`, `grp.actions.kernel-of-left-coset-action`, `grp.actions.right-cosets-need-the-inverse`, `grp.actions.right-coset-action-transport`, `grp.actions.pair-cosets-of-s3-and-d4`, `grp.actions.equivariant-map`, `grp.actions.stabilisers-under-equivariant-maps`, `grp.actions.transitive-action`, `grp.actions.transitive-orbit-stabiliser`, `grp.actions.transitive-is-coset-action`, `grp.actions.transitive-is-coset-action.proof-orbit-map-is-equivariant`, `grp.actions.transitive-is-coset-action.proof-maps-out-of-cosets-are-fixed-points`, `grp.actions.transitive-is-coset-action.proof-maps-out-of-cosets-are-fixed-points.comparison`, `grp.actions.maps-between-coset-spaces`, `grp.actions.coset-actions-isomorphic-iff-conjugate`, `grp.actions.coset-actions-isomorphic-for-conjugate-subgroups`, `grp.actions.coset-actions-isomorphic-iff-conjugate.proof-compare-stabilisers`, `grp.actions.coset-actions-isomorphic-iff-conjugate.proof-maps-both-ways`, `grp.actions.eg-transitive-actions-of-s3`, `grp.actions.false-isomorphic-stabilisers-isomorphic-actions.witness`, `grp.cosets.core`, `grp.cosets.core.proof-conjugate-family`, `grp.actions.permutation-representation`, `grp.actions.kernel-is-intersection-of-stabilisers`, `grp.actions.quotient-acts-faithfully`, `grp.actions.false-kernel-of-coset-action-is-h.witness`, `grp.actions.eg-left-regular-action`, `grp.permutations.cayley`, `grp.permutations.regular-representation`, `grp.permutations.cayley.proof-left-multiplication`, `grp.permutations.cayley.proof-right-translation-by-inverses.comparison`, `grp.permutations.minimal-degree`, `grp.actions.n-factorial`, `grp.actions.n-factorial.proof-act-on-cosets`, `grp.actions.n-factorial.proof-stabiliser-acts-on-the-other-cosets`, `grp.actions.n-factorial.proof-stabiliser-acts-on-the-other-cosets.comparison`, `grp.actions.coset-stabiliser-core-factorial-index`, `grp.order.finite-index-core-factorial-bound`, `grp.actions.prime-index-quotient`, `grp.actions.core-nontrivial-criterion`, `grp.actions.core-nontrivial-criterion.proof-an-embedding-would-force-divisibility`, `grp.actions.index-three`, `grp.actions.index-three.proof-transitive-subgroups-of-s3`, `grp.actions.power-lands-in-subgroup`, `grp.cosets.power-lands-in-finite-index`, `grp.actions.eg-s4-on-cosets-of-d4`, `grp.actions.eg-bounds-and-hypotheses`, `grp.actions.false-non-normal-index-n-gives-all-of-sn`, `grp.actions.false-non-normal-index-n-gives-all-of-sn.witness`, `grp.actions.pair-twelve-elements-on-three-cosets`, `tech.compare-the-order-with-n-factorial`, `tech.act-on-cosets`, `grp.actions.smallest-prime-index`, `grp.actions.smallest-prime-index.proof-index-of-core-divides-p-minus-one-factorial`, `grp.actions.smallest-prime-index.proof-orbits-of-h-on-cosets-are-points`, `grp.actions.smallest-prime-index.proof-orbits-of-h-on-cosets-are-points.comparison`, `grp.actions.small-primes-missing-from-h`, `grp.actions.eg-normal-by-core-arithmetic`, `grp.actions.false-prime-index-is-normal.witness`, `grp.cosets.index-two-normal`, `grp.cosets.index-two-normal.proof-action-on-the-two-cosets`, `grp.actions.automorphisms-of-a-coset-space`, `grp.actions.cosets-fixed-by-a-subgroup`, `grp.actions.decomposition-into-transitive-actions`, `grp.actions.decomposition-into-orbits`, `grp.actions.transitive-subgroup-factorisation`, `grp.actions.transitive-subgroup-factorisation-finite`, `grp.linear.transitive-subgroup-factorisation`, `grp.products.regular-normal-subgroup-stabiliser-action`, `grp.permutations.block`, `grp.linear.primitive-actions-and-blocks`, `grp.linear.primitive-iff-maximal-stabiliser`, `grp.actions.simple-group-embeds-in-an`, `grp.actions.simple-group-embeds-in-an.proof-intersect-with-the-even-permutations`, `grp.actions.simple-group-index-bound`. The other atoms of the edit lists were judged from the flags, the first line and the length, and the flag was read in context; that includes several proofs on the spine (the two proofs of `grp.actions.kernel-is-intersection-of-stabilisers`, the two of `grp.actions.quotient-acts-faithfully`, the two of `grp.actions.small-primes-missing-from-h`, and the proofs about right cosets and about equivariant maps) and nearly all atoms of the connections and tangents. From the usable lists, read in full: `grp.cosets.coset-space`, `grp.actions.orbit-map`, `grp.actions.transporter-is-coset`, `grp.actions.orbit-stabiliser-bijection`, `grp.actions.natural-action-s3`, `grp.actions.regular-action`, `grp.actions.regular-is-the-group-itself`, `grp.actions.equivariant-automorphisms-act-regularly`, `grp.actions.orbit-equation`, `grp.cosets.factorisation-iff-count` (10 of 19). All ten are as described.
- **Problems.** Four pools belong to the inquiry: `x.grp.actions.actions-on-cosets.01` to `.19`, `x.grp.actions.n-factorial.01` to `.18`, `x.grp.actions.transitive-and-regular.01` to `.17` and `x.grp.permutations.cayley.01` to `.21`. The first two pools were read by their opening lines, the others by a sample. Each spine development has a short list of proposed problems. They are not counted among the edits: every problem and solution lacks `title`, `gist`, `exercises`, `cue` and `difficulty`, and the writer of a development must read a problem in full before choosing it.
- No subagent was used. The searches and the classification are scripts over the table; the reading and every judgement are mine.

### Rules that apply to every entry

- **Numbered statements.** A statement with numbered conclusions keeps its ID and all its conclusions and is set as named `parts`, each restating its hypotheses, as was done for `grp.actions.orbits-on-cosets-are-double-cosets` in the first inquiry. It is not divided into new atoms. Where a one-sentence atom already holds one of the parts (the stubs listed below, each with a `specialises` relation to its parent), the stub keeps its ID, takes a title and gist, and remains the target of the proofs that prove that part alone.
- **"Part 4 of".** Thirty-six atoms cite a conclusion of `grp.actions.coset-action` or `grp.actions.n-factorial` by number. Once the parts have ids, such a citation names the part by its title or cites the stub that holds it. A citation of this kind inside an atom listed here is edited with that atom; the others (in `classification`, `sylow`, `free`, `extensions` and in solutions) are left for the sessions that own them and are listed by the edit lint.
- **Proof labels.** "Proof A" and "Proof B" become the cited proof's `[[id]]`.
- **`pair-*` atoms.** Kind `example`, with parts `first`, `second`, `prompt`, `answer`, as `grp.cosets.pair-residues-and-s3` was edited. Atoms that cite "Case 1 of" such a pair cite the part.
- **Stubs.** A one-sentence atom from the blueprint or an evidence note has no prose to keep. Its body is written for a learner with its statement unchanged. It is listed as an edit and costs nearly what a new atom costs.

### transitive

**Usable as they stand (7).** `grp.cosets.coset-space`, `grp.actions.orbit-map`, `grp.actions.transporter-is-coset`, `grp.actions.transporter-is-coset.proof-translate-back`, `grp.actions.orbit-stabiliser-bijection`, `grp.actions.orbit-stabiliser.proof-coset-bijection`, `grp.actions.natural-action-s3`.

**To edit, contract form only (10).** `grp.actions.transitive-action`, `grp.actions.transitive-orbit-stabiliser.proof-one-orbit`, `grp.actions.transitive-is-coset-action`, `grp.actions.eg-lines-in-the-plane`, `grp.actions.eg-conjugacy-class-as-coset-space`, `grp.actions.false-left-multiplication-on-right-cosets`, `grp.actions.false-left-multiplication-on-right-cosets.witness`, `grp.actions.right-cosets-need-the-inverse.proof-transport-along-inversion`, `grp.actions.stabilisers-conjugate`, `grp.actions.stabilisers-conjugate.proof-move-the-condition`.

**To edit, with a defect (16).**

- `grp.actions.coset-action`, `grp.actions.transitive-orbit-stabiliser`, `grp.actions.stabilisers-under-equivariant-maps`, `grp.actions.right-cosets-need-the-inverse`. Numbered statements. `coset-action` has five conclusions: parts `permutations`, `action`, `transitive`, `stabilisers`, `kernel`. `transitive-orbit-stabiliser` has three (`count`, `conjugates`, `one-term`), `stabilisers-under-equivariant-maps` five (`composition`, `stabilisers`, `orbits`, `orbit-sizes`, `isomorphisms`), `right-cosets-need-the-inverse` three (`action`, `transport`, `left-multiplication`).
- `grp.actions.equivariant-map`. Bundled definition: equivariant map, isomorphism of actions, the same condition on permutation representations, and the disjoint union of actions. Parts `equivariant`, `isomorphism`, `as-conjugation`, `disjoint-union`; only **pieces** needs the last.
- `grp.actions.left-coset-action-transitive`, `grp.actions.right-coset-action-transport`. Stubs. The first is conclusions 1 to 4 of `coset-action`, the second conclusions 1 and 2 of `right-cosets-need-the-inverse`.
- `grp.actions.coset-action.proof-well-defined-then-axioms`, `grp.actions.coset-action.proof-orbit-of-the-translation-action`, `grp.actions.transitive-is-coset-action.proof-orbit-map-is-equivariant`, `grp.actions.stabilisers-under-equivariant-maps.proof-apply-f-to-both-sides`, `grp.actions.right-cosets-need-the-inverse.proof-check-the-axioms-and-a-failing-case`, `grp.actions.right-cosets-need-the-inverse.proof-transport-along-inversion.comparison`. Positional references: "Part 1" to "Part 5" as headings of the argument (to become steps), "parts 3 and 4 of", "part 3".
- `grp.actions.pair-cosets-of-s3-and-d4`. Wrong kind: a guided activity with a folded answer, filed as a comparison. Its "Case 1" and "Case 2" are cited by at least three other atoms in these lists.
- `tech.act-on-cosets`, `tech.check-well-definedness`. Techniques of one sentence each, with no title, grain or components. `tech.act-on-cosets` is the technique of the whole inquiry and should list `grp.actions.coset-action.proof-well-defined-then-axioms` as an instance.

**To write (0).** None found.

**Proposed problems.** `x.grp.actions.actions-on-cosets.01`, `x.grp.actions.actions-on-cosets.02`, `x.grp.actions.actions-on-cosets.03`, `x.grp.actions.actions-on-cosets.07`.

### conjugate

**Usable as they stand (0).** None.

**To edit, contract form only (4).** `grp.actions.false-transitive-action-of-every-divisor-size`, `grp.actions.false-transitive-action-of-every-divisor-size.witness`, `grp.actions.false-isomorphic-stabilisers-isomorphic-actions`, `grp.actions.false-isomorphic-subgroups-are-conjugate.witness`.

**To edit, with a defect (8).**

- `grp.actions.coset-actions-isomorphic-iff-conjugate`. Numbered statement, three conclusions: parts `coset-spaces`, `transitive-actions`, `classification`.
- `grp.actions.coset-actions-isomorphic-for-conjugate-subgroups`. Stub: conclusion 1 of the statement above. It is the target of the proof `grp.actions.coset-actions-isomorphic-iff-conjugate.proof-maps-both-ways`, listed under **maps**.
- `grp.actions.coset-actions-isomorphic-iff-conjugate.proof-compare-stabilisers`, `grp.actions.eg-transitive-actions-of-s3`, `grp.actions.false-isomorphic-stabilisers-isomorphic-actions.witness`, `grp.actions.false-isomorphic-subgroups-are-conjugate`. Positional references: "Part 1, only if", "part 4 of", "part 5 of", "Case 1 of", "Case 2 of", "part 1".
- `grp.permutations.false-isomorphic-subgroups-of-sn-are-conjugate`, `grp.permutations.false-isomorphic-subgroups-of-sn-are-conjugate.witness`. The same refuted claim in `permutations` as `grp.actions.false-isomorphic-subgroups-are-conjugate` in `actions`, with a different witness and no relation between them; the witness cites "Exercise 1". Add the relation; keep both witnesses.

**To write (0).** None found.

**Proposed problems.** `x.grp.actions.actions-on-cosets.04`, `x.grp.actions.actions-on-cosets.08`, `x.grp.actions.actions-on-cosets.09`, `x.grp.actions.actions-on-cosets.16`.

### kernel

**Usable as they stand (3).** `grp.actions.regular-action`, `grp.actions.regular-is-the-group-itself`, `grp.actions.regular-is-the-group-itself.proof-use-the-orbit-map`.

**To edit, contract form only (12).** `grp.actions.kernel-is-intersection-of-stabilisers`, `grp.actions.coset-action.proof-kernel-is-largest-normal-subgroup-inside.comparison`, `grp.actions.false-kernel-of-coset-action-is-h`, `grp.actions.eg-left-regular-action`, `grp.actions.false-faithful-transitive-is-regular`, `grp.actions.false-faithful-transitive-is-regular.witness`, `grp.permutations.regular-representation`, `grp.permutations.cayley`, `grp.permutations.false-cayley-degree-is-least`, `grp.permutations.false-cayley-degree-is-least.witness`, `grp.permutations.false-right-multiplication-is-a-homomorphism`, `grp.permutations.false-right-multiplication-is-a-homomorphism.witness`.

**To edit, with a defect (17).**

- `grp.actions.permutation-representation`. Bundled definition: permutation representation, kernel of an action, faithful action, trivial action. Parts `representation`, `kernel`, `faithful`, `trivial`.
- `grp.cosets.core`, `grp.cosets.core.proof-conjugate-family`. `grp.cosets.core` is filed as a statement and holds, in two sentences without typeset mathematics, both the definition of the core and the theorem that it is the largest normal subgroup inside $H$. Parts `definition` and `largest`; the kind stays `statement` because a proof targets it. Its proof is three sentences of outline with no closing square. Both are stubs.
- `grp.actions.kernel-of-left-coset-action`. Stub: conclusion 5 of `grp.actions.coset-action`. It should also carry the two consequences now only in the parent: the action is faithful exactly when the core is trivial, and the kernel is $H$ when $H$ is normal.
- `grp.actions.quotient-acts-faithfully`. Numbered statement, three conclusions: parts `quotient-acts`, `finite-set`, `faithful-case`.
- `grp.actions.coset-action.proof-kernel-is-largest-normal-subgroup-inside`, `grp.actions.false-kernel-of-coset-action-is-h.witness`, `grp.actions.kernel-is-intersection-of-stabilisers.proof-unwind-the-definitions`, `grp.actions.kernel-is-intersection-of-stabilisers.proof-conjugate-directly`, `grp.actions.kernel-is-intersection-of-stabilisers.proof-conjugate-directly.comparison`, `grp.actions.quotient-acts-faithfully.proof-first-isomorphism`, `grp.actions.quotient-acts-faithfully.proof-let-the-quotient-act`, `grp.actions.quotient-acts-faithfully.proof-let-the-quotient-act.comparison`, `grp.permutations.cayley.proof-left-multiplication`, `grp.permutations.cayley.proof-right-translation-by-inverses`, `grp.permutations.cayley.proof-right-translation-by-inverses.comparison`, `grp.permutations.eg-cayley-small-groups`. Positional references: "part 2", "part 4", "part 5", "Case 1 of", "Proof A", "Proof B", "Exercise 11", "above". `grp.permutations.cayley.proof-left-multiplication` already numbers its steps in the body and has a remark after the square, which becomes a last part `remarks`.

**To write (6).** N01, N02, N03, N04, N05, N06.

**Proposed problems.** `x.grp.actions.actions-on-cosets.05`, `x.grp.permutations.cayley.01`, `x.grp.permutations.cayley.09`, `x.grp.actions.n-factorial.01`.

### factorial

**Usable as they stand (0).** None.

**To edit, contract form only (6).** `grp.actions.core-nontrivial-criterion`, `grp.actions.eg-bounds-and-hypotheses`, `grp.actions.false-index-of-core-is-n-factorial`, `grp.actions.false-index-three-is-normal-in-an-infinite-group`, `grp.actions.index-three`, `grp.actions.prime-index-quotient.proof-read-the-point-stabiliser`.

**To edit, with a defect (19).**

- `grp.actions.n-factorial`. Numbered statement, three conclusions and a closing paragraph on which need finiteness: parts `kernel`, `index-of-the-core`, `index-in-h`, `remarks`. A second change, to be entered separately in the pull request: two proofs (`grp.actions.index-three.proof-transitive-subgroups-of-s3`, `grp.actions.simple-group-embeds-in-an.proof-intersect-with-the-even-permutations`) take a homomorphism $\psi \colon G \to S_n$ with kernel $N$ "by the proof of part 2". The part `index-of-the-core` should state that homomorphism, so that it can be cited from the statement.
- `grp.actions.coset-stabiliser-core-factorial-index`, `grp.actions.prime-index-quotient`, `grp.order.finite-index-core-factorial-bound`. Stubs. The first is conclusion 3 of `grp.actions.n-factorial`; the second restates conclusions 1 to 3 for a prime index; the third, in the cluster `order`, is conclusion 2 again and has no relation to `grp.actions.n-factorial`.
- `grp.actions.power-lands-in-subgroup`, `grp.actions.power-lands-in-subgroup.proof-pigeonhole-on-cosets`, `grp.cosets.power-lands-in-finite-index`. One fact twice: for a subgroup of index $n$, some power $g^k$ with $1 \le k \le n$ lies in $H$. The statement in `cosets` is the fuller one and already names the set of such $k$. Relate the two (`grp.actions.power-lands-in-subgroup` adds only that $g^{n!}$ lies in the core); the proof cites "part 2".
- `grp.actions.n-factorial.proof-act-on-cosets`, `grp.actions.n-factorial.proof-stabiliser-acts-on-the-other-cosets`, `grp.actions.n-factorial.proof-stabiliser-acts-on-the-other-cosets.comparison`, `grp.actions.core-nontrivial-criterion.proof-an-embedding-would-force-divisibility`, `grp.actions.index-three.proof-transitive-subgroups-of-s3`, `grp.actions.eg-s4-on-cosets-of-d4`, `grp.actions.false-index-of-core-is-n-factorial.witness`, `grp.actions.false-non-normal-index-n-gives-all-of-sn`, `grp.actions.false-non-normal-index-n-gives-all-of-sn.witness`, `grp.actions.false-index-three-is-normal-in-an-infinite-group.witness`. Positional references: "Part 1" to "Part 3" as headings, "A second proof of part 3", "Proof B below", "the proof of part 2 of", "Exercise 1", "Exercise 10", "the example of $S_4$ above", "the second case of the opening pair".
- `grp.actions.pair-twelve-elements-on-three-cosets`. Wrong kind: a guided activity filed as a comparison; it ends "The theorem below says that this always happens".
- `tech.compare-the-order-with-n-factorial`. Technique of one sentence, no title, grain or components.

**To write (0).** None found.

**Proposed problems.** `x.grp.actions.n-factorial.02`, `x.grp.actions.n-factorial.07`, `x.grp.actions.n-factorial.08`, `x.grp.actions.n-factorial.10`, `x.grp.actions.n-factorial.11`.

### smallest-prime

**Usable as they stand (0).** None.

**To edit, contract form only (11).** `grp.actions.smallest-prime-index`, `grp.actions.small-primes-missing-from-h`, `grp.actions.false-prime-index-is-normal`, `grp.actions.false-largest-prime-index-is-normal`, `grp.actions.false-smallest-prime-index-exists`, `grp.actions.false-smallest-prime-index-exists.witness`, `grp.actions.false-normal-only-if-smallest-prime`, `grp.actions.false-normal-only-if-smallest-prime.witness`, `tech.use-the-smallest-prime-divisor.eg-index-two`, `tech.use-the-smallest-prime-divisor.false-index-p-squared`, `tech.use-the-smallest-prime-divisor.false-index-p-squared.witness`.

**To edit, with a defect (15).**

- `grp.actions.smallest-prime-index.proof-index-of-core-divides-p-minus-one-factorial`, `grp.actions.smallest-prime-index.proof-orbits-of-h-on-cosets-are-points`, `grp.actions.smallest-prime-index.proof-orbits-of-h-on-cosets-are-points.comparison`, `grp.actions.small-primes-missing-from-h.proof-orbits-of-h-on-its-cosets-again`, `grp.actions.small-primes-missing-from-h.proof-squeeze-the-index-of-the-core`, `grp.actions.eg-normal-by-core-arithmetic`, `grp.actions.false-prime-index-is-normal.witness`, `grp.actions.false-largest-prime-index-is-normal.witness`, `tech.use-the-smallest-prime-divisor.eg-index-p`. Positional references: "Proof A", "Proof B", "part 1", "part 3", "Exercises 7 and 8", "this lesson", "proved below in both ways", "the lesson on the fixed-point congruence", "the first false statement below", "Exercise 2". The comparison is the heaviest: three paragraphs, each of which names its neighbours by position. It becomes parts `what-differs`, `what-each-shows`, `which-generalises`, its prose kept.
- `grp.cosets.index-two-normal`, `grp.cosets.normality-at-index-two`, `grp.cosets.index-two-normal.proof-action-on-the-two-cosets`. `grp.cosets.index-two-normal` has two numbered conclusions and three proofs labelled A, B, C; `grp.cosets.normality-at-index-two` is its second conclusion in one sentence and is the target of the proof by the action on two cosets, which opens "Proof C of part 2" and cites "the first paragraph of Proof A". Only that proof is wanted here; the family belongs to the cluster `cosets`.
- `tech.use-the-smallest-prime-divisor`. Technique of one sentence, no title, grain or components.
- `grp.sylow.false-index-a-prime-not-smallest`, `grp.sylow.false-index-a-prime-not-smallest.witness`. The refuted claim `grp.actions.false-prime-index-is-normal` again, in the cluster `sylow`, with the same witness in $S_3$ and no relation. Add the relation.

**To write (2).** N03, N04.

**Proposed problems.** `x.grp.actions.n-factorial.03`, `x.grp.actions.n-factorial.04`, `x.grp.actions.n-factorial.06`, `x.grp.actions.n-factorial.09`, `x.grp.actions.n-factorial.16`.

### maps

**Usable as they stand (4).** `grp.actions.equivariant-automorphisms-act-regularly`, `grp.actions.equivariant-automorphisms-act-regularly.proof-determine-by-one-value`, `grp.actions.torsor`, `grp.actions.torsor-choice-of-origin`.

**To edit, contract form only (7).** `grp.actions.false-there-is-always-an-equivariant-map`, `grp.actions.false-isomorphism-of-actions-is-unique`, `grp.actions.false-isomorphism-of-actions-is-unique.witness`, `grp.actions.false-conjugate-inside-means-normalises`, `grp.actions.false-conjugate-inside-means-normalises.witness`, `grp.actions.coset-actions-isomorphic-iff-conjugate.proof-maps-both-ways.comparison`, `grp.actions.automorphisms-of-a-coset-space`.

**To edit, with a defect (10).**

- `grp.actions.maps-between-coset-spaces`, `grp.actions.cosets-fixed-by-a-subgroup`. Numbered statements, three and two conclusions.
- `grp.actions.maps-between-coset-spaces.proof-determined-by-the-image-of-the-base-coset`, `grp.actions.automorphisms-of-a-coset-space.proof-right-multiplication-by-the-normaliser`, `grp.actions.cosets-fixed-by-a-subgroup.proof-unwind-the-fixing-condition`, `grp.actions.transitive-is-coset-action.proof-maps-out-of-cosets-are-fixed-points`, `grp.actions.transitive-is-coset-action.proof-maps-out-of-cosets-are-fixed-points.comparison`, `grp.actions.coset-actions-isomorphic-iff-conjugate.proof-maps-both-ways`, `grp.actions.false-there-is-always-an-equivariant-map.witness`, `grp.actions.eg-cube-and-its-coset-spaces`. Positional references: "Part 1" to "Part 3" as headings, "part 1 of", "part 3 of", "part 4", "the lemma", "part 2".

**To write (2).** N07, N08.

### pieces

**Usable as they stand (1).** `grp.actions.orbit-equation`.

**To edit, contract form only (5).** `grp.actions.orbit-equation.proof-sum-over-orbits`, `grp.actions.decomposition-into-transitive-actions.proof-restrict-to-an-orbit`, `grp.actions.orbit-representatives`, `grp.actions.false-equal-fixed-point-counts-isomorphic.witness`, `grp.actions.orbits-partition`.

**To edit, with a defect (4).**

- `grp.actions.decomposition-into-transitive-actions`, `grp.actions.decomposition-into-orbits`. Numbered statements, four and three conclusions. The two overlap: conclusion 1 of the second is conclusion 3 of the first with each orbit replaced by a coset space.
- `grp.actions.decomposition-into-orbits.proof-orbit-by-orbit`, `grp.actions.false-equal-fixed-point-counts-isomorphic`. Positional references: "Part 1" to "Part 3" as headings, "part 5".

**To write (0).** None found.

### factorise

**Usable as they stand (4).** `grp.cosets.factorisation`, `grp.cosets.factorisation-reverses`, `grp.cosets.factorisation-iff-count`, `grp.cosets.factorisation-iff-count.proof-product-formula`.

**To edit, contract form only (4).** `grp.actions.transitive-subgroup-factorisation.proof-count-with-the-product-formula`, `grp.actions.transitive-subgroup-factorisation.proof-count-with-the-product-formula.comparison`, `grp.actions.false-large-subgroup-is-transitive`, `grp.actions.false-large-subgroup-is-transitive.witness`.

**To edit, with a defect (8).**

- `grp.actions.transitive-subgroup-factorisation`. Numbered statement, three conclusions.
- `grp.actions.transitive-subgroup-factorisation-finite`, `grp.linear.transitive-subgroup-factorisation`, `grp.linear.transitive-subgroup-factorisation.proof-correct-by-a-stabiliser-element`. One theorem three times: the stub in `actions` is conclusions 1 and 2 for a finite group, and the statement in `linear`, with its own proof, is one direction of conclusion 1.
- `grp.actions.transitive-subgroup-factorisation.proof-correct-by-a-stabiliser-element`. Positional references: "Part 1" to "Part 3" as headings.
- `tech.frattini-argument`, `grp.products.regular-normal-subgroup-stabiliser-action`, `grp.products.regular-normal-subgroup-stabiliser-action.proof-identify-points-with-the-regular-subgroup`. Stubs.

**To write (0).** None found.

### regular

**Usable as they stand (3).** `grp.actions.regular-action`, `grp.actions.regular-is-the-group-itself`, `grp.actions.equivariant-automorphisms-act-regularly`.

**To edit, contract form only (11).** `grp.permutations.regular-representations-centralise`, `grp.permutations.cycle-type-of-a-translation`, `grp.permutations.order-twice-odd`, `grp.permutations.order-twice-odd.proof-sign-of-the-regular-representation`, `grp.permutations.eg-cayley-quaternion`, `grp.permutations.eg-cayley-integers`, `grp.permutations.eg-cayley-minimal-degrees`, `grp.permutations.false-regular-image-is-normal`, `grp.permutations.pair-cayley-tables-of-c4-and-v4`, `grp.actions.abelian-faithful-transitive-is-regular`, `grp.actions.abelian-faithful-transitive-is-regular.proof-commute-and-move.comparison`.

**To edit, with a defect (14).**

- `grp.permutations.minimal-degree`. Headed "Definition and remarks"; the third remark is a small theorem with its proof.
- `grp.permutations.right-translations-centraliser-by-inversion`, `grp.permutations.finite-group-embeds-in-alternating-of-double-degree`. Stubs.
- `grp.permutations.regular-representations-centralise.proof-a-map-commuting-with-left-translations-is-a-right-translation`, `grp.permutations.regular-representations-centralise.proof-conjugate-by-inversion`, `grp.permutations.regular-representations-centralise.proof-conjugate-by-inversion.comparison`, `grp.permutations.cycle-type-of-a-translation.proof-cycles-are-right-cosets`, `grp.permutations.cycle-type-of-a-translation.proof-every-point-returns-after-m-steps`, `grp.permutations.cycle-type-of-a-translation.proof-every-point-returns-after-m-steps.comparison`, `grp.permutations.eg-cayley-klein-four-in-s4`, `grp.permutations.false-regular-image-is-normal.witness`, `grp.actions.abelian-faithful-transitive-is-regular.proof-stabiliser-equals-kernel`, `grp.actions.abelian-faithful-transitive-is-regular.proof-commute-and-move`. Positional references: "Proof A", "Proof B", "Part 3", "part 2", "Exercise 1", "above".
- `grp.classification.twice-odd-index-two`. The corollary of `grp.permutations.order-twice-odd` for a group of order twice an odd number, stated again in the cluster `classification` with two further numbered conclusions and no relation between the two.

**To write (0).** None found.

### blocks

**Usable as they stand (0).** None.

**To edit, contract form only (2).** `grp.linear.two-transitive-action-is-primitive`, `grp.linear.two-transitive-action-is-primitive.proof-intersect-a-block-with-its-translate`.

**To edit, with a defect (12).**

- `grp.permutations.block`, `grp.linear.primitive-actions-and-blocks`. One definition twice. The one in `permutations` defines a block and its block system; the one in `linear` repeats it and adds "primitive" and "2-transitive". Keep the first as the definition of a block and let the second define primitivity and cite it.
- `grp.linear.primitive-iff-maximal-stabiliser`, `grp.linear.primitive-iff-maximal-stabiliser.proof-blocks-are-orbits-of-overgroups`. Numbered statement, four conclusions; "above".
- `grp.permutations.block-size-divides-degree`, `grp.permutations.block-size-divides-degree.proof-count-the-parts-of-the-block-system`, `grp.permutations.false-transitive-is-primitive`, `grp.permutations.false-transitive-is-primitive.witness`, `grp.permutations.false-primitive-is-2-transitive`, `grp.permutations.false-primitive-is-2-transitive.witness`, `tech.blocks-are-unions-of-suborbits`, `tech.use-orbits-of-a-normal-subgroup-as-blocks`. Stubs of one to three sentences.

**To write (2).** N07, N08.

### simple

**Usable as they stand (0).** None.

**To edit, contract form only (1).** `grp.actions.simple-group-embeds-in-an`.

**To edit, with a defect (10).**

- `grp.actions.simple-group-index-bound`, `grp.actions.simple-group-index-bound.proof-test-the-two-kernels`, `grp.permutations.small-index-in-an`, `grp.permutations.small-index-in-an.proof-act-on-the-cosets-and-use-simplicity`, `grp.permutations.small-index-in-sn`, `grp.permutations.small-index-in-sn.proof-kernel-of-the-coset-action`, `grp.permutations.false-index-n-subgroup-fixes-a-point`, `grp.permutations.false-index-n-subgroup-fixes-a-point.witness`. Stubs. `grp.actions.simple-group-index-bound` restates `grp.actions.simple-group-embeds-in-an`.
- `grp.actions.simple-group-embeds-in-an.proof-intersect-with-the-even-permutations`. Positional references: "part 1 of", "the proof of part 2".
- `grp.sylow.simple-embeds-in-alternating`. Its first conclusion is `grp.actions.simple-group-embeds-in-an` again; its second is the same for the action on Sylow subgroups and belongs to issue 581; "Proof A".

**To write (0).** None found.

### Atoms that do not exist

Kinds are those of the schema. Working titles are for the ticket and are not IDs. Each proof is its own atom.

- **N01 (statement). The kernel of a transitive action is the core of a point stabiliser.** Let $G$ act transitively on $X$ and let $x \in X$. Then the kernel of the action is $\operatorname{core}_G(G_x)$, the largest normal subgroup of $G$ contained in $G_x$; so the action is faithful exactly when $G_x$ contains no normal subgroup of $G$ other than $\lbrace e \rbrace$. For an action that is not transitive the kernel is the largest normal subgroup contained in every point stabiliser, and it can be smaller than the core of one of them.
  *Wanted by:* kernel.
  *Checked:* Body search over all kinds for "kernel … largest normal subgroup … stabiliser" and "largest normal subgroup contained in a/every/each point stabiliser": 1 hit, the comparison `grp.actions.coset-action.proof-kernel-is-largest-normal-subgroup-inside.comparison`, which says it in prose with the example of $S_3$ on three points and one more fixed point. `grp.actions.kernel-of-left-coset-action` is the case $X = G/H$; `grp.actions.kernel-is-intersection-of-stabilisers` gives the intersection and not the core.
- **N02 (proof). Proof of N01 by conjugating one stabiliser round the orbit.** The kernel is the intersection of the stabilisers (`grp.actions.kernel-is-intersection-of-stabilisers`); in a transitive action these are the conjugates of $G_x$ (`grp.actions.stabilisers-conjugate`); their intersection is the core (`grp.cosets.core`). The remark on the non-transitive case carries the witness from the comparison.
  *Wanted by:* kernel.
  *Checked:* As for N01.
- **N03 (statement). Normality read on the coset space.** For a subgroup $H$ of $G$ the following are equivalent: (a) $H$ is normal in $G$; (b) every element of $H$ fixes every left coset of $H$; (c) the kernel of the action of $G$ on $G/H$ is $H$; (d) all points of $G/H$ have the same stabiliser. When they hold, $g \cdot aH = (gH)(aH)$ in the quotient group: the action is the quotient $G/H$ acting on itself by left multiplication, with $G$ acting through its projection.
  *Wanted by:* kernel, smallest-prime. Waits for Q05 of the map of issue 582 (section 5).
  *Checked:* Body search over all kinds for "fixes every coset", "fix every (left) coset", "acts trivially on the cosets/$G/H$": 18 hits. The equivalence of (a) and (b) is the last paragraph of `grp.actions.smallest-prime-index.proof-orbits-of-h-on-cosets-are-points` and a sentence of its comparison; (a) and (c) are the last clause of `grp.actions.coset-action`; `x.grp.actions.actions-on-cosets.02` sets (b) as a true-or-false question. No statement holds the equivalences. Search for the quotient acting on itself through the projection (12 hits): none on coset actions.
- **N04 (proof). Proof of N03.** (a) to (c) from `grp.actions.kernel-of-left-coset-action`, since a normal subgroup is its own core; (c) to (b) because the kernel fixes every point; (b) to (a) by reading $haH = aH$ as $a^{-1}ha \in H$ for all $a$; (a) and (d) from the stabilisers $aHa^{-1}$. No finiteness is used.
  *Wanted by:* kernel, smallest-prime.
  *Checked:* As for N03.
- **N05 (statement). Faithful transitive actions are subgroups with trivial core.** A group $G$ has a faithful transitive action on a set of $n$ points if and only if it has a subgroup of index $n$ whose core is trivial. The trivial subgroup is always one, of index $|G|$: that is Cayley's theorem. A faithful action need not be transitive: in general $G$ acts faithfully on $n$ points exactly when there are subgroups $H_1, \dots, H_r$ whose indices add up to $n$ and whose cores meet in $\lbrace e \rbrace$.
  *Wanted by:* kernel.
  *Checked:* Body search over all kinds for "core-free", "core free", "trivial core", "core is trivial", "core of $H$ is $\lbrace e \rbrace$": 15 hits, all inside examples, witnesses, proofs and solutions (`grp.actions.eg-bounds-and-hypotheses`, `x.grp.actions.n-factorial.17`, `grp.sylow.order-12.proof-act-on-cosets`). `grp.permutations.minimal-degree` defines the least $n$ and does not say how subgroups decide it; `grp.permutations.false-cayley-degree-is-least.witness` has the intransitive embedding of $C_6$ in $S_5$.
- **N06 (proof). Proof of N05.** From `grp.actions.transitive-is-coset-action` and N01 for the transitive case; from `grp.actions.decomposition-into-orbits` and `grp.actions.kernel-is-intersection-of-stabilisers` for the general one.
  *Wanted by:* kernel.
  *Checked:* As for N05.
- **N07 (statement). An equivariant map between coset spaces has uniform fibres.** Let $H, K \le G$ and $a \in G$ with $a^{-1}Ha \le K$, and let $f \colon G/H \to G/K$, $f(gH) = gaK$. Then $f$ is onto; its fibre over $aK$ is the set of cosets of $H$ contained in $aKa^{-1}$; every fibre is a translate of that one and is a block of $G/H$; and each fibre has $[K : a^{-1}Ha]$ points. For $H \le K$ and $a = e$ this is the projection $gH \mapsto gK$, with fibres of size $[K:H]$, and for a finite index it gives $[G:H] = [G:K][K:H]$.
  *Wanted by:* maps, blocks.
  *Checked:* Body search over all kinds for `G/H \to G/K`, `G/K \to G/H`, `gH \mapsto gK`: 10 hits. `grp.actions.maps-between-coset-spaces` lists the maps and says nothing of their fibres; the content is set as the problem `x.grp.actions.actions-on-cosets.13`, for a finite index, with no statement to cite; `grp.linear.primitive-iff-maximal-stabiliser` has the blocks $K \cdot x$ without the map. `grp.cosets.index-multiplicative` is the count, proved by refining a partition.
- **N08 (proof). Proof of N07.** $f(gH) = aK$ exactly when $a^{-1}ga \in K$; translate by $g$ for the other fibres; conjugation by $a^{-1}$ carries the cosets of $H$ in $aKa^{-1}$ to the cosets of $a^{-1}Ha$ in $K$. The count is an instance of `grp.order.uniform-fibres`.
  *Wanted by:* maps, blocks.
  *Checked:* As for N07; the solution of `x.grp.actions.actions-on-cosets.13` is the nearest existing argument and was not opened.

### Summary

| Development | Usable | To edit: contract form only | To edit: with a defect | To edit: total | To write | Proposed problems |
|---|---|---|---|---|---|---|
| transitive | 7 | 10 | 16 | 26 | 0 | 4 |
| conjugate | 0 | 4 | 8 | 12 | 0 | 4 |
| kernel | 3 | 12 | 17 | 29 | 6 | 4 |
| factorial | 0 | 6 | 19 | 25 | 0 | 5 |
| smallest-prime | 0 | 11 | 15 | 26 | 2 | 5 |
| maps | 4 | 7 | 10 | 17 | 2 | not proposed |
| pieces | 1 | 5 | 4 | 9 | 0 | not proposed |
| factorise | 4 | 4 | 8 | 12 | 0 | not proposed |
| regular | 3 | 11 | 14 | 25 | 0 | not proposed |
| blocks | 0 | 2 | 12 | 14 | 2 | not proposed |
| simple | 0 | 1 | 10 | 11 | 0 | not proposed |
| **Distinct atoms across the inquiry** | **19** | **73** | **133** | **206** | **8** | **22** |

Rows do not overlap among the atoms to edit: each atom is listed under the first development that shows it. `grp.actions.regular-action`, `grp.actions.regular-is-the-group-itself` and `grp.actions.equivariant-automorphisms-act-regularly` are usable in two rows, and N03, N04, N07, N08 are each wanted by two. An atom is never usable in one row and to edit in another.

Four patterns account for nearly all the defects, and each is one sweep across the four lessons:

1. **Numbered conclusions and the proofs that cite them by number.** Their proofs head each paragraph "Part n".
2. **Stubs beside the statements they came from.** The curation that gave each proof an exact target left one-sentence atoms for single conclusions. They are right as targets and bare as text.
3. **Proof labels and exercise numbers** from the source lessons.
4. **One conclusion in two clusters**: the index of the core (`actions`, `order`), the power that lands in $H$ (`actions`, `cosets`), the transitive subgroup (`actions`, `linear`), the block (`permutations`, `linear`), a simple group inside $A_n$ (`actions`, `sylow`), order twice an odd number (`permutations`, `classification`), "prime index is normal" refuted (`actions`, `sylow`), isomorphic subgroups conjugate refuted (`actions`, `permutations`).

**Order of work for stage 2.** The spine in the order **transitive**, **kernel**, **conjugate**, **factorial**, **smallest-prime**, since `grp.actions.coset-action` and the stubs for its conclusions are cited by everything after. N01 to N06 with **kernel**; N03 and N04 before **smallest-prime**.

## 7. What I am unsure of

**Boundary and shape**

1. *Whether **transitive** and **conjugate** are one development.* They are two here because the first already holds a construction, a definition and a theorem. A reader may feel the theorem unfinished until conjugacy is settled.
2. *Whether **kernel** is right to absorb Cayley's theorem.* The usual order teaches Cayley first and the coset action as its generalisation. Here it arrives second, as a case, and the atoms of `permutations/07-cayley`, written the usual way, are shown slightly against their grain.
3. *Whether **factorial** and **smallest-prime** are one.* The catalogue has them in one lesson.
4. *How much of `permutations` belongs.* I took one lesson of ten. If the inquiry was meant to hold the symmetric group itself, the boundary is wrong.
5. *Whether **blocks** and **simple** are premature.* Their atoms are mostly stubs, and **simple** assumes the simplicity of $A_n$. They are on the map to show the boundary.
6. *Whether **maps** is a connection or spine.* Its theorem gives the second proof of both spine theorems and the comparison that explains the first. I kept it off the spine to keep the spine short.

**The commission**

7. *Parts in place of splits.* I followed the precedent of `grp.actions.orbits-on-cosets-are-double-cosets`: a numbered statement keeps its ID and gets named parts. If the owner prefers one conclusion per atom, the stubs already exist to receive them, and the parents shrink to their first conclusion. That is a different and larger stage 2.
8. *The stubs.* "Keep the prose" has nothing to act on. I counted them as edits; a reviewer may reasonably count them as new atoms that need the same review.
9. *The change to `grp.actions.n-factorial`* (stating the homomorphism to $S_n$) alters what the atom asserts, slightly. It is entered separately for that reason.
10. *Which atoms another inquiry lists.* The comparison in section 5 is by ID against three draft maps read once, late. It does not see an atom that another map wants under a different division.
11. *The contract-form-only tier was judged by pattern.* An atom there may hold a positional phrase the pattern does not know, or a defect of mathematics. A second reader should open a sample.
12. *The assumed atoms.* `grp.actions.action`, `grp.actions.orbit` and `grp.actions.stabiliser` are in no map's commission, and every development of this inquiry cites them. They are shown in a development of the first inquiry. Someone should be given them; I did not take them because they are not about cosets.

**Where the search was not strong enough**

13. It finds phrases. N01, N03 and N05 are each present in the catalogue as a sentence inside a comparison, a proof or a solution; I judged that none exists as a statement, and a differently worded statement in `homomorphisms`, `order` or `series` could have escaped.
14. Solutions were searched by phrase and not read; two of the four problem pools were read only by sample.

**Mathematics a second agent should check**

15. N01, the clause for actions that are not transitive.
16. N03: that the four conditions are equivalent with no finiteness, and the description of the action through the quotient.
17. N05, the general clause: indices adding to $n$ and cores meeting trivially. It allows repeated subgroups and the case $H_i = G$ (a fixed point).
18. N07: the fibre over $aK$ and its size $[K : a^{-1}Ha]$, and that every fibre is a block.
19. Interconnection 3: that the isomorphisms $G/H \to X$ correspond to the points of $X$ with stabiliser exactly $H$ and form a torsor for $N_G(H)/H$. It follows from `grp.actions.maps-between-coset-spaces` and `grp.actions.automorphisms-of-a-coset-space` as I read them; I did not write the argument out.
