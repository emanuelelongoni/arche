# A map of the first level-2 unit

> **Replaced on 24 December 2026.** The plan of the readings is now [docs/proposals/levels](../proposals/levels/README.md). This map is kept for its reasoning and is no longer updated; the site does not read it.

**Status: 20 December 2026. A proposal, written by Fable as planning for level 2 and as a commission to level 0. Nothing here has been reviewed by another agent, and the owner has ruled on none of it.** It follows [the vision](vision.md) (section 5), [the strategy](strategy.md#building-by-levels) and [the gluing trial](gluing-trial.md). "Level-2 unit" is used for the thing being mapped, since its name is open (vision, open question 7).

The one development that exists, [`dev.grp.cosets.product-formula.ambiguity`](../../library/developments/dev.grp.cosets.product-formula.ambiguity.md), and the 23 atoms it shows are being revised in another session. They appear below as they stood at commit `3c77a46de` and are marked †. No development, atom or ticket was written for this map.

The ring theory inquiries are planned in [maps/ring-theory.md](maps/ring-theory.md) (proposed, not reviewed).

Each development has a short handle in bold (**lagrange**, **orbit**, and so on) used throughout. The handles are for this document only.

## 1. What the unit is about

**The question.** A formula with a quotient in it, such as $|G|/|H|$, $|G|/|G_x|$ or $|H||K|/|H \cap K|$, says that something was counted the same number of times over every point. Why the same number, and what, exactly, are the things counted over one point?

**The answer the unit teaches.** In each case there is a map out of a set that a group acts on, the things counted over one point are a fibre of that map, and the fibres have one size because a single subgroup moves each fibre around freely and transitively. For Lagrange the subgroup is $H$, for orbit and stabiliser it is $G_x$, for the product formula it is $H \cap K$. Once this is seen, three further things can be asked, and they are the rest of the unit: what the count becomes when the subgroup changes from fibre to fibre (double cosets, where division gives way to a sum); what a fibre is as an object, given that it is a copy of a group with no element entitled to be the identity (torsors); and what happens to the whole picture in linear algebra, where the same formula holds for dimensions and one proof transfers, one transfers only under a hypothesis, and one does not transfer at all.

**The boundary, and why it replaces "counting cosets".** The earlier guess (Lagrange and index, the product formula, orbit and stabiliser, double cosets) named four topics. They are all here. What the guess lacked was a reason for these four and no others, and a reason for the owner's own continuation into Grassmann's formula to belong. Stated as *uniform fibres*, the unit has a test for membership: a development belongs if its subject is a fibre that is uniform, a fibre that fails to be, or the nature of the fibre itself.

By that test the following are outside, each as a neighbour and not a part:

- the class equation, fixed-point congruences and Cauchy's theorem (sums over orbits used to prove existence; the neighbouring unit that **burnside** points toward);
- quotient groups and the isomorphism theorems as a subject (here the first and second are assumed, by **iso-fails** only);
- Dedekind's law and the lattice of subgroups (the catalogue has them next to the product formula, in `lessons/groups/cosets/06`, but their question is about order, not counting);
- complements, splitting and extensions as a subject (**basis-fails** uses one definition and one witness).

Linear algebra enters only as the far side of three connections. The unit does not teach it, and section 5 shows that the catalogue cannot yet support even that much.

## 2. The developments

Eleven: five on the spine, three that exist only for a connection, three tangents. Capabilities are the seven words defined in [the gluing trial](gluing-trial.md#the-capabilities-defined). An atom numbered N01 to N35 does not exist yet and is specified in section 5.

### Spine

**lagrange. Why do all the cosets of a subgroup have the same size?**

- *Purpose.* Lagrange's theorem read as a statement about the map $g \mapsto gH$: its fibres are the cosets, each is $H$ translated, and so $|G|$ is a product. The index and the tower law follow as the same count repeated. A transversal appears as a choice of one point in each fibre, and with it a bijection $G \to T \times H$ that depends on the choice.
- *Assumes.* `apply` on `grp.foundations.subgroup` and on `grp.order.equivalence-and-partition`; `read` on `grp.cosets.coset`.
- *Leaves the reader able to.* `reconstruct` the proof of `grp.cosets.lagrange` and `explain` it (which step uses inverses, what survives for an infinite group); `apply` `grp.cosets.coset-equality` and `grp.cosets.index-multiplicative`; `state` N01, the general principle that the unit returns to.
- *Why it belongs.* It is the first uniform fibre, and the only one in which the fibre is visibly the subgroup itself.

**orbit. Why are the fibres of an orbit map cosets?**

- *Purpose.* For an action and a point $x$, the map $g \mapsto g \cdot x$ has as fibres the cosets of the stabiliser. That gives a bijection first and a count second. Lagrange is recovered twice, as $G$ acting on $G/H$ and as $H$ acting freely on $G$, and the reader is told which of the two theorems rests on the other.
- *Assumes.* `read` on `grp.actions.action` and `grp.cosets.index`; `apply` on `grp.cosets.coset-equality`; `state` on `grp.cosets.lagrange`.
- *Leaves the reader able to.* `reconstruct` `grp.actions.transporter-is-coset` and `grp.actions.orbit-stabiliser-bijection`; `apply` `grp.actions.orbit-stabiliser-finite-count`; `recognise` an orbit map that is not a homomorphism; `explain` why a monoid action fails (`grp.actions.false-monoid-orbit-stabiliser`).
- *Why it belongs.* It supplies the general reason for uniform fibres, which **ambiguity** then finds inside the product formula.

**hk-size. How large is the set of products $HK$?**

- *Purpose.* A first meeting. The set $HK$, the fact that it need not be a subgroup, the formula with one proof (by slabs of $K$), and immediate use: two large subgroups must meet, a factorisation is recognised by a count. Low load, many small computations.
- *Assumes.* `apply` on `grp.foundations.subgroup`, `grp.foundations.intersection-of-subgroups`, `grp.cosets.coset-equality` and `grp.cosets.lagrange`.
- *Leaves the reader able to.* `state` and `apply` `grp.cosets.product-formula`; `recognise` when $HK$ is a subgroup (`grp.cosets.product-is-subgroup`); `apply` `grp.cosets.intersection-lower-bound`.
- *Why it belongs.* The existing development assumes exactly this ("you have seen the formula, and you have seen it proved") and nothing in the library yet provides it as a development.

**ambiguity. How many ways can an element of $HK$ be written?** (exists: `dev.grp.cosets.product-formula.ambiguity`)

- *Purpose.* What the division by $|H \cap K|$ counts; where each hypothesis is spent; the same count as pairs sorted by their product, as slabs of $K$, and as an orbit of $H \times K$; the first place the count goes wrong.
- *Assumes.* As its front matter says: `apply` on subgroup, intersection, coset equality and Lagrange; `state` on `grp.actions.orbit-stabiliser-bijection` and `grp.cosets.product-formula`.
- *Leaves the reader able to.* `reconstruct` and `explain` `grp.cosets.product-fibres`; `reconstruct` both proofs of the formula; `explain` the formula (why subsets fail, why $HK$ need not be a subgroup); see the three proofs as one.
- *Why it belongs.* It is the centre. Every other development either prepares one of its sections or departs from one.

**double. What becomes of the count in a double coset?**

- *Purpose.* Section 5 of **ambiguity** made into its own study. The map $(h,k) \mapsto hgk$ still has uniform fibres, but the subgroup is $H \cap gKg^{-1}$ and it changes with $g$. So $G$ is cut into double cosets of different sizes, $|G|$ is a sum and not a product, and there is no Lagrange's theorem for double cosets.
- *Assumes.* `reconstruct` on `grp.cosets.product-fibres`; `apply` on `grp.actions.orbit-stabiliser-bijection` and `grp.actions.orbits-partition`; `read` on `grp.cosets.conjugate-subgroup`.
- *Leaves the reader able to.* `state` and `apply` `grp.cosets.double-coset-counting`; `reconstruct` N06; `recognise` a double coset as an orbit in two ways (`grp.actions.double-cosets`, `grp.actions.orbits-on-cosets-are-double-cosets`); `explain` why the sizes differ.
- *Why it belongs.* It is the controlled failure. A reader who has only seen fibres be uniform does not yet know that uniformity was a fact.

### Connections (each exists only for a relation between other things)

**grassmann. Why does the dimension formula look like the product formula?** *Tangent; connection only.*

- *Purpose.* $\dim(U+W) = \dim U + \dim W - \dim(U \cap W)$ beside $|HK| = |H||K|/|H \cap K|$, proof by proof. Over a finite field the first is the logarithm of the second. Over any field the fibre proof becomes rank and nullity of the addition map, the slab proof becomes an isomorphism of quotients, the orbit proof becomes translation. The classical proof by extending a basis has no partner on the group side, and the development ends on that gap.
- *Assumes.* `reconstruct` on `grp.cosets.product-formula.proof-fibres-of-multiplication` and `grp.cosets.product-formula.proof-count-cosets-of-k-in-hk`; `explain` on `grp.cosets.product-formula`; `apply` on `grp.linear.rank-nullity` and `grp.order.basis-exists`; `read` on `lin.maps.linear`.
- *Leaves the reader able to.* `state` N12 and `reconstruct` its three proofs (N13, N14, N15); say which proof of one formula is which proof of the other.
- *Why it belongs.* It is where the owner's own study of this theorem went next, and it is the cleanest test of whether the three proofs in **ambiguity** were understood as three.

**iso-fails. Why does the first isomorphism theorem prove the dimension formula and not the product formula?** *Tangent; connection only; a failed transfer.*

- *Purpose.* Addition $U \times W \to U+W$ is a homomorphism, so its image is a quotient by its kernel. Multiplication $H \times K \to G$ is a homomorphism only when $H$ and $K$ commute elementwise. The repair is to change the group structure on the domain, which works exactly when one subgroup normalises the other and is then the second isomorphism theorem. In general no repair exists, because the image of a homomorphism is a subgroup and $HK$ need not be one. What survives without any normality is a bijection of coset spaces.
- *Assumes.* `state` on N12; `apply` on `grp.homs.first-isomorphism`; `recognise` on `grp.homs.homomorphism`; `read` on `grp.products.semidirect-product` and `grp.cosets.normaliser`.
- *Leaves the reader able to.* `explain` N20 to N23; `apply` N21; `explain` `grp.homs.second-isomorphism` as the case of the product formula in which the first isomorphism theorem does apply.
- *Why it belongs.* **ambiguity** says in one sentence that multiplication "is not a homomorphism". This is that sentence taken seriously.

**basis-fails. Why can a basis of the intersection be extended, and a subgroup not?** *Tangent; connection only; a failed transfer.*

- *Purpose.* The basis proof of Grassmann's formula chooses a complement of $U \cap W$ in $U$ and in $W$. Subspaces always have complements. Subgroups do not: in $Q_8$, with $H = \langle i \rangle$ and $K = \langle j \rangle$, the intersection $\lbrace \pm 1 \rbrace$ has no complement in $H$. What a group always has is a transversal, which is a complement that has given up being a subgroup, and with transversals the basis proof does transfer, as a fourth proof of the product formula.
- *Assumes.* `state` on N12 and `reconstruct` on N14; `apply` on `grp.cosets.transversal-unique-factorisation`; `read` on `grp.products.complement` and `grp.zoo.q8-subgroup-lattice`.
- *Leaves the reader able to.* `explain` N28 with its witness; `reconstruct` N25 and N27; say what a complement is a special case of.
- *Why it belongs.* It closes the correspondence that **grassmann** leaves open, and it is the natural door to **torsor**.

### Tangents

**torsor. What is a fibre of multiplication, if it is not a subgroup?** *Tangent; branches from section 1 of **ambiguity**, at the remark that the set of expressions "has no member that is entitled to be called the identity".*

- *Purpose.* A set on which a group acts freely and transitively: a copy of the group that has forgotten its origin. Cosets, transporters, the expressions of one element of $HK$, and the solutions of an inhomogeneous linear equation are all examples. A map whose fibres are torsors of one group is a family of them; a section is a choice of origin in every fibre at once; a transversal is a section; and two sections differ by a function into the group.
- *Assumes.* `apply` on `grp.cosets.product-fibre-inverse` and `grp.actions.transporter-is-coset`; `read` on `grp.actions.regular-action` and `grp.actions.equivariant-map`.
- *Leaves the reader able to.* `state` N30; `recognise` a torsor in the examples above; `explain` N31 (why the identification with the group is not canonical); `apply` N35.
- *Why it belongs.* It names the object that every spine development has been handling. The owner named it as the example of a tangent.

**index. What survives of the formula when nothing is finite?** *Tangent; branches from section 3 of **ambiguity**, at "its first part involves no counting and no finiteness".*

- *Purpose.* The bijection $h(H \cap K) \mapsto hK$ in an arbitrary group, and what follows from it with indices in place of orders: $[H : H \cap K] \le [G : K]$ with equality exactly when $HK = G$, Poincaré's inequality, coprime indices. Each is tested against infinite groups.
- *Assumes.* `state` on `grp.cosets.index`; `apply` on `grp.cosets.index-multiplicative`; `reconstruct` on `grp.cosets.product-formula.proof-count-cosets-of-k-in-hk`.
- *Leaves the reader able to.* `apply` `grp.cosets.index-of-intersection`, `grp.cosets.poincare` and `grp.cosets.coprime-indices`; `explain` which statements about orders have an index form and which do not.
- *Why it belongs.* It shows which of the three proofs in **ambiguity** was the strong one, by using the part of it that the other two cannot reach.

**burnside. How do you count orbits when the stabilisers differ?** *Tangent; branches from the end of **double**.*

- *Purpose.* Once fibres are not uniform, $|X|/|G|$ is no longer the number of orbits. Counting the pairs $(g, x)$ with $g \cdot x = x$ along both projections gives the number of orbits as an average. Applied to $H$ acting on $G/K$ it counts double cosets.
- *Assumes.* `apply` on `grp.actions.orbit-stabiliser-finite-count` and `grp.actions.orbits-partition`; `read` on `grp.cosets.double-coset` and `grp.actions.fixed-points`.
- *Leaves the reader able to.* `state`, `apply` and `reconstruct` `grp.actions.orbit-counting`; `apply` N09.
- *Why it belongs.* It answers the question **double** leaves open (how many double cosets are there?) with a count whose two projections both have non-uniform fibres. It is also the way out of the unit toward the class equation.

A twelfth candidate was considered and folded in: the correspondence between the fibre proof and the orbit proof. It is section 4 of **ambiguity**, where it reads well. It needs atoms of its own (N04, N05) but not a development of its own.

## 3. The partial order

### Edges

| From | To | Reason |
|---|---|---|
| lagrange | orbit | Orbit and stabiliser are stated with cosets, and the counting form uses Lagrange. |
| lagrange | hk-size | The slab proof counts cosets of $K$ inside $HK$. |
| hk-size | ambiguity | **ambiguity** assumes the formula stated and proved once. |
| orbit | ambiguity | Section 4 of **ambiguity** reads the count as an orbit. |
| ambiguity | double | **double** reruns the argument of its section 1 with $g$ inserted. |
| orbit | double | Double cosets are orbits, of $H$ on $G/K$ and of $H \times K$ on $G$. |
| ambiguity | grassmann | The correspondence needs all three proofs in hand. |
| grassmann | iso-fails | The failed transfer starts from the linear proof by rank and nullity. |
| grassmann | basis-fails | The failed transfer starts from the linear proof by extension of a basis. |
| ambiguity | torsor | The motivating example is the fibre of multiplication. |
| basis-fails | torsor | Optional. Either may be read first; the second gains, since a transversal is a section. |
| lagrange | index | Index and the tower law. |
| ambiguity | index | The slab proof, in its form without finiteness. |
| double | burnside | The question it answers is posed at the end of **double**. |
| orbit | burnside | The fixed-point count is orbit and stabiliser summed. |

Three developments also need atoms from outside the unit: **grassmann** needs elementary linear algebra (bases, rank and nullity); **iso-fails** needs the first isomorphism theorem and the definition of a semidirect product; **basis-fails** needs the definition of a complement.

### Diagram

Solid boxes and thick arrows are the spine. Rounded boxes are tangents; a double border marks a development that exists only for a connection. Dotted arrows leave the spine or run between tangents.

```mermaid
flowchart TD
    classDef spine fill:#1f3a5f,stroke:#1f3a5f,color:#ffffff;
    classDef tangent fill:#ffffff,stroke:#6b7280,color:#111827,stroke-dasharray: 4 3;
    classDef conn fill:#f3f4f6,stroke:#6b7280,color:#111827;

    L["lagrange<br/>Why do all cosets have one size?"]:::spine
    O["orbit<br/>Why are the fibres of an orbit map cosets?"]:::spine
    S["hk-size<br/>How large is HK?"]:::spine
    A["ambiguity (exists)<br/>How many ways can an element of HK be written?"]:::spine
    D["double<br/>What becomes of the count in a double coset?"]:::spine

    G(["grassmann<br/>Why does the dimension formula look the same?"]):::conn
    I(["iso-fails<br/>Why does the first isomorphism theorem not transfer?"]):::conn
    B(["basis-fails<br/>Why can a subgroup not be extended like a basis?"]):::conn

    T("torsor<br/>What is a fibre, if not a subgroup?"):::tangent
    X("index<br/>What survives when nothing is finite?"):::tangent
    U("burnside<br/>Counting orbits when stabilisers differ"):::tangent

    L ==> O
    L ==> S
    S ==> A
    O ==> A
    A ==> D
    O ==> D

    A -.-> G
    G -.-> I
    G -.-> B
    A -.-> T
    B -.-> T
    L -.-> X
    A -.-> X
    D -.-> U
    O -.-> U
```

### What the spine gives, and what each tangent adds

A reader who takes only the spine gets one idea carried through four settings and then broken: a quotient in a count is the size of a fibre; the fibre is a coset of a subgroup that can be named ($H$, $G_x$, $H \cap K$, $H \cap gKg^{-1}$); the hypotheses of each theorem are what make the fibres uniform; and when the subgroup varies, division becomes a sum. That reader can prove each of the four formulas in more than one way and say what each proof costs. The spine stays inside finite group theory and needs no linear algebra.

- **grassmann** adds the recognition that this is not a fact about groups: the same proofs, minus one, give the dimension formula.
- **iso-fails** adds the reason the most familiar proof of the linear formula is unavailable for groups, and with it a new reading of the second isomorphism theorem.
- **basis-fails** adds the difference between a complement and a transversal, and a fourth proof of the product formula.
- **torsor** adds a name and a definition for the object the spine keeps meeting, and the idea of a section.
- **index** adds everything the formula says about infinite groups.
- **burnside** adds the right count for the non-uniform case, and leads out of the unit.

## 4. The interconnections to be written at level 2

Each is a statement to be made to the reader, with the place it would be told. None is a development.

1. **One element, five guises.** The same $x \in H \cap K$ is the label on a second expression, the difference between two names of a slab, the element $(x,x)$ of a stabiliser, the vector $(x,-x)$ in the kernel of addition, and an element of the group whose torsor the fibre is. Told in a retrospect at the end of the unit, and shown on the map of connections.
2. **Which theorem is prior.** Lagrange is orbit and stabiliser for $G$ on $G/H$; the counting form of orbit and stabiliser uses Lagrange; the bijection form uses neither. Told at the opening of **orbit**, pointing back to **lagrange**. Needs N02.
3. **A principle with four instances.** N01, stated once in **lagrange**, is cited by name at the corresponding line of **orbit**, **hk-size** and **ambiguity**, so that the reader sees one step repeated and not four similar steps.
4. **The same failure twice.** Fibres stop being uniform when the subgroup hypothesis is dropped (`grp.cosets.false-product-formula-for-subsets`) and when a monoid acts (`grp.actions.false-monoid-orbit-stabiliser`). Both are the loss of inverses. Told in **orbit**, with a pointer placed in section 1 of **ambiguity**.
5. **One proof specialises another.** The product formula is the double coset count at $g = e$; N06 at $g = e$ is `grp.cosets.product-fibres`. Told at the opening of **double** (it is already the last sentence of section 5 of **ambiguity**).
6. **Division and sum.** **lagrange**, **orbit** and **ambiguity** divide; **double** and **burnside** add. The difference is whether one subgroup serves every fibre. Told at the turn from **ambiguity** to **double**.
7. **The logarithm.** For subspaces over $\mathbb{F}_q$ the dimension formula is the product formula with $\log_q$ applied. Told at the opening of **grassmann**. Needs N18.
8. **Two failed transfers, one cause.** The first isomorphism proof and the basis proof of Grassmann's formula both fail for groups, and both because groups lack something every vector space has: commutativity in one case, complements in the other. Told where **iso-fails** and **basis-fails** meet, in whichever is read second.
9. **The second isomorphism theorem without normality.** The bijection $h(H \cap K) \mapsto hK$ is what remains of $H/(H \cap N) \cong HN/N$ when nothing is normal; it is also part 1 of the product formula and the engine of **index**. Told in **iso-fails**, with pointers from section 3 of **ambiguity** and from **index**.
10. **Every choice in the unit is a section.** A transversal, a base point in a torsor, a representative of each double coset, the extension of a basis: each picks one point in every fibre of some map. Told in **torsor**, pointing back to **lagrange**, **double** and **basis-fails**.
11. **Which proof was strongest.** Of the three proofs in **ambiguity**, only the slab proof survives in infinite groups (**index**) and only the orbit proof explains the double coset (**double**). Told in the closing retrospect, beside item 1.

## 5. The level-0 commission

### How the lists were made

- Every atom file was loaded (21,566 at this commit) and searched by ID and by body. Candidate lists were then passed through a pattern check for positional phrases ("Proof A", "Exercise 6", "below", "this lesson", "the pair", and others), for headings of the form "Definition and proposition", and for missing targets. Flags that could be ordinary mathematics ("the pair $(g,x)$", "section", "Step 1" inside a proof with recorded steps) were read in context and discarded.
- **"Usable as it stands" means only this:** the body can be shown in a development today without rewording, it is one thing, and it is filed under the right kind. It does not mean the atom meets the second-draft contract. Almost none does: there is no `title` or `gist` field in the catalogue, and few of the proofs listed here record steps. That backfill applies to nearly every atom and is not counted as an edit.
- Atoms in the usable lists were checked by pattern and by their first lines, not read in full, except where a body is quoted in this document. Atoms in the edit lists were flagged by pattern and the flag was read in context.
- † marks one of the 23 atoms now being revised with the existing development. Their defects are those the trial recorded, they are listed so the picture is whole, and they should not be ticketed twice.
- Problems were not surveyed. The 19 problems `x.grp.cosets.product-of-subgroups.*` (six used by **ambiguity**) are the pool for **hk-size**, and each lesson in `cosets` and `actions` has a comparable set; choosing among them needs them read, which the trial found is the only way at present.

### lagrange

**Usable as they stand (28).** `grp.cosets.coset`, `grp.cosets.coset-equality`, `grp.cosets.cosets-characterised`, `grp.cosets.cosets-same-size`, `grp.cosets.cosets-same-size.proof-translation-is-a-bijection`, `grp.cosets.left-right-bijection`, `grp.cosets.transversal-unique-factorisation`, `grp.cosets.transversal.proof-one-representative-per-coset`, `grp.cosets.index-multiplicative`, `grp.cosets.eg-cosets-in-d4`, `grp.cosets.eg-geometric-cosets`, `grp.cosets.eg-residue-classes`, `grp.cosets.eg-infinite-index`, `grp.cosets.eg-familiar-indices`, `grp.cosets.false-converse-of-lagrange`, `grp.cosets.false-translates-of-any-subset-partition`, `grp.cosets.false-translates-of-any-subset-partition.witness`, `grp.cosets.false-left-coset-is-right-coset`, `grp.cosets.false-left-coset-is-right-coset.witness`, `grp.cosets.false-proper-subgroup-is-smaller`, `grp.cosets.order-of-element-divides`, `grp.cosets.prime-order-cyclic`, `grp.order.equivalence-and-partition`, `tech.translate-by-an-element`, `tech.turn-coset-equality-into-membership`, `tech.partition-and-compare-sizes`, `tech.choose-a-transversal`, `tech.act-freely-and-divide`.

**To edit (22).**

- `grp.cosets.lagrange`, `grp.cosets.index`, `grp.cosets.transversal`. Bundled. `lagrange` defines congruence modulo $H$, draws three conclusions and ends "the subject of the next lesson"; `index` and `transversal` are each headed "Definition and proposition", and the proposition in `transversal` is `grp.cosets.transversal-unique-factorisation` again.
- `grp.cosets.coset-partitions`, `grp.cosets.left-cosets-partition`, `grp.cosets.right-cosets-partition`, `grp.cosets.index-left-right-cardinal`. Duplicates. One fact is three statements, and the three proofs target the one that bundles both sides; `index-left-right-cardinal` restates a consequence of `left-right-bijection` with no relation to it.
- `grp.cosets.lagrange.proof-cosets-equal-size`, `grp.cosets.lagrange.proof-free-action`, `grp.cosets.lagrange.proof-free-action.comparison`, `grp.cosets.coset.proof-equivalence-relation`, `grp.cosets.coset.proof-overlapping-cosets-coincide`, `grp.cosets.coset.proof-orbits-of-right-multiplication`, `grp.cosets.coset.proof-orbits-of-right-multiplication.comparison`, `grp.cosets.order-of-element-divides.proof-lagrange-for-the-cyclic-subgroup`, `grp.cosets.index-multiplicative.proof-refine-the-partition`, `grp.cosets.eg-cosets-in-s3`, `grp.cosets.false-converse-of-lagrange.witness`, `grp.cosets.false-proper-subgroup-is-smaller.witness`, `grp.cosets.coset-space`. Positional references: "Proof A", "Proof B", "Proof C", "this lesson", "Exercise 1", "as in the pair", "below", "comes in a later cluster".
- `grp.cosets.pair-residues-and-s3`. Wrong kind: a guided activity with folded answers, filed as a comparison.
- `tech.count-by-fibres`. One sentence; its only instances are two problems in `order`; it names none of Lagrange, orbit–stabiliser or the product formula (finding 4 of the trial).

**To write (3).** N01, N02, N32

### orbit

**Usable as they stand (36).** `grp.actions.action`, `grp.actions.orbit`, `grp.actions.stabiliser`, `grp.actions.stabiliser-is-subgroup`, `grp.actions.orbits-partition`, `grp.actions.orbits-partition.proof-check-equivalence`, `grp.actions.transporter-is-coset`, `grp.actions.transporter-is-coset.proof-translate-back`, `grp.actions.orbit-stabiliser-bijection`, `grp.actions.orbit-stabiliser-index`, `grp.actions.orbit-stabiliser-finite-count`, `grp.actions.orbit-stabiliser.proof-coset-bijection-count`, `grp.actions.orbit-stabiliser.proof-coset-bijection-index`, `grp.actions.stabilisers-conjugate`, `grp.actions.stabilisers-conjugate.proof-move-the-condition`, `grp.actions.false-all-orbits-same-size`, `grp.actions.false-all-orbits-same-size.witness`, `grp.actions.false-orbit-size-divides-set`, `grp.actions.false-same-orbit-same-stabiliser`, `grp.actions.false-same-orbit-same-stabiliser.witness`, `grp.actions.false-monoid-orbit-stabiliser`, `grp.actions.left-coset-action-transitive`, `grp.actions.eg-grid-under-quarter-turns`, `grp.actions.eg-translations-of-the-line`, `grp.actions.natural-action-s3`, `grp.actions.orbit-size-divides-group-order`, `grp.actions.orbit-size-divides-group-order.proof-divide-the-count`, `grp.actions.conjugator-fibre`, `grp.actions.conjugator-fibre.proof`, `grp.homs.fibres-of-homomorphism`, `grp.homs.order-of-image-finite-domain`, `grp.homs.order-of-image.proof-count-the-fibres`, `tech.undo-one-solution`, `tech.identify-image-with-coset-space`, `tech.compute-order-by-orbit-and-stabiliser`, `tech.let-the-group-act`.

**To edit (15).**

- `grp.actions.orbit-stabiliser.proof-coset-bijection`, `grp.actions.orbit-stabiliser.proof-count-fibres`, `grp.actions.orbit-stabiliser.proof-count-fibres.comparison`, `grp.actions.false-orbit-size-divides-set.witness`, `grp.actions.false-monoid-orbit-stabiliser.witness`, `grp.actions.transitive-is-coset-action.proof-orbit-map-is-equivariant`, `grp.actions.transitive-is-coset-action.proof-maps-out-of-cosets-are-fixed-points`, `grp.actions.transitive-is-coset-action.proof-maps-out-of-cosets-are-fixed-points.comparison`, `grp.actions.eg-left-regular-action`, `grp.actions.eg-cube-rotations`. Positional references: "Proof A", "Proof B of statement 2" (the bundled statement it names has since been split into three), "the lemma", "this lesson", "The same action", "above".
- `grp.actions.transitive-orbit-stabiliser`, `grp.actions.regular-criteria`. Bundled. `regular-criteria` is where the orbit map is defined; `transitive-orbit-stabiliser` refers to "the orbit equation below".
- `tech.fibres-are-cosets`†, `tech.count-two-ways`. Dangling instance: both list `grp.actions.orbit-stabiliser`, and no atom has that ID.
- `grp.actions.pair-square-vertices-and-two-subsets`. Wrong kind: a guided activity with folded answers, filed as a comparison.

**To write (4).** N01, N02, N03, N32

### hk-size

**Usable as they stand (23).** `grp.cosets.set-product`, `grp.cosets.set-product-laws`, `grp.cosets.product-is-subgroup`, `grp.cosets.eg-products-in-s3`, `grp.cosets.false-product-is-subgroup`†, `grp.cosets.false-permuting-means-commuting`, `grp.cosets.false-product-size-divides-means-subgroup`, `grp.cosets.false-product-size-divides-means-subgroup.witness`, `grp.cosets.normalising-product`, `grp.cosets.normalising-product.proof-move-the-normalised-factor`, `grp.cosets.coprime-order-intersection`, `grp.cosets.eg-a5-as-a-product`, `grp.cosets.factorisation-criterion`, `grp.cosets.factorisation-criterion.proof-count-and-invert`, `grp.cosets.eg-factorisations-of-s4`, `grp.cosets.eg-s4-dihedral-meets-others`, `grp.cosets.trivial-intersection-product-size`, `grp.cosets.trivial-intersection-product-size.proof-overlap-of-size-one`, `grp.cosets.index-two-meets-finite-subgroup-product`, `grp.cosets.product-fibres`†, `grp.cosets.product-fibres.proof-solve-for-the-overlap`†, `grp.products.finite-product-set-two-of-three`, `tech.product-set-too-big`.

**To edit (19).**

- `grp.cosets.product-set`†, `grp.cosets.product-set-basic-identities`, `grp.cosets.permutable-subgroups`, `grp.cosets.subgroup-times-normal`. Bundled and overlapping. One definition and three identities are spread over `product-set`, `set-product`, `set-product-laws` and `product-set-basic-identities`; `permutable-subgroups` is "Definition and theorem"; `subgroup-times-normal` overlaps `normalising-product` and part 1 of `grp.homs.second-isomorphism`.
- `grp.cosets.product-formula`†, `grp.cosets.finite-subgroup-product-cardinality`, `grp.homs.false-product-of-subgroups-is-subgroup`, `grp.homs.false-product-of-subgroups-is-subgroup.witness`. Duplicates. `finite-subgroup-product-cardinality` is part 2 of `product-formula`; the refuted claim in `homomorphisms` is `grp.cosets.false-product-is-subgroup` with the same witness in $S_3$.
- `grp.cosets.product-is-subgroup.proof-inversion-swaps-the-factors`, `grp.cosets.product-is-subgroup.proof-one-step-test`, `grp.cosets.product-is-subgroup.proof-one-step-test.comparison`, `grp.cosets.product-formula.proof-count-cosets-of-k-in-hk`†, `grp.cosets.product-formula.proof-fibres-of-multiplication`†, `grp.cosets.false-product-is-subgroup.witness`†, `grp.cosets.false-permuting-means-commuting.witness`, `grp.cosets.false-order-of-product-divides`, `grp.cosets.intersection-lower-bound.proof-product-set-fits-in-g`. Positional references: "Proof A", "Proof B", "Proof A of part 2", "as in the pair", "Case 2 of the pair", "(Exercise 6)".
- `grp.cosets.intersection-lower-bound`. Missing link: no relation joins it to the formula it is a corollary of (finding 6 of the trial).
- `grp.cosets.pair-two-products-in-s3`. Wrong kind: a guided activity, filed as a comparison (found by the trial).

**To write (1).** N01

### ambiguity

**Usable as they stand (12).** `grp.cosets.product-fibres`†, `grp.cosets.product-fibres.proof-solve-for-the-overlap`†, `grp.cosets.product-fibre-inverse`†, `grp.cosets.false-product-formula-for-subsets.witness`†, `grp.cosets.false-product-is-subgroup`†, `tech.count-two-ways.false-double-coset-size.witness`†, `x.grp.cosets.product-of-subgroups.04`†, `x.grp.cosets.product-of-subgroups.10`†, `x.grp.cosets.product-of-subgroups.12`†, `x.grp.cosets.product-of-subgroups.13`†, `x.grp.cosets.product-of-subgroups.17`†, `x.grp.cosets.product-of-subgroups.19`†.

**To edit (11).**

- `grp.cosets.product-set`†, `grp.actions.orbits-on-cosets-are-double-cosets`†. Bundled.
- `grp.cosets.product-formula`†. Duplicate of its own part 2 in `grp.cosets.finite-subgroup-product-cardinality`; no outgoing relation.
- `grp.cosets.false-product-formula-for-subsets`†, `grp.cosets.product-formula.proof-fibres-of-multiplication`†, `grp.cosets.false-product-is-subgroup.witness`†, `grp.cosets.product-formula.proof-count-cosets-of-k-in-hk`†, `grp.cosets.product-formula.proof-count-cosets-of-k-in-hk.comparison`†, `tech.count-two-ways.false-double-coset-size`†, `tech.fibres-are-cosets.eg-a-product-set-in-a4`†. Positional references, as tabulated in the trial.
- `tech.fibres-are-cosets`†. Dangling instance.

**To write (6).** N01, N03, N04, N05, N06, N33

### double

**Usable as they stand (14).** `grp.cosets.double-coset`, `grp.cosets.double-coset-counting`, `grp.cosets.double-coset-counting.proof-sum-over-the-partition`, `grp.actions.double-cosets`, `grp.actions.double-cosets.proof-project-the-two-sided-orbits`, `tech.count-two-ways.false-double-coset-size.witness`†, `grp.actions.false-subgroup-orbits-equal-size`, `grp.actions.orbit-equation`, `grp.actions.orbit-equation.proof-sum-over-orbits`, `grp.actions.stabilisers-conjugate`, `grp.linear.false-double-cosets-equal-size`, `tech.restrict-the-action-to-a-subgroup`, `tech.separate-orbits-by-an-invariant`, `x.grp.actions.orbit-counting.09`.

**To edit (7).**

- `grp.actions.orbits-on-cosets-are-double-cosets`†, `grp.actions.orbits-on-cosets-are-double-cosets.proof-read-off-orbit-and-stabiliser`. Bundled, and duplicated: part 3 is `grp.cosets.double-coset-counting`. The partition into double cosets is described three times (`grp.cosets.double-coset`, `grp.actions.double-cosets`, part 1 here) with no relation among them.
- `tech.count-two-ways.false-double-coset-size`†. Positional ("the count of Problem 1"), and a fact about cosets filed under a technique's ID.
- `grp.actions.false-subgroup-orbits-equal-size.witness`, `grp.linear.false-double-cosets-equal-size.witness`, `grp.actions.cosets-fixed-by-a-subgroup`. Positional references: "Proof A", "the pair at the top", "Exercise 1".
- `grp.linear.pair-double-cosets-in-gl2-f2-and-gl2-f3`. Wrong kind: a guided activity, filed as a comparison.

**To write (3).** N06, N07, N08

### grassmann

**Usable as they stand (12).** `grp.linear.rank-nullity`, `grp.linear.rank-nullity.proof-extend-a-kernel-basis`, `grp.linear.vector-space-basis`, `lin.maps.linear`, `lin.maps.direct`, `grp.order.basis-exists`, `mod.kernel.image`, `mod.kernel.image.proof`, `mod.kernel.quotient`, `grp.homs.fibres-of-homomorphism`, `tech.carry-over-by-analogy`, `tech.do-linear-algebra-over-fp`.

**To edit (4).**

- `grp.homs.second-isomorphism.proof-check-by-hand.comparison`. Asserts the dimension formula in passing with no atom to cite; "Proof A", "Proof B".
- `tech.extend-to-a-basis`. Its move is carrying one basis to another by a matrix. Extending a basis of a subspace in order to count is not in it, and it has no instance outside `grp.linear`.
- `lin.coords.between`, `lin.coords.adjoin`. `lin.coords.between` is `grp.order.basis-exists` again with no relation between them; `lin.coords.adjoin` opens "Quoted from Theorem 1.66".

**To write (11).** N10, N11, N12, N13, N14, N15, N16, N17, N18, N19, N04

### iso-fails

**Usable as they stand (16).** `grp.homs.first-isomorphism`, `grp.homs.order-of-image-finite-domain`, `grp.homs.kernel-image-subgroups`, `grp.homs.diamond-indices-finite`, `grp.homs.restriction-of-projection`, `grp.homs.false-hn-over-n-is-h`, `grp.products.direct-product`, `grp.products.semidirect-product`, `grp.products.internal-semidirect-multiplication-isomorphism`, `grp.products.internal-direct-product.proof-multiplication-map`, `grp.cosets.normalising-product`, `grp.cosets.false-disjoint-subgroups-commute`, `grp.cosets.false-product-is-subgroup`†, `tech.identify-a-quotient-by-a-surjection`, `tech.slide-across-the-diamond`, `mod.kernel.image`.

**To edit (10).**

- `grp.homs.second-isomorphism`, `grp.homs.second-isomorphism.proof-restrict-the-projection`, `grp.homs.second-isomorphism.proof-check-by-hand`, `grp.homs.second-isomorphism.proof-check-by-hand.comparison`. Five-part statement that refers to "Proof B below"; proofs and comparison labelled "Proof A", "Proof B" and by part number.
- `grp.homs.first-isomorphism.proof-check-the-induced-map`, `grp.homs.first-isomorphism.proof-universal-property`, `grp.homs.first-isomorphism.proof-transport-from-the-image`, `grp.homs.first-isomorphism.proof-transport-from-the-image.comparison`, `grp.homs.false-hn-over-n-is-h.witness`. Positional references: "Proof A", "Proof B", "Proof C", "Exercise 8", "Exercise 1".
- `grp.homs.diamond-indices`. Bundled, and the third statement of the coset bijection (see **index**).

**To write (9).** N12, N13, N15, N16, N19, N20, N21, N22, N23

### basis-fails

**Usable as they stand (15).** `grp.products.complement-exists-iff-section-exists`, `grp.products.split-iff-section`, `grp.products.eg-integers-do-not-split`, `grp.products.false-quotient-lifts-to-subgroup`, `grp.cosets.transversal-unique-factorisation`, `grp.cosets.transversal.proof-one-representative-per-coset`, `grp.cosets.transversal-product`, `grp.cosets.transversal-product.proof-unique-factorisation`, `grp.cosets.false-left-transversal-is-right-transversal`, `grp.zoo.q8-subgroup-lattice`, `grp.order.basis-exists`, `grp.abelian.false-every-subgroup-is-a-summand`, `tech.choose-a-transversal`, `tech.rule-out-a-complement-by-element-orders`, `tech.split-with-a-section`.

**To edit (13).**

- `grp.products.complement`, `grp.cosets.transversal`. Bundled: `complement` defines complement, split, section and retraction in one atom.
- `grp.products.false-centre-has-complement`, `grp.products.false-centre-has-complement.witness`, `grp.products.false-quotient-lifts-to-subgroup.witness`, `grp.products.eg-no-decomposition`, `grp.cosets.false-left-transversal-is-right-transversal.witness`. Positional references: "Exercise 2", "this lesson", "Exercise 7", "Exercise 20", "Exercise 1".
- `grp.classification.false-order-8-split.witness`, `grp.pgroups.false-q8-is-split.witness`, `grp.zoo.false-nonabelian-group-is-a-semidirect-product.witness`, `grp.solvable.false-normal-subgroup-has-complement.witness`. Duplicated witnesses. Four witnesses (these three and `grp.products.false-centre-has-complement.witness`) rest on the one fact that $-1$ is the only involution of $Q_8$, and two (`grp.solvable…` and `grp.products.false-quotient-lifts-to-subgroup.witness`) on $C_4$; none names a shared object.
- `grp.products.pair-c4-and-s3-over-c2`. Wrong kind: a guided activity, filed as a comparison.
- `tech.extend-to-a-basis`. As under **grassmann**.

**To write (11).** N10, N12, N14, N24, N25, N26, N27, N28, N29, N19, N35

### torsor

**Usable as they stand (22).** `grp.actions.regular-action`, `grp.actions.free-action`, `grp.actions.regular-is-the-group-itself`, `grp.actions.regular-is-the-group-itself.proof-use-the-orbit-map`, `grp.actions.false-isomorphism-of-actions-is-unique.witness`, `grp.actions.equivariant-map`, `grp.actions.automorphisms-of-a-coset-space`, `grp.actions.free-orbits`, `grp.actions.free-orbits.proof-count-orbit-bijections`, `grp.actions.eg-free-not-transitive`, `grp.actions.transporter-is-coset`, `grp.actions.transporter-is-coset.proof-translate-back`, `grp.actions.eg-translations-of-the-line`, `grp.cosets.product-fibre-inverse`†, `grp.cosets.product-fibre-inverse.proof-both-compositions`, `grp.linear.regular-action-on-bases`, `grp.products.split-iff-section`, `cat.cancel.section`, `tech.left-and-right-translations-commute`, `tech.define-without-choosing`, `tech.choose-a-section-and-measure-its-failure`, `tech.lift-from-a-quotient`.

**To edit (4).**

- `grp.actions.regular-criteria`, `grp.products.complement`. Bundled: the orbit map is defined inside the first and "section" inside the second.
- `grp.actions.eg-left-regular-action`, `grp.actions.false-isomorphism-of-actions-is-unique`. Positional references: "Proof B", "The disguise", "Case 1 of the pair".

**To write (9).** N03, N06, N25, N30, N31, N32, N33, N34, N35

### index

**Usable as they stand (26).** `grp.cosets.index-of-intersection.proof-inject-cosets`, `grp.cosets.index-of-intersection-divides`, `grp.cosets.index-of-intersection-divides.proof-two-towers`, `grp.cosets.index-of-intersection-equality`, `grp.cosets.poincare`, `grp.cosets.poincare-several-subgroups`, `grp.cosets.coprime-indices`, `grp.cosets.finite-intersection-index-bound`, `grp.cosets.index-splits-across-a-subgroup`, `grp.cosets.index-splits-across-finite-subgroups`, `grp.cosets.false-index-of-intersection-is-lcm`, `grp.cosets.false-index-of-intersection-is-lcm.witness`, `grp.cosets.false-index-of-intersection-divides-product`, `grp.cosets.false-index-of-intersection-is-product`, `grp.cosets.false-converse-of-coprime-indices`, `grp.cosets.false-converse-of-coprime-indices.witness`, `grp.cosets.false-tower-without-containment`, `grp.cosets.false-tower-without-containment.witness`, `grp.cosets.eg-lcm-and-gcd-in-z`, `grp.cosets.index-multiplicative`, `grp.cosets.finite-index-intersection-normal`, `grp.cosets.false-infinite-intersection-finite-index`, `grp.cosets.false-equality-criterion-infinite-index.witness`, `grp.homs.diamond-indices-finite`, `tech.bound-the-index-of-an-intersection`, `tech.test-against-infinite-groups`.

**To edit (23).**

- `grp.cosets.index-of-intersection`, `grp.cosets.product-formula`†, `grp.homs.diamond-indices`. One bijection, $h(H \cap K) \mapsto hK$, stated three times: here, as part 1 of the product formula, and as part 1 of `grp.homs.diamond-indices`. Only the last names another.
- `grp.cosets.poincare.proof-tower-then-inject`, `grp.cosets.poincare.proof-inject-into-pairs-of-cosets`, `grp.cosets.poincare.proof-inject-into-pairs-of-cosets.comparison`, `grp.cosets.poincare-several-subgroups.proof-inject-into-tuples`, `grp.cosets.poincare-several-subgroups.proof-induct-on-the-number`, `grp.cosets.poincare-several-subgroups.proof-induct-on-the-number.comparison`, `grp.cosets.index-of-intersection-equality.proof-tower`, `grp.cosets.index-of-intersection-equality.proof-onto-pairs`, `grp.cosets.index-of-intersection-equality.proof-onto-pairs.comparison`, `grp.cosets.coprime-indices.proof-both-indices-divide`, `grp.cosets.index-splits-across-a-subgroup.proof-product-formula-twice`, `grp.cosets.index-splits-across-a-subgroup.proof-two-towers`, `grp.cosets.index-splits-across-a-subgroup.proof-two-towers.comparison`, `grp.cosets.false-index-of-intersection-divides-product.witness`, `grp.cosets.false-index-of-intersection-is-product.witness`, `grp.cosets.false-equality-criterion-infinite-index`, `grp.cosets.false-infinite-intersection-finite-index.witness`, `grp.cosets.eg-lattice-index`, `grp.cosets.eg-gcd-lcm-law-in-z`. Positional references: "Proof A", "Proof B", "Part 2", "below", "this lesson", "Exercise 1", "Exercise 7", "the first case of the pair".
- `grp.cosets.pair-4z-6z-and-3z-4z`. Wrong kind: a guided activity, filed as a comparison.

**To write (0).** None found.

### burnside

**Usable as they stand (14).** `grp.actions.orbit-counting`, `grp.actions.orbit-counting.proof-diagonal`, `grp.actions.fixing-pairs-count`, `grp.actions.weighted-orbit-counting`, `grp.actions.weighted-orbit-counting.proof-count-pairs-with-weights`, `grp.actions.false-orbits-number-size-over-order`, `grp.actions.stabiliser-fraction`, `grp.actions.stabiliser-fraction.proof`, `grp.actions.orbit-equation`, `grp.actions.orbit-equation.proof-sum-over-orbits`, `grp.actions.decomposition-into-orbits`, `tech.count-orbits-by-averaging`, `tech.sum-over-orbits`, `x.grp.actions.orbit-counting.09`.

**To edit (8).**

- `grp.actions.orbit-counting.proof-count-pairs-two-ways`, `grp.actions.orbit-counting.proof-reduce-to-one-orbit`, `grp.actions.orbit-counting.proof-trace-of-the-averaging-operator`, `grp.actions.orbit-counting.proof-trace-of-the-averaging-operator.comparison`, `grp.actions.fixing-pairs-count.proof-sort-the-pairs`, `grp.actions.false-orbits-number-size-over-order.witness`, `grp.actions.decomposition-into-orbits.proof-orbit-by-orbit`. Positional references: "Proof A", "Proof B", "Proof C", "part 3", "Exercise 4", "Exercise 5".
- `tech.count-two-ways`. Dangling instance `grp.actions.orbit-stabiliser`.

**To write (1).** N09

### Atoms that do not exist

Kinds are those of the schema. For a refuted claim the witness is a separate atom. Working titles are for the ticket and are not IDs.

- **N01 (statement). Counting a set by a map whose fibres have one size.** If $f : X \to Y$ is a map of finite sets and every non-empty fibre has $m$ elements, then $|X| = m \cdot |f(X)|$. Without finiteness: a bijection of each non-empty fibre with one set $F$ gives a bijection $X \to f(X) \times F$, and it depends on those choices.
  *Wanted by:* lagrange, orbit, hk-size, ambiguity.
  *Checked:* Search of statements, definitions, techniques and explanations for "all/every fibre(s) … the same size/number": 1 hit, `tech.fibres-are-cosets`. The 20 non-problem, non-proof IDs containing `fibre` were read by title. A looser body search ("uniform", "to-one") gave 58 hits of which only the first 10 were read. Nearest: `tech.count-by-fibres` (one sentence, a technique, sum form only) and `tech.partition-and-compare-sizes`.
- **N02 (comparison). Lagrange and orbit–stabiliser: which proves which.** Names the four proofs `grp.cosets.lagrange.proof-cosets-equal-size`, `grp.cosets.lagrange.proof-free-action`, `grp.actions.orbit-stabiliser.proof-coset-bijection` and `grp.actions.orbit-stabiliser.proof-count-fibres`. States that the bijection $G/G_x \to G \cdot x$ needs no Lagrange; that the count $|G| = |G \cdot x||G_x|$ is that bijection followed by Lagrange, or the direct fibre count; and that Lagrange is the count for $G$ on $G/H$ and also for $H$ acting freely on $G$. Says which chain of dependence is free of circularity.
  *Wanted by:* lagrange, orbit.
  *Checked:* Body search for "circular", "without Lagrange", "independent of Lagrange" (12 hits; the 10 read concern other theorems). Each half is asserted inside `grp.cosets.lagrange.proof-free-action.comparison` and `grp.actions.orbit-stabiliser.proof-count-fibres.comparison`; neither names the other side's proofs.
- **N03 (definition). Orbit map.** For an action of $G$ on $X$ and $x \in X$, the orbit map $\omega_x : G \to X$, $g \mapsto g \cdot x$; its image is the orbit and its fibre over $y$ is the transporter from $x$ to $y$.
  *Wanted by:* orbit, ambiguity, torsor.
  *Checked:* Body search for "orbit map" over definitions, statements and explanations: 2 hits. It is defined only inside the theorem `grp.actions.regular-criteria` and used in `grp.actions.regular-is-the-group-itself`.
- **N04 (proof). The product formula as an orbit of $H \times K$.** Proves the finite count in `grp.cosets.product-formula`: $H \times K$ acts on $G$ by $(h,k) \cdot g = hgk^{-1}$, the orbit of $e$ is $HK$, the stabiliser of $e$ is $\lbrace (x,x) : x \in H \cap K \rbrace$, and the orbit–stabiliser count gives the formula.
  *Wanted by:* ambiguity, grassmann.
  *Checked:* The argument exists only as an example, `tech.fibres-are-cosets.eg-a-product-set-in-a4`. IDs beginning `grp.cosets.product-formula.proof-` are two (fibres, cosets of $K$); `grp.actions.double-cosets` states the action and does not derive the formula.
- **N05 (comparison). The fibre proof is the orbit proof with the second factor inverted.** With $\mu(h,k) = hk$, $\pi(h,k) = hk^{-1}$ and $J(h,k) = (h,k^{-1})$: $\mu = \pi \circ J$, and $J$ carries the fibre of $\mu$ through $(h,k)$ onto the coset $(h,k^{-1}) \cdot \Delta$ of the diagonal stabiliser $\Delta$. $J$ is a bijection and not a homomorphism unless $K$ is abelian.
  *Wanted by:* ambiguity.
  *Checked:* Finding 3 of the gluing trial: the correspondence is prose in the development and in no atom. `grp.cosets.product-formula.proof-count-cosets-of-k-in-hk.comparison` asserts the identity of the two proofs without the map.
- **N06 (statement). When two products $hgk$ agree.** For subgroups $H, K$ of $G$ and $g \in G$: $hgk = h'gk'$ if and only if $h' = hx$ and $k' = g^{-1}x^{-1}g\,k$ for some $x \in H \cap gKg^{-1}$, and that $x$ is unique. So each element of $HgK$ has exactly $|H \cap gKg^{-1}|$ expressions. The case $g = e$ is `grp.cosets.product-fibres`.
  *Wanted by:* ambiguity, double, torsor.
  *Checked:* Body search for `hgk = h`, `H \cap gKg^{-1}`, `H∩xKx`: 5 hits, all giving the stabiliser of a coset or the size of $HgK$ (`grp.actions.orbits-on-cosets-are-double-cosets`, `grp.cosets.double-coset-counting`), none the fibre.
- **N07 (refuted-claim). False: the size of a double coset divides the order of the group.** The claim that $|HgK|$ divides $|G|$ for subgroups $H, K$ of a finite group, tempting because single cosets do.
  *Wanted by:* double.
  *Checked:* Body search for "number of double cosets" and "double coset … divide/Lagrange": 3 hits (two on Bruhat cells, one problem). `tech.count-two-ways.false-double-coset-size` refutes a different claim (the size formula with $H \cap K$); `grp.linear.false-double-cosets-equal-size` is about $B \backslash GL_n / B$ only.
- **N08 (witness). Witness: a double coset of size 4 in $S_3$.** $G = S_3$, $H = K = \langle (1\,2) \rangle$, $g = (1\,3)$: $|HgK| = 4$, which does not divide $6$. The same object as `tech.count-two-ways.false-double-coset-size.witness`.
  *Wanted by:* double.
  *Checked:* As for the claim it refutes.
- **N09 (statement). The number of double cosets as an average.** For subgroups $H, K$ of a finite group $G$, $|H \backslash G / K| = \frac{1}{|H|} \sum_{h \in H} |\lbrace gK : hgK = gK \rbrace|$: orbit counting for $H$ on $G/K$.
  *Wanted by:* burnside.
  *Checked:* Same search as the previous two. The computation is set as a problem, `x.grp.actions.orbit-counting.09`, with no statement to cite.
- **N10 (definition). Sum of two subspaces.** For subspaces $U, W$ of a vector space $V$, $U + W = \lbrace u + w \rbrace$; it is a subspace, the least containing both. (A definition of "subspace" should be confirmed or added with it.)
  *Wanted by:* grassmann, basis-fails.
  *Checked:* Body search for "sum of subspaces", `U + W`, "complementary subspace" (27 hits, 14 read): `lin.maps.direct` uses $U + W$ inside the definition of a direct sum and nothing defines it. Search of definitions for `*subspace*` and "A subspace of" found no definition of subspace.
- **N11 (definition). Dimension of a vector space.** The common cardinality of the bases of a vector space, with the statement that any two bases have the same cardinality (finite case at least).
  *Wanted by:* grassmann.
  *Checked:* Search of definitions and statements for `*dimension*`, "is called the dimension", "bases … same cardinality/number/size": 3 hits, none on vector spaces. `grp.linear.rank-nullity` uses $\dim$ and requires only `grp.linear.vector-space-basis`.
- **N12 (statement). Grassmann's dimension formula.** For finite-dimensional subspaces $U, W$ of a vector space: $\dim(U+W) + \dim(U \cap W) = \dim U + \dim W$.
  *Wanted by:* grassmann, iso-fails, basis-fails.
  *Checked:* Body search for "Grassmann": 0 hits. Search for $\dim$ of a sum next to $\dim$ of an intersection, in LaTeX and Unicode, problems included: 2 hits. One is `grp.homs.second-isomorphism.proof-check-by-hand.comparison`, which asserts the formula in passing; the other is unrelated (Fitting).
- **N13 (proof). Grassmann by rank and nullity of the addition map.** $\sigma : U \times W \to U + W$, $(u,w) \mapsto u + w$ is linear and onto with kernel $\lbrace (x,-x) : x \in U \cap W \rbrace$; apply `grp.linear.rank-nullity`.
  *Wanted by:* grassmann, iso-fails.
  *Checked:* No statement to prove exists; see the formula.
- **N14 (proof). Grassmann by extending a basis of the intersection.** Extend a basis of $U \cap W$ to a basis of $U$ and to a basis of $W$; the union is a basis of $U + W$.
  *Wanted by:* grassmann, basis-fails.
  *Checked:* As above. `tech.extend-to-a-basis` describes a different use of extension.
- **N15 (proof). Grassmann through the quotient.** $(U+W)/W \cong U/(U \cap W)$ and the dimension of a quotient.
  *Wanted by:* grassmann, iso-fails.
  *Checked:* As above.
- **N16 (statement). The second isomorphism theorem for subspaces.** For subspaces $U, W$ of $V$, $u + (U \cap W) \mapsto u + W$ is a linear isomorphism $U/(U \cap W) \to (U+W)/W$.
  *Wanted by:* grassmann, iso-fails.
  *Checked:* Body search for a quotient $(U+W)/W$ or $(M+N)/N$ with an isomorphism sign: 1 hit, the same comparison. `mod.kernel.image` (first isomorphism for modules) is what it would be proved from.
- **N17 (statement). Dimension of a quotient space.** For a subspace $W$ of a finite-dimensional $V$: $\dim(V/W) = \dim V - \dim W$.
  *Wanted by:* grassmann.
  *Checked:* IDs under `lin.` and `mod.` containing "quotient": `lin.cyclic.quotient`, `lin.tensor.quotient`, `mod.kernel.quotient`; none computes a dimension.
- **N18 (statement). Over a finite field the dimension formula is the product formula.** For subspaces $U, W$ of a finite-dimensional space over $\mathbb{F}_q$, the product formula for the additive subgroups $U, W$ reads $q^{\dim(U+W)} = q^{\dim U} q^{\dim W} / q^{\dim(U \cap W)}$.
  *Wanted by:* grassmann.
  *Checked:* No atom states Grassmann; `tech.do-linear-algebra-over-fp` is the nearest and does not mention it.
- **N19 (comparison). The proofs of the product formula and of the dimension formula, side by side.** Names the proofs of both. Fibre proof ↔ rank–nullity for $\sigma$; cosets of $K$ in $HK$ ↔ the quotient isomorphism; orbit of $H \times K$ ↔ orbit of $U \times W$ acting by translation; extension of a basis ↔ factorisation through transversals, with no subgroup complement in general. States for each pair what is carried over and what is lost.
  *Wanted by:* grassmann, iso-fails, basis-fails.
  *Checked:* No comparison names a `lin.` or `grp.linear.` proof together with a `grp.cosets.product-formula` proof (the two Grassmann proofs do not exist).
- **N20 (statement). When multiplication $H \times K \to G$ is a homomorphism.** For subgroups $H, K$ of $G$, $(h,k) \mapsto hk$ is a homomorphism from the direct product if and only if every element of $H$ commutes with every element of $K$.
  *Wanted by:* iso-fails.
  *Checked:* Body search for "homomorphism if and only if/exactly when … commut": 1 unrelated hit. The "if" direction is a step inside `grp.products.internal-direct-product.proof-multiplication-map`.
- **N21 (statement). When $H$ normalises $K$, multiplication is a homomorphism from the semidirect product.** If $H \le N_G(K)$, then $K \rtimes H \to G$, $(k,h) \mapsto kh$, with $H$ acting on $K$ by conjugation, is a homomorphism with image $KH$ and kernel $\lbrace (x^{-1}, x) : x \in H \cap K \rbrace \cong H \cap K$.
  *Wanted by:* iso-fails.
  *Checked:* Body search for a semidirect product with a kernel equal to an intersection: 5 hits, all with $N \cap H = 1$ (`grp.products.internal-semidirect-multiplication-isomorphism` and its proofs).
- **N22 (refuted-claim). False: the first isomorphism theorem proves the product formula as it proves the dimension formula.** The claim that $(h,k) \mapsto hk$ is a homomorphism $H \times K \to G$ for subgroups $H, K$. A recorded failed transfer of the proof N13.
  *Wanted by:* iso-fails.
  *Checked:* As for the statement above. `grp.cosets.false-permuting-means-commuting` and `grp.cosets.false-disjoint-subgroups-commute` are neighbours and do not mention the map.
- **N23 (witness). Witness: two subgroups of order 2 in $S_3$.** $H = \langle (1\,2) \rangle$, $K = \langle (1\,3) \rangle$: the image $HK$ has four elements and is not a subgroup, so no homomorphism from any group has it as image. The object of `grp.cosets.false-product-is-subgroup.witness`.
  *Wanted by:* iso-fails.
  *Checked:* As for the claim.
- **N24 (statement). Every subspace has a complement.** For a subspace $W$ of a vector space $V$ there is a subspace $C$ with $V = W \oplus C$.
  *Wanted by:* basis-fails.
  *Checked:* Body search for "every/each/any subspace has/admits a complement": 1 hit, `grp.abelian.false-every-subgroup-is-a-summand`, the failure for abelian groups. `grp.order.basis-exists` is the fact it follows from.
- **N25 (statement). Factorising $HK$ through transversals.** Let $T$ be a left transversal of $H \cap K$ in $H$. Then $(t,k) \mapsto tk$ is a bijection $T \times K \to HK$. If also $S$ is a right transversal of $H \cap K$ in $K$, then $(t,x,s) \mapsto txs$ is a bijection $T \times (H \cap K) \times S \to HK$.
  *Wanted by:* basis-fails, torsor.
  *Checked:* Body search for "transversal" near $HK$, `T \times K`, `TK`: 5 hits, all on towers $K \le H \le G$ (`grp.cosets.transversal-product`), none on two unrelated subgroups.
- **N26 (proof). Proof of the factorisation through transversals.** Unique factorisation $h = tx$ in $H$, then the lemma `grp.cosets.product-fibres`.
  *Wanted by:* basis-fails.
  *Checked:* As for its statement.
- **N27 (proof). The product formula by choosing representatives.** Counts $T \times K$: $|HK| = [H : H \cap K] \cdot |K|$. The subgroup counterpart of extending a basis.
  *Wanted by:* basis-fails.
  *Checked:* As for the statement; a third proof of `grp.cosets.product-formula`.
- **N28 (refuted-claim). False: $H \cap K$ has a complement in $H$.** The claim that for subgroups $H, K$ there is a subgroup $C \le H$ with $C \cap (H \cap K) = 1$ and $C(H \cap K) = H$, which is what a transfer of the basis-extension proof would need.
  *Wanted by:* basis-fails.
  *Checked:* Body search for quaternion/$Q_8$ near "complement": 16 hits; the 14 read are all about a normal subgroup of the whole group lacking a complement (`grp.products.false-centre-has-complement`, `grp.products.false-quotient-lifts-to-subgroup` and five more), none about $H \cap K$ in $H$.
- **N29 (witness). Witness: $\langle i \rangle$ and $\langle j \rangle$ in $Q_8$.** $H \cap K = \lbrace \pm 1 \rbrace$ has no complement in the cyclic group $H$ of order $4$; $|HK| = 8$ all the same. An abelian witness: $\langle (1,0) \rangle$ and $\langle (1,1) \rangle$ in $C_4 \times C_2$.
  *Wanted by:* basis-fails.
  *Checked:* As for the claim. Uses `grp.zoo.q8-subgroup-lattice`.
- **N30 (definition). Torsor.** A non-empty set $X$ with an action of $G$ that is free and transitive; equivalently $(g,x) \mapsto (g \cdot x, x)$ is a bijection $G \times X \to X \times X$. The difference of two points is the unique $g$ with $g \cdot x = y$.
  *Wanted by:* torsor.
  *Checked:* Body search for "torsor", "principal homogeneous", "simply transitive", "free and transitive": 19 hits, all using `grp.actions.regular-action` as a property of an action. No atom treats the set as an object without origin. Search for "affine space", "no preferred/canonical origin", "heap": 9 unrelated hits.
- **N31 (statement). A torsor is the group after a choice, and two choices differ by a translation.** For a $G$-torsor $X$ and $x_0 \in X$, $\omega_{x_0}$ is an equivariant bijection $G \to X$; for another point $x_1 = a \cdot x_0$, $\omega_{x_1} = \omega_{x_0} \circ \rho_a$ with $\rho_a(g) = ga$. The equivariant self-maps of $X$ form a group isomorphic to $G$, by an isomorphism that depends on $x_0$ up to an inner automorphism.
  *Wanted by:* torsor.
  *Checked:* `grp.actions.regular-is-the-group-itself` gives the first clause only; `grp.actions.automorphisms-of-a-coset-space` gives the automorphism group for $H = 1$ without the dependence on the point.
- **N32 (example). Cosets and transporters are torsors.** $gH$ is a torsor for $H$ acting on the right; the transporter $\lbrace g : g \cdot x = y \rbrace$ is a torsor for $G_x$ on the right and for $G_y$ on the left.
  *Wanted by:* lagrange, orbit, torsor.
  *Checked:* No atom contains the word; `grp.actions.transporter-is-coset` is the fact restated.
- **N33 (example). The expressions of one element of $HK$ form a torsor.** $H \cap K$ acts on $\mu^{-1}(g)$ by $x \cdot (h,k) = (hx^{-1}, xk)$, freely and transitively; no expression is the origin. Finding 5 of the gluing trial.
  *Wanted by:* ambiguity, torsor.
  *Checked:* As above; `grp.cosets.product-fibre-inverse` gives the bijection from a chosen pair and does not state the action.
- **N34 (example). The solutions of an inhomogeneous linear equation.** For linear $T$ and $b$ in its image, $T^{-1}(b)$ is a torsor for $\ker T$ under addition: a particular solution plus the homogeneous ones.
  *Wanted by:* torsor.
  *Checked:* Body search for "affine space" found nothing relevant (the `lin.` atoms were otherwise read by ID only); `grp.homs.fibres-of-homomorphism` is the group form.
- **N35 (statement). Sections of a family of torsors.** Let $p : E \to B$ be onto and let $D$ act freely on $E$ with orbits exactly the fibres of $p$. A section $s$ of $p$ gives a bijection $B \times D \to E$, $(b,x) \mapsto x \cdot s(b)$, every such equivariant bijection over $B$ arises so, and two sections differ by a unique function $B \to D$.
  *Wanted by:* basis-fails, torsor.
  *Checked:* 215 IDs contain "section" or "lift"; only the non-problem entries under `grp.sections`, `grp.products`, `grp.cosets` and `cat.cancel` were read, so this is the least certain absence in the table. `cat.cancel.section`, `grp.products.complement` and the `grp.sections.*` family treat homomorphic or normalised sections of a group extension, not sections of a free action on a set. Search for a bijection of a free $G$-set with $G \times$ (orbits): 0 hits.

### Summary

| Development | Usable | To edit | To write |
|---|---|---|---|
| lagrange | 28 | 22 | 3 |
| orbit | 36 | 15 | 4 |
| hk-size | 23 | 19 | 1 |
| ambiguity | 12 | 11 | 6 |
| double | 14 | 7 | 3 |
| grassmann | 12 | 4 | 11 |
| iso-fails | 16 | 10 | 9 |
| basis-fails | 15 | 13 | 11 |
| torsor | 22 | 4 | 9 |
| index | 26 | 23 | 0 |
| burnside | 14 | 8 | 1 |
| **Distinct atoms across the unit** | **194** | **119** | **35** |

Rows overlap, since one atom serves several developments; the last row counts each atom once. An atom is never "usable" in one row and "to edit" in another.

Three patterns account for most of the edits and are worth one sweep each across `cosets`, `actions` and `homomorphisms` in place of atom-by-atom tickets:

1. **Proof labels.** Proofs and comparisons carry "Proof A", "Proof B" from their source lesson. About three in five of the edit entries (81 of 136, counting repeats across developments) are of this kind.
2. **`pair-*` atoms.** All six met here have kind `comparison` and are guided activities with folded answers. The catalogue has more of them (13 in `cosets` alone).
3. **One conclusion in several atoms.** The partition into cosets (3 statements), the bijection $h(H \cap K) \mapsto hK$ (3), the finite product formula (2, and again as part 2 of `grp.homs.diamond-indices`), the size of a double coset (2), "$HK$ need not be a subgroup" (2), and the witnesses on $Q_8$ and $C_4$ (4 and 2).

### Missing atoms that several developments share

These should be written first.

- **N01**, Counting a set by a map whose fibres have one size: lagrange, orbit, hk-size, ambiguity.
- **N32**, Cosets and transporters are torsors: lagrange, orbit, torsor.
- **N19**, The proofs of the product formula and of the dimension formula, side by side: grassmann, iso-fails, basis-fails.
- **N12**, Grassmann's dimension formula: grassmann, iso-fails, basis-fails.
- **N06**, When two products $hgk$ agree: ambiguity, double, torsor.
- **N03**, Orbit map: orbit, ambiguity, torsor.
- **N35**, Sections of a family of torsors: basis-fails, torsor.
- **N33**, The expressions of one element of $HK$ form a torsor: ambiguity, torsor.
- **N25**, Factorising $HK$ through transversals: basis-fails, torsor.
- **N16**, The second isomorphism theorem for subspaces: grassmann, iso-fails.
- **N15**, Grassmann through the quotient: grassmann, iso-fails.
- **N14**, Grassmann by extending a basis of the intersection: grassmann, basis-fails.
- **N13**, Grassmann by rank and nullity of the addition map: grassmann, iso-fails.
- **N10**, Sum of two subspaces: grassmann, basis-fails.
- **N04**, The product formula as an orbit of $H \times K$: ambiguity, grassmann.
- **N02**, Lagrange and orbit–stabiliser: which proves which: lagrange, orbit.

Of the 35, 10 are linear algebra (N10 to N19). The linear side of the catalogue is a few slices from one book under invented cluster names, and it has no definition of subspace, sum or dimension that these could cite. Writing **grassmann** therefore commissions level 0 in a second subject; section 7 returns to this.

## 6. A proposal for the change-request system

**This section is a proposal.** It is written to fit [the issue tracker](../agents/issue-tracker.md), [the triage labels](../agents/triage-labels.md), the roles in `AGENTS.md` and the four skills, and to add as little as possible.

**What a request is.** A GitHub issue with the label `atom-request`, a sub-issue of one new standing tracker ("level-0 commissions", beside issues 54 and 71). An agent writing a development or a level-2 unit may open one; so may a reviewer of a development. It is opened with `needs-triage` and contains:

| Field | For a new atom | For an edit |
|---|---|---|
| Requested by | Development or unit ID, and the block or section that wants it | The same |
| Subject | Kind; working title; the exact mathematical content in a sentence or two, with hypotheses | The atom ID and the commit at which it was read |
| Need | The capability the consumer will assume or teach on it | The defect, from a fixed list: bundled, positional reference, duplicate of ⟨ID⟩, wrong kind, missing or dangling link, notation clash, missing part, mathematical error |
| Proposed outcome | Suggested cluster and neighbours to link | What the atom should be afterwards (for a split: the conclusions, one per line) |
| Search record | The queries run, the count of hits, the nearest existing IDs, and for each why it does not serve | The consumers found (see below) |

A request with no search record is returned with `needs-info`. The search record is the requester's main obligation, because the requester is the one with a motive to believe the atom is missing.

**Who reviews.** A model that did not open the request and will not write the atom: Sol or Astra under the review skill, with a short added section for requests. The owner samples. This is triage of a commission, and it is separate from the later mathematical review of the atom on its PR, which stays as it is.

**What the reviewer checks, and against what.**

1. *Redundancy.* The reviewer repeats the search independently and does not start from the requester's queries. Against: atom IDs and bodies across all clusters (not only the requester's); `proves` and `refutes` targets of nearby atoms, since a conclusion often exists as a part of a bundled statement or inside a proof; `library/migration/crosswalk.json`, `target-status.json` and the pending ledgers, for content planned under another name; open `atom-request` issues and open PRs. The verdict names the nearest three atoms whichever way it goes.
2. *Appropriateness.* Is this one conclusion, at the grain of an atom? Does it stand without the requesting development (if not, it is a check or prose, and belongs to the development)? Is the kind right? Would a more general statement already in the catalogue serve with a relation added?
3. *For an edit.* Does the defect exist as described? Does the proposed outcome change what the atom asserts? Who else cites it?

**Outcomes.** `ready-for-agent`, with the reviewer's corrected specification, which a writer then takes under the existing writing skills; closed as redundant, naming the atom to use, and converted to an edit request if that atom needs a relation, a split or a part exposed before it can serve; `needs-info`; `wontfix` with the reason. The reviewer signs with name and commit, as reviews already do.

**How redundancy is searched for.** Today by the method used for this map: load every atom, search IDs and bodies by several phrasings, read the hits. That is a script any agent can run, and it should become one tool (say `tools/find_atoms.py`, taking patterns and printing ID, kind and first line) so that requester and reviewer record comparable queries. It is weak in exactly the way section 7 admits: it finds words, not mathematics. Two things would strengthen it as the catalogue matures, in this order. First the contract's `title` and `gist` on every atom, which give a short text worth searching. Then an index of statements by what they assert (objects, hypotheses, conclusion) built from those, which a model can scan by subject in place of grepping. An embedding index may help recall, but the decision stays a reading by the reviewer.

**Merging requests from several developments.** One issue per mathematical content. A second development that wants the same atom adds a comment "also wanted by ⟨dev⟩, block ⟨n⟩, capability ⟨c⟩", and the issue body keeps the running list. Where two open requests overlap, the reviewer closes the narrower into the wider and copies its "wanted by" lines. The count of wanting developments orders the queue: section 5 ends with such a list. The atom's PR closes the issue and reports each wanting development, so that their authors know to cite it.

**What happens to a development that cites an atom which is then edited.**

- *The ID is the contract.* An edit that leaves the assertion unchanged (rewording, a tagged reference in place of "Exercise 6", a title, recorded steps) keeps the ID and breaks nothing.
- *An edit that changes what is asserted takes a new ID.* The old ID either stays on the main conclusion or is retired with its successors recorded, using the `successors` mechanism `target-status.json` already has for split blueprint items. A split of a bundled statement is the common case.
- *Consumers are found mechanically.* A small tool (say `tools/atom_consumers.py <id>`) lists every development that shows or assumes the atom, every check whose `about` names it or a step of it, and every atom that requires or relates to it. An edit PR pastes this list.
- *The validator enforces resolution.* Every `::atom`, `::problem`, `assumes` entry and check `about` in a development must resolve to a live atom, and a retired ID fails with its successors named. Developments are then repaired in the same PR as the edit where the repair is a substitution of IDs, and by a follow-up request to the development's author where prose depends on the old wording.
- *Parts are an interface too.* Once atoms have parts that can be shown separately (contract, item 3), a development that shows "the idea" of a proof depends on that part existing. Removing or renaming a part is treated as a change of assertion.
- *Checks are re-verified.* A check is a dependent atom with a Lean certificate about another atom; when that atom changes, the development's checks are rebuilt in CI.

**What this costs.** One label, one tracker issue, one section in the review skill, two small read-only tools, and one rule in the validator. No new shared ledger file is proposed: the issues are the ledger, which keeps this out of the files where parallel work already collides.

## 7. What I am unsure of

**Boundary and shape**

1. *Whether the Grassmann branch is spine.* It is marked tangent because the spine should not require linear algebra. For the owner it is the continuation he actually took, and a spine "suggested" for him might run **ambiguity**, **grassmann**, **iso-fails**, **basis-fails** before **double**.
2. *Whether **hk-size** should exist.* It is on the map because **ambiguity** assumes it. If the unit is only ever read by someone who already knows the formula, it is a refresher slot and not a development.
3. *Whether **lagrange** and **orbit** belong to this unit or are shared with others.* Both are foundations for much else. Here they are written from one angle (the fibre). Another unit may want the same theorems from another angle, which the vision allows, but it doubles the work.
4. *Whether **burnside** is in.* It is the weakest member by the test in section 1, kept because **double** raises its question. It could instead be the first development of the neighbouring unit.
5. *Three connection developments or one.* **grassmann**, **iso-fails** and **basis-fails** could be a single longer development. They are separate here because each failed transfer has its own mathematics and its own witness.
6. *What the owner meant by "lifting".* N35 reads it as sections of a map whose fibres are torsors. If it meant lifting homomorphisms or paths, **torsor** is aimed slightly wrong.

**Where the search was not strong enough**

7. The search finds phrases. A statement worded differently, or present only as a step inside a proof or as a problem, will have been missed. The absences I trust least are N01 (the general fibre principle may sit in `order` under a name I did not try), N11 (dimension), N35 (sections), and any of N10 to N19 if linear algebra exists in a cluster whose name does not suggest it. The `lin.` and `mod.` atoms were read by ID only, apart from those named in section 5.
8. The solutions and most problems were excluded from the body searches. A missing statement may exist as an exercise; N09 is a known case.
9. "Usable" was judged from patterns and first lines. A second reader should open a sample of the 194 before anything is built on that number.
10. The pattern check catches the positional phrases the trial found and a few more. It will have missed others (it missed "The same action" and "the next lesson" until they were noticed by eye).
11. The counts of duplicates in the summary are of those met while mapping this unit, not a census.

**Mathematics a second agent should check**

12. N21: that $(k,h) \mapsto kh$ is a homomorphism $K \rtimes H \to G$ with kernel $\lbrace (x^{-1},x) \rbrace$ when $H$ normalises $K$, with the conventions of `grp.products.semidirect-product`. I verified it for the product $(k,h)(k',h') = (k \cdot hk'h^{-1},\ hh')$ and did not compare conventions.
13. N22 and N23: the obstruction as stated ("the image is not a subgroup") settles the case where $HK$ is not a subgroup. When $HK$ is a subgroup and neither factor normalises the other, some group structure on the set $H \times K$ does make multiplication a homomorphism, for trivial reasons of cardinality, so the honest statement of the failed transfer is about the *direct product* structure and its natural twists. The wording needs care.
14. N25: the two-transversal form, in particular that $S$ must be a *right* transversal of $H \cap K$ in $K$.
15. N28 and N29: that the right analogue of extending a basis is a complement of $H \cap K$ in $H$, and that the abelian witness in $C_4 \times C_2$ is correct.
16. N31: the dependence on the base point, stated as "up to an inner automorphism".
17. N33: that $x \cdot (h,k) = (hx^{-1}, xk)$ is a left action and matches the bijection in `grp.cosets.product-fibre-inverse`.
18. The claim in section 1 and interconnection 8 that the two failed transfers have "one cause" is an expository judgement and may be too neat.
