# A map of the inquiry "quotients"

> **Replaced on 24 December 2026.** The plan of the readings is now [docs/proposals/levels](../../proposals/levels/README.md). This map is kept for its reasoning and is no longer updated; the site does not read it.

**Status: 21 December 2026. A proposal, written by Fable as stage 1 of issue 582 under the common brief of tracker issue 580. Nothing here has been reviewed by another agent, and the owner has ruled on none of it.** It follows the form of [the map of the first inquiry](../level-2-map.md), which is the model, and uses the capability words of [the gluing trial](../gluing-trial.md#the-capabilities-defined). "The first map" below means that document, and its handles (**lagrange**, **orbit**, **hk-size**, **ambiguity**, **double**, **iso-fails**, **index**, **torsor**, **burnside**) are used as it defines them.

No atom, development or ticket was written for this map. Each development has a short handle in bold, for this document only. An atom numbered Q01 to Q07 does not exist yet and is specified in section 5. Linear algebra is out of scope.

## 1. What the inquiry is about

**The question.** A map out of a group cuts the group into fibres. When can the fibres themselves be multiplied, so that they form a group, and what is that group?

**The answer the unit teaches.** The fibres can be multiplied through their members exactly when the product of two fibres does not depend on the members chosen. For a partition of a group that condition has one solution: the block containing the identity is a subgroup $N$ whose conjugates stay inside it, and the blocks are its cosets. The same subgroups arise in a second way, as the kernels of homomorphisms, and the fibres of a homomorphism are the cosets of its kernel. So "a partition whose blocks multiply", "a normal subgroup" and "a kernel" are three descriptions of one thing, and the group of blocks is the quotient $G/N$. Once this is seen, the rest of the unit asks what the quotient knows. Every homomorphism is the projection onto a quotient, followed by an isomorphism, followed by an inclusion (the first isomorphism theorem). The subgroups of the quotient are the subgroups of $G$ that contain $N$ (the correspondence). A subgroup that does not contain $N$ is seen only through its image, which is a quotient of that subgroup (the second theorem), and a quotient of a quotient is a quotient (the third).

**The test for membership.** A development belongs if its subject is a partition of a group whose blocks multiply, the map whose fibres those blocks are, or what such a map lets one see of the group: its subgroups, its indices, its further quotients.

By that test the following are outside, each as a neighbour and not a part:

- why the fibres have one size, and what the fibres of a map that is not a homomorphism are (the first inquiry; here Lagrange's theorem and the equality of cosets are assumed);
- the set of cosets of a subgroup that is not normal, as a set the group acts on (issue 583, coset actions; here it appears once, in **any-map**, as the case in which the fibres do not multiply);
- finding the quotient again inside the group: complements, sections, splitting (issue 584; here two refuted claims mark the door);
- repeated quotients: normal series, composition factors, the Jordan–Hölder theorem and Zassenhaus's lemma (`grp.homs.butterfly` and its family apply the second theorem twice; their question is about chains, and they belong with `series`);
- automorphisms, characteristic subgroups and the quotient $G/Z(G) \cong \operatorname{Inn}(G)$ (these fill half of the cluster `homomorphisms`; their subject is the maps of a group to itself);
- quotients of products and the Chinese remainder theorem (`grp.homs.quotient-of-product`, `grp.products.crt`: applications of the first theorem that belong with `products`);
- presentations, where a quotient is taken of a free group.

**The boundary as drawn in the ticket, and what changed.** The ticket expected a spine of five: well-definedness, kernels, the first theorem, the correspondence, the second and third theorems. All five are here. One was added: **quotient**, a first meeting with the group $G/N$ and with computing in it, placed between the first two. The catalogue separates the theorem that the product of cosets is well defined from the theorem that the cosets then form a group, each with two proofs, and the second has the examples; a development that did both would be the longest in the unit and would reach its first example late. The universal property of the quotient was considered as a seventh spine development and folded into **first-iso**, where it is one of the three proofs (section 7, item 2).

**Dedekind's law and the subgroup lattice.** The tracker leaves these to this map. The decision: the correspondence theorem does not take them in as a subject. Two checks settle it. No proof in the families of `grp.homs.correspondence`, `grp.homs.correspondence-for-surjections`, `grp.homs.second-isomorphism` or `grp.homs.third-isomorphism` cites Dedekind's law in its body, its prerequisites or its relations (script over the catalogue: 0 of the 15 atoms). And by the test above, the lattice of all subgroups is not something a quotient lets one see: the correspondence sees only the interval above $N$. What the correspondence does use is a vocabulary (meet, join, order isomorphism, the interval above a subgroup), and that is assumed at `read`. One point of contact is taken in, as the tangent **dedekind**: the quotient and the kernel together determine a subgroup among the subgroups comparable with it, which is `grp.cosets.dedekind-cancellation`, proved from the law. The rest (modular and distributive lattices, the lattice of a cyclic group, chain lengths, about 70 statements, definitions, examples and refuted claims in `order` and `foundations`) has a question of its own, what the order among subgroups knows about the group, and is a candidate for a further inquiry with Dedekind's law as its first theorem.

## 2. The developments

Eleven: six on the spine, one that exists only for a connection, four tangents.

### Spine

**blocks. When can the blocks of a partition of a group be multiplied?**

- *Purpose.* The rule $(aH)(bH) = abH$ is tried on the cosets of a subgroup and fails in $S_3$. The failure is located: one coset, two names, two answers. The condition that removes it is found by computing, and it is that conjugates of elements of $H$ stay in $H$; that is taken as the definition of a normal subgroup, and its other forms follow. Then the question is turned round: among all partitions of a group, the ones whose blocks multiply are exactly the partitions into cosets of a normal subgroup, the block of $e$.
- *Assumes.* `apply` on `grp.cosets.coset-equality`; `read` on `grp.cosets.coset` and `grp.cosets.conjugate`; `state` on `grp.foundations.subgroup`.
- *Leaves the reader able to.* `state` and `recognise` `grp.cosets.normal-subgroup`; `reconstruct` and `explain` `grp.cosets.coset-multiplication-well-defined` (which single instance of the condition forces normality); `reconstruct` `grp.cosets.compatible-partition-is-normal-cosets`; `apply` `grp.cosets.move-past-normal`; `explain` why a monoid fails (`grp.cosets.false-compatible-partition-in-a-monoid`).
- *Why it belongs.* It is the question of the inquiry asked of a partition, before any map is in sight, and it is where the definition of a normal subgroup is earned.

**quotient. What group do the cosets of a normal subgroup form?**

- *Purpose.* A first meeting. The quotient group, proved to be a group twice (the axioms come down from $G$; the cosets are multiplied as sets), its order, and the working rule that $aN$ is the identity exactly when $a \in N$. Then computation: residues, $\mathbb{R}/\mathbb{Z}$, $S_4/V_4$, $GL_n/SL_n$, $D_4$ and $Q_8$ modulo their centres, and the order of an element of a quotient. Low load, many small cases.
- *Assumes.* `apply` on `grp.cosets.coset-multiplication-well-defined` and `grp.cosets.coset-equality`; `state` on `grp.cosets.normal-subgroup` and `grp.cosets.lagrange`; `read` on `grp.cosets.index` and `grp.cosets.set-product-laws`.
- *Leaves the reader able to.* `state` `grp.cosets.quotient-group`; `reconstruct` its two proofs; `apply` `grp.cosets.order-in-quotient`; `recognise` a quotient in the examples; `explain` why two isomorphic normal subgroups can have different quotients, and why a quotient need not be a subgroup.
- *Why it belongs.* **kernel** and everything after it assume the group $G/N$ in hand, and nothing in the unit otherwise gives the reader a quotient to compute in.

**kernel. Which subgroups are kernels?**

- *Purpose.* A homomorphism sorts its domain by value. Each fibre is a coset of the kernel, on the left and on the right at once, so the kernel is normal; and every normal subgroup is the kernel of the projection onto its quotient. With **blocks** this closes a circle: a partition whose blocks multiply, a normal subgroup and a kernel are one thing, and a surjection from a group to a set has fibres that multiply exactly when the set can be made a group for which the map is a homomorphism (Q01).
- *Assumes.* `state` on `grp.cosets.quotient-group` and `grp.cosets.normal-subgroup`; `apply` on `grp.cosets.coset-equality`; `reconstruct` on `grp.cosets.compatible-partition-is-normal-cosets`.
- *Leaves the reader able to.* `state` `grp.homs.homomorphism` and `grp.homs.canonical-projection`; `reconstruct` `grp.homs.fibres-of-homomorphism` and both proofs of `grp.homs.kernel-normal`; `apply` `grp.homs.injective-iff-trivial-kernel`; `state` and `explain` Q01; `recognise` a subgroup that is not a kernel (`grp.homs.false-every-subgroup-is-a-kernel`).
- *Why it belongs.* It is the inquiry's question in the form the ticket gives it, and it joins the partition of **blocks** to the map of every later development.

**first-iso. What is left of a homomorphism once its kernel is divided out?**

- *Purpose.* First, when a homomorphism on $G$ gives a map on $G/N$: exactly when $N$ lies in the kernel, and then the induced map is unique and is a homomorphism. Taking $N$ to be the whole kernel makes it injective, which is the first isomorphism theorem: a homomorphism is a projection, then an isomorphism, then an inclusion. Three proofs, each taking something different as given. Then the habit the theorem pays for: to identify a quotient, define a map on the group and not on the cosets.
- *Assumes.* `reconstruct` on `grp.homs.fibres-of-homomorphism`; `state` on `grp.homs.kernel-normal` and `grp.homs.canonical-projection`; `apply` on `grp.homs.injective-iff-trivial-kernel`.
- *Leaves the reader able to.* `state` and `apply` `grp.homs.quotient-universal-property`; `reconstruct` the three proofs of `grp.homs.first-isomorphism` and `explain` the theorem (which direction of one equivalence is "well defined" and which is "injective"; what fails when the map is not onto); `explain` Q03; `select` `tech.identify-a-quotient-by-a-surjection`.
- *Why it belongs.* It answers the second half of the question, what the group of fibres is: a copy of the image.

**correspondence. What are the subgroups of a quotient?**

- *Purpose.* Going down to the quotient and back up adds the kernel: $\pi^{-1}(\pi(A)) = AN$. So the subgroups of $G/N$ are the subgroups of $G$ that contain $N$, each seen once, with inclusion, intersections, joins, indices and normality all matched. The same holds along any surjective homomorphism. What is lost is stated as carefully as what is kept: the map is not injective on subgroups that do not contain $N$.
- *Assumes.* `apply` on `grp.homs.canonical-projection` and `grp.homs.fibres-of-homomorphism`; `state` on `grp.homs.first-isomorphism`; `read` on `grp.foundations.lattice`, `grp.foundations.meet-and-join`, `grp.foundations.join-of-subgroups` and `grp.order.order-isomorphism`.
- *Leaves the reader able to.* `apply` `grp.homs.image-preimage-formulas`; `state` `grp.homs.correspondence` and `reconstruct` its proof by unions of cosets; `apply` `grp.homs.correspondence-for-surjections`; `select` `tech.lift-from-a-quotient`; `recognise` the two hypotheses that cannot be dropped (`grp.homs.false-correspondence-without-surjectivity`, `grp.homs.false-correspondence-all-subgroups`).
- *Why it belongs.* It is the full account of what the map $G \to G/N$ lets one see of the subgroups of $G$.

**second-third. What is a quotient of a subgroup, and a quotient of a quotient?**

- *Purpose.* Two questions the correspondence leaves, each answered by applying the first theorem to one map. A subgroup $H$ that does not contain $N$ has an image in $G/N$; the image is $HN/N$, and restricting the projection to $H$ shows it is $H/(H \cap N)$. A normal subgroup $M/N$ of the quotient can be divided out in turn; composing the two projections shows the result is $G/M$. Each hypothesis is tested against its witness, and the part of the second theorem that needs no normality is separated from the part that does.
- *Assumes.* `apply` on `grp.homs.first-isomorphism` and `grp.homs.quotient-universal-property`; `state` on `grp.homs.correspondence`; `apply` on `grp.homs.image-preimage-formulas`; `read` on `grp.cosets.normaliser`.
- *Leaves the reader able to.* `state` and `reconstruct` `grp.homs.second-isomorphism` and `grp.homs.third-isomorphism` (two proofs each); `apply` `grp.homs.restriction-of-projection`; `explain` each hypothesis by its witness; `state` `grp.homs.diamond-index-equality` and say what it keeps of the second theorem; `explain` Q04.
- *Why it belongs.* A reader who has only met subgroups above $N$ and quotients of $G$ cannot yet handle a subgroup across $N$ or a quotient taken twice, and both occur in every later use of quotients.

### Connection (exists only for a relation between other things)

**any-map. How much of the first isomorphism theorem is true of every map?** *Connection only; joins **first-iso** to **orbit** of the first inquiry.*

- *Purpose.* Three kinds of map, one argument at three strengths. Any map of sets is a surjection onto its set of fibres, a bijection, and an inclusion. An orbit map $g \mapsto g \cdot x$ adds that the fibres are cosets of one subgroup, so they have one size, but they need not multiply. A homomorphism adds that they do. Between the last two stands one statement (Q05): the fibres of an orbit map multiply exactly when the stabiliser is normal, and then the quotient acts on the orbit freely and transitively.
- *Assumes.* `reconstruct` on `grp.homs.first-isomorphism.proof-transport-from-the-image`; `state` on `grp.actions.orbit-stabiliser-bijection` and `grp.actions.transporter-is-coset`; `apply` on `grp.cosets.coset-multiplication-well-defined`.
- *Leaves the reader able to.* `state` `grp.order.canonical-factorisation` and `grp.order.well-defined-map`; `recognise` which of the three kinds a given map is; `state` and `explain` Q05; say which sentence of the first theorem is true of every map and which needs a homomorphism.
- *Why it belongs.* `grp.homs.first-isomorphism.proof-transport-from-the-image.comparison` already says in a sentence that the third proof "is the same argument as the orbit–stabiliser theorem". This is that sentence taken seriously, and it is where the two inquiries are one.

### Tangents

**index-two. Why is a subgroup of index two always normal?** *Tangent; branches from **blocks**, at the first list of normal subgroups.*

- *Purpose.* The smallest case, where normality costs nothing: the only other coset is the complement, on either side. Three proofs, the parity rule that is the multiplication table of the quotient of order two, squares, and the failure at index three.
- *Assumes.* `state` on `grp.cosets.normal-subgroup`; `apply` on `grp.cosets.coset-equality`; `read` on `grp.cosets.index`.
- *Leaves the reader able to.* `reconstruct` the three proofs of `grp.cosets.index-two-normal`; `apply` `grp.cosets.index-two-parity` and `grp.cosets.index-two-contains-squares`; `explain` the failure at index three.
- *Why it belongs.* It is a partition into two blocks that always multiply, and the reader can see the whole quotient at once.

**inherit. What does a quotient keep of a group, and what can be lifted back?** *Tangent; branches from **quotient**, at the order of an element of $G/N$.*

- *Purpose.* Properties that pass down to every quotient, the ones that do not come back up, and the first theorem proved by passing to a quotient: if $G/Z(G)$ is cyclic then $G$ is abelian.
- *Assumes.* `apply` on `grp.cosets.quotient-group` and `grp.cosets.order-in-quotient`; `read` on `grp.cosets.centre`.
- *Leaves the reader able to.* `apply` `grp.cosets.quotient-inherits` and `grp.cosets.lifting-from-quotient`; `reconstruct` `grp.cosets.quotient-by-centre-cyclic`; `recognise` the false lifts.
- *Why it belongs.* It is the quotient used as an instrument, which is how the neighbouring inquiries will meet it.

**dedekind. What does a quotient see of a subgroup that does not contain the kernel?** *Tangent; branches from **correspondence**, at the refuted claim that $H \mapsto HN/N$ is injective on all subgroups.*

- *Purpose.* The image $HN/N$ and the trace $H \cap N$ are two shadows of $H$. Neither determines $H$, and both together do not either; but among subgroups one of which contains the other, they do. That is the cancellation form of Dedekind's law, and the law is proved for it.
- *Assumes.* `state` on `grp.homs.correspondence` and `grp.homs.restriction-of-projection`; `apply` on `grp.cosets.product-is-subgroup`.
- *Leaves the reader able to.* `state` and `apply` `grp.cosets.dedekind-law` and `grp.cosets.dedekind-cancellation`; `explain` each hypothesis by its witness; `explain` Q07.
- *Why it belongs.* It measures exactly what the correspondence loses. It is also the door to the lattice of subgroups, which is outside.

**simple. Which quotients have no quotients of their own?** *Tangent; branches from **correspondence**, at the matching of normal subgroups.*

- *Purpose.* By the correspondence, $G/M$ has no proper non-trivial normal subgroup exactly when no normal subgroup lies strictly between $M$ and $G$. Simple groups, maximal normal subgroups, what a homomorphism out of a simple group can be, and the simple abelian groups.
- *Assumes.* `apply` on `grp.homs.correspondence`; `state` on `grp.homs.kernel-normal`.
- *Leaves the reader able to.* `state` `grp.homs.simple-group`; `reconstruct` `grp.homs.maximal-normal-subgroup` and `grp.homs.homs-from-simple`; `apply` `grp.homs.two-maximal-normal`.
- *Why it belongs.* It is the correspondence used once, for the question of where dividing stops, and it leads out of the unit toward composition series.

Two candidates were considered and folded in. The universal property of the quotient is the first section of **first-iso**. The bijection $h(H \cap K) \mapsto hK$, the second theorem without normality, is told inside **second-third** and belongs as a study to **index** of the first inquiry.

## 3. The partial order

### Edges

| From | To | Reason |
|---|---|---|
| blocks | quotient | The quotient is a group because the product of cosets is well defined. |
| quotient | kernel | The projection $G \to G/N$ needs the group $G/N$. |
| blocks | kernel | Q01 joins the compatible partition to the kernel. |
| kernel | first-iso | The induced map is well defined and injective because the fibres are the cosets of the kernel. |
| first-iso | correspondence | The index and quotient clauses use the first theorem. |
| kernel | correspondence | The projection and its fibres. |
| correspondence | second-third | The image of $H$ is named as the subgroup $HN/N$ of the quotient; the third theorem is a clause of the correspondence. |
| first-iso | second-third | Each theorem is the first applied to one map, and the third uses the universal property. |
| first-iso | any-map | The connection starts from the third proof of the first theorem. |
| blocks | index-two | The definition of normality and its coset form. |
| quotient | inherit | Computing in $G/N$. |
| correspondence | dedekind | The refuted claim it starts from. |
| correspondence | simple | The matching of normal subgroups. |
| second-third | dedekind | Optional. Either may be read first; **dedekind** gains, since $HN$ and $H \cap N$ are then familiar. |

**any-map** also needs **orbit** of the first inquiry. One edge is weaker than it looks: `grp.homs.correspondence.proof-transport-through-the-projection` cites the third theorem for one clause, so a reader who takes **correspondence** before **second-third** is given the proof by unions of cosets, which is self-contained.

### Diagram

Solid boxes and thick arrows are the spine. Rounded boxes are tangents; the stadium is the development that exists only for a connection. Dotted arrows leave the spine.

```mermaid
flowchart TD
    classDef spine fill:#1f3a5f,stroke:#1f3a5f,color:#ffffff;
    classDef tangent fill:#ffffff,stroke:#6b7280,color:#111827,stroke-dasharray: 4 3;
    classDef conn fill:#f3f4f6,stroke:#6b7280,color:#111827;

    B["blocks<br/>When can the blocks of a partition be multiplied?"]:::spine
    Q["quotient<br/>What group do the cosets form?"]:::spine
    K["kernel<br/>Which subgroups are kernels?"]:::spine
    F["first-iso<br/>What is left once the kernel is divided out?"]:::spine
    C["correspondence<br/>What are the subgroups of a quotient?"]:::spine
    S["second-third<br/>A quotient of a subgroup, a quotient of a quotient"]:::spine

    A(["any-map<br/>How much is true of every map?"]):::conn

    I("index-two<br/>Why is index two always normal?"):::tangent
    H("inherit<br/>What does a quotient keep?"):::tangent
    D("dedekind<br/>A subgroup that does not contain the kernel"):::tangent
    M("simple<br/>Quotients with no quotients"):::tangent

    B ==> Q
    Q ==> K
    B ==> K
    K ==> F
    F ==> C
    K ==> C
    C ==> S
    F ==> S

    F -.-> A
    B -.-> I
    Q -.-> H
    C -.-> D
    S -.-> D
    C -.-> M
```

### What the spine gives, and what each of the others adds

A reader who takes only the spine can say when a set of fibres is a group and what group it is; can prove that normal subgroups, kernels and partitions whose blocks multiply are the same things; can prove the first, second and third isomorphism theorems and the correspondence, each in more than one way, and say where each hypothesis is spent; and has the working habit of defining a map on the group and letting the first theorem carry it to the quotient.

- **any-map** adds the place of all this beside orbit and stabiliser: which part is true of every map, which of every orbit map, which only of a homomorphism.
- **index-two** adds the one case that can be seen whole.
- **inherit** adds the quotient as a tool for proving things about $G$.
- **dedekind** adds the measure of what the correspondence loses, and Dedekind's law.
- **simple** adds the point at which dividing stops, and leads out of the unit.

## 4. The interconnections to be written at level 2

Each is a statement to be made to the reader, with the place it would be told. None is a development.

1. **One subgroup, three descriptions.** $N$ is the block of $e$ in a partition whose blocks multiply, a subgroup closed under conjugation, and the kernel of a homomorphism. Told at the end of **kernel** as far as Q01 goes, and completed at the end of **first-iso**, where a surjection is known up to isomorphism by its kernel. Needs Q01 and Q03.
2. **Well defined and injective are one equivalence read twice.** $f(a) = f(b) \iff aK = bK$: right to left makes the map on cosets well defined, left to right makes it injective. The universal property separates them: $N \subseteq \ker f$ buys the first, $N = \ker f$ the second. Told in **first-iso**, from `grp.homs.first-isomorphism.proof-transport-from-the-image.comparison`.
3. **Define the map on the group, not on the cosets.** The first theorem is used this way in `grp.homs.second-isomorphism.proof-restrict-the-projection` and in `grp.homs.third-isomorphism.proof-compose-projections`, and each has a second proof that defines the map on cosets and checks it by hand. Told at the opening of **second-third**, pointing back to **first-iso**.
4. **Cosets multiplied as sets.** The set product of two cosets of a normal subgroup is a coset. It gives a proof that $G/N$ is a group with no choice of representatives (**quotient**), it is condition 7 of the definition of normality (**blocks**), and it is how the third proof of the first theorem multiplies fibres before knowing they are cosets (**first-iso**). Told in **first-iso**.
5. **The same failure, a third and a fourth time.** In a monoid a compatible partition is not determined by the block of the identity (`grp.cosets.false-compatible-partition-in-a-monoid`), and a homomorphism with trivial kernel need not be injective (`grp.homs.false-trivial-kernel-monoid`). Both are the loss of inverses, as are the two failures in interconnection 4 of the first map. Told in **kernel**, pointing back to **blocks** and across to **orbit**.
6. **Three maps, one argument.** Told in **any-map**; see its purpose. Needs Q05.
7. **The second theorem without normality.** The bijection $h(H \cap K) \mapsto hK$ is what remains of $H/(H \cap N) \cong HN/N$ when nothing is normal: `grp.homs.diamond-indices`, part 1. It is interconnection 9 of the first map, told there in **iso-fails**. Here it is told in **second-third**, at the point where the hypotheses of the second theorem are weakened one at a time, with a pointer to **index**.
8. **The third theorem is a clause of the correspondence.** Part 5 of `grp.homs.correspondence` and part 4 of `grp.homs.third-isomorphism` are one statement. Told at the turn from **correspondence** to **second-third**. Needs Q04.
9. **What a quotient forgets.** Three things, each with its witness: the subgroups that do not contain $N$ (**dedekind**), the order of an element, which a lift need not keep (**inherit**), and any copy of itself inside $G$ (`grp.cosets.false-quotient-is-a-subgroup`, which is where issue 584 begins). Told in the closing retrospect.
10. **Normal because it is a kernel.** A subgroup of index two is the kernel of the action on its two cosets (`grp.cosets.index-two-normal.proof-action-on-the-two-cosets`); a preimage of a normal subgroup is the kernel of a composite (`grp.homs.preimage-of-subgroup.proof-kernel-of-composite`); $H \cap N$ is normal in $H$ as the kernel of a restriction. Told in **second-third**, pointing back to **index-two** and **correspondence**, and out to issue 583.
11. **Which proof travels.** Of the three proofs of the first theorem, the proof from the image goes down to maps of sets and across to orbit maps; the proof from the universal property goes unchanged to rings and modules; the proof by hand shows where each hypothesis is used. Told in the closing retrospect, beside item 1.

## 5. The level-0 commission

### How the lists were made

- Every atom file was loaded (21,669 at commit `b6e5a5db`). Candidates were found by ID (every non-problem ID in `homomorphisms`, and every ID in `cosets`, `foundations`, `order` and the technique atoms that matches one of about twenty stems: normal, quotient, kernel, congruence, compatible, well-defined, correspondence, lattice, dedekind, modular, index-two, lift, and so on), and then by body, problems and solutions included, for each thing that seemed to be missing. The searches behind Q01 to Q07 are recorded with them.
- Each candidate was passed through a pattern check for positional phrases ("Proof A", "Exercise 8", "this lesson", "the lesson", "the pair", "above", "below", "this cluster", "the script", a link to a lesson) and for folded answers in an atom of kind `comparison`. Every flag was read in its sentence. Ten were ordinary mathematics and were discarded ("the subgroups above $N$", "bounded from above", "the pair $(h_0 y, y^{-1} k_0)$", an ID containing `below`).
- **Three bins, where the first map had two.** *In contract form*: the atom has a title and gist already, from the first inquiry's work; nothing is asked. *Sound*: the body can be shown today without rewording, it is one thing, and it is filed under the right kind; stage 2 gives it the contract's fields (title, gist, parts, and for a proof its steps, hypotheses and techniques) around the prose it has. *To edit*: something in the body must change, and the entry says what. The first map did not count the backfill of fields as an edit; nor does this one, but stage 2 does that work on every sound atom a spine development shows.
- **What was opened and read in full**, as the sample behind "sound": `grp.cosets.compatible-partition`, `grp.cosets.compatible-partition-is-normal-cosets` and its proof; `grp.cosets.coset-multiplication-well-defined`, its two proofs and their comparison; `grp.cosets.quotient-group`, its two proofs and their comparison; `grp.homs.fibres-of-homomorphism` and its proof; `grp.homs.kernel-normal`, its two proofs and their comparison; `grp.homs.canonical-projection` and its proof; `grp.homs.first-isomorphism` and the comparison of its three proofs; `grp.homs.quotient-universal-property`; `grp.homs.induced-homomorphism`; `grp.homs.restriction-of-projection`; `grp.homs.image-preimage-formulas`; `grp.homs.second-isomorphism`, `grp.homs.second-isomorphism.proof-restrict-the-projection` and the comparison; `grp.homs.third-isomorphism`, `grp.homs.third-isomorphism.proof-compose-projections` and the comparison; `grp.homs.correspondence-for-surjections`; `grp.homs.correspondence.proof-union-of-cosets.comparison`; `grp.homs.diamond-indices`; `grp.order.congruence-on-group`; `grp.order.canonical-factorisation`; `grp.order.correspondence-lattice-isomorphism`. That is 37 atoms, all on the spine. The other proofs on the spine were read for their first 900 characters. Atoms of the tangents were classified by pattern and by their first lines only.
- Of the 37, 21 are filed under "to edit" below. In most of them the defect is a proof label that the pattern check also found. What the reading added, and no pattern finds, is every entry below about a bundle or about one conclusion held in several atoms. Of the other 16, one is already in contract form and 15 are filed as sound; in those the reading found nothing to change.
- Problems were not surveyed. Each statement on the spine has a numbered set (`x.grp.homs.first-isomorphism.*`, `x.grp.homs.second-isomorphism.*`, and so on), and choosing among them needs them read.
- An atom of another unit that a development assumes, and may show, is listed as *assumed* and is not commissioned here.
- **Numbering is kept.** Other atoms cite these statements by part or by condition number: 40 atoms cite a numbered condition of `grp.cosets.normal-subgroup`, 27 a part of `grp.homs.correspondence`, 12 of `grp.cosets.quotient-group`, 10 of `grp.homs.second-isomorphism`, 9 of `grp.homs.maximal-normal-subgroup`, 5 of `grp.homs.kernel-normal`, 4 of `grp.homs.third-isomorphism` (script over all bodies, problems and solutions included). So every entry below that speaks of a bundle asks for `parts` inside the atom with its numbers unchanged, and none asks for content to move to another id.
- Lists overlap between developments, since one atom serves several. An atom is never in two bins. Counts were computed from the lists by script.

### Atoms the first inquiry also lists or shows

These decide who edits what, and are the first judgement call for the owner.

- **Already in contract form on the base branch, not to be touched:** `grp.homs.diamond-indices`, `grp.homs.diamond-index-equality`, `grp.homs.diamond-index-equality.proof-match-cosets`, `tech.fibres-are-cosets`, `grp.cosets.dedekind-law.proof-chase-an-element`.
- **Shown in a development that exists.** `grp.homs.fibres-of-homomorphism` is shown in `dev.grp.actions.orbit-map.fibres-are-cosets` and in `dev.grp.actions.torsors.fibre-of-multiplication`; it has no title yet. Whoever edits it reads both afterwards and brings them into line (contract, "Editing an existing atom", rule 6). `grp.cosets.false-product-is-subgroup` is shown in two developments of the first inquiry and is only assumed here.
- **Listed "to edit" by the first map under iso-fails, and on this map's spine:** `grp.homs.second-isomorphism`, `grp.homs.second-isomorphism.proof-restrict-the-projection`, `grp.homs.second-isomorphism.proof-check-by-hand`, `grp.homs.second-isomorphism.proof-check-by-hand.comparison`, `grp.homs.first-isomorphism.proof-check-the-induced-map`, `grp.homs.first-isomorphism.proof-universal-property`, `grp.homs.first-isomorphism.proof-transport-from-the-image`, `grp.homs.first-isomorphism.proof-transport-from-the-image.comparison`, `grp.homs.false-hn-over-n-is-h.witness`. The labels "Proof A", "Proof B" and "Exercise" that the first map found in these nine are gone at this commit and the three proofs of the first theorem record steps; none has a title. The tracker's rule gives a doubly listed atom to the lower ticket number, which would be the first inquiry (issue 535). **Proposed instead: issue 582 brings these nine into contract form**, because **iso-fails** needs linear algebra and is not scheduled, and they are this inquiry's spine. If **iso-fails** is written later it reads them as they then stand.
- **Listed "usable" by the first map and listed here:** `grp.homs.first-isomorphism`, `grp.homs.homomorphism`, `grp.homs.kernel-image-subgroups`, `grp.homs.order-of-image-finite-domain`, `grp.homs.order-of-image.proof-count-the-fibres`, `grp.homs.restriction-of-projection`, `grp.homs.false-hn-over-n-is-h`, `grp.homs.diamond-indices-finite`, `grp.homs.false-product-of-subgroups-is-subgroup`, `grp.homs.false-product-of-subgroups-is-subgroup.witness`, `grp.cosets.subgroup-times-normal`, `grp.cosets.eg-residue-classes`, `tech.identify-a-quotient-by-a-surjection`, `tech.slide-across-the-diamond`, `tech.lift-from-a-quotient`, `tech.identify-image-with-coset-space`. Seven of these are "to edit" below, for reasons the first map's two bins did not record (a bundle, a repeated conclusion, a technique in one sentence).

The maps of issues 581 (`docs/vision/maps/orbit-sums.md`) and 584 (`docs/vision/maps/complements.md`) were on their branches when this was finished and were searched for every ID listed here; section 6 gives what was found. No map of issue 583 was up, so that side is named from here only.

### blocks

**Assumed from another unit (4).** `grp.cosets.coset-equality`, `tech.turn-coset-equality-into-membership`, `grp.cosets.conjugate`, `grp.cosets.coset`.

**Sound; contract fields only (18).** `grp.cosets.compatible-partition`, `grp.cosets.eg-partition-of-multiplicative-integers`, `grp.cosets.false-compatible-partition-in-a-monoid`, `grp.cosets.coset-multiplication-well-defined`, `grp.cosets.false-one-sided-containment`, `grp.cosets.move-past-normal`, `grp.cosets.move-past-normal.proof-solve-for-the-new-element`, `grp.cosets.false-quotient-by-any-subgroup`, `grp.cosets.false-gh-to-hg-well-defined`, `grp.cosets.false-gh-to-hg-well-defined.witness`, `grp.cosets.eg-normal-subgroups`, `grp.cosets.abelian-all-normal.proof-conjugation-is-trivial`, `grp.cosets.false-every-subgroup-normal`, `grp.cosets.false-every-subgroup-normal.witness`, `grp.cosets.eg-squaring-on-residues`, `grp.order.false-one-sided-compatibility`, `grp.order.well-defined-operation`, `tech.check-well-definedness.eg-coset-product`.

**To edit (20).**

- `grp.cosets.normal-subgroup`, `grp.cosets.normal-subgroup-equivalences`. One conclusion in two atoms, and a bundle. The definition is headed "Definition and theorem" and holds seven equivalent conditions; the second atom repeats the seven and is the target of `grp.cosets.normal-subgroup.proof-cycle-of-implications`. The seven conditions keep their numbers in the definition, since 40 atoms cite them there. Give it parts (the defining condition, that every conjugate of an element of $H$ lies in $H$; the equivalent forms), and have the second atom say that it is the statement those forms make and the target of the proof.
- `grp.cosets.compatible-partition-is-normal-cosets`, `grp.order.congruence-on-group`. One theorem in the language of partitions and again in the language of congruences. Neither names the other, and each has its own proofs. Keep both; relate them, and say in each which language it speaks.
- `grp.cosets.compatible-partition-is-normal-cosets.proof-block-of-the-identity`, `grp.cosets.false-compatible-partition-in-a-monoid.witness`, `grp.cosets.coset-multiplication-well-defined.proof-change-representatives`, `grp.cosets.coset-multiplication-well-defined.proof-through-compatible-partitions`, `grp.cosets.coset-multiplication-well-defined.proof-through-compatible-partitions.comparison`, `grp.cosets.normal-subgroup.proof-cycle-of-implications`, `grp.cosets.false-one-sided-containment.witness`, `grp.cosets.false-quotient-by-any-subgroup.witness`, `grp.cosets.eg-not-normal`, `grp.cosets.abelian-all-normal`, `grp.order.congruence-on-group.proof-class-of-the-identity`, `grp.order.congruence-on-group.proof-set-product-of-cosets`, `grp.order.congruence-on-group.proof-set-product-of-cosets.comparison`, `grp.order.false-one-sided-compatibility.witness`. Positional references: "Exercise n", "Lesson n", "Proof A", "Proof B", "above", "below", "the pair", "this cluster", "this lesson".
- `grp.cosets.pair-residues-quaternions-and-s3`. Wrong kind: a guided activity with folded answers, filed as a comparison.
- `tech.check-well-definedness`. A technique in one sentence: it does not say when to use it or what to check.

**To write (0).** None found.

### quotient

**Assumed from another unit (5).** `grp.cosets.set-product-laws`, `grp.cosets.set-product-laws.proof-unwind-the-definitions`, `grp.cosets.coset-space`, `grp.cosets.index`, `grp.cosets.lagrange`.

**Sound; contract fields only (9).** `grp.cosets.eg-residue-classes`, `grp.cosets.eg-residues-and-circle`, `grp.cosets.eg-a4-s4-mod-v4`, `grp.cosets.eg-gl-mod-sl`, `grp.cosets.eg-integer-matrices-mod-even`, `grp.cosets.order-in-quotient.proof-coset-power-is-the-identity-coset`, `grp.order.eg-order-in-quotient`, `grp.cosets.false-isomorphic-normal-subgroups-isomorphic-quotients.witness`, `grp.cosets.false-quotient-is-a-subgroup.witness`.

**To edit (11).**

- `grp.cosets.quotient-group`. Bundled, headed "Theorem and definition": the set product, the group, its order, and a working rule that is `grp.cosets.coset-equality` again. Divide into parts so that the definition can be shown alone.
- `grp.cosets.false-quotient-is-a-subgroup`, `grp.cosets.false-isomorphic-normal-subgroups-isomorphic-quotients`. Each claim is refuted a second time in `homomorphisms`, as `grp.homs.false-quotient-embeds` and `grp.homs.false-iso-subgroups-iso-quotients` (listed under **first-iso**); the first has a third copy, `grp.zoo.false-every-quotient-is-isomorphic-to-a-subgroup`, which the map of issue 584 found. The `cosets` atom of each pair names the other; the `homomorphisms` atom does not.
- `grp.cosets.quotient-group.proof-axioms-descend`, `grp.cosets.quotient-group.proof-set-product-of-cosets`, `grp.cosets.quotient-group.proof-set-product-of-cosets.comparison`, `grp.cosets.eg-quotients-by-centre-d4-q8`, `grp.cosets.order-in-quotient`. Positional references: "Exercise n", "Proof A", "Proof B", "below", "next lesson", "the pair", "this cluster".
- `grp.cosets.pair-d4-and-q8-central-quotients`, `grp.cosets.pair-rotations-in-d4-and-even-permutations-in-s3`. Wrong kind: a guided activity with folded answers, filed as a comparison.
- `tech.work-in-a-quotient`. A technique in one sentence: it does not say when to use it or what to check.

**To write (0).** None found.

### kernel

**In contract form (1).** `tech.fibres-are-cosets`.

**Sound; contract fields only (16).** `grp.homs.kinds-of-homomorphism`, `grp.homs.hom-preserves-structure`, `grp.homs.hom-preserves-structure.proof-cancel-in-the-target`, `grp.homs.kernel-image-subgroups`, `grp.homs.fibres-of-homomorphism.proof-move-to-the-identity`, `grp.homs.canonical-projection`, `grp.homs.canonical-projection.proof-read-off-the-quotient`, `grp.homs.false-every-subgroup-is-a-kernel`, `grp.homs.false-every-subgroup-is-a-kernel.witness`, `grp.homs.injective-iff-trivial-kernel`, `grp.homs.false-trivial-kernel-monoid`, `grp.homs.false-trivial-kernel-without-hom`, `grp.homs.eg-sign-on-s3`, `grp.homs.eg-homomorphisms-out-of-s3`, `grp.homs.order-of-image-finite-domain`, `grp.homs.order-of-image.proof-count-the-fibres`.

**To edit (17).**

- `grp.homs.homomorphism`. Bundled: defines homomorphism, kernel, image, the image of a subset and fibre, and fixes the convention for composition. Divide into parts, so that **kernel** can withhold the kernel and the fibre until they are wanted.
- `grp.homs.kernel-normal`, `grp.homs.kernel-normal-from-fibres`, `grp.homs.fibres-of-homomorphism`. The description of the fibres is stated three times: as part 3 of the first, as the whole of the second, and as the third. `grp.homs.kernel-normal.proof-left-and-right-fibres` is headed "parts 1 and 3" of the first and targets the second. Keep the three parts of `grp.homs.kernel-normal` and have part 3 point to `grp.homs.fibres-of-homomorphism` as the statement about fibres; have the middle atom say which part it restates. `grp.homs.fibres-of-homomorphism` is shown in two developments of the first inquiry (see above).
- `grp.homs.kernel-image-subgroups.proof-subgroup-test`, `grp.homs.kernel-normal.proof-conjugate-lands-in-kernel`, `grp.homs.kernel-normal.proof-left-and-right-fibres`, `grp.homs.kernel-normal.proof-left-and-right-fibres.comparison`, `grp.homs.injective-iff-trivial-kernel.proof-fibre-size`, `grp.homs.injective-iff-trivial-kernel.proof-fibre-size.comparison`, `grp.homs.injective-iff-trivial-kernel.proof-kernel-test`, `grp.homs.false-trivial-kernel-monoid.witness`, `grp.homs.false-trivial-kernel-without-hom.witness`, `grp.homs.eg-standard-maps`. Positional references: "Exercise n", "Proof A", "Proof B", "below", "the lesson", "the opening pair", "this cluster".
- `grp.homs.pair-reduction-and-determinant`. Wrong kind: a guided activity with folded answers, filed as a comparison.
- `tech.show-normal-as-a-kernel`, `tech.list-the-possible-kernels`. A technique in one sentence: it does not say when to use it or what to check.

**To write (2).** Q01, Q02

### first-iso

**Sound; contract fields only (26).** `grp.homs.first-isomorphism`, `grp.homs.first-isomorphism.proof-check-the-induced-map`, `grp.homs.first-isomorphism.proof-transport-from-the-image`, `grp.homs.first-isomorphism.proof-transport-from-the-image.comparison`, `grp.homs.first-isomorphism.proof-universal-property`, `grp.homs.induced-homomorphism`, `grp.homs.quotient-universal-property`, `grp.homs.quotient-universal-property.proof-constant-on-cosets`, `grp.homs.false-any-rule-on-cosets`, `grp.homs.false-any-rule-on-cosets.witness`, `grp.homs.false-quotient-is-codomain`, `grp.homs.false-quotient-is-codomain.witness`, `grp.homs.false-quotient-embeds.witness`, `grp.homs.eg-define-on-the-group-not-the-cosets`, `grp.homs.eg-quotients-by-surjections`, `grp.homs.eg-circle-as-quotient`, `grp.homs.eg-cyclic-groups-as-quotients-of-z`, `grp.homs.eg-embedding-onto-image`, `grp.homs.eg-s4-modulo-v4`, `grp.homs.subgroups-are-images`, `grp.homs.subgroups-are-images.proof`, `grp.homs.false-iso-quotients-iso-kernels`, `grp.homs.false-iso-quotients-iso-kernels.witness`, `tech.check-well-definedness.eg-induced-map`, `grp.order.canonical-factorisation`, `grp.homs.order-of-image-index`.

**To edit (5).**

- `grp.homs.false-quotient-embeds`, `grp.homs.false-iso-subgroups-iso-quotients`. Second refutations of claims refuted in `cosets` (see **quotient**); the second carries two witnesses inside the claim, where the schema wants a witness atom.
- `grp.homs.pair-projections-of-z-and-d4`. Wrong kind: a guided activity with folded answers, filed as a comparison.
- `tech.identify-a-quotient-by-a-surjection`, `tech.factor-through-the-quotient`. A technique in one sentence: it does not say when to use it or what to check.

**To write (1).** Q03

### correspondence

**Assumed from another unit (4).** `grp.foundations.lattice`, `grp.foundations.meet-and-join`, `grp.foundations.join-of-subgroups`, `grp.order.order-isomorphism`.

**Sound; contract fields only (20).** `grp.homs.subgroups-above.proof-intersect-and-generate`, `grp.homs.subgroups-above-complete-lattice`, `grp.homs.image-and-preimage`, `grp.homs.image-preimage-formulas`, `grp.homs.image-preimage-formulas.proof-same-value-same-coset`, `grp.homs.image-of-normal-subgroup.proof-push-conjugates-forward`, `grp.homs.correspondence-for-surjections`, `grp.homs.false-correspondence-without-surjectivity`, `grp.homs.false-correspondence-without-surjectivity.witness`, `grp.homs.false-correspondence-all-subgroups`, `grp.homs.false-correspondence-all-subgroups.witness`, `grp.homs.false-preimage-of-image`, `grp.homs.false-preimage-of-image.witness`, `grp.homs.false-union-of-cosets-is-subgroup`, `grp.homs.false-image-of-normal-is-normal`, `grp.homs.false-image-of-normal-is-normal.witness`, `grp.homs.order-iso-preserves-bounds`, `grp.homs.order-iso-preserves-bounds.proof-bounds-both-ways`, `grp.order.maps-induced-on-subgroups`, `tech.lift-from-a-quotient.eg-subgroups-above-the-centre-of-d6`.

**To edit (23).**

- `grp.homs.correspondence`, `grp.order.correspondence-lattice-isomorphism`, `grp.order.quotient-isomorphism-of-subgroup-lattices`. A statement in five parts, with parts 1 to 3 stated again by the two `order` atoms (the last is the target of one proof). Give `grp.homs.correspondence` parts, so that a development can show the bijection before the rest; have the `order` atoms say that they are its lattice form.
- `grp.homs.subgroups-above`. Two definitions (the interval above $N$, and a lattice isomorphism) and "the correspondence theorem below".
- `grp.homs.preimage-of-subgroup`, `grp.homs.preimage-of-normal-subgroup`. Part 2 of the first is the second, which exists as the target of `grp.homs.preimage-of-subgroup.proof-kernel-of-composite`.
- `grp.homs.preimage-of-subgroup.proof-kernel-of-composite`, `grp.homs.preimage-of-subgroup.proof-kernel-of-composite.comparison`, `grp.homs.preimage-of-subgroup.proof-subgroup-test-and-conjugate`, `grp.homs.image-of-normal-subgroup`, `grp.homs.correspondence.proof-transport-through-the-projection`, `grp.homs.correspondence.proof-union-of-cosets`, `grp.homs.correspondence.proof-union-of-cosets.comparison`, `grp.homs.correspondence-for-surjections.proof-image-preimage-formulas`, `grp.homs.correspondence-for-surjections.proof-transport-from-the-quotient`, `grp.homs.false-union-of-cosets-is-subgroup.witness`, `grp.order.correspondence-lattice-isomorphism.proof-an-order-isomorphism-keeps-all-bounds`, `grp.order.correspondence-lattice-isomorphism.proof-check-preimages-directly`, `grp.order.correspondence-lattice-isomorphism.proof-check-preimages-directly.comparison`, `grp.order.maps-induced-on-subgroups.proof-image-below-iff-below-preimage`, `grp.homs.eg-chain-in-s4`. Positional references: "Exercise n", "Proof A", "Proof B", "above", "below", "the pair", a link to a lesson.
- `grp.homs.pair-z12-and-s4-tops`. Wrong kind: a guided activity with folded answers, filed as a comparison.
- `tech.lift-from-a-quotient`. A technique in one sentence: it does not say when to use it or what to check.

**To write (0).** None found.

### second-third

**Assumed from another unit (2).** `grp.cosets.normaliser`, `grp.cosets.false-product-is-subgroup`.

**In contract form (3).** `grp.homs.diamond-indices`, `grp.homs.diamond-index-equality`, `grp.homs.diamond-index-equality.proof-match-cosets`.

**Sound; contract fields only (31).** `grp.homs.restriction-of-projection`, `grp.homs.restriction-of-projection.proof-kernel-and-preimage`, `grp.homs.second-isomorphism.proof-check-by-hand`, `grp.homs.second-isomorphism.proof-check-by-hand.comparison`, `grp.homs.second-isomorphism.proof-restrict-the-projection`, `grp.homs.nested-normal-pair`, `grp.homs.false-hn-over-n-is-h`, `grp.homs.false-hn-over-n-is-h.witness`, `grp.homs.false-third-without-containment`, `grp.homs.false-third-without-normal-bottom`, `grp.homs.false-third-without-normal-bottom.witness`, `grp.homs.false-normal-upstairs-from-relative`, `grp.homs.false-normal-upstairs-from-relative.witness`, `grp.homs.eg-third-theorem-in-the-integers`, `grp.homs.eg-gcd-and-lcm`, `grp.homs.eg-quotients-are-not-fractions`, `grp.homs.diamond-indices.proof-count-pairs`, `grp.homs.diamond-indices.proof-count-pairs.comparison`, `grp.homs.diamond-indices.proof-match-cosets`, `grp.homs.false-diamond-other-side`, `grp.homs.false-diamond-other-side.witness`, `grp.homs.complement-copies-quotient`, `grp.homs.complement-copies-quotient.proof-from-the-diamond`, `grp.homs.complement-copies-quotient.proof-move-past-the-normal-factor`, `grp.cosets.subgroup-times-normal`, `grp.cosets.subgroup-times-normal.proof-move-n-across-h`, `grp.cosets.normality-is-relative`, `grp.cosets.normality-is-relative.proof-restrict-the-conjugators`, `grp.cosets.false-normality-transitive`, `grp.homs.composite-of-homomorphisms`, `grp.homs.composite-of-homomorphisms.proof-apply-the-rule-twice`.

**To edit (18).**

- `grp.homs.second-isomorphism`. A statement in five parts, of which parts 1 to 3 are `grp.homs.restriction-of-projection` and `grp.cosets.subgroup-times-normal` again and part 5 is a second theorem (the hypothesis weakened to "$H$ normalises $N$"). Divide into parts; the isomorphism is the theorem.
- `grp.homs.third-isomorphism`. A statement in four parts; part 4 is the quotient clause of part 5 of `grp.homs.correspondence`, and neither atom names the other.
- `grp.homs.false-product-of-subgroups-is-subgroup`, `grp.homs.false-product-of-subgroups-is-subgroup.witness`. A second refutation of `grp.cosets.false-product-is-subgroup`, which the first inquiry shows. Keep it as the pointer it is: it says what the claim would do for the second theorem.
- `grp.homs.diamond-indices-finite`. Restates part 2 of `grp.homs.diamond-indices` and the product formula; it exists as the target of `grp.homs.diamond-indices.proof-count-pairs`. Have it say so.
- `grp.homs.third-isomorphism.proof-compose-projections`, `grp.homs.third-isomorphism.proof-compose-projections.comparison`, `grp.homs.third-isomorphism.proof-induced-map`, `grp.homs.false-third-without-containment.witness`, `grp.homs.false-third-without-normal-middle`, `grp.homs.false-third-without-normal-middle.witness`, `grp.homs.eg-cancellation-and-the-third-theorem`, `grp.homs.complement-copies-quotient.proof-from-the-diamond.comparison`, `grp.cosets.false-normality-transitive.witness`. Positional references: "Case n of", "Exercise n", "Proof A", "Proof B", "the lesson", "the opening pair".
- `grp.homs.pair-integers-mod-12-and-d4-mod-half-turn`. Wrong kind: a guided activity with folded answers, filed as a comparison.
- `tech.multiply-by-a-normal-subgroup`, `tech.slide-across-the-diamond`, `tech.intersect-two-normal-subgroups`. A technique in one sentence: it does not say when to use it or what to check.

**To write (1).** Q04

### any-map

**Assumed from another unit (3).** `grp.actions.orbit-stabiliser-bijection`, `tech.identify-image-with-coset-space`, `grp.actions.transporter-is-coset`.

**Sound; contract fields only (12).** `grp.order.kernel-of-a-map`, `grp.order.kernel-of-a-map.proof-equality-is-an-equivalence`, `grp.order.quotient-set`, `grp.order.well-defined-map`, `grp.order.well-defined-operation`, `grp.order.canonical-factorisation`, `grp.order.map-between-quotients`, `grp.order.map-between-quotients.proof-compose-then-factor`, `grp.order.false-well-defined-so-injective`, `grp.order.false-well-defined-so-injective.witness`, `grp.foundations.transport-of-structure.proof-pull-each-axiom-back`, `grp.homs.first-isomorphism.proof-transport-from-the-image`.

**To edit (10).**

- `grp.order.well-defined-map.proof-compose-with-a-section`, `grp.order.well-defined-map.proof-compose-with-a-section.comparison`, `grp.order.well-defined-map.proof-graph-is-single-valued`, `grp.order.well-defined-operation.proof-change-one-argument-at-a-time`, `grp.order.well-defined-operation.proof-product-relation`, `grp.order.well-defined-operation.proof-product-relation.comparison`, `grp.order.canonical-factorisation.proof-quotient-by-the-kernel`, `grp.order.canonical-factorisation.proof-send-each-value-to-its-fibre`, `grp.order.canonical-factorisation.proof-send-each-value-to-its-fibre.comparison`, `grp.foundations.transport-of-structure`. Positional references: "Lesson n", "Proof A", "Proof B", "the pair", "this cluster".

**To write (3).** Q01, Q05, Q06

### index-two

**Sound; contract fields only (5).** `grp.cosets.index-two-subgroup`, `grp.cosets.index-two-parity`, `grp.cosets.index-two-parity.proof-only-two-cosets`, `grp.cosets.false-index-three-normal`, `grp.cosets.index-two-contains-squares`.

**To edit (15).**

- `grp.cosets.index-two-normal`, `grp.cosets.normality-at-index-two`. One conclusion in two atoms; the second is one bare sentence and is the target of the third proof.
- `grp.cosets.index-two-normal.proof-action-on-the-two-cosets`, `grp.cosets.index-two-normal.proof-action-on-the-two-cosets.comparison`, `grp.cosets.index-two-normal.proof-chase-a-conjugate`, `grp.cosets.index-two-normal.proof-complement-is-the-other-coset`, `grp.cosets.index-two-parity.proof-multiply-in-the-quotient`, `grp.cosets.false-index-three-normal.witness`, `grp.cosets.eg-standard-index-two`, `grp.cosets.index-two-contains-squares.proof-parity-rule`, `grp.cosets.index-two-contains-squares.proof-powers-land`, `grp.cosets.index-two-contains-squares.proof-powers-land.comparison`, `grp.cosets.index-two-contains-squares.proof-quotient-of-order-two`, `grp.cosets.eg-index-two-in-v4-d4-q8`. Positional references: "Exercise n", "Proof A", "Proof B", "Proof C", "below", "later lesson", "the pair", "the script", "this lesson".
- `tech.complement-is-a-coset`. A technique in one sentence: it does not say when to use it or what to check.

**To write (0).** None found.

### inherit

**Sound; contract fields only (12).** `grp.cosets.quotient-inherits.proof-push-generators-and-identities-down`, `grp.cosets.quotient-of-cyclic`, `grp.cosets.quotient-by-centre-cyclic`, `grp.cosets.false-centre-of-quotient`, `grp.cosets.false-centre-of-quotient.witness`, `grp.cosets.false-abelian-central-quotient`, `grp.cosets.false-central-quotient-has-trivial-centre`, `grp.cosets.false-central-quotient-has-trivial-centre.witness`, `tech.lift-from-a-quotient.false-lift-an-element-of-the-same-order`, `tech.lift-from-a-quotient.false-lift-an-element-of-the-same-order.witness`, `tech.lift-from-a-quotient.false-a-subgroup-of-the-quotient-has-a-copy-upstairs`, `tech.lift-from-a-quotient.false-a-subgroup-of-the-quotient-has-a-copy-upstairs.witness`.

**To edit (11).**

- `grp.cosets.quotient-inherits`, `grp.cosets.quotient-of-cyclic.proof-coset-of-a-generator-generates`, `grp.cosets.lifting-from-quotient`, `grp.cosets.lifting-from-quotient.proof-a-power-lands-in-n`, `grp.cosets.quotient-by-centre-cyclic.proof-centraliser-is-everything`, `grp.cosets.quotient-by-centre-cyclic.proof-centraliser-is-everything.comparison`, `grp.cosets.quotient-by-centre-cyclic.proof-power-times-central`, `grp.cosets.false-abelian-central-quotient.witness`. Positional references: "Exercise n", "Proof A", "Proof B", "above", "below".
- `tech.rule-out-cyclic-central-quotient`, `tech.assemble-from-normal-subgroup-and-quotient`, `tech.evaluate-a-word-on-lifts`. A technique in one sentence: it does not say when to use it or what to check.

**To write (0).** None found.

### dedekind

**In contract form (1).** `grp.cosets.dedekind-law.proof-chase-an-element`.

**Sound; contract fields only (13).** `grp.cosets.dedekind-law.proof-unions-of-right-cosets`, `grp.cosets.dedekind-law.proof-unions-of-right-cosets.comparison`, `grp.cosets.dedekind-cancellation.proof-apply-the-law`, `grp.cosets.dedekind-cancellation.proof-count-with-the-product-formula`, `grp.cosets.dedekind-cancellation.proof-count-with-the-product-formula.comparison`, `grp.cosets.dedekind-intermediate`, `grp.cosets.dedekind-intermediate.proof-intersect-the-factorisation`, `grp.cosets.false-dedekind-without-containment`, `grp.cosets.false-dedekind-without-containment.witness`, `grp.cosets.false-cancellation-without-containment`, `grp.cosets.false-cancellation-without-containment.witness`, `grp.order.false-lattice-from-kernel-and-quotient`, `grp.order.false-lattice-from-kernel-and-quotient.witness`.

**To edit (5).**

- `grp.cosets.dedekind-law`, `grp.cosets.dedekind-law-for-subgroups`. One law in two atoms; the second is the target of `grp.cosets.dedekind-law.proof-unions-of-right-cosets`.
- `grp.cosets.dedekind-cancellation`, `grp.cosets.dedekind-cancellation-finite`. The same, for the cancellation form and its finite case.
- `tech.apply-dedekind-modular-law`. A technique in one sentence: it does not say when to use it or what to check.

**To write (1).** Q07

### simple

**Sound; contract fields only (10).** `grp.homs.simple-group`, `grp.homs.homs-from-simple`, `grp.homs.false-simple-quotient-unique`, `grp.homs.false-simple-quotient-unique.witness`, `grp.homs.false-every-group-has-maximal-normal`, `grp.homs.false-every-group-has-maximal-normal.witness`, `grp.homs.false-maximal-subgroup-is-normal`, `grp.homs.false-maximal-subgroup-is-normal.witness`, `grp.homs.false-simple-has-no-subgroups`, `grp.homs.false-simple-has-no-subgroups.witness`.

**To edit (15).**

- `grp.homs.maximal-normal-subgroup`. Bundled, headed "Definition and theorem".
- `grp.homs.simple-abelian`, `grp.homs.simple-abelian-iff-cyclic-prime-order`. One conclusion in two atoms; the second is the target of the proof by power maps.
- `grp.homs.maximal-normal-subgroup.proof-correspondence-of-normal-subgroups`, `grp.homs.homs-from-simple.proof-the-kernel-is-normal`, `grp.homs.two-maximal-normal`, `grp.homs.two-maximal-normal.proof-image-contains-both-factors`, `grp.homs.two-maximal-normal.proof-image-contains-both-factors.comparison`, `grp.homs.two-maximal-normal.proof-solve-for-an-element`, `grp.homs.eg-maximal-normal-in-small-groups`, `grp.homs.eg-simple-groups-and-non-examples`, `grp.homs.simple-abelian.proof-name-a-subgroup`, `grp.homs.simple-abelian.proof-power-maps`, `grp.homs.simple-abelian.proof-power-maps.comparison`. Positional references: "Exercise n", "Exercises n", "Proof A", "Proof B", "above", "below", "the script", "this lesson".
- `tech.take-a-maximal-normal-subgroup`. A technique in one sentence: it does not say when to use it or what to check.

**To write (0).** None found.

### Atoms that do not exist

Kinds are those of the schema. Working titles are for the ticket and are not IDs.

- **Q01 (statement). A surjection out of a group whose fibres multiply.** Let $G$ be a group, $X$ a set and $f : G \to X$ a surjective map. The following are equivalent: (a) $f(a) = f(a')$ and $f(b) = f(b')$ imply $f(ab) = f(a'b')$; (b) there is a binary operation on $X$ with $f(ab) = f(a)f(b)$ for all $a, b \in G$; (c) the fibre $N$ containing $e$ is a normal subgroup of $G$, and the fibres of $f$ are the cosets of $N$. When they hold, the operation in (b) is unique, $X$ is a group under it, and $f$ is a homomorphism with kernel $N$. (That $aN \mapsto f(a)$ is then an isomorphism $G/N \to X$ is the first isomorphism theorem, and is left to **first-iso**.)
  *Wanted by:* kernel, any-map.
  *Checked:* Body search, problems included, for "fibres … form a group" (1 hit, a step inside `grp.homs.first-isomorphism.proof-transport-from-the-image`) and for "(group structure|operation) on … (making|such that|for which) … homomorphism" (0 hits). Nearest: `grp.foundations.transport-of-structure` (the case of a bijection), `grp.cosets.compatible-partition-is-normal-cosets` (the partition without the map), part 3 of `grp.homs.first-isomorphism` (groups up to isomorphism, no map to a set).
- **Q02 (proof). Proof of Q01 through the compatible partition.** (a) and (b) are equivalent by defining $f(a) \ast f(b) = f(ab)$, which is a rule on $X$ because $f$ is onto and is well defined exactly by (a); (a) and (c) are equivalent by `grp.cosets.compatible-partition-is-normal-cosets`; the group axioms on $X$ are those of $G$ carried along a surjection. It cites nothing later than **kernel**.
  *Wanted by:* kernel.
  *Checked:* As for the statement it proves.
- **Q03 (comparison). Compatible partition, normal subgroup, kernel.** Names `grp.cosets.compatible-partition-is-normal-cosets`, `grp.order.congruence-on-group`, `grp.cosets.normal-subgroup` and `grp.homs.kernel-normal`, and states the three bijections among the compatible partitions of $G$, the normal subgroups of $G$, and the surjective homomorphisms out of $G$ taken up to an isomorphism of the target that commutes with them. Says which description is used for what: the partition to see why the condition is forced, the subgroup to test it, the map to use it.
  *Wanted by:* first-iso, since the third bijection is the first isomorphism theorem; **kernel** tells the first two from the atoms that exist.
  *Checked:* The last sentence of `grp.homs.kernel-normal` gives one of the three, the last paragraph of `grp.order.congruence-on-group` another; neither names the other, and the two partition theorems do not name each other (script over bodies, prerequisites and relations). Body search for "up to (an )?isomorphism" next to "surjective homomorphism" was not run separately; see section 7, item 8.
- **Q04 (comparison). The second and third theorems as the first theorem applied to one map each.** Names `grp.homs.first-isomorphism`, `grp.homs.second-isomorphism.proof-restrict-the-projection`, `grp.homs.third-isomorphism.proof-compose-projections`, `grp.homs.restriction-of-projection` and part 5 of `grp.homs.correspondence`. For a normal subgroup $N$ with projection $\pi$: the second theorem is the first applied to $\pi$ restricted to $H$, whose image $HN/N$ the correspondence matches with $HN$; the third is the first applied to $\pi$ followed by the projection of $G/N$ onto $(G/N)/(M/N)$, and is the quotient clause of the correspondence.
  *Wanted by:* second-third.
  *Checked:* Body search for "three isomorphism theorems", "all three theorems", "isomorphism theorems (are|as|all)": 0 hits. `grp.homs.eg-quotients-are-not-fractions` sets the three formulas side by side as a warning about cancelling and does not say which map each comes from; each of the two comparisons under the second and third theorems speaks of its own theorem only.
- **Q05 (statement). When the fibres of an orbit map multiply.** Let $G$ act on a set, let $x$ be a point with orbit $O$ and stabiliser $G_x$. The following are equivalent: (a) the partition of $G$ into the fibres of $g \mapsto g \cdot x$ is compatible with multiplication; (b) $G_x \trianglelefteq G$; (c) every point of $O$ has stabiliser $G_x$; (d) $G_x$ is the kernel of the action of $G$ on $O$. When they hold, $gG_x \cdot y = g \cdot y$ is a well-defined action of $G/G_x$ on $O$ that is free and transitive.
  *Wanted by:* any-map.
  *Checked:* Body search, problems included, for a normal stabiliser next to "kernel" (2 hits: a remark in `grp.actions.abelian-faithful-transitive-is-regular.proof-commute-and-move.comparison`, "whenever a stabiliser of a transitive action is a normal subgroup, it is the kernel", and a line in `x.grp.linear.iwasawa.18.solution`); for "acts regularly on the orbit" and "kernel of the action on the orbit" (0 hits each). The `actions` cluster was otherwise searched by these phrases only; the mapper of issue 583 may know a statement this search missed.
- **Q06 (proof). Proof of Q05 from the conjugacy of stabilisers.** (a) and (b) by `grp.actions.transporter-is-coset` and `grp.cosets.coset-multiplication-well-defined`; (b) and (c) by `grp.actions.stabilisers-conjugate`; (c) and (d) since the kernel of the action on $O$ is the intersection of the stabilisers of its points.
  *Wanted by:* any-map.
  *Checked:* As for the statement it proves.
- **Q07 (comparison). What the image and the trace determine of a subgroup.** Names `grp.homs.false-correspondence-all-subgroups`, `grp.cosets.dedekind-cancellation`, `grp.cosets.false-cancellation-without-containment` and `grp.order.false-lattice-from-kernel-and-quotient`. For $N \trianglelefteq G$: $H \mapsto HN/N$ forgets $H$ below $N$, $H \mapsto H \cap N$ forgets it above; the pair determines $H$ among subgroups comparable with it and not in general.
  *Wanted by:* dedekind.
  *Checked:* Body search for "determined … by its (image|intersection) … (intersection|image|product)": 1 hit, the sentence in `grp.cosets.dedekind-cancellation` itself, which does not mention quotients. No atom of the Dedekind family names `grp.homs.correspondence` or `grp.cosets.quotient-group` (script; the one exception is a technique example about complements).

### Summary

| Development | In contract form | Sound | To edit | To write |
|---|---|---|---|---|
| blocks (spine) | 0 | 18 | 20 | 0 |
| quotient (spine) | 0 | 9 | 11 | 0 |
| kernel (spine) | 1 | 16 | 17 | 2 |
| first-iso (spine) | 0 | 26 | 5 | 1 |
| correspondence (spine) | 0 | 20 | 23 | 0 |
| second-third (spine) | 3 | 31 | 18 | 1 |
| any-map | 0 | 12 | 10 | 3 |
| index-two | 0 | 5 | 15 | 0 |
| inherit | 0 | 12 | 11 | 0 |
| dedekind | 1 | 13 | 5 | 1 |
| simple | 0 | 10 | 15 | 0 |
| **Distinct atoms across the unit** | **5** | **169** | **150** | **7** |

Rows overlap; the last row counts each atom once. Three patterns account for most of the edits:

1. **Proof labels and lesson references.** "Proof A", "Proof B", "Exercise n", "this lesson": 94 of the 150 distinct atoms to edit. One sweep across `cosets`, `homomorphisms` and `order` would do them.
2. **One conclusion in several atoms.** The curation of the catalogue gave some proofs a narrower statement to prove, and left the wider one standing: the seven conditions of normality (2 atoms), the fibres as cosets of the kernel (3), the correspondence (3, with the third theorem's relative form a fourth), Dedekind's law (2), index two (2). Two refuted claims are refuted once in `cosets` and again in `homomorphisms`. The edit keeps every id, says in each atom which one it is, and relates them.
3. **`pair-*` atoms.** Seven met here have kind `comparison` and are guided activities with folded answers, as the first map found.

## 6. Where the inquiry meets the others

By development. "First" is the first inquiry (uniform fibres); numbers are tickets.

| Development | Meets | At |
|---|---|---|
| blocks | First: **lagrange** | Assumes the partition into cosets and `grp.cosets.coset-equality`, which **lagrange** teaches. |
| blocks | First: **orbit**, interconnection 4 | The failure in a monoid, here for compatible partitions. |
| quotient | First: **lagrange** | $\lvert G/N \rvert = [G:N]$ is Lagrange's count; `grp.cosets.index` and `grp.cosets.lagrange` are assumed, and are in contract form. |
| quotient | 584 | `grp.cosets.false-quotient-is-a-subgroup` and its second statement `grp.homs.false-quotient-embeds`, with their witnesses: the question of 584, refuted in general. 584's map lists all four under its **absent**, to edit, and says 582 edits first. |
| kernel | First: **orbit**, **lagrange** | `grp.homs.fibres-of-homomorphism` is the ticket's named meeting point. It is in the first map's list for **orbit** and is shown in two of its developments. `tech.fibres-are-cosets` serves both. |
| kernel | 583 | Kernels of actions: `tech.show-normal-as-a-kernel` is the move behind the core of a subgroup. |
| first-iso | First: **iso-fails** | **iso-fails** assumes `apply` on `grp.homs.first-isomorphism` and lists its three proofs; see section 5 for who edits. |
| first-iso | 581 | $\lvert G \rvert = \lvert \ker f \rvert \lvert \operatorname{im} f \rvert$ (`grp.homs.order-of-image-finite-domain`) is the count that orbit sums start from. |
| quotient, correspondence | 581 | 581's connection **induction** and its tangent **normaliser** assume `apply` on `grp.cosets.quotient-group` and `grp.homs.correspondence`, pass to $G/Z$ for a central $Z$ and pull a subgroup back. Its map says both atoms are 582's to edit and that **induction** waits on them. `tech.lift-from-a-quotient` is the move; 584's map lists it too. |
| correspondence | 583 | The subgroups containing the kernel of the action on $G/H$ are the subgroups of the image; 583 will want `grp.homs.correspondence-for-surjections`. |
| second-third | First: **iso-fails** | The whole family of `grp.homs.second-isomorphism`; the first map's N21 (multiplication from a semidirect product) has $H \cap K$ as kernel where this map has it as the kernel of a restriction. |
| second-third | First: **index**, **hk-size** | The ticket's second meeting point: $h(H \cap K) \mapsto hK$, in `grp.homs.diamond-indices` (in contract form). `grp.cosets.product-is-subgroup` and `grp.cosets.false-product-is-subgroup` are assumed from **hk-size**. |
| second-third | 584 | `grp.homs.complement-copies-quotient`: when $H \cap K$ is trivial, $HK/K \cong H$. It is the definition of a complement read as a theorem. 584's map names it, with `grp.homs.false-hn-over-n-is-h` and its witness, as shared atoms that 582 edits first. |
| any-map | First: **orbit**, **torsor**, **lagrange** | The development is the meeting. Q05 ends on a free and transitive action, which is a torsor in the first map's sense (its N30); `grp.order.canonical-factorisation` is the sum form of its N01. |
| any-map | 583 | Q05 is a statement about the action on an orbit; 583 may claim it. |
| index-two | 583 | `grp.cosets.index-two-normal.proof-action-on-the-two-cosets` is the smallest coset action; `tech.act-on-cosets` is 583's. |
| index-two | 584 | `grp.cosets.false-index-two-splits-off` (not listed here) is a door to 584. |
| inherit | 581 | `grp.cosets.quotient-by-centre-cyclic` is what turns "the centre of a $p$-group is not trivial" into "a group of order $p^2$ is abelian". 581's map does not list it by this ID. |
| inherit | 584 | The false lifts under `tech.lift-from-a-quotient` are refuted sections; 584's map lists the four atoms under its **section** and **absent**. Two inquiries list them, and 582 has the lower number. |
| dedekind | First: outside list | The first map put Dedekind's law outside. `grp.cosets.dedekind-cancellation.proof-count-with-the-product-formula` rests on **hk-size**. |
| dedekind | 584 | `grp.products.complements-in-intermediate-and-quotient` is proved by Dedekind's law and the second theorem. |
| simple | none | Leads to composition series, which no ticket holds. |

## 7. What I am unsure of

**Boundary and shape**

1. *Whether **quotient** should be its own development.* It was added to the expected spine. If **blocks** is to end with the group $G/N$ in hand, **quotient** shrinks to a set of examples.
2. *Whether the universal property deserves a development.* It is inside **first-iso**. It is used by the third theorem and by every map between quotients, and **first-iso** is the heaviest development on the spine with it.
3. *The order of **correspondence** and **second-third**.* The ticket reads the second and third theorems from the correspondence, and the map follows it. The catalogue's lessons run the other way (second, third, then correspondence), and one proof of the correspondence cites the third theorem. Either order can be written; only the edge changes.
4. *Whether **second-third** is one development or two.* The two theorems share a method and no mathematics.
5. *The decision on Dedekind's law.* **dedekind** takes in the law and its cancellation form, 19 atoms, and leaves the lattice outside. An owner who wants the lattice inside this unit would add the interval theorems of `order` to **correspondence**; an owner who wants it wholly outside would drop **dedekind** and keep only the refuted claim it starts from.
6. *Whether **any-map** belongs here or to the first inquiry.* It is drawn here because its starting point is a proof of the first theorem. Q05 may belong to issue 583.
7. *Whether **simple** and **inherit** are tangents of this unit or openings of others.* Both lead out.

**Where the search was not strong enough**

8. The search finds phrases. Q03's third bijection (surjections up to isomorphism of the target) may exist under wording I did not try, and Q05 may exist in `actions` or `permutations`.
9. The cluster `homomorphisms` holds about 230 statements, definitions, examples and refuted claims. Those on automorphisms and characteristic subgroups (about a third) were set aside by ID and not read.
10. "Sound" rests on a full reading of 37 atoms and a pattern check of the rest. The tangents' lists were not sampled at all.
11. The pattern check knows the phrases listed in section 5. It learned "the lesson", "this cluster", "the script" and links to lessons only when they were seen by eye, and there will be others.
12. The seven `pair-*` atoms were classed as the wrong kind from their folded answers, without being read through.
13. Problems were not surveyed.

**Mathematics a second agent should check**

14. Q01: that (b) needs no more than a binary operation on $X$ (the group axioms follow because $f$ is onto), and that the statement is right as given for a surjection only.
15. Q05: the equivalence of (c) and (d), and that the induced action of $G/G_x$ is free.
16. Q03: the phrase "up to an isomorphism of the target that commutes with them" is the usual one and needs care when written out.
17. The statement in section 1 that a partition whose blocks multiply, a normal subgroup and a kernel are "one thing" is three bijections; the map says no more than the atoms named in Q03 prove.
18. Interconnection 8 says that part 5 of the correspondence and part 4 of the third theorem are one statement. They were compared by reading, not symbol by symbol.

**For stage 2**

19. The entries under "one conclusion in several atoms" ask for a decision that an edit alone cannot make: which atom is the statement and which the pointer. The contract says to keep ids and to keep what an atom is for; the entry for each says which I would choose, and the pull request for that family should put the choice first.
20. What needs a certificate later, none of which is written here: the proofs Q02 and Q06, and the checks of each development when it is written. No Lean and no Sage was run for this map.
