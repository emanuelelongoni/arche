# A map of the inquiry "complements"

> **Replaced on 24 December 2026.** The plan of the readings is now [docs/proposals/levels](../../proposals/levels/README.md). This map is kept for its reasoning and is no longer updated; the site does not read it.

**Status: 21 December 2026. A proposal, written by Fable as stage 1 of issue 584 under the common brief of issue 580. Nothing here has been reviewed by another agent, and the owner has ruled on none of it.** It follows the form of [the map of the first inquiry](../level-2-map.md), which is the model, and uses the seven capability words of [the gluing trial](../gluing-trial.md#the-capabilities-defined). Atoms are as they stood at commit `b6e5a5db` of `claude/inquiry-uniform-fibres`. No atom, development or ticket was written for this map.

Each development has a short handle in bold (**copy**, **section**, and so on). The handles are for this document only. An atom numbered C01 to C15 does not exist yet and is specified in section 5.

## 1. What the unit is about

**The question.** A quotient $G/N$ is built from $G$, and its elements are the cosets of $N$. When is there a subgroup of $G$ that is a copy of it: a subgroup with exactly one element in each coset?

**The answer the unit teaches.** Choosing one element from each coset is always possible; the choice is a transversal, or, read as a map $G/N \to G$, a section of the quotient map. The quotient is found again inside $G$ exactly when some choice is closed under multiplication, which is the same as the section being a homomorphism. Such a subgroup is a complement of $N$. Four things follow, and they are the unit. When a complement $H$ exists, $G$ is rebuilt from $N$, $H$ and one more piece of information, the way $H$ conjugates $N$; this is the semidirect product. The extra information is empty exactly when $H$ is normal too, and then the product is direct. A complement need not exist, and the first obstruction can be read off from orders of elements: in $C_4$, in $Q_8$ and in $\mathbb{Z}$ the elements a copy of the quotient would need are not there. And when one complement exists there are usually others; all of them are obtained from one by a function $H \to N$ satisfying a twisted form of the homomorphism rule, and those conjugate to the first correspond to the functions that come from a single element of $N$.

**The test for membership.** A development belongs if its subject is a homomorphic section of a quotient map $G \to G/N$: what one is, what it gives, why one may fail to exist, or how many there are.

By that test the following are outside, each as a neighbour and not a part:

- factor sets, $H^2$ and the classification of extensions that do not split (what a section leaves behind when it is not a homomorphism; **defect** walks to the edge of this and stops);
- the classification of semidirect products up to isomorphism, with the families built that way (`grp.products.semidirect-isomorphism-criterion`, `grp.products.count-semidirect-products`, the holomorph, groups of order $pq$): their question is which groups can be built, not whether a quotient returns;
- transfer and Burnside's normal $p$-complement theorem (`grp.extensions.burnside-normal-complement`), where the subgroup is given and a normal complement is sought, and Hall's theorems on complements of subgroups that are not normal;
- direct products as a subject (the universal property, the Chinese remainder theorem, Goursat's lemma); **direct** uses one definition and one lemma;
- direct summands of abelian groups as a subject (divisible and free abelian groups, torsion), and complements of subspaces, which are linear algebra and out of scope under the common brief. **absent** uses one witness from `abelian`.

**The expected spine, and what was changed.** Issue 584 expected six spine developments. The map keeps all six and their order of dependence, with two changes of emphasis and four additions.

- *Failure is read third, not fifth.* **absent** depends only on **copy**, and the question "when?" is first answered by "not always". It is the same development the ticket expected.
- *Retractions are folded into **direct***, where they are the criterion (`grp.products.retraction-gives-direct-factor`), and are not a development.
- *The Schur–Zassenhaus theorem is a tangent (**coprime**), not spine.* It is the unit's strongest positive answer, but both proofs of its abelian case work with a section that is not a homomorphism, and the general case needs Sylow's theorems and the Frattini argument, which no spine development assumes.
- *Added: one connection (**stabiliser**) and two further tangents (**free**, **defect**).* Each is where the inquiry meets a neighbour: coset actions, free groups, and extensions.

## 2. The developments

Ten: six on the spine, one that exists only for a connection, three tangents.

### Spine

**copy. When is a set of coset representatives a subgroup?** *Spine.*

- *Purpose.* The quotient map $\pi : G \to G/N$ and two quotients of order $2$: in $S_3$ over $A_3$ a representative of each coset can be chosen so that the two form a subgroup, in $C_4$ over $\lbrace e, a^2 \rbrace$ it cannot. A complement is defined, and the first theorem says what the definition means: $NH = G$ says every coset meets $H$, $N \cap H = \lbrace e \rbrace$ says no coset meets it twice. Unique factorisation $g = nh$ and the isomorphism $H \cong G/N$ follow, and for finite groups a count decides (any two of $N \cap H = \lbrace e \rbrace$, $NH = G$, $|N||H| = |G|$).
- *Assumes.* `apply` on `grp.cosets.coset-equality` and on `grp.cosets.transversal-unique-factorisation`; `state` on `grp.cosets.transversal`; `read` on the quotient group and its projection (owned by the inquiry "quotients"); `state` on `grp.cosets.product-formula`.
- *Leaves the reader able to.* `state` `grp.products.complement`; `reconstruct` and `explain` C01 (which condition gives "at least one", which "at most one"); `apply` `grp.products.semidirect-finite-criterion`; `recognise` a complement and its near misses (a transversal that is not a subgroup, a subgroup isomorphic to the quotient that is not a complement, a pair with $NH = G$ and a non-trivial intersection).
- *Why it belongs.* It turns the question into a definition, and it is where the unit leaves uniform fibres: a transversal there was any choice, and here the choice is asked to be a subgroup.

**section. What makes a choice of representatives a homomorphism?** *Spine.*

- *Purpose.* The same choice read as a map $s : G/N \to G$ with $\pi \circ s = \mathrm{id}$. Complements are exactly the images of the sections that are homomorphisms, and the two descriptions determine each other. This gives a way to build a complement, by lifting generators of the quotient and checking that their relations survive, and a first theorem of existence: an infinite cyclic quotient always comes back, because a generator of $\mathbb{Z}$ has no relation to satisfy. The projection $g = nh \mapsto h$ is the same information seen from $G$: an endomorphism $r$ with $r \circ r = r$.
- *Assumes.* `reconstruct` on C01; `state` on `grp.products.complement`; `apply` on `grp.homs.homs-from-cyclic`; `read` on `grp.order.transversal-section-correspondence` and, for the reader who has taken **torsor**, on `grp.actions.sections-of-a-family-of-torsors`.
- *Leaves the reader able to.* `state` C04; `reconstruct` `grp.products.split-iff-section`; `apply` and `select` `tech.split-with-a-section`; `apply` `grp.products.infinite-cyclic-quotient-splits` and `explain` why "infinite" cannot be dropped (`grp.products.false-cyclic-quotient-splits`); `recognise` a complement from an idempotent endomorphism (`grp.products.semidirect-by-retraction`).
- *Why it belongs.* It is the form of the question that can be worked with: a complement is hard to search for among subgroups and easy to test as a map on generators.

**absent. What stops a quotient from coming back?** *Spine.*

- *Purpose.* The claim that every normal subgroup has a complement, and its refutation three times over, each by a different reading of one obstruction. In $C_4$ the coset that must supply an element of order $2$ contains none. In $Q_8$ every non-trivial subgroup contains $-1$, so no two non-trivial subgroups meet trivially. In $\mathbb{Z}$ any two non-zero subgroups meet. Then what does and does not pass along: a complement of $N$ in $G$ gives one in every intermediate subgroup, and nothing in general for a smaller normal subgroup.
- *Assumes.* `reconstruct` on C01; `apply` on `grp.products.semidirect-unique-factorisation` (a complement is isomorphic to the quotient); `read` on `grp.zoo.q8-subgroup-lattice`.
- *Leaves the reader able to.* `apply` and `select` `tech.rule-out-a-complement-by-element-orders`; `state` and `apply` C07 and C09; `explain` `grp.products.false-quotient-lifts-to-subgroup` by choosing the witness that breaks each weakened claim (cyclic quotient, central subgroup, abelian group); `recognise` that lifting each generator to its own order is not enough (`tech.split-with-a-section.false-generators-lift-to-their-orders`).
- *Why it belongs.* Without it the definition in **copy** reads as a description of every normal subgroup. It also supplies the witness the first inquiry's **basis-fails** wants.

**twist. What does a group remember besides a normal subgroup and a copy of the quotient?** *Spine.*

- *Purpose.* With a complement $H$ every element is $nh$ once, so $G$ is $N \times H$ as a set. The multiplication is not that of the direct product: moving $h$ past $n$ costs a conjugation, $hn = (hnh^{-1})h$. So $G$ is determined by $N$, $H$ and the homomorphism $H \to \operatorname{Aut}(N)$ given by conjugation, and conversely any such triple builds a group, the semidirect product. The recognition theorem says the two constructions are inverse. $N$ and $G/N$ alone do not determine $G$, even when a complement exists.
- *Assumes.* `apply` on `grp.products.semidirect-unique-factorisation`; `state` on `grp.products.complement`; `read` on `grp.homs.conjugation-automorphism` and on the automorphism group.
- *Leaves the reader able to.* `state` `grp.products.semidirect-product`; `reconstruct` `grp.products.internal-semidirect-product.proof-move-h-past-n`; `apply` `grp.products.internal-semidirect-product` to name a group as $N \rtimes_\varphi H$ (dihedral groups, $S_n$, affine maps); `explain` what fails if the twist is by bijections (`grp.products.false-semidirect-twist-by-bijections`) or if the intersection is not trivial (`grp.products.false-trivial-intersection-not-needed`).
- *Why it belongs.* It is what finding the quotient again is worth: with the copy in hand the group is known from two smaller groups and an action.

**direct. When is the copy of the quotient normal as well?** *Spine.*

- *Purpose.* The four ways of saying that the twist is empty: the action is trivial, $H$ is normal, $H$ and $N$ commute elementwise, the coordinate $nh \mapsto n$ is a homomorphism. The last is a retraction of $G$ onto $N$, and retractions onto a normal subgroup correspond to its normal complements. A complemented normal subgroup need not be a direct factor ($A_3$ in $S_3$); a central one always is.
- *Assumes.* `apply` on `grp.products.internal-semidirect-product`; `state` on `grp.products.semidirect-product`; `read` on `grp.products.direct-product`.
- *Leaves the reader able to.* `reconstruct` `grp.products.normal-trivial-intersection-commute.proof-commutator-in-both`; `state` and `apply` `grp.products.semidirect-direct-iff-trivial-action` and `grp.products.retraction-gives-direct-factor`; `explain` `grp.products.false-complemented-is-direct-factor`; `recognise` a direct factor by a retraction and say why normality of $N$ is needed (`grp.products.false-retraction-without-normality`).
- *Why it belongs.* It separates the two things a beginner runs together, "the quotient is a subgroup" and "the group is a product", and says exactly what the second adds.

**count. How many copies of the quotient are there, and when are they conjugate?** *Spine.*

- *Purpose.* All complements of $N$ are isomorphic, and a conjugate of a complement is a complement, but two complements need not be conjugate ($V_4$). Fix one complement $H$. Any other meets each coset $Nh$ once, in $d(h)h$, and the function $d : H \to N$ is a crossed homomorphism; this is a bijection. Conjugating $H$ itself by $n \in N$ gives the principal crossed homomorphism of $n$. The complements of the rotations in $D_4$, of $A_n$ in $S_n$, of $V_4$ in $S_4$ and of the translations in $D_\infty$ are counted this way, and the count is $|Z^1|$, not $|H^1|$.
- *Assumes.* `reconstruct` on `grp.products.split-iff-section`; `apply` on `grp.products.internal-semidirect-product` (the conjugation action); `state` on C04; `read` on `grp.cosets.normaliser`.
- *Leaves the reader able to.* `state` `grp.products.crossed-homomorphism`; `reconstruct` `grp.products.complements-and-crossed-homomorphisms.proof-measure-the-section`; `apply` `grp.products.complements-and-crossed-homomorphisms` to list the complements in a small group and sort them into classes; `apply` C11; `explain` `grp.products.false-complements-conjugate` and `grp.extensions.false-h1-counts-complements`.
- *Why it belongs.* The ticket asks it, and it is where a complement turns out to be a choice once more: the set of complements has no preferred member (C13).

### Connection (exists only for a relation between other things)

**stabiliser. When is a point stabiliser a complement?** *Connection, to the inquiry "coset actions".*

- *Purpose.* For $N \trianglelefteq G$ and $H \le G$, $H$ is a complement of $N$ exactly when $N$ acts regularly on $G/H$ by left multiplication. So a transitive group with a regular normal subgroup is that subgroup extended by a point stabiliser, and the stabiliser's action on the points is its conjugation action on $N$. Read in $S_4$ (the four points and $V_4$), in the affine maps of a line, and against $S_n$ for $n \ge 5$, where no such normal subgroup exists.
- *Assumes.* `state` on `grp.products.complement`; `apply` on `grp.actions.orbit-stabiliser-bijection` and `grp.actions.left-coset-action-transitive`; `read` on `grp.actions.regular-action`.
- *Leaves the reader able to.* `reconstruct` C14; `apply` `grp.products.regular-normal-subgroup-stabiliser-action`; `recognise` a semidirect product from a regular normal subgroup; `explain` why the word "normal" carries `grp.products.point-stabiliser-normal-complement`.
- *Why it belongs.* It is the same sentence as C01 with the two subgroups exchanged: there $H$ is a transversal of $N$, here $N$ is a transversal of $H$.

### Tangents

**coprime. Why does coprimality force a complement?** *Tangent; branches from **absent** and from **count**.*

- *Purpose.* Every witness in **absent** has $|N|$ and $[G:N]$ sharing a prime. When they are coprime and $N$ is abelian, a complement exists and any two are conjugate: take any section, measure its failure to be a homomorphism, and average the failure away, which is possible because $[G:N]$ is invertible on $N$. The statement for arbitrary $N$ and its reduction to the abelian case are stated and placed.
- *Assumes.* `state` on C04; `apply` on `grp.products.split-iff-section` and `grp.products.complements-and-crossed-homomorphisms`; `read` on `grp.solvable.hall-subgroup`.
- *Leaves the reader able to.* `state` `grp.solvable.schur-zassenhaus` and `grp.solvable.schur-zassenhaus-conjugacy`; `reconstruct` `grp.solvable.schur-zassenhaus-abelian-case.proof-average-a-section`; `apply` the theorem to split a group over a normal Sylow subgroup; `explain` where each proof stops without coprimality.
- *Why it belongs.* It is the general theorem behind every small example in which a complement was found by counting.

**free. Which quotients always come back?** *Tangent; branches from **section**.*

- *Purpose.* The argument for an infinite cyclic quotient used one thing: a homomorphism out of $\mathbb{Z}$ may send the generator anywhere. A free group has that property for a whole basis, so every extension with a free quotient splits. A free abelian quotient is not enough in general; it is enough when the whole group is abelian (stated in the catalogue for finite rank).
- *Assumes.* `reconstruct` on `grp.products.infinite-cyclic-quotient-splits.proof-define-the-section-on-a-generator`; `state` on C04; `read` on `grp.free.free-group`.
- *Leaves the reader able to.* `state` and `apply` `grp.extensions.free-quotient-splits`; `explain` `grp.extensions.false-free-abelian-quotient-splits`.
- *Why it belongs.* It answers "when?" from the side of the quotient alone.

**defect. What does a section leave behind when it is not a homomorphism?** *Tangent; branches from **section**; the way out of the unit toward extensions.*

- *Purpose.* For any section $s$ the element $f(x,y) = s(x)s(y)s(xy)^{-1}$ lies in $N$, and $s$ is a homomorphism exactly when $f$ is trivial. Changing the section changes $f$ in a controlled way, so the question "is there a complement?" becomes "can $f$ be changed to the trivial function?". The development states this for abelian $N$, works it in $C_4$ and in one split example, and stops before cohomology.
- *Assumes.* `state` on C04; `apply` on `grp.products.split-iff-section`; `read` on `grp.actions.sections-of-a-family-of-torsors`.
- *Leaves the reader able to.* `apply` `tech.choose-a-section-and-measure-its-failure`; `state` `grp.extensions.factor-set` (parts 1 and 2); `explain` `grp.extensions.false-nonzero-factor-set-means-nonsplit`.
- *Why it belongs.* It is the subject of **section** with the hypothesis removed, and it is where the neighbouring unit begins.

## 3. The partial order

### Edges

| From | To | Reason |
|---|---|---|
| copy | section | A section is the transversal of **copy** read as a map; the theorem is C01 restated. |
| copy | absent | Each refutation shows that no subgroup meets every coset once. |
| copy | twist | The set $N \times H$ and unique factorisation come from **copy**. |
| twist | direct | "Direct" is a condition on the action that **twist** defines. |
| section | count | A second complement is a second homomorphic section, compared with the first. |
| twist | count | The crossed rule is written with the conjugation action. |
| section | absent | Optional. The failure in $C_4$ is seen as a generator with no lift of its order. |
| section | free | The same proof with a basis in place of one generator. |
| section | defect | The failure of a section to be a homomorphism is measured. |
| absent | coprime | The theorem answers the witnesses of **absent**. |
| count | coprime | Conjugacy is proved by showing a crossed homomorphism principal. |
| copy | stabiliser | C14 is C01 with the roles exchanged. |
| twist | stabiliser | The stabiliser's action on points is the conjugation action. |
| defect | coprime | Optional. The averaging proof averages the function of **defect**. |

**copy**, **section** and **absent** need the quotient group and its projection from the inquiry "quotients" (#582). **stabiliser** needs the action on cosets from "coset actions" (#583). **coprime** needs Sylow's theorems for its general case only. No development needs linear algebra.

### Diagram

Solid boxes and thick arrows are the spine. Rounded boxes are tangents; a double border marks the development that exists only for a connection. Dotted arrows leave the spine.

```mermaid
flowchart TD
    classDef spine fill:#1f3a5f,stroke:#1f3a5f,color:#ffffff;
    classDef tangent fill:#ffffff,stroke:#6b7280,color:#111827,stroke-dasharray: 4 3;
    classDef conn fill:#f3f4f6,stroke:#6b7280,color:#111827;

    C["copy<br/>When is a set of representatives a subgroup?"]:::spine
    S["section<br/>What makes a choice a homomorphism?"]:::spine
    A["absent<br/>What stops a quotient from coming back?"]:::spine
    T["twist<br/>What does the group remember besides N and the copy?"]:::spine
    D["direct<br/>When is the copy normal as well?"]:::spine
    N["count<br/>How many copies, and when conjugate?"]:::spine

    P(["stabiliser<br/>When is a point stabiliser a complement?"]):::conn

    Z("coprime<br/>Why does coprimality force a complement?"):::tangent
    F("free<br/>Which quotients always come back?"):::tangent
    X("defect<br/>What does a section leave behind?"):::tangent

    C ==> S
    C ==> A
    C ==> T
    T ==> D
    S ==> N
    T ==> N

    S -.-> F
    S -.-> X
    A -.-> Z
    N -.-> Z
    C -.-> P
    T -.-> P
```

### What the spine gives, and what each of the others adds

A reader who takes only the spine can say what it means for a quotient to sit inside its group, in three equivalent forms (a subgroup meeting each coset once, a homomorphic section, an idempotent endomorphism); can decide the question in a small group, in both directions; can write the group as a semidirect product when the answer is yes and say whether it is direct; and can list all the copies and sort them into conjugacy classes. The spine needs quotient groups and nothing from actions beyond conjugation.

- **stabiliser** adds the picture of a complement as a point stabiliser, and with it a supply of examples from permutation groups.
- **coprime** adds the one general theorem of existence and conjugacy, and the method of averaging.
- **free** adds the quotients that return whatever the kernel is.
- **defect** adds the measure of how far a group is from splitting, and leads out of the unit.

## 4. The interconnections to be written at level 2

Each is a statement to be made to the reader, with the place it would be told. None is a development.

1. **One choice, three guises.** A complement, a homomorphic section and an idempotent endomorphism with kernel $N$ are one piece of data. Told at the end of **section**, and used in **count** (sections), **absent** (subgroups) and **direct** (endomorphisms).
2. **A complement is a section that kept the structure.** Uniform fibres taught that a transversal trivialises $G$ as a set, $G/N \times N \to G$. The same map from a homomorphic section is an isomorphism of groups from a semidirect product. Told at the opening of **twist**, pointing back to **torsor** and **lagrange** of the first inquiry. Needs C06.
3. **The same sentence with the subgroups exchanged.** $H$ is a transversal of $N$ (C01); $N$ is a transversal of $H$ (C14). Told in **stabiliser**.
4. **Two sections differ by a function; two homomorphic sections differ by a crossed homomorphism.** `grp.actions.sections-of-a-family-of-torsors` says the first for any family of torsors. **count** is what remains of it when both sections are homomorphisms. Told at the opening of **count**.
5. **The complements have no origin.** For abelian $N$ the bijection from $Z^1$ to the complements depends on the complement chosen first; the set of complements is a torsor (C13). Told at the end of **count**, pointing to **torsor**.
6. **Three refutations, one obstruction.** $C_4$, $Q_8$ and $\mathbb{Z}$ fail for one reason seen two ways: a coset holds no element of the order it would have to supply (C07), and non-trivial subgroups cannot avoid each other (C09). Told in **absent**; a pointer is placed in each of the duplicated witnesses listed in section 5.
7. **What a count decides and what it does not.** The finite criterion of **copy** needs a subgroup of the right order to exist; **absent** shows none may; **coprime** shows that coprimality supplies one. Told at the opening of **coprime**.
8. **Direct is semidirect with nothing to remember.** The four conditions of **direct** are four ways of saying the homomorphism of **twist** is trivial. Told at the turn from **twist** to **direct**.
9. **A measured failure, then an averaged one.** **defect** measures a section; **coprime** removes what was measured; **count** is the case in which there was nothing to remove and the measure is taken between two sections. Told in a closing retrospect.
10. **Where the quotient cannot be found, it can still be acted on.** $G/N$ always exists as a set that $G$ acts on, and as a group; what may be missing is a copy inside $G$. Told at the opening of **copy**, pointing to the inquiries "quotients" and "coset actions".

## 5. The level-0 commission

### How the lists were made

- Every atom file was loaded with a script (21,669 at this commit; none failed to parse) and searched by ID and by body. The searches run for each atom called missing are recorded with it. The atoms of six lessons were listed whole by their `source.path`: `products` 07, 08 and 09, `extensions` 02 and 05, `solvable` 07. Outside those, IDs across all clusters were searched for `complement`, `split`, `section`, `retract`, `crossed`, `zassenhaus`, `transversal` and `lift`, and bodies for "complement" (448 atoms of the group theory and technique clusters outside problems, 89 of them in `products` and 98 in `extensions`; these were read by ID and opening, not all in full).
- Each candidate was passed through a pattern check written for this map: positional phrases ("Proof A", "Exercise 8", "this lesson", "above", "below", "the pair", "Case 2", "part 3 of", "the theorem on", "the remark after"), headings of the form "Definition and …" or naming several concepts, and missing targets. Every hit on "above", "below", "the lemma", "this lesson", "the pair" and "Case" was read in context, and ordinary mathematics ("order below $8$", "the pair $(n, h)$", a proof by cases) was discarded. A reference to another atom by part number ("part 3 of [[…]]") is counted as positional, since the parts become titled. No subagent was used; the classification is this script's and its output was read.
- **"Usable as it stands" means what it means in the model:** the body can be shown today without rewording, it is one thing, and it is filed under the right kind. It does not mean contract form. Of the 1,044 atoms in `products` and the 725 in `extensions`, none has a `title`, so every atom below needs a title and gist, and nearly every proof needs recorded steps, when its development is prepared. That backfill is not counted as an edit. A statement in several numbered parts is not counted as bundled unless a second atom restates one of its parts.
- **Read in full**, not only by pattern and first lines: `grp.products.complement`, `grp.products.split-iff-section` and its proof by inverting the projection, `grp.products.complements-and-crossed-homomorphisms` and its proof by measuring the section, `grp.products.internal-semidirect-product` and its proof by moving $h$ past $n$, `grp.products.semidirect-structure`, `grp.products.multiplication-from-semidirect`, `grp.products.semidirect-finite-criterion.proof-count-the-product-set`, `grp.products.infinite-cyclic-quotient-splits.proof-define-the-section-on-a-generator`, `grp.products.retraction-gives-direct-factor.proof-kernel-of-the-retraction`, `grp.products.normal-trivial-intersection-commute.proof-commutator-in-both`, `grp.products.eg-sn-by-a-transposition`, `grp.products.eg-d4-two-ways`, `grp.products.eg-infinite-dihedral-complements`, `grp.products.eg-integers-do-not-split`, `grp.products.eg-no-decomposition`, `grp.products.false-trivial-intersection-not-needed.witness`, `grp.products.false-complemented-is-direct-factor.witness`, the three witnesses in $C_4$ (`grp.products.false-quotient-lifts-to-subgroup.witness`, `grp.products.false-cyclic-quotient-splits.witness`, `grp.extensions.false-every-extension-splits.witness`), `grp.extensions.complements-and-h1`, `grp.extensions.false-h1-counts-complements` with its witness, `grp.extensions.section`, `tech.split-with-a-section.eg-sign` and `grp.order.eg-transversals-in-s3`. Of these, fifteen are in a usable list; the sample found nothing the pattern check had missed except one reference to "the first row of the table" in `grp.cosets.eg-transversals-v4-a4-s4`, which was then added to the patterns. All other atoms in the usable lists were checked by pattern and by their first lines only.
- **The eight written developments**, their sidecar directories and their Lean files were searched for every ID named in this document. They show seven atoms of the lists below (`grp.cosets.transversal`, `grp.cosets.transversal-unique-factorisation`, `grp.cosets.transversal.proof-one-representative-per-coset`, `grp.actions.torsor`, `grp.actions.family-of-torsors`, `grp.actions.sections-of-a-family-of-torsors`, `grp.actions.eg-cosets-and-transporters-are-torsors`) and assume an eighth (`grp.actions.regular-action`); all eight are titled and in the usable lists. No atom in an edit list here is shown or assumed by a written development. One is cited in prose: the closing section of `dev.grp.actions.torsors.fibre-of-multiplication` links `grp.products.split-iff-section`, so that development is read again when the atom is edited.
- Problems were not surveyed. The pools are `x.grp.products.complements-and-splitting.*` (20), `x.grp.products.internal-semidirect-product.*` (21), `x.grp.products.semidirect-product.*` (20), `x.grp.extensions.split-extensions.*` (13), `x.grp.extensions.derivations-and-schur-zassenhaus.*` (15) and `x.grp.solvable.schur-zassenhaus.*` (17). Several atoms below cite one of these by ID; that is a reference to an atom and is not counted as positional.

### The pairs, and which atom is shown

A pattern runs through `products`: a statement in several parts, written for teaching, and beside it a short statement of one conclusion, related to the long one as `specialises`. Each theorem had two proofs. In every pair below, one proof's `proves` field now names the long statement and the other's names the short one, so the comparison atom that goes with them compares proofs of two different statements, and several opening lines still say "Proof A" and "Proof B" of one theorem. Stage 2 has to settle each pair before a development shows it. The map proposes one rule: **the long statement is shown; both statements stay, each with the proof that targets it**; the long statement's parts are titled, each proof's opening line is brought into agreement with its `proves`, and the comparison names both targets and says which conclusion the second proof reaches. The pairs on the spine:

| Long statement | Short statement, target of the second proof | Also stated in |
|---|---|---|
| `grp.products.split-iff-section` | `grp.products.complement-exists-iff-section-exists` | `grp.extensions.split-iff-complement` |
| `grp.products.semidirect-unique-factorisation` | `grp.products.semidirect-projection-and-quotient` | `grp.homs.complement-copies-quotient`; part 1 of `grp.products.complements-are-isomorphic` |
| `grp.products.semidirect-finite-criterion` | `grp.products.finite-product-set-two-of-three` | |
| `grp.products.internal-semidirect-product` | `grp.products.internal-semidirect-multiplication-isomorphism` | `grp.products.multiplication-from-semidirect` (more general) |
| `grp.products.semidirect-direct-iff-trivial-action` | `grp.products.normal-standard-complement-trivial-action` | |
| `grp.products.retraction-gives-direct-factor` | `grp.products.retraction-onto-normal-subgroup-product` | `grp.extensions.retraction-gives-direct-product` |
| `grp.products.inner-action-gives-direct-product` | `grp.products.lifted-inner-action-direct-product` | |
| `grp.products.infinite-cyclic-quotient-splits` | `grp.products.lift-of-infinite-cyclic-generator-complements` | |
| `grp.products.complements-and-crossed-homomorphisms` | `grp.products.crossed-homomorphisms-parametrise-complements` | `grp.extensions.complements-and-h1` (abelian $N$) |

**The definitions.** "Complement" is defined in `grp.products.complement` and again in `grp.products.semidirect-decomposition`; "section" and "homomorphic section" in `grp.products.complement`, in `grp.extensions.section` with `grp.extensions.split-extension`, in `grp.actions.family-of-torsors` and in `cat.cancel.section`. The map proposes that `grp.products.complement` is the definition of complement, that C04 is the definition of a section of a quotient map (needing no exact sequences), and that the others are related to these.

### copy

*Spine.*

**Usable as they stand (21).** `grp.products.semidirect-unique-factorisation.proof-project-onto-h`, `grp.products.semidirect-unique-factorisation.proof-project-onto-h.comparison`, `grp.products.semidirect-finite-criterion.proof-count-the-product-set`, `grp.products.semidirect-finite-criterion.proof-injective-multiplication-map`, `grp.products.semidirect-finite-criterion.proof-injective-multiplication-map.comparison`, `grp.products.eg-sn-by-a-transposition`, `grp.products.eg-d4-two-ways`, `grp.products.false-trivial-intersection-not-needed`, `grp.products.false-trivial-intersection-not-needed.witness`, `grp.products.false-exact-factorisation-is-semidirect`, `grp.products.false-subgroups-of-semidirect-split`, `grp.products.false-subgroups-of-semidirect-split.witness`, `grp.homs.false-hn-over-n-is-h`, `grp.homs.false-hn-over-n-is-h.witness`, `grp.cosets.transversal`, `grp.cosets.transversal-unique-factorisation`, `grp.cosets.transversal.proof-one-representative-per-coset`, `grp.order.false-lattice-complement-is-group-complement`, `tech.choose-a-transversal`, `tech.recognise-a-product-from-inside`, `tech.recognise-a-product-from-inside.false-a-copy-of-the-quotient-is-a-complement`.

**To edit (15).**

- `grp.products.complement`, `grp.products.semidirect-decomposition`. Bundled, and the word is defined twice. `grp.products.complement` holds four definitions (complement and split, section, homomorphic section, retraction) and then a statement with its proof ("a complement is a transversal that is a subgroup"), which two proofs cite as "the remark after". It keeps complement and split, says in one sentence each what moved, and points: the statement and proof go to C01 and C02, sections to C04, retractions to C05. `semidirect-decomposition` defines complement again and the conjugation action with it; it keeps the notation $G = N \rtimes H$ and the action as two titled parts and cites `grp.products.complement` for the word.
- `grp.products.semidirect-unique-factorisation`, `grp.products.semidirect-projection-and-quotient`, `grp.homs.complement-copies-quotient`, `grp.products.semidirect-finite-criterion`, `grp.products.finite-product-set-two-of-three`. Paired statements (see the table of pairs). Part 2 of `semidirect-unique-factorisation` is one direction of C01, its part 3 is `semidirect-projection-and-quotient`, and its part 1 is part 1 of `grp.homs.complement-copies-quotient`, which lives in `homomorphisms` with no relation to either. `finite-product-set-two-of-three` restates the first sentence of the finite criterion. `semidirect-unique-factorisation` also refers to "Case 2 of" a comparison.
- `grp.products.pair-c4-and-s3-over-c2`. Wrong kind: a guided activity in two cases, filed as a comparison (the first map lists it too). Its title is this inquiry's question, and the development opens on it.
- `grp.products.semidirect-unique-factorisation.proof-second-isomorphism`, `grp.products.eg-s4-over-klein`, `grp.products.false-exact-factorisation-is-semidirect.witness`, `grp.cosets.eg-transversals-v4-a4-s4`, `grp.order.false-lattice-complement-is-group-complement.witness`, `tech.recognise-a-product-from-inside.false-a-copy-of-the-quotient-is-a-complement.witness`, `grp.order.eg-transversals-in-s3`. Positional references: "above", "later lesson", "part 1 of", "part 3 of", "the first row of the table", "the pair", "the theorem on".

**To write (3).** C01, C02, C03

### section

*Spine.*

**Usable as they stand (20).** `grp.products.split-iff-section.proof-through-idempotent-endomorphisms`, `grp.products.split-iff-section.proof-through-idempotent-endomorphisms.comparison`, `grp.products.semidirect-by-retraction`, `grp.products.semidirect-by-retraction.proof-kernel-and-image`, `grp.products.infinite-cyclic-quotient-splits.proof-define-the-section-on-a-generator`, `grp.products.infinite-cyclic-quotient-splits.proof-exponents-in-the-quotient`, `grp.products.infinite-cyclic-quotient-splits.proof-exponents-in-the-quotient.comparison`, `grp.products.false-cyclic-quotient-splits`, `grp.extensions.split-iff-complement.proof-image-of-the-section`, `grp.order.transversal-section-correspondence`, `grp.actions.family-of-torsors`, `grp.actions.sections-of-a-family-of-torsors`, `cat.cancel.section`, `tech.split-with-a-section.eg-sign`, `tech.split-with-a-section.eg-cube-rotations-over-the-axes`, `tech.split-with-a-section.false-generators-lift-to-their-orders`, `tech.split-with-a-section.false-abstractly-split-means-split`, `tech.split-with-a-section.false-abstractly-split-means-split.witness`, `tech.lift-from-a-quotient.false-a-subgroup-of-the-quotient-has-a-copy-upstairs`, `tech.lift-from-a-quotient.false-a-subgroup-of-the-quotient-has-a-copy-upstairs.witness`.

**To edit (14).**

- `grp.products.complement`, `grp.order.transversal`. Bundled. `grp.products.complement` as under **copy**. `grp.order.transversal` is headed "Definition and proposition", and its proposition is `grp.order.transversal-section-correspondence`.
- `grp.products.split-iff-section`, `grp.products.complement-exists-iff-section-exists`, `grp.extensions.split-iff-complement`, `grp.extensions.section`, `grp.extensions.split-extension`, `grp.products.infinite-cyclic-quotient-splits`, `grp.products.lift-of-infinite-cyclic-generator-complements`. Paired statements and a second set of definitions. One theorem is stated three times: `split-iff-section`, its short form `complement-exists-iff-section-exists`, and `grp.extensions.split-iff-complement` in the language of extensions, joined only by `grp.products.complement`'s relation to `grp.extensions.extension`. `grp.extensions.section` and `grp.extensions.split-extension` define section and homomorphic section a second time; each gets a relation to C04. The two statements on an infinite cyclic quotient are a long form and its short form.
- `tech.split-with-a-section`, `tech.lift-from-a-quotient`. One sentence of body each, with no `grain` and no parts. `tech.split-with-a-section` is the technique of this development and should say what is checked: that the relations of the quotient hold among the chosen lifts.
- `grp.products.false-cyclic-quotient-splits.witness`. As under **absent**.
- `grp.products.split-iff-section.proof-invert-the-restricted-projection`, `tech.split-with-a-section.false-generators-lift-to-their-orders.witness`. Positional references: "Exercise 12", "the remark after".

**To write (3).** C04, C05, C06

### absent

*Spine.*

**Usable as they stand (18).** `grp.products.false-centre-has-complement`, `grp.products.false-cyclic-quotient-splits`, `grp.products.eg-integers-do-not-split`, `grp.products.false-complement-passes-to-smaller-normal`, `grp.products.complements-in-intermediate-and-quotient`, `grp.zoo.q8-subgroup-lattice`, `grp.foundations.unique-involution-central`, `grp.classification.false-order-8-split`, `grp.pgroups.false-q8-is-split`, `grp.zoo.false-nonabelian-group-is-a-semidirect-product`, `grp.abelian.false-every-subgroup-is-a-summand`, `grp.zoo.false-dn-splits-off-its-centre`, `grp.pgroups.false-cyclic-index-p-always-splits.witness`, `tech.lift-from-a-quotient.false-lift-an-element-of-the-same-order.witness`, `tech.recognise-a-product-from-inside.false-every-normal-subgroup-has-a-complement.witness`, `tech.split-with-a-section.false-abstractly-split-means-split`, `tech.split-with-a-section.false-abstractly-split-means-split.witness`, `tech.split-with-a-section.false-generators-lift-to-their-orders`.

**To edit (35).**

- `grp.products.false-quotient-lifts-to-subgroup`, `grp.products.false-nonsimple-groups-split`, `grp.solvable.false-normal-subgroup-has-complement`, `grp.extensions.false-every-extension-splits`, `tech.recognise-a-product-from-inside.false-every-normal-subgroup-has-a-complement`, `tech.build-a-semidirect-product.false-every-extension-splits`. One refuted claim ("every normal subgroup has a complement") filed six times, in `products`, `solvable`, `extensions` and under two techniques. The development shows `false-quotient-lifts-to-subgroup`; the others get a relation to it.
- `grp.products.false-quotient-lifts-to-subgroup.witness`, `grp.products.false-nonsimple-groups-split.witness`, `grp.products.false-cyclic-quotient-splits.witness`, `grp.extensions.false-every-extension-splits.witness`, `grp.products.false-centre-has-complement.witness`, `grp.products.eg-no-decomposition`, `grp.products.eg-q8-no-pair`, `grp.classification.false-order-8-split.witness`, `grp.pgroups.false-q8-is-split.witness`, `grp.zoo.false-nonabelian-group-is-a-semidirect-product.witness`, `grp.zoo.false-every-quotient-is-isomorphic-to-a-subgroup.witness`, `grp.solvable.false-normal-subgroup-has-complement.witness`. Duplicated witnesses with no shared object (the first map found four of them). They rest on two facts, that $C_4$ has one subgroup of order $2$ and that $-1$ lies in every non-trivial subgroup of $Q_8$; some use both. Each should cite C09, or C07 where the argument is by orders, and say only what is particular to its claim.
- `grp.zoo.false-every-quotient-is-isomorphic-to-a-subgroup`, `grp.cosets.false-quotient-is-a-subgroup`, `grp.homs.false-quotient-embeds`, `grp.cosets.false-quotient-is-a-subgroup.witness`, `grp.homs.false-quotient-embeds.witness`. A second refuted claim, weaker than the first ("every quotient is isomorphic to some subgroup"), filed three times, in `zoo`, `cosets` and `homomorphisms`, each with $Q_8$ over its centre as witness. The map of the inquiry "quotients" lists the last four, and #582 edits them.
- `grp.products.pair-c4-and-s3-over-c2`, `grp.extensions.pair-d4-and-q8-over-c4`. Wrong kind: guided activities with folded answers, filed as comparisons.
- `tech.rule-out-a-complement-by-element-orders`. One sentence of body; the instances it records are objects and statements, and none of these witnesses. It should state the move in general (C07) and name both of its forms: no element of the needed order outside $N$, and a subgroup that every candidate must contain (C09).
- `grp.products.eg-quaternion-in-sl2-and-gl2-f3`, `grp.products.false-complement-passes-to-smaller-normal.witness`, `grp.products.complements-in-intermediate-and-quotient.proof-dedekind-on-the-factorisation`, `grp.extensions.false-complement-passes-down`, `grp.extensions.false-complement-passes-down.witness`, `grp.abelian.false-every-subgroup-is-a-summand.witness`, `grp.pgroups.false-cyclic-index-p-always-splits`, `tech.lift-from-a-quotient.false-lift-an-element-of-the-same-order`, `tech.split-with-a-section.false-generators-lift-to-their-orders.witness`. Positional references: "above", "below", "Exercise 12", "Exercise 8", "part 1 of", "part 2 of", "part 3 of", "part 4 of", "Proof A", "Proof B", "the theorem on".

**To write (5).** C01, C07, C08, C09, C10

### twist

*Spine.*

**Usable as they stand (23).** `grp.products.semidirect-product-is-a-group`, `grp.products.semidirect-structure`, `grp.products.semidirect-structure.proof-projection-and-inclusions`, `grp.products.internal-semidirect-product.proof-move-h-past-n`, `grp.products.semidirect-universal-property`, `grp.products.multiplication-from-semidirect.proof-move-h-past-k`, `grp.products.eg-affine-maps`, `grp.products.false-semidirect-symmetric`, `grp.products.false-semidirect-symmetric.witness`, `grp.products.false-semidirect-needs-only-a-map`, `grp.products.false-semidirect-of-abelian-is-abelian`, `grp.products.false-semidirect-of-abelian-is-abelian.witness`, `grp.products.false-semidirect-powers-coordinatewise`, `grp.products.false-semidirect-powers-coordinatewise.witness`, `grp.products.semidirect-inverse-and-powers`, `grp.products.semidirect-inverse-and-powers.proof-induct-on-the-exponent`, `grp.products.false-multiplication-is-homomorphism`, `grp.products.false-multiplication-is-homomorphism.witness`, `grp.homs.conjugation-automorphism`, `grp.classification.split-data-determine-group`, `grp.extensions.false-kernel-and-quotient-determine-group`, `grp.products.false-trivial-intersection-not-needed`, `grp.products.false-trivial-intersection-not-needed.witness`.

**To edit (21).**

- `grp.products.semidirect-decomposition`, `grp.products.semidirect-product`. Bundled. `semidirect-decomposition` as under **copy**. `semidirect-product` holds the definition, the notation $C_n \rtimes_t C_m$ with its justification, and a paragraph that refers to "Case 1 above" and "Case 2" of a comparison; the cyclic notation becomes a titled part or its own atom.
- `grp.products.internal-semidirect-product`, `grp.products.internal-semidirect-multiplication-isomorphism`, `grp.products.multiplication-from-semidirect`. Paired statements. Part 2 of `internal-semidirect-product` is `internal-semidirect-multiplication-isomorphism`. `multiplication-from-semidirect` is the same map without the hypotheses $NH = G$ and $N \cap H = \lbrace e \rbrace$, and nothing relates it to the recognition theorem it generalises.
- `grp.products.pair-s3-and-c6-conjugation`, `grp.products.pair-triangle-and-affine-maps`. Wrong kind: guided activities with folded answers, filed as comparisons. Other atoms of this development cite their cases by number.
- `tech.build-a-semidirect-product`. One sentence, about constructing a group of a wanted order; the move this development needs (carry $h$ past $n$ at the cost of a conjugation) is the idea of `grp.products.internal-semidirect-product.proof-move-h-past-n` and is named by no technique.
- `grp.products.semidirect-product-is-a-group.proof-check-the-axioms`, `grp.products.semidirect-product-is-a-group.proof-realise-as-permutations`, `grp.products.semidirect-product-is-a-group.proof-realise-as-permutations.comparison`, `grp.products.internal-semidirect-product.proof-by-universal-property`, `grp.products.internal-semidirect-product.proof-by-universal-property.comparison`, `grp.products.semidirect-universal-property.proof-define-on-the-two-factors`, `grp.products.eg-dihedral`, `grp.products.dihedral-as-semidirect`, `grp.products.dihedral-as-semidirect.proof-rotations-and-one-reflection`, `grp.products.false-semidirect-needs-only-a-map.witness`, `grp.extensions.false-kernel-and-quotient-determine-group.witness`, `grp.products.false-semidirect-twist-by-bijections`, `grp.products.false-semidirect-twist-by-bijections.witness`. Positional references: "Case 1", "Case 2", "of the pair", "part 1 of", "part 5 of", "Proof A", "Proof B", "statement 3", "the pair", "the theorem on".

**To write (1).** C06

### direct

*Spine.*

**Usable as they stand (20).** `grp.products.internal-direct-product`, `grp.products.normal-trivial-intersection-commute`, `grp.products.normal-trivial-intersection-commute.proof-commutator-in-both`, `grp.products.retraction-gives-direct-factor.proof-kernel-of-the-retraction`, `grp.products.retraction-gives-direct-factor.proof-map-into-the-product`, `grp.products.retraction-gives-direct-factor.proof-map-into-the-product.comparison`, `grp.products.false-retraction-without-normality`, `grp.products.false-retraction-without-normality.witness`, `grp.products.false-complemented-is-direct-factor.witness`, `grp.products.false-dihedral-is-direct`, `grp.products.false-dihedral-is-direct.witness`, `grp.products.false-sn-is-an-times-c2`, `grp.products.eg-only-the-trivial-action`, `grp.products.eg-d6-centre-times-s3`, `grp.products.semidirect-abelian-iff`, `grp.products.false-inner-action-gives-direct-product`, `grp.extensions.split-central-is-direct`, `grp.extensions.false-split-means-direct.witness`, `grp.cosets.false-index-two-splits-off`, `grp.cosets.false-index-two-splits-off.witness`.

**To edit (20).**

- `grp.products.direct-factor`. Bundled: internal direct product of two subgroups and direct factor in one definition.
- `grp.products.semidirect-direct-iff-trivial-action`, `grp.products.normal-standard-complement-trivial-action`, `grp.products.retraction-gives-direct-factor`, `grp.products.retraction-onto-normal-subgroup-product`, `grp.extensions.retraction-gives-direct-product`, `grp.products.inner-action-gives-direct-product`, `grp.products.lifted-inner-action-direct-product`. Paired statements. Each of the three theorems has a short form, and the retraction theorem is stated a third time in `extensions` (related as `equivalent-to`, with its own two proofs labelled "Proof A" and "Proof B"). `semidirect-direct-iff-trivial-action` is stated for the external product only; the development needs it for a complement inside a group, which today takes `internal-semidirect-product` to transfer.
- `grp.products.false-complemented-is-direct-factor`, `grp.series.false-complemented-normal-subgroup-is-a-direct-factor`, `grp.extensions.false-split-means-direct`. One refuted claim filed three times, in `products`, `series` and `extensions`, with no relation among them.
- `tech.shear-the-complement`, `tech.retract-onto-a-factor`. One or two sentences each, with no `grain` and no parts.
- `grp.products.semidirect-direct-iff-trivial-action.proof-conjugate-the-complement`, `grp.products.semidirect-direct-iff-trivial-action.proof-conjugate-the-complement.comparison`, `grp.products.semidirect-direct-iff-trivial-action.proof-normal-complement-commutes`, `grp.products.false-sn-is-an-times-c2.witness`, `grp.products.semidirect-abelian-iff.proof-reduce-to-direct-product`, `grp.products.inner-action-gives-direct-product.proof-shear-the-complement`, `grp.products.false-inner-action-gives-direct-product.witness`. Positional references: "part 1 of", "part 2 of", "part 3 of", "part 5 of", "Proof A", "Proof B", "the lemma", "the theorem on".

**To write (1).** C05

### count

*Spine.*

**Usable as they stand (10).** `grp.products.complements-and-crossed-homomorphisms.proof-measure-the-section`, `grp.products.complements-and-crossed-homomorphisms.proof-measure-the-section.comparison`, `grp.products.eg-complements-of-an-in-sn`, `grp.products.eg-complements-of-klein-in-s4`, `grp.products.eg-infinite-dihedral-complements`, `grp.extensions.false-h1-counts-complements`, `grp.abelian.false-complement-unique`, `grp.actions.sections-of-a-family-of-torsors`, `grp.actions.torsor`, `grp.actions.complement-of-index-two-is-one-class`.

**To edit (22).**

- `grp.products.complements-are-isomorphic`, `grp.products.complements-and-crossed-homomorphisms`, `grp.products.crossed-homomorphisms-parametrise-complements`, `grp.extensions.complements-and-h1`, `grp.products.crossed-homomorphism`, `grp.extensions.derivation`. Paired statements and a concept with two names. Part 1 of `complements-are-isomorphic` is `semidirect-projection-and-quotient` again. `complements-and-crossed-homomorphisms` has a short form, and its part 4 is `grp.extensions.complements-and-h1` for abelian $N$; that part says each class has $[N : C_N(H)]$ members only for abelian $N$, which C11 gives in general. `grp.products.crossed-homomorphism` and `grp.extensions.derivation` (headed "Definition and proposition", four parts) define one notion, multiplicatively and additively, with no relation between them.
- `grp.products.false-complements-conjugate`, `grp.extensions.false-complements-are-conjugate`, `grp.solvable.false-complements-conjugate-without-coprimality`, `grp.products.false-complements-conjugate.witness`, `grp.solvable.false-complements-conjugate-without-coprimality.witness`. One refuted claim filed three times with the witness $V_4$ three times; only the `solvable` copy is related to the `products` one.
- `grp.extensions.pair-reflections-in-d3-and-d4`. Wrong kind: a guided activity with folded answers, filed as a comparison.
- `tech.shear-the-complement`. Two sentences; it describes the choice of $d$ that makes a product direct and not the general move, replacing $H$ by $\lbrace d(h)h \rbrace$, which is the idea of this development.
- `grp.products.complements-are-isomorphic.proof-conjugate-by-the-n-part`, `grp.products.complements-and-crossed-homomorphisms.proof-one-point-in-each-coset`, `grp.products.eg-complements-in-d4`, `grp.extensions.false-complements-are-conjugate.witness`, `grp.extensions.complements-and-h1.proof-correct-a-homomorphic-section`, `grp.extensions.false-h1-counts-complements.witness`, `grp.extensions.false-invariant-complement-is-unique`, `grp.extensions.false-invariant-complement-is-unique.witness`, `grp.abelian.false-complement-unique.witness`. Positional references: "Case 1", "Case 2", "Exercise 1", "Exercise 15", "Exercise 16", "Exercise 3", "part 3 of", "part 4 of", "Proof A", "Proof B", "Proof C", "the pair", "the remark after", "the theorem on", "this lesson".

**To write (5).** C01, C04, C11, C12, C13

### stabiliser

*Connection.*

**Usable as they stand (8).** `grp.products.regular-normal-subgroup-stabiliser-action`, `grp.products.regular-normal-subgroup-stabiliser-action.proof-identify-points-with-the-regular-subgroup`, `grp.products.eg-complements-of-klein-in-s4`, `grp.products.eg-affine-maps`, `grp.actions.regular-action`, `grp.actions.left-coset-action-transitive`, `grp.actions.torsor`, `grp.actions.eg-cosets-and-transporters-are-torsors`.

**To edit (11).**

- `grp.products.affine-group`. Bundled: headed "Definition and" a proposition.
- `grp.products.sn-as-semidirect`, `grp.products.s4-and-a4-split-over-klein-four`, `grp.zoo.s4-point-stabiliser-complement`, `grp.products.point-stabiliser-normal-complement`, `grp.products.small-symmetric-point-stabiliser-normal-complement`, `grp.products.large-symmetric-point-stabiliser-no-normal-complement`. Paired statements: two long statements, each with short forms, and the case of $S_4$ over $V_4$ a third time in `zoo`.
- `grp.products.point-stabiliser-normal-complement.proof-normal-subgroup-of-order-n`, `grp.products.point-stabiliser-normal-complement.proof-stabiliser-acts-on-the-complement`, `grp.products.point-stabiliser-normal-complement.proof-stabiliser-acts-on-the-complement.comparison`, `grp.products.sn-as-semidirect.proof-point-stabiliser-misses-v4`. Positional references: "Exercise 20", "part 1 of", "part 3 of", "Proof A", "Proof B", "the theorem on".

**To write (2).** C14, C15

### coprime

*Tangent.*

**Usable as they stand (18).** `grp.solvable.hall-subgroup`, `grp.solvable.schur-zassenhaus`, `grp.solvable.schur-zassenhaus-abelian-case.proof-average-a-section`, `grp.solvable.schur-zassenhaus-abelian-case.proof-act-on-classes-of-transversals`, `grp.solvable.schur-zassenhaus-abelian-case.proof-act-on-classes-of-transversals.comparison`, `grp.solvable.schur-zassenhaus-conjugacy`, `grp.solvable.schur-zassenhaus-conjugacy.proof-reduce-to-abelian-or-to-sylow`, `grp.solvable.complement-of-normal-hall-subgroup-by-order`, `grp.solvable.false-complement-of-normal-hall-subgroup-is-normal`, `grp.solvable.false-complement-of-normal-hall-subgroup-is-normal.witness`, `grp.solvable.false-hall-subgroup-has-complement.witness`, `grp.extensions.false-coprime-without-finiteness`, `grp.extensions.false-coprime-without-finiteness.witness`, `grp.extensions.false-conjugate-complements-need-coprime`, `grp.extensions.false-conjugate-complements-need-coprime.witness`, `grp.products.false-splitting-without-coprime.witness`, `grp.cosets.coprime-order-intersection`, `tech.average-over-the-group`.

**To edit (14).**

- `grp.solvable.schur-zassenhaus-abelian-case`, `grp.extensions.schur-zassenhaus-abelian-kernel`, `grp.solvable.eg-averaging-a-section-in-a4`, `grp.solvable.false-hall-subgroup-has-complement`, `grp.extensions.false-hall-subgroup-has-complement`. Duplicates across `solvable` and `extensions`. The abelian case is two statements (related as `equivalent-to`) with two pairs of proofs, by averaging and by an action on classes of transversals; the worked example in $A_4$ and the refuted claim about Hall subgroups each exist twice. The development shows the `solvable` set, which does not need factor sets.
- `grp.solvable.pair-complements-in-d5-and-a4`. Wrong kind: a guided activity with folded answers, filed as a comparison.
- `grp.solvable.schur-zassenhaus.proof-reduce-to-abelian-by-frattini-argument`, `grp.solvable.complement-of-normal-hall-subgroup-by-order.proof-squeeze-the-intersection`, `grp.extensions.schur-zassenhaus-abelian-kernel.proof-average-the-factor-set`, `grp.extensions.schur-zassenhaus-abelian-kernel.proof-act-on-classes-of-transversals`, `grp.extensions.eg-averaging-in-a4`, `grp.products.false-splitting-without-coprime`, `tech.split-with-a-section.false-elementwise-coprime-kernel-splits`, `tech.split-with-a-section.false-elementwise-coprime-kernel-splits.witness`. Positional references: "above", "below", "Problem 3", "Proof A", "Proof B", "the lemma", "the theorem on", "Theorem 5".

**To write (1).** C04

### free

*Tangent.*

**Usable as they stand (11).** `grp.extensions.free-quotient-splits`, `grp.extensions.free-quotient-splits.proof-lift-a-basis`, `grp.extensions.false-free-abelian-quotient-splits`, `grp.extensions.false-free-abelian-quotient-splits.witness`, `grp.extensions.eg-z-squared-over-z`, `grp.abelian.false-every-surjection-splits`, `grp.abelian.eg-splitting-a-map-onto-z2`, `grp.free.free-group`, `grp.free.free-product-retraction-to-one-factor`, `tech.split-with-a-section.eg-retraction-of-a-free-product`, `tech.split-with-a-section.eg-torsion-splits-off`.

**To edit (3).**

- `grp.products.infinite-cyclic-quotient-splits`, `tech.split-with-a-section`. As under **section**.
- `grp.abelian.surjection-onto-free-splits`. Positional references: "this lesson".

**To write (1).** C04

### defect

*Tangent.*

**Usable as they stand (6).** `grp.extensions.split-iff-class-zero`, `grp.extensions.false-nonzero-factor-set-means-nonsplit`, `grp.extensions.false-nonzero-factor-set-means-nonsplit.witness`, `grp.extensions.false-lifts-give-an-action`, `grp.actions.sections-of-a-family-of-torsors`, `grp.extensions.extension-problem`.

**To edit (11).**

- `grp.sections.room`, `grp.sections.cocycle`, `grp.sections.change`, `grp.sections.differential`, `grp.sections.return`, `grp.sections.swap`, `grp.extensions.factor-set`. One theory told twice. The atoms of the cluster `sections` are written without LaTeX around one example filed as an `object`; `sections.cocycle` and `sections.change` are parts 1 and 2 of `grp.extensions.factor-set`, which has four parts and refers to "this lesson". No relation joins the two families.
- `grp.extensions.pair-carry-and-quaternion-signs`. Wrong kind: a guided activity with folded answers, filed as a comparison.
- `tech.choose-a-section-and-measure-its-failure`. One sentence, with no `grain` and no parts; it is the technique of this development and of the averaging proof in **coprime**.
- `grp.extensions.section`. As under **section**.
- `grp.extensions.false-lifts-give-an-action.witness`. Positional references: "part 2 of".

**To write (2).** C04, C06

### Counts

An atom wanted by several developments is listed under each, with one verdict throughout. In all, 301 distinct atoms are listed, 144 as usable and 157 to edit; on the spine, 105 and 121.

| Development | Usable | To edit | To write |
|---|---|---|---|
| copy | 21 | 15 | 3 |
| section | 20 | 14 | 3 |
| absent | 18 | 35 | 5 |
| twist | 23 | 21 | 1 |
| direct | 20 | 20 | 1 |
| count | 10 | 22 | 5 |
| stabiliser | 8 | 11 | 2 |
| coprime | 18 | 14 | 1 |
| free | 11 | 3 | 1 |
| defect | 6 | 11 | 2 |

### The atoms to be written

Fifteen. Each entry gives the kind, what the atom must say, the developments that want it, and the searches that found it absent. IDs are for stage 2 to choose; the cluster is `products` unless said.

- **C01 (statement). A complement is a transversal that is a subgroup.** Let $N \trianglelefteq G$ and $H \le G$. Then $NH = G$ if and only if every coset of $N$ contains an element of $H$, and $N \cap H = \lbrace e \rbrace$ if and only if no coset of $N$ contains two. So $H$ is a complement of $N$ exactly when $H$ is a transversal of $N$.
  *Wanted by:* copy, absent, count (and section, which assumes it).
  *Checked:* It exists only as an unnumbered paragraph of `grp.products.complement`, cited by two proofs as "the remark after", and in one direction as part 2 of `grp.products.semidirect-unique-factorisation`. Body search for "transversal" within a sentence of "subgroup": 10 atoms, none stating it; `grp.order.eg-transversals-in-s3` uses the phrase for one example.
- **C02 (proof). Proof of C01, one condition at a time.** The two short arguments now in the paragraph of `grp.products.complement`, as two steps. The prose moves; it is not rewritten.
  *Wanted by:* copy.
  *Checked:* As for C01.
- **C03 (example). Which transversals are subgroups.** For four normal subgroups of index $2$, the transversals containing $e$ listed and tested: $C_4$ over its subgroup of order $2$ (two, neither a subgroup), $C_6$ over $C_3$ (three, one a subgroup), $V_4$ over a subgroup of order $2$ (two, both), $S_3$ over $A_3$ (three, all).
  *Wanted by:* copy.
  *Checked:* Body search for "how many transversals", "number of transversals", "transversals are subgroups": 0. `grp.order.eg-transversals-in-s3` counts the eight transversals of a subgroup of order $2$ in $S_3$ that is not normal; `grp.products.pair-c4-and-s3-over-c2` treats two of the four cases as a guided activity.
- **C04 (definition). Section of a quotient map; homomorphic section.** For $N \trianglelefteq G$ with projection $\pi$: a section is a map $s : G/N \to G$ with $\pi \circ s = \mathrm{id}$, equivalently $s(x) \in x$ for every coset $x$; it is normalised if $s(N) = e$, and homomorphic if it is a homomorphism. Its image is a transversal, and every transversal is the image of exactly one section.
  *Wanted by:* section, count, coprime, free, defect.
  *Checked:* The content is part 2 of `grp.products.complement` and is defined again for extensions in `grp.extensions.section` and `grp.extensions.split-extension`, which need `grp.extensions.extension`. No atom defines it for a quotient map alone.
- **C05 (definition). Retraction onto a subgroup.** A homomorphism $r : G \to N$ with $r(n) = n$ for $n \in N$, for a subgroup $N$, normal or not.
  *Wanted by:* direct, section.
  *Checked:* Part 3 of `grp.products.complement`. IDs containing "retract": 22 outside problems, all statements, proofs or examples about retractions and none a definition; the phrase "is called a retraction" or an italic *retraction* occurs in 3 bodies (`grp.products.complement`, `grp.extensions.retraction-gives-direct-product`, `cat.cancel.retraction`).
- **C06 (example). The quotient map as a family of torsors, and what a homomorphic section adds.** $\pi : G \to G/N$ with $N$ acting by left multiplication is a family of $N$-torsors (`grp.actions.family-of-torsors`); a section $s$ gives the bijection $G/N \times N \to G$, $(x, n) \mapsto n\,s(x)$; when $s$ is a homomorphism this bijection is an isomorphism of groups from the semidirect product for the conjugation action. Cluster `actions` or `products`.
  *Wanted by:* section, twist, defect; interconnection 2.
  *Checked:* Body search for "torsor" in `products`, `extensions` and `solvable`: 2 atoms, neither about a quotient map. `grp.actions.eg-cosets-and-transporters-are-torsors` gives one coset as a torsor, not the family.
- **C07 (statement). A complement supplies an element of each order found in the quotient.** Let $N \trianglelefteq G$ have a complement. Then every coset $x \in G/N$ contains an element whose order in $G$ equals the order of $x$ in $G/N$. So if some coset of order $m$ contains no element of order $m$, $N$ has no complement. This covers all three witnesses of **absent**: the coset $\lbrace a, a^3 \rbrace$ in $C_4$, the coset $\lbrace i, -i \rbrace$ of the centre of $Q_8$, and the coset $1 + n\mathbb{Z}$ in $\mathbb{Z}$. The converse fails (`tech.split-with-a-section.false-generators-lift-to-their-orders`).
  *Wanted by:* absent.
  *Checked:* `tech.rule-out-a-complement-by-element-orders` is one sentence with one instance. Body search for "no element of order" near "coset" or "outside", and for a lift or preimage "of the same order": 27 atoms outside problems, read by ID and opening: particular groups, and the refuted converse; no statement of the criterion among them.
- **C08 (proof). Proof of C07.** The restriction of $\pi$ to a complement is an isomorphism (`grp.products.semidirect-unique-factorisation`), and an isomorphism preserves orders.
  *Wanted by:* absent.
  *Checked:* As for C07.
- **C09 (statement). A subgroup contained in every non-trivial subgroup forbids complements.** Let $G$ have a subgroup $M \ne \lbrace e \rbrace$ contained in every subgroup of $G$ other than $\lbrace e \rbrace$. Then no normal subgroup $N$ with $\lbrace e \rbrace \ne N \ne G$ has a complement. Instances: cyclic groups of prime-power order, $Q_8$. With a remark on $\mathbb{Z}$, where no such $M$ exists and any two non-zero subgroups meet all the same.
  *Wanted by:* absent; interconnection 6.
  *Checked:* Body search for "every non-trivial subgroup contains", "unique minimal subgroup", "contained in every non-trivial subgroup": 7 atoms, all about $Q_8$ or $C_{p^k}$ in particular (three of them witnesses listed under **absent**). `grp.products.eg-no-decomposition` states it for three groups without the general sentence.
- **C10 (proof). Proof of C09.** A complement $H$ of such an $N$ is not $\lbrace e \rbrace$, so $M \le N \cap H$.
  *Wanted by:* absent.
  *Checked:* As for C09.
- **C11 (statement). The conjugates of a complement.** Let $H$ be a complement of $N \trianglelefteq G$. Then $N_G(H) = C_N(H)\,H$, where $C_N(H)$ is the set of elements of $N$ commuting with every element of $H$, and the conjugates of $H$ in $G$ are in bijection with the cosets of $C_N(H)$ in $N$. Nothing is assumed abelian or finite.
  *Wanted by:* count.
  *Checked:* Body search for "normaliser" near "complement" and for "$C_N(H)$": 13 atoms outside problems. The two statements among them are `grp.products.normaliser-of-regular-subgroup`, on another subject, and `grp.products.complements-and-crossed-homomorphisms`, whose part 4 gives the count $[N : C_N(H)]$ under the hypothesis that $N$ is abelian; `grp.products.eg-complements-in-d4` computes it in one group. The proofs among the 13 were not read. Part 3 of `grp.products.complements-are-isomorphic` gives that conjugates by $G$ are conjugates by $N$, which is the first step.
- **C12 (proof). Proof of C11.** If $n \in N$ normalises $H$ then $nhn^{-1}h^{-1} \in N \cap H$ for every $h \in H$; then orbit and stabiliser for $N$ acting on the conjugates of $H$.
  *Wanted by:* count.
  *Checked:* As for C11.
- **C13 (example). The homomorphic sections form a torsor.** Let $N$ be abelian and suppose $\pi : G \to G/N$ has a homomorphic section. Then $Z^1(G/N, N)$ acts on the set of homomorphic sections by $(d \cdot s)(x) = d(x)\,s(x)$, freely and transitively; the bijection with $Z^1$ depends on the section chosen first, and no complement is the origin. Cluster `products` or `actions`.
  *Wanted by:* count; interconnection 5.
  *Checked:* Body search for "torsor" followed in the same sentence by "complement" or "section": 0; for "torsor" in `products`, `extensions` and `solvable`: 2 atoms, on other subjects. `grp.extensions.complements-and-h1` gives the bijection from a fixed section and does not state the action.
- **C14 (statement). A complement is a subgroup on whose cosets $N$ acts regularly.** Let $N \trianglelefteq G$ and $H \le G$. Then $H$ is a complement of $N$ if and only if $N$, acting on $G/H$ by left multiplication, is transitive and free; equivalently, $N$ is a left transversal of $H$.
  *Wanted by:* stabiliser; interconnection 3.
  *Checked:* Body search for "acts regularly on" cosets and for "regular" near "complement": 3 atoms, the two proofs of the abelian Schur–Zassenhaus theorem by an action on classes of transversals and one comparison. `grp.products.regular-normal-subgroup-stabiliser-action` starts from a regular normal subgroup and does not state the equivalence; `grp.order.eg-transversals-in-s3` is the instance $A_3$ in $S_3$.
- **C15 (proof). Proof of C14.** The orbit of the coset $H$ under $N$ is all of $G/H$ exactly when $NH = G$; the stabiliser in $N$ of $gH$ is $N \cap gHg^{-1} = g(N \cap H)g^{-1}$, by normality of $N$.
  *Wanted by:* stabiliser.
  *Checked:* As for C14.

**In order of demand.** C04 is wanted by five developments; C01 by three and assumed by a fourth; C06 by three; C05 by two; the rest by one. Before the spine can be written: C01, C02, C04 and C05, which are the split of `grp.products.complement`, then C07 to C12. C03, C06 and C13 can follow their developments' first drafts.

## 6. Where the inquiry meets the others

**The first inquiry, "uniform fibres" (#535).**

- **lagrange.** **copy** begins from its transversal: `grp.cosets.transversal`, `grp.cosets.transversal-unique-factorisation` and `grp.cosets.transversal.proof-one-representative-per-coset`, which are in contract form and are used as they stand.
- **torsor.** **section**, **count** and **defect** use `grp.actions.family-of-torsors` and `grp.actions.sections-of-a-family-of-torsors`; C06 and C13 are new examples of a torsor, and interconnections 2, 4 and 5 are told against that development.
- **hk-size** and **ambiguity.** The finite criterion in **copy** is the product formula with a trivial intersection (`grp.cosets.product-formula`, `grp.cosets.trivial-intersection-product-size`), and `grp.products.false-trivial-intersection-not-needed.witness` is its fibre of size two.
- **basis-fails** and **iso-fails**, which that map proposed and which are not written, since they wait for linear algebra. Its commission lists atoms that are on this map's spine. To edit (ten): `grp.products.complement`, `grp.products.pair-c4-and-s3-over-c2`, `grp.products.false-centre-has-complement`, `grp.products.false-centre-has-complement.witness`, `grp.products.false-quotient-lifts-to-subgroup.witness`, `grp.products.eg-no-decomposition`, `grp.classification.false-order-8-split.witness`, `grp.pgroups.false-q8-is-split.witness`, `grp.zoo.false-nonabelian-group-is-a-semidirect-product.witness`, `grp.solvable.false-normal-subgroup-has-complement.witness`. As usable: `grp.products.split-iff-section`, `grp.products.complement-exists-iff-section-exists`, `grp.products.eg-integers-do-not-split`, `grp.products.false-quotient-lifts-to-subgroup`, `grp.products.semidirect-product`, `grp.products.internal-semidirect-multiplication-isomorphism`, `tech.split-with-a-section`, `tech.rule-out-a-complement-by-element-orders`. Its atoms N28 and N29 (the claim that $H \cap K$ has a complement in $H$, refuted in $Q_8$) are still unwritten and would cite C09. By the rule of the common brief the lower ticket edits a shared atom; no session holds those two developments, so section 7 asks who does.

**"Orbit sums" (#581).** Its map puts the door at the end of its development on the conjugacy of Sylow subgroups: a normal Sylow subgroup is the first normal subgroup for which a complement is always found. That is **coprime** here, which uses Sylow's theorems and the Frattini argument for the general case (`grp.sylow.existence`), and whose second proof of the abelian case finds a complement as a point stabiliser of an action on classes of transversals. **count** sorts complements into orbits of $N$ under conjugation. The two maps share no atom that either lists to edit.

**"Quotients" (#582).** **copy**, **section** and **absent** assume the quotient group, the projection and the first isomorphism theorem (`grp.homs.first-isomorphism`), which that map owns. Its map names three doors to this one, and all three are in the lists above. Shared atoms, which #582 edits first and this inquiry then takes as it finds them: `grp.homs.complement-copies-quotient` (the second isomorphism theorem with a trivial intersection), `grp.homs.false-hn-over-n-is-h`, `grp.homs.false-hn-over-n-is-h.witness`, `tech.lift-from-a-quotient`, `tech.lift-from-a-quotient.false-a-subgroup-of-the-quotient-has-a-copy-upstairs`, `tech.lift-from-a-quotient.false-a-subgroup-of-the-quotient-has-a-copy-upstairs.witness`, `tech.lift-from-a-quotient.false-lift-an-element-of-the-same-order`, `tech.lift-from-a-quotient.false-lift-an-element-of-the-same-order.witness`, `grp.cosets.false-quotient-is-a-subgroup`, `grp.cosets.false-quotient-is-a-subgroup.witness`, `grp.homs.false-quotient-embeds`, `grp.homs.false-quotient-embeds.witness`. Two verdicts differ: that map calls `grp.homs.complement-copies-quotient` and `tech.lift-from-a-quotient.false-lift-an-element-of-the-same-order` sound, and this one lists the first as one of a pair and the second for a positional phrase; #582 decides, with these reasons before it. That map mentions without listing `grp.products.complements-in-intermediate-and-quotient` (proved by Dedekind's law) and `grp.cosets.false-index-two-splits-off`; those stay with this inquiry. Interconnection 10 is told against that inquiry.

**"Coset actions" (#583).** **stabiliser** is the meeting place, and that map's development on factorisations stops at the same statement from its side: a regular normal subgroup is a complement of a point stabiliser. C14 is a statement about the action of $N$ on $G/H$. Shared atoms, which #583 edits first: `grp.actions.left-coset-action-transitive`, `grp.products.regular-normal-subgroup-stabiliser-action`, `grp.products.regular-normal-subgroup-stabiliser-action.proof-identify-points-with-the-regular-subgroup`. One verdict differs: that map calls the two `regular-normal-subgroup` atoms stubs to be edited, and this one found no defect by pattern; #583 decides. `grp.actions.regular-action` and `grp.actions.torsor` are usable on both maps. If the owner prefers one development to two, **stabiliser** should go to #583 and C14 with it.

The three sibling maps were read as drafts in their authors' working copies when this one was finished (that of #581 as pull request 585; that of #583 still had uncommitted changes), by intersecting every atom ID they name with the IDs named here. They may change before they are ruled on.

## 7. What I am unsure of

1. **Who edits the atoms the first map already commissioned.** Ten atoms of this spine are in the edit lists of **basis-fails**, above all `grp.products.complement`, whose split (C01, C02, C04, C05) every spine development here waits for. The common brief gives a shared atom to the lower ticket, which would be the first inquiry; nobody is writing **basis-fails**. I propose that this inquiry edits them and that **basis-fails**, if it is written, takes them as it finds them. This needs a ruling before stage 2 touches them.
2. **The rule for pairs.** Keeping both statements, each with its proof, keeps the teaching text and the curated proof targets, but it leaves two atoms per theorem for good and a comparison between proofs of different statements. The alternative is to retire the short one of each pair and point both proofs at the long statement, which changes `proves` fields set in curation. I have not tested either on a written development.
3. **Whether C04 should exist.** It makes a third definition of "section" beside `grp.extensions.section` and `cat.cancel.section`. I think the spine should not need exact sequences to say the word, but one could instead rewrite `grp.extensions.section` for a quotient map and let the extensions lesson specialise it.
4. **Whether absent is one development.** It carries three witnesses, two new statements and the passage to subgroups and quotients. The last part, on subgroups and quotients, may belong in **count** or be dropped.
5. **Whether coprime is rightly a tangent.** It is the theorem most readers would name first. I kept it off the spine because of what it assumes, not because of its weight, and its averaging proof is long (the `solvable` proof atom is about 5,900 characters).
6. **The usable lists.** Outside the atoms named as read in full, "usable" rests on a pattern check and first lines. The pattern check is mine and has no test; it found one phrase late. I expect more atoms to move to the edit lists when they are read for stage 2.
7. **Duplicates across clusters.** I found the six copies of "every normal subgroup has a complement" and the three of "complements are conjugate" by reading IDs and openings. There are probably more in `abelian`, `series` and `pgroups` that state the same thing under another name; the search for C07 turned up one I had not listed, and the map of "quotients" two more (`grp.cosets.false-quotient-is-a-subgroup`, `grp.homs.false-quotient-embeds`), which no search of mine by ID had matched.
8. **C09 and $\mathbb{Z}$.** The statement as specified covers $C_{p^k}$ and $Q_8$ and not $\mathbb{Z}$, which has no minimal subgroup. A writer may prefer the wider statement, that any two non-trivial subgroups meet non-trivially.
9. **The boundary with extensions.** **defect** stops before $H^2$ by decision, not by a test. The membership test admits it and would admit much of the extensions cluster too; **defect** may belong to the neighbouring unit.
10. **Complements of subgroups that are not normal.** The catalogue's definition requires $N$ normal, and so does this map, since the question is about a quotient group. The other case is left to "coset actions".
