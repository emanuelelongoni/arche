# A map of the inquiry "one prime at a time"

> **Replaced on 24 December 2026.** The plan of the readings is now [docs/proposals/levels](../../proposals/levels/README.md). This map is kept for its reasoning and is no longer updated; the site does not read it.

**Status: 24 December 2026. Written by Opus 5.6, at the owner's request, together with the five readings of its spine. Nothing here has been reviewed by another agent, and the owner has ruled on none of it.** It follows the form of [the map of "orbit sums"](orbit-sums.md), and it begins where that map stops: "what is done with the Sylow counts once they are known" is there named as a neighbour and left out.

Each development has a short handle in bold. The handles are for this document and for the garden only.

## 1. What the inquiry is about

**The question.** Sylow's theorems speak of a finite group at one prime at a time, and they know nothing of the group but its order. How much of a finite group does its order already decide?

**The answer the unit teaches.** At each prime the group has one class of conjugate Sylow subgroups. That is a set which it moves about, and the size of the set is limited by two conditions on a number. If the size is one, the prime gives a normal subgroup. If it is more than one, the group acts on something, and the action can be used: it embeds the group, or counts its elements, or lets one recognise it. The normaliser keeps the books, because it is the stabiliser of a point. The order can therefore forbid a great deal. It cannot show that a group exists, and it does not say how the part at one prime acts on the part at another.

**A test for membership.** A development belongs if it starts from the family of Sylow subgroups of a group, as a set on which the group acts, and draws a conclusion about the group. Outside, as neighbours:

- why Sylow subgroups exist, are conjugate and are $1$ modulo $p$ in number (**sylow-exists** and **sylow-conjugate** of "orbit sums"). The first reading here meets existence once more, by a route through matrices;
- how one part acts on another, as a subject (**twist** of "complements"). This inquiry arrives at the question and hands it over;
- the structure of one group of prime power order;
- the simplicity of the alternating groups, which is used and cited.

## 2. The developments

Nine: five on the spine, which are written, and four tangents, which are not.

### Spine

**see. What does a Sylow subgroup belong to?**

- *Purpose.* In $GL_2(\mathbb{F}_3)$ each Sylow $3$-subgroup belongs to a line, in $S_4$ each Sylow $2$-subgroup to a way of pairing four things off, in $GL_n(\mathbb{F}_p)$ each Sylow $p$-subgroup to a flag. If $gP_xg^{-1} = P_{gx}$, then counting Sylow subgroups is counting the things, and the normaliser is the stabiliser. Then every finite group is placed inside a group of matrices and takes a Sylow subgroup from it, which proves that they exist.
- *Assumes.* `state` on `grp.sylow.counting`; `apply` on `grp.sylow.conjugacy`, `grp.actions.fixed-point-congruence` and `grp.actions.orbit-stabiliser-finite-count`.
- *Leaves the reader able to.* `state` and `apply` `grp.sylow.sylow-of-gl`; `reconstruct` `grp.sylow.sylow-descends-to-subgroup`; `explain` `grp.sylow.existence.proof-embed-in-gl`; find what a given Sylow subgroup belongs to.
- *Why it belongs.* It gives the family of Sylow subgroups a face before anything is deduced from its size.

**fifteen. How many groups have fifteen elements?**

- *Purpose.* Order $15$ leaves only the cyclic group; order $21$ has room for seven subgroups of order $3$, and the maps $x \mapsto cx + d$ on $\mathbb{Z}/7$ use the room. An unknown group of order $pq$ is recognised by its action on its own Sylow subgroups. Then the numbers with only one group.
- *Assumes.* `apply` on `grp.sylow.counting` and `grp.sylow.conjugacy`.
- *Leaves the reader able to.* `state` and `reconstruct` `grp.sylow.order-pq`; `apply` `grp.sylow.affine-group-of-order-pq`; `state` `grp.classification.cyclic-orders` and `explain` the count in its proof.
- *Why it belongs.* It is the first case where the order decides everything, and the first where it does not.

**product. When is a group the product of its Sylow subgroups?**

- *Purpose.* $C_6$ and $S_3$ have the same parts. A finite group is the direct product of its Sylow subgroups exactly when each is normal. One move decides it in practice: conjugate a Sylow subgroup away and bring it back from inside. It gives the subgroups that are their own normalisers, the finite nilpotent groups, and the Frattini argument.
- *Assumes.* `apply` on `grp.sylow.conjugacy` and `grp.sylow.normal-iff-unique`; `state` on `grp.pgroups.normalisers-grow`.
- *Leaves the reader able to.* `reconstruct` `grp.sylow.all-sylow-normal`, `grp.sylow.normaliser-self-normalising` and `grp.sylow.frattini-argument`; `state` and `apply` `grp.nilpotent.finite-characterisation`.
- *Why it belongs.* It is the case in which the primes do not act on each other, and so it shows what the Sylow subgroups leave out in every other case.

**forbids. How can a number forbid a simple group?**

- *Purpose.* Most orders below $60$ allow only one Sylow subgroup for some prime. The six others fall because the group is too large to move so few subgroups, or too small to hold so many. At $60$ every argument is silent, and silence proves nothing.
- *Assumes.* `apply` on `grp.sylow.counting`; `read` on `grp.sylow.elements-of-order-p`.
- *Leaves the reader able to.* `apply` `grp.sylow.sylow-count-factorial` and `grp.sylow.elements-of-order-p`; `state` `grp.sylow.no-simple-below-60`; `explain` `grp.sylow.false-sylow-subgroups-meet-trivially` and `grp.sylow.false-every-test-passed-means-simple`.
- *Why it belongs.* It is the inquiry's question in its purest form, and it finds the limit of the answer.

**sixty. Why is there only one simple group with sixty elements?**

- *Purpose.* From "simple" and $60$ the numbers of axes of the icosahedron come back as Sylow numbers. Then five things are found for the group to permute, in the case of five Sylow $2$-subgroups and in the case of fifteen. A second proof starts from the six Sylow $5$-subgroups and uses that $A_6$ is simple.
- *Assumes.* `apply` on `grp.sylow.sylow-count-factorial`, `grp.sylow.elements-of-order-p` and `grp.actions.coset-action`.
- *Leaves the reader able to.* `reconstruct` `grp.sylow.simple-of-order-60.proof-index-five-subgroup`; `explain` `grp.sylow.simple-of-order-60.proof-six-sylow-5-subgroups`; `apply` `grp.sylow.order-60-several-sylow-5`.
- *Why it belongs.* The number does not decide, and one word more does. Every tool of the spine is used once.

### Tangents

**symmetric. What do the Sylow subgroups of a symmetric group look like?** *Tangent; branches from **see**, at the pairs in $S_4$.*

- *Purpose.* The pairs of pairs in $S_4$ continue: a Sylow $p$-subgroup of $S_n$ belongs to a tree of blocks, one for each digit of $n$ in base $p$, and it is a product of repeated wreath products. Legendre's formula says that it is large enough.
- *Assumes.* `apply` on `grp.sylow.conjugacy`; `read` on `grp.products.wreath-product`.
- *Leaves the reader able to.* `state` and `apply` `grp.sylow.sylow-of-sn`.
- *Why it belongs.* It answers the question of **see** for the other family of groups in which every finite group lies.

**split. When does one prime split off from the rest?** *Tangent; branches from **product**, at a group in which only some Sylow subgroups are normal.*

- *Purpose.* If a Sylow subgroup lies in the centre of its normaliser, the elements of order prime to $p$ form a normal subgroup that it complements. The transfer proves it, and it follows that a group with cyclic Sylow subgroups is solvable.
- *Assumes.* `state` on `grp.sylow.frattini-argument`; `read` on `grp.extensions.transfer`.
- *Leaves the reader able to.* `state` and `apply` `grp.extensions.burnside-normal-complement`.
- *Why it belongs.* It is the strongest conclusion about a group that can be read off at one prime.

**several. What happens if one takes several primes at a time?** *Tangent; branches from **product**, at the question which part acts on which.*

- *Purpose.* A subgroup whose order takes the full power of some of the primes need not exist: $A_5$ has none of order $15$. In a solvable group they exist, are conjugate and contain all others, as Sylow subgroups do, and only solvable groups have them all.
- *Assumes.* `apply` on `grp.sylow.conjugacy`; `state` on `grp.sylow.frattini-argument`.
- *Leaves the reader able to.* `explain` `grp.solvable.eg-hall-subgroups-of-a5` and `state` `grp.solvable.hall-existence` and `grp.solvable.hall-converse`.
- *Why it belongs.* It shows that "one prime" in Sylow's theorem is a hypothesis.

**next. What is the next simple group?** *Tangent; branches from **sixty**, after its two proofs.*

- *Purpose.* After $60$ the next order is $168$. The arguments of **forbids** exclude the orders between, and at $168$ the counts give eight Sylow $7$-subgroups. The group is found among the matrices of **see**, moving the seven points of the smallest projective plane.
- *Assumes.* `apply` on `grp.sylow.sylow-count-factorial`; `state` on `grp.sylow.sylow-of-gl`.
- *Leaves the reader able to.* `state` and `apply` `grp.sylow.simple-168-first-facts`; `explain` `grp.linear.gl3-f2-acts-on-eight-sylow-subgroups`.
- *Why it belongs.* It brings the end of the spine back to its beginning.

## 3. The partial order

| From | To | Reason |
|---|---|---|
| see | fifteen | The seven subgroups of order $3$ are looked for as the stabilisers of seven points. |
| fifteen | forbids | The count of the elements of each order is learned on $15$ and used on $30$ and $56$. |
| fifteen | product | Optional. The group of order $21$ is a first case where one prime acts on another. |
| see | product | The normaliser as a stabiliser, and conjugating a Sylow subgroup about. |
| forbids | sixty | Both arguments are used, and the question is left open there. |
| see | symmetric | Branches from the pairs in $S_4$. |
| product | split | Branches from the last section. |
| product | several | Branches from the last section. |
| sixty | next | Branches from the end. |
| sylow-conjugate (of "orbit sums") | see | Conjugacy and the counts are assumed throughout. |
| factorial (of "coset actions") | forbids | The homomorphism to $S_k$ and what a too large order does to it. |
| first-iso (of "quotients") | sixty | An action with trivial kernel makes the group a group of permutations. |

## 4. The interconnections to be told at level 2

1. **One set, one action.** In all five readings $G$ acts by conjugation on its Sylow subgroups for one prime. In **see** the set is recognised, in **fifteen** it is numbered, in **product** it is a point, in **forbids** it is too small or too large, and in **sixty** it is searched for five things.
2. **The normaliser is a stabiliser.** Lines, flags, pairings, points of $\mathbb{Z}/7$ and axes of the icosahedron are the same remark. In **product** the remark that nothing above a normaliser is moved is again about a point and its stabiliser.
3. **Permitted is not present.** Order $21$ permits seven subgroups of order $3$ and they had to be built; order $30$ permits six of order $5$ and there is no such group; order $60$ permits and there is $A_5$.
4. **Counting elements needs prime order.** The count of **fifteen** works because subgroups of prime order meet in $e$. **forbids** shows it failing in $S_4$, and **sixty** turns the failure into a tool: if there is no room, two Sylow subgroups overlap, and what they share has a large centraliser.
5. **Two overgroups.** Every group lies in a group of matrices and in a group of permutations. **see** goes down from the first to find a subgroup. **sixty** goes up into the second to find out what a group is.
6. **Order $21$ again.** The multiplier in **fifteen** is the smallest case of what **product** says the parts leave out, and it is a twist in the sense of "complements".

## 5. The level-0 commission

The readings needed no new atom. The atoms they tell are held, and so are those a reading of each tangent would start from.

### Held

| Handle | Atoms |
|---|---|
| see | `grp.linear.complete-flag`, `grp.sylow.sylow-of-gl`, `grp.sylow.sylow-descends-to-subgroup`, `grp.sylow.existence.proof-embed-in-gl`, `grp.sylow.eg-gl2-f3`, `grp.sylow.pair-squares-and-lines` |
| fifteen | `grp.sylow.affine-group-of-order-pq`, `grp.sylow.order-pq`, `grp.classification.cyclic-orders`, `grp.sylow.order-pq-structure` |
| product | `grp.sylow.all-sylow-normal`, `grp.sylow.normaliser-self-normalising`, `grp.nilpotent.finite-characterisation`, `grp.sylow.frattini-argument` |
| forbids | `grp.sylow.sylow-count-factorial`, `grp.sylow.no-simple-below-60`, `grp.sylow.elements-of-order-p`, `grp.sylow.false-sylow-subgroups-meet-trivially` |
| sixty | `grp.sylow.simple-of-order-60`, `grp.zoo.a5-icosahedron`, `grp.sylow.order-60-several-sylow-5`, `grp.sylow.order-60-sylow-numbers` |
| symmetric | `grp.sylow.sylow-of-sn`, `grp.products.wreath-product`, `grp.products.iterated-wreath-of-cp` |
| split | `grp.extensions.burnside-normal-complement`, `grp.extensions.transfer`, `grp.extensions.z-group-is-solvable` |
| several | `grp.solvable.eg-hall-subgroups-of-a5`, `grp.solvable.hall-existence`, `grp.solvable.hall-containment`, `grp.solvable.hall-converse` |
| next | `grp.sylow.simple-168-first-facts`, `grp.linear.gl3-f2-acts-on-eight-sylow-subgroups` |
