# Ring theory: the inquiries and the order of work

**Status: proposed by Opus 5.6 on 22 December 2026, not reviewed, not accepted by the owner.** This page gathers four maps. Each map plans the spine of one inquiry (level 2), its developments (level 1), and the atoms (level 0) that neither the library nor the tickets of issue 408 supply. No atom, development or ticket was written.

The words "inquiry", "development", "spine", "connection" and "tangent" are used as in [the map of the first inquiry](../level-2-map.md).

## 1. The four inquiries

| Map | Question | Answer in one sentence | Spine |
|---|---|---|---|
| [forcing](ring-forcing.md) | What ring results when an equation is made true, and what is left of the old one? | Add a letter for what is new and divide by the ideal of what must vanish; the maps out are the solutions, and what is lost can be computed in the three basic cases. | kill, reduce, root, field, invert |
| [splitting](ring-splitting.md) | When is a ring a product of smaller rings, and how can one tell from inside? | When it has a central idempotent other than $0$ and $1$; comaximal ideals produce them, and a finite commutative ring splits into local rings in one way. | pair, interpolate, idempotent, finite |
| [factorisation](ring-factorisation.md) | What does it take for factorisation to be unique, and what can be done when it is not? | Factoring must end and irreducibles must be prime; principal ideals give both; when the second fails, ideals sometimes replace the missing divisors. | two-notions, unique, stop, principal, polynomials, ideals |
| [points](ring-points.md) | What do the maps from a ring to fields tell about its elements? | They decide which elements are units and which are nilpotent, and nothing finer; the local rings together lose nothing. | value, units, nilpotents, near, everywhere |

A question was admitted if its answer uses results that a course places in different chapters, and if a reader could ask it before knowing the answer. "Ideals", "Euclidean domains" and "polynomial rings" are not questions of this kind. The first is a tool of all four inquiries, the second a reason for a hypothesis in **principal**, and the third a construction in **forcing** and a theorem in **polynomials**.

**A fifth inquiry is named and not planned.** "What can be proved about a ring whose ideals cannot climb for ever?" would unite the finite generation of ideals, Hilbert's basis theorem, and the structure of Artinian rings. Its material is in tickets #447 to #451, none of which has a pull request, and a good answer probably needs modules, which are outside the source. I recommend planning it when those tickets are done.

**Left out on purpose:** modules, noncommutative structure theory, Galois theory, algebraic number theory beyond one example, and algebraic geometry.

## 2. How the four are related

- **forcing** is assumed by the others. Its first development, **kill**, defines ideals and quotient rings, and is needed by **pair**, **principal**, **ideals** and **value**. Its last, **invert**, is needed by **polynomials**, **value**, **nilpotents** and **near**.
- **splitting** needs only **kill**, and no other inquiry needs it.
- **factorisation** needs **kill** and **invert**. It gives one method to the last development of **points**.
- **points** needs **kill**, **invert** and **ideals**.

A script read the tables of section 3 of the four maps and found 30 edges between 20 developments and no cycle.

One equation returns in all four: $1 = a + b$ with $a$ and $b$ in two given ideals. It gives an inverse in **field**, an idempotent in **pair**, a prime element in **principal**, and in **everywhere** a finite sum of multipliers. This is worth telling at level 2 in each place, and it may deserve a technique atom.

## 3. How they are related to the five group inquiries

| Group inquiry | What happens for rings | Decision |
|---|---|---|
| Quotients (582) | The same question with nearly the same answer. The group theorem covers the addition, and only the multiplication has to be looked at. | Extend. No separate inquiry on ideals and quotients. **kill** proves the one new thing. |
| Uniform fibres (535) | The theorem applies to the additive group: $\lvert R\rvert = \lvert I\rvert\,\lvert R/I\rvert$. | Extend by a sentence in **kill**. |
| Complements (584) | A similar question with a different answer: a two-sided ideal has at most one two-sided complement, and one idempotent decides. | New inquiry, **splitting**, with a comparison (atom S09). |
| Coset actions (583) | A resemblance in form only: what does every view of an object miss? | New inquiry, **points**, with the resemblance told once. |
| Orbit sums (581) | Nothing was found that serves a spine. | No connection. |

**One connection development is proposed for the inquiry "quotients"**, and not planned in detail: **ring-case**, "Which theorems on quotient groups hold for rings without new work?" It would take the second and third isomorphism theorems and the correspondence between ideals, and show at each step that only absorption is new. It waits for tickets #431 and #435. Until it exists, the ring maps use these theorems as atoms.

**What a reader must know from group theory.** The quotient group and the property of maps out of it, from **quotient** and **first-iso** of "quotients". The equality of cosets, from the first inquiry. Direct products, for the comparison in **idempotent**. The rest of group theory is not needed.

The maps of "quotients", "orbit sums", "coset actions" and "complements" are on pull requests 585 to 588 and are not on this branch, so they are named here and not linked.

## 4. What is missing

73 atoms are neither in the library, nor on a pull request, nor promised by a ticket of issue 408. Section 5 of each map lists them with their content.

| Inquiry | statement | definition | proof | example | false claim | witness | comparison | explanation | total |
|---|---|---|---|---|---|---|---|---|---|
| forcing | 7 | 0 | 7 | 1 | 1 | 1 | 2 | 0 | 19 |
| splitting | 7 | 0 | 7 | 3 | 2 | 2 | 3 | 0 | 24 |
| factorisation | 3 | 0 | 4 | 1 | 1 | 1 | 2 | 1 | 13 |
| points | 4 | 1 | 5 | 1 | 2 | 2 | 2 | 0 | 17 |
| all | 21 | 1 | 23 | 6 | 6 | 6 | 9 | 1 | 73 |

The writer checked every statement in these lists by a proof or a computation by hand. The finite and numerical claims were also computed with SageMath 10.10: the pairs of remainders that occur, idempotents and nilpotents in quotients of $\mathbb{Z}$, the locality of finite rings of the form $(\mathbb{Z}/n)[t]/(q)$ with $q$ a monic quadratic, the elements lost when $s$ is made invertible in $\mathbb{Z}/n$, and the ideals over $2$, $3$ and $7$ in $\mathbb{Z}[\sqrt{-5}]$ and over $2$ in $\mathbb{Z}[\sqrt{-3}]$. These computations are not evidence files of the library. No agent other than the writer has read the mathematics.

"Missing" was decided by searching the statements of the library and of the open ring theory pull requests up to 658, and by reading the ring theory index. A statement in other words may have escaped. The writer of an atom should search again.

## 5. The order of implementation

1. **kill.** It needs no new atom. It can be written when pull requests 647, 648 and 650 are merged. Two of the atoms it shows, `ring.forced.descent` and `ring.forced.image`, are not yet in form.
2. **splitting, as the first complete inquiry.** It depends on nothing but **kill**, its examples are finite, and its answers are easy to check.
   - **pair** needs three new atoms (S01, S02, S06) and pull request 653.
   - **idempotent** needs three (S07 to S09) and pull request 656.
   - **finite** needs fifteen (S10 to S24) and pull request 651. Only the comparison S20 waits for #450.
   - **interpolate** waits for tickets #436 and #442.
3. **The rest of forcing.** **root** can follow **kill** at once, since its five atoms (F01 to F04, F12) depend on no unwritten ticket. **reduce** waits for #425, **field** for #438, #441 and #467, and **invert** for #453 and #454.
4. **factorisation.** It waits for #438, #455 and #456, then for #424 and #465. **ideals** needs #438 and eight new atoms (U05 to U12).
5. **points.** **units** has nearly all its atoms on pull request 649. **value**, **near** and **everywhere** wait for **invert**.

So the tickets of issue 408 that unblock most of this plan are #425, #436, #438, #442, #453, #454, #455 and #456.

## 6. What the implementation of the group maps taught

The first developments of the group inquiries showed where a plan of this kind goes wrong. The four maps try to allow for it, and whoever writes the tickets should too.

- **What a development assumes was always listed too briefly.** Each pull request had to add atoms that the shown proofs cite. The lists here name what the central proofs cite; the writer must still compute the full list from the chosen proofs.
- **A check needs something to point at.** A check of the form "locate the step" needs a proof with recorded steps. Every new proof here should have them.
- **Statements hidden in a remark or in a larger theorem cannot be shown alone.** That is why small facts such as S12 have their own atoms.
- **The capabilities `state` and `select` are not tested by the present forms of check.** The checks proposed here test `apply`, `recognise`, `reconstruct` and `explain`.
- **An atom used by two inquiries needs one owner.** F05 and F15 belong to **forcing**, `ring.local` to **splitting**, and the ideals over $21$ to **factorisation**.

## 7. Decisions for the owner

1. **Are these the right four questions?** I recommend accepting four and leaving finiteness for later. If one had to go, it should be **points**, which is the most abstract and comes last.
2. **Should quotient rings have an inquiry of their own?** I recommend not: **kill** and the connection **ring-case** cover it.
3. **Which inquiry is implemented first?** I recommend **kill** and then **splitting**, as a trial of the whole path from atoms to inquiry, before the longer ones.
4. **Who writes the missing atoms?** The tickets of issue 408 cover the book, and these atoms are not in it as units. I recommend one new ticket for each development that lacks atoms, separate from 408, with the atoms placed in the clusters that 408 has planned.
5. **Does "factorisation" end with an example or with a theorem?** I recommend the example of $21$, and a plain statement that the general theorem on ideals is not proved in the library. The theorem would need its own family of atoms.
6. **Is a finite ring split by powers of elements or by the theory of Artinian rings?** I recommend powers. The Artinian proof is compared with it when #450 exists.
7. **Do "near" and "everywhere" belong to the spine of "points"?** I recommend yes. Without them the inquiry ends with what values lose. Cutting them would save seven atoms (P11 to P17).
8. **Who brings the older atoms into form?** Many atoms these developments show have no title and gist. Tickets of 408 name most of them. The maps mark those that no ticket names, and I recommend adding them to the new tickets of point 4.

## 8. Relation to the seeds of ticket 475

Ticket #475 will gather, in a file `ring-theory-seeds.md` beside this one, the notes "for levels 1 and 2" left in the pull requests of issue 408. That file will record what the writers of the atoms noticed, and will not decide anything. These maps were written before it, with the notes of the pull requests open on 22 December 2026 at hand. When it exists, each seed should be placed in a development here, listed as a tangent, or set aside with a reason, and the maps should be corrected where a seed shows something better.

## 9. What I am unsure of

1. Whether **forcing** is one question. Quotients, new roots and inverses are one construction, and a learner may see three. The table of the three losses is meant to hold them together. If a reviewer finds it artificial, **invert** should move to the beginning of **points**.
2. Whether twenty developments on the spines are too many. The first candidates for merging are **two-notions** with **unique**, and **near** with **everywhere**.
3. The proposed checks. They were computed and not tried on a reader, and none has a Lean certificate.
