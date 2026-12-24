# Ring theory: the inquiries and the order of work

> **Replaced on 24 December 2026.** The plan of the readings is now [docs/proposals/levels](../../proposals/levels/README.md). This map is kept for its reasoning and is no longer updated; the site does not read it.

**Status: proposed by Opus 5.6 on 22 December 2026; read twice by GPT-6.3 Astra and revised after each reading; the last, short revision has not been read again. On the same day the owner followed all the recommendations of section 7.** This page gathers four maps. Each map plans the spine of one inquiry (level 2), its developments (level 1), and the atoms (level 0) that neither the library nor the tickets of issue 408 supply. No atom, development or ticket was written.

The words "inquiry", "development", "spine", "connection" and "tangent" are used as in [the map of the first inquiry](../level-2-map.md).

## 1. The four inquiries

| Map | Question | Answer in one sentence | Spine |
|---|---|---|---|
| [forcing](ring-forcing.md) | When an equation is imposed on a ring, which universal solution does it have, and what survives of the old ring? | Add a letter for what is new and divide by the ideal of what must vanish; the maps out are the solutions, and in the three basic cases the elements lost can be computed. | kill, reduce, root, field, invert |
| [splitting](ring-splitting.md) | When does a ring come apart as a product of two nonzero rings, and how can one tell from inside? | Exactly when it has a central idempotent other than $0$ and $1$. Comaximal ideals $I$ and $J$ make $R/(I \cap J)$ a product, and a nonzero finite commutative ring splits into local rings in one way. | pair, idempotent, finite |
| [factorisation](ring-factorisation.md) | What does it take for factorisation to be unique, and what can be done when it is not? | Every nonzero nonunit must have a finished factorisation, and irreducibles must be prime. In a domain, principal ideals give both. When the second fails, two factorisations can sometimes be refined to the same prime ideals. | two-notions, unique, stop, principal, polynomials, ideals |
| [points](ring-points.md) | What do the maps from a ring to fields tell about its elements: what do field values lose, and what does local information recover? | Values determine an element exactly up to a nilpotent, and they decide which elements are units. The local rings together determine the element. | value, units, nilpotents, near, everywhere |

A question was admitted if its answer uses results that a course places in different chapters, and if a reader could ask it before knowing the answer. "Ideals", "Euclidean domains" and "polynomial rings" are not questions of this kind. The first is a tool of all four inquiries, the second a reason for a hypothesis in **principal**, and the third a construction in **forcing** and a theorem in **polynomials**.

**A fifth inquiry is named and not planned.** "What can be proved about a ring whose ideals cannot climb for ever?" would unite the finite generation of ideals, Hilbert's basis theorem, and the structure of Artinian rings. Its material is in tickets #447 to #451, none of which has a pull request, and a good answer probably needs modules, which are outside the source. I recommend planning it when those tickets are done.

**Left out on purpose:** modules, noncommutative structure theory, Galois theory, algebraic number theory beyond one example, and algebraic geometry.

## 2. How the four are related

- **forcing** is assumed by the others. Its first development, **kill**, defines ideals and quotient rings, and is needed by **pair**, **stop**, **principal**, **ideals** and **value**. Its last, **invert**, is needed by **polynomials**, **value**, **nilpotents** and **near**.
- **splitting** needs only **kill**, and no other inquiry needs it.
- **factorisation** needs **kill** and **invert**.
- **points** needs **kill** and **invert**. It meets "factorisation" in one example and does not depend on it.

A script read the tables of section 3 of the four maps and found 28 edges between the 19 spine developments and no cycle. The connection **interpolate** of "splitting" is planned in detail as well. It depends on **pair** only.

One equation returns in all four: $1 = a + b$ with $a$ and $b$ in two given ideals. It gives an inverse in **field**, an idempotent of $R/(I \cap J)$ in **pair**, a prime element in **principal**, and in **everywhere** a finite sum of multipliers. This is worth telling at level 2 in each place, and it may deserve a technique atom.

## 3. How they are related to the five group inquiries

| Group inquiry | What happens for rings | Decision |
|---|---|---|
| Quotients (582) | The same question with nearly the same answer. The group theorem covers the addition, and only the multiplication has to be looked at. | Extend. No separate inquiry on ideals and quotients. **kill** proves the one new thing. |
| Uniform fibres (535) | The theorem applies to the additive group: $\lvert R\rvert = \lvert I\rvert\,\lvert R/I\rvert$. | Extend by a sentence in **kill**. |
| Complements (584) | A similar question with a different answer: a two-sided ideal has at most one two-sided complement, and one idempotent decides. | New inquiry, **splitting**, with a comparison (atom S09). |
| Coset actions (583) | A resemblance in form only: what does every view of an object miss? | New inquiry, **points**, with the resemblance told once. |
| Orbit sums (581) | Nothing was found that serves a spine. | No connection. |

**One connection development is proposed for the inquiry "quotients"**, and not planned in detail: **ring-case**, "Which theorems on quotient groups hold for rings without new work?" It would take the second and third isomorphism theorems and the correspondence between ideals, and show at each step that only absorption is new. Its atoms are on pull requests 663 and 665. Until it exists, the ring maps use these theorems as atoms.

**What a reader must know from group theory.** The quotient group and the property of maps out of it, from **quotient** and **first-iso** of "quotients". The equality of cosets, from the first inquiry. Direct products, for the comparison in **idempotent**. The rest of group theory is not needed.

The maps of "quotients", "orbit sums", "coset actions" and "complements" are on pull requests 585 to 588 and are not on this branch, so they are named here and not linked.

## 4. What is missing

74 atoms are neither in the library, nor on a pull request, nor promised by a ticket of issue 408. Section 5 of each map lists them with their content.

| Inquiry | statement | definition | proof | example | false claim | witness | comparison | explanation | total |
|---|---|---|---|---|---|---|---|---|---|
| forcing | 8 | 0 | 8 | 1 | 1 | 1 | 2 | 0 | 21 |
| splitting | 6 | 0 | 7 | 3 | 2 | 2 | 3 | 0 | 23 |
| factorisation | 3 | 1 | 5 | 1 | 1 | 1 | 2 | 1 | 15 |
| points | 3 | 1 | 4 | 1 | 2 | 2 | 2 | 0 | 15 |
| all | 20 | 2 | 24 | 6 | 6 | 6 | 9 | 1 | 74 |

The writer checked every statement in these lists by a proof or a computation by hand, and GPT-6.3 Astra checked each of them in the first version of the plan. It found the assertions sound apart from gaps and qualifications, which were repaired. In its second reading it checked the changed assertions, accepted the four inquiries, and found one false entry (in U13), two dependencies on proofs that the plan had overlooked, and several boundary cases. These are repaired in the present text. The four atoms S12, S13, P05 and P06 of the first version were withdrawn because the library has what they say. F20 and F21 were added after the first reading. S25, U14 and U15 were added after the second and have not been read. The finite and numerical claims were also computed with SageMath 10.10: the pairs of remainders that occur, idempotents and nilpotents in quotients of $\mathbb{Z}$, the locality of finite rings of the form $(\mathbb{Z}/n)[t]/(q)$ with $q$ a monic quadratic, the elements lost when $s$ is made invertible in $\mathbb{Z}/n$, and the ideals over $2$, $3$ and $7$ in $\mathbb{Z}[\sqrt{-5}]$ and over $2$ in $\mathbb{Z}[\sqrt{-3}]$. These computations are not evidence files of the library. After the revision, every number in the proposed checks was computed again with a script.

"Missing" was decided by searching the statements of the library and of the open ring theory pull requests up to 665, and by reading the ring theory index. A statement in other words may have escaped. The writer of an atom should search again.

## 5. The order of implementation

1. **kill.** It needs no new atom. It can be written when pull requests 647, 648, 650, 661 and 665 are merged. Every atom it shows is then in form.
2. **splitting, as the first complete inquiry.** It depends on nothing but **kill**, its examples are finite, and its answers are easy to check. Everything it needs from the tickets of issue 408 is on open pull requests, except the proof for Artinian rings (#450) that S20 compares.
   - **pair** needs three new atoms (S01, S02, S06) and pull requests 653 and 662. S06 is proved by hand on remainders $a + bx$ and does not wait for **reduce**.
   - **idempotent** needs three (S07 to S09) and pull request 656.
   - **finite** needs thirteen (S10, S11, S14 to S24) and pull request 651.
   - **interpolate**, the connection, needs four (S03 to S05, S25) and pull requests 653, 659 and 662. It proves existence by Lagrange's formula and uniqueness by degrees, without F05 and without division. It can follow **pair** at any time, and the spine does not wait for it.
3. **The rest of forcing.** **root** can follow **kill** at once, since its five atoms (F01 to F04, F12) depend on no unwritten ticket. **reduce** waits for #425. **field** waits for **reduce** and for #438, #441 and #467, and needs F20 and F21, which can be written at any time. **invert** waits for **root**, #453 and #454.
4. **factorisation.** **two-notions** needs two new atoms (U14, U15) and waits for #438, **unique** for #455, **stop** and **principal** for #438, #455 and #456. **polynomials** waits for **invert** and for #424 and #465, and for pull request 654, which proves in full that $K[x]$ is a principal ideal domain, so that #425 is not needed here, and for #439 if contents are treated through greatest common divisors. **ideals** needs #438 and eight new atoms (U05 to U12).
5. **points.** **units** has nearly all its atoms on pull request 649, but follows **value**. **value**, **nilpotents** and **near** wait for **invert** or for #453, and **everywhere** follows **near**.

So the tickets without a pull request that unblock most of this plan are #425, #438, #453, #454, #455 and #456.

## 6. What the implementation of the group maps taught

The first developments of the group inquiries showed where a plan of this kind goes wrong. The four maps try to allow for it, and whoever writes the tickets should too.

- **What a development assumes was always listed too briefly.** Each pull request had to add atoms that the shown proofs cite. The lists here name what the central proofs cite; the writer must still compute the full list from the chosen proofs.
- **A check needs something to point at.** A check of the form "locate the step" needs a proof with recorded steps. Every new proof here should have them.
- **Statements hidden in a remark or in a larger theorem cannot be shown alone.** That is why small facts such as S07 have their own atoms.
- **The capabilities `state` and `select` are not tested by the present forms of check.** The checks proposed here test `apply`, `recognise`, `reconstruct` and `explain`.
- **A question with two right answers must allow two marks.** The maps say where a choice has more than one correct answer. A typed answer must be accepted in every equivalent form unless one form is asked for.
- **An atom used by two inquiries needs one owner.** F05 and F15 belong to **forcing**, `ring.local` to **splitting**, and the ideals over $21$ to **factorisation**.

## 7. Decisions of the owner

**Decided on 22 December 2026.** The owner first approved the judgment calls in the description of pull request 664 and the start of the work, and then followed the recommendations below on points 2, 4, 6, 7 and 8 ("Follow them all"). Points 1, 3 and 5 are among the judgment calls. So every recommendation below stands as decided. The atoms and developments written from this plan are drafts until the owner accepts them.

GPT-6.3 Astra answered each point in its first reading, and in its second it asked for no further change to the four inquiries. Where it agreed only with a qualification, the qualification is given.

1. **Are these the right four questions?** I recommend accepting four and leaving finiteness for later. If work has to be postponed, **points** should be postponed and not dropped. The reader agreed.
2. **Should quotient rings have an inquiry of their own?** I recommend not: **kill** and the connection **ring-case** cover it. The reader agreed.
3. **Which inquiry is implemented first?** I recommend **kill** and then the spine of **splitting**, as a trial of the whole path from atoms to inquiry. *The reader's qualification:* interpolation should be settled separately. It is now a connection, and the spine does not wait for it.
4. **Who writes the missing atoms?** I recommend one new ticket for each development that lacks atoms, separate from issue 408, with the atoms placed in the clusters that 408 has planned. *The reader's qualification:* first remove duplicates, and give each shared atom to one ticket.
5. **Does "factorisation" end with an example or with a theorem?** I recommend the example of $21$, as the answer to whether two factorisations can be refined to the same prime ideals, and a plain statement that the general theorem is not proved in the library. The reader agreed.
6. **Is a finite ring split by powers of elements or by the theory of Artinian rings?** I recommend powers. The Artinian proof is compared with it when #450 exists. The reader agreed.
7. **Do "near" and "everywhere" belong to the spine of "points"?** I recommend yes, with the question enlarged to ask what local information recovers. The reader agreed on that condition, and that the detour through **ideals** be removed, which has been done. Cutting them would save seven atoms (P11 to P17).
8. **Who brings the older atoms into form?** Many atoms these developments show have no title and gist. Tickets of 408 name most of them. I recommend adding the others, which the maps mark, to the new tickets of point 4. The reader agreed, provided that the list is made again from the open branches at that time.

## 8. Relation to the seeds of ticket 475

Ticket #475 will gather, in a file `ring-theory-seeds.md` beside this one, the notes "for levels 1 and 2" left in the pull requests of issue 408. **The file now exists**, on pull request 713, and places each question it gathers in a development of these maps or outside the plan. That file will record what the writers of the atoms noticed, and will not decide anything. These maps were written before it, with the notes of the pull requests open on 22 December 2026 at hand. When it exists, each seed should be placed in a development here, listed as a tangent, or set aside with a reason, and the maps should be corrected where a seed shows something better.

## 9. What I am unsure of

1. Whether learners will see **forcing** as one inquiry. It stays one, on the advice of the reader, and is organised around two questions: which universal solution an equation has, and what survives of the old ring. Every development of its spine answers at least one of them.
2. Whether nineteen developments on the spines are too many. The first candidates for merging are **two-notions** with **unique**, and **near** with **everywhere**. The reader advised against both.
3. The proposed checks. They were computed and not tried on a reader, and none has a Lean certificate.
