# The atlas

**Status: 22 December 2026. A proposal by Opus 5.6, written from memory and from what the library holds. GPT-6.3 Astra gave every bridge and turn a first read on 22 December, and its corrections are made. That read was briefed by the writer, so it is not the independent review, which is still owed. The owner has ruled on none of it, beyond saying of the first file, on group theory, that it is a good way to propose.**

Each file here says how one field might grow: its shape, its inquiries as questions, how it can be turned, what joins it to other fields, and what to write first. This page joins them, and then says in what order to build.

| Field | The shape it was given |
|---|---|
| [Group theory](group-theory.md) | A tree whose root is the action |
| [Ring theory](ring-theory.md) | A tree whose trunk divides where commutativity is given up |
| [Linear algebra](linear-algebra.md) | A wheel |
| [Fields and Galois theory](fields-and-galois.md) | A tree |
| [Other algebra](other-algebra.md) | Several young trees: homological algebra, Lie algebras, representations, quantum groups, universal algebra |
| [Category theory](category-theory.md) | A turntable: a hub on which other trees are turned |
| [Logic and set theory](logic-and-set-theory.md) | A grove, beside a ladder of strength |
| [Topology](topology.md) | A trellis: methods grow upwards, dimensions run across |
| [Geometry](geometry.md) | A wheel whose hub is the geometries governed by a group |
| [Analysis](analysis.md) | A river: one source, three channels, and a delta where the equations are |
| [Number theory, combinatorics, probability, dynamics, computation, physics](other-fields.md) | Six sketches, each with a shape of its own |

**The marks.** *Exists*: there are readings. *Enough*: the atoms needed for a first reading are there. *Some*: part of them. *Nothing*: all is to be written. They were given by reading the catalogue, not by checking every proof.

## Seven ways to turn the atlas

A field is one way of arranging mathematics. Each turn below arranges the same inquiries by another principle. In each case something exact carries the turn, at least between some of the places it joins. Where nothing does, it is only a resemblance, and a reading should say so.

1. **By what acts.** Put a group in the middle and let it act: on its own cosets, on the roots of an equation, on the fibres of a covering, on vectors, on a geometry. A transitive action is the action on the cosets of a stabiliser, wherever it occurs.
2. **By what is reversed.** Vectors and measurements, subgroups and fields in between, an abelian group and its characters, Boolean algebras and their spaces, equations and solutions. Each is a pair of order-reversing maps or a contravariant functor, and the question is always which objects return unharmed.
3. **By what is local.** One prime, one point, one place, one finite part of a theory. The question is whether local answers fit together. Remainders modulo coprime numbers always do, local solutions of an equation may not, and sheaf cohomology measures one kind of failure.
4. **By what is chosen.** Representatives, bases, square roots, lifts. What a choice spoils is often a cocycle, and asking whether a better choice exists is asking whether its class is zero. This joins extensions of groups, twisted forms, division algebras and line bundles.
5. **By what is averaged.** A finite sum, an integral over a compact group, an invariant mean, a long time. Maschke's theorem is the first case. Where averaging fails, as when the characteristic divides the order or the group is not amenable, a different subject begins.
6. **By what is approximated.** Newton's method, power series, completions, finite quotients, contractions. A complete space is one in which a good enough approximation is enough.
7. **By which list appears.** The same diagrams, $A_n$, $D_n$, $E_6$, $E_7$, $E_8$, classify the irreducible finite reflection groups in which every rotation by two mirrors has order at most $3$, the simple complex Lie algebras with roots of one length, and the connected quivers with finitely many indecomposable representations. Why one list serves so often is itself an inquiry.

## What the tables say

This part is made from the bridge tables of the files by `python3 tools/atlas.py --write`. It counts what was written down, so an inquiry that nobody has yet joined to anything looks lonelier here than it is in mathematics.

<!-- made by tools/atlas.py -->

**The fields.**

| Field | Inquiries | Exists | Enough | Some | Nothing | Bridges | Strongest neighbours |
|---|---:|---:|---:|---:|---:|---:|---|
| group theory | 62 | 5 | 18 | 21 | 18 | 55 | fields and galois (8), other algebra (8), ring theory (6) |
| ring theory | 36 | 1 | 3 | 17 | 15 | 19 | group theory (6), analysis (2), geometry (2) |
| linear algebra | 32 | 0 | 7 | 9 | 16 | 27 | group theory (5), physics (3), analysis (2) |
| fields and galois | 39 | 0 | 5 | 11 | 23 | 22 | group theory (8), linear algebra (2), topology (2) |
| other algebra | 36 | 0 | 1 | 11 | 24 | 22 | group theory (8), geometry (4), topology (4) |
| category theory | 37 | 0 | 10 | 11 | 16 | 19 | group theory (5), topology (4), logic and set theory (3) |
| logic and set theory | 34 | 0 | 2 | 7 | 25 | 18 | category theory (3), group theory (3), geometry (2) |
| topology | 38 | 0 | 10 | 9 | 19 | 27 | analysis (5), category theory (4), group theory (4) |
| geometry | 37 | 0 | 1 | 8 | 28 | 26 | group theory (5), other algebra (4), number theory (3) |
| analysis | 38 | 0 | 0 | 5 | 33 | 20 | topology (5), probability (3), ring theory (2) |
| number theory | 11 | 0 | 1 | 2 | 8 | 11 | geometry (3), fields and galois (2), logic and set theory (2) |
| combinatorics | 12 | 0 | 1 | 3 | 8 | 8 | group theory (3), linear algebra (2), topology (1) |
| probability | 13 | 0 | 0 | 2 | 11 | 9 | analysis (3), linear algebra (2), group theory (1) |
| dynamics | 12 | 0 | 0 | 0 | 12 | 9 | group theory (2), geometry (2), linear algebra (2) |
| computation | 12 | 0 | 1 | 4 | 7 | 9 | group theory (3), category theory (1), fields and galois (1) |
| physics | 12 | 0 | 0 | 2 | 10 | 9 | linear algebra (3), analysis (2), category theory (1) |

**The knots.** The inquiries from which bridges lead into the most other fields.

| Inquiry | Field | Mark | Leads into |
|---|---|---|---|
| What does a choice of representatives leave behind when it is not a homomorphism? | group theory | Enough | category theory, fields and galois, other algebra, ring theory, topology |
| What do its maps to the circle know about an abelian group? | group theory | Enough | analysis, computation, dynamics, fields and galois |
| Why is something counted the same number of times over every point? | group theory | Exists | combinatorics, fields and galois, linear algebra |
| What does elimination decide? | linear algebra | Enough | geometry, group theory, ring theory |
| What shape do the prime ideals of a ring make? | ring theory | Some | analysis, geometry, logic and set theory |
| Which spaces lie evenly over a given one? | topology | Some | analysis, fields and galois, group theory |
| What does a group generated by mirrors remember of its mirrors? | group theory | Some | geometry, other algebra, ring theory |
| What does a group look like through its action on the cosets of a subgroup? | group theory | Exists | fields and galois, geometry, topology |
| When are two operators the same up to a change of basis? | linear algebra | Some | group theory, other algebra, ring theory |
| What does it cost to choose? | logic and set theory | Enough | analysis, group theory, ring theory |
| What does a loop remember after it is deformed? | topology | Some | analysis, fields and galois, linear algebra |
| Which division rings have a given centre? | fields and galois | Some | group theory, other algebra |
| Which equations can be solved by radicals? | fields and galois | Some | group theory, linear algebra |
| What space do all the lines form? | geometry | Some | group theory, linear algebra |
| What is left when a group has been taken apart as far as it will go? | group theory | Enough | fields and galois, other algebra |
| When does a linear action fall into pieces? | group theory | Enough | other algebra, ring theory |
| Is an object anything more than the arrows into it? | category theory | Enough | group theory, topology |
| What does an adjunction look like when there is at most one arrow each way? | category theory | Enough | fields and galois, logic and set theory |
| When can functions themselves be an object? | category theory | Enough | computation, logic and set theory |
| How can a message survive errors? | computation | Enough | fields and galois, probability |

**The kinds of bridge.** uses: 60, is a case of: 23, same proof: 11, same theorem: 22, dual: 6, dictionary: 33.

<!-- end -->

## Who keeps what

Several files claim the same matter. An inquiry should have one home and be reached from the others. I propose:

| Matter | Home | Reached from |
|---|---|---|
| When two operators are the same up to a change of basis | linear algebra | ring theory, which gives the second proof through modules over $k[x]$ |
| Modules over a principal ideal domain | ring theory | group theory, linear algebra |
| When every module falls into simple ones | ring theory | group theory (Maschke), other algebra |
| Division rings with a given centre | fields and Galois theory | ring theory, other algebra |
| Rings with the same modules | category theory | ring theory, other algebra |
| Extensions of modules, resolutions, spectral sequences | other algebra | ring theory, topology |
| Extensions of groups | group theory | other algebra |
| A group recovered from its representations | category theory | other algebra |
| The fundamental group and coverings | topology | group theory, fields and Galois theory |
| Critical points, knots, manifolds as spaces | topology | geometry, analysis, physics |
| Curvature | geometry | topology, analysis |
| Convex sets | geometry | linear algebra keeps systems of inequalities |
| What no procedure can decide, and proofs as programs | logic | group theory, computation, category theory |
| Codes | computation | group theory, where their atoms are filed now; fields and Galois theory |
| Conserved quantities, uncertainty | geometry and analysis | physics, which says what they mean |
| Efficient computation | computation | logic, linear algebra |
| Functions, equivalence relations, countability | a common root under every tree | all |

## The course of the mathematics

### By arcs, not by fields

Building one field to the end and then the next would leave the connections to the last, and they are what Archē is for. Building everywhere at once would leave a thousand stubs. So the proposal is to follow **arcs**: one idea, carried through several fields, with every reading useful by itself. Each arc below starts from something the library already holds.

**1. The same number over every point.** Why cosets have one size; orbits; the product formula; pairs of remainders; how many solutions a linear system has; how many sheets a covering has; why the degree of a Galois extension is the order of its group.
*Fields: groups, rings, linear algebra, topology, fields.*

**2. What may be set equal to zero.** Quotient groups; quotient rings and adjoining a root; quotient spaces; presentations; coequalisers. In each case one map is forced and everything else factors through it.
*Fields: groups, rings, topology, categories.*

**3. Linear algebra when division is not allowed.** Elimination; elimination over the integers; finitely generated abelian groups; the canonical forms of a matrix; modules that are not free.
*Fields: linear algebra, rings, groups.*

**4. Taking apart and putting back.** Averaging; perpendicular complements; idempotents; what a choice of representatives leaves behind; how two modules can be stuck together; elements of norm one; division algebras.
*Fields: groups, linear algebra, rings, other algebra, fields.*

**5. Turning the arrows round.** Dual spaces; orders and closure; the fields in between; characters of abelian groups; Fourier series; coverings and subgroups; equations and solutions; adjoint functors.
*Fields: linear algebra, fields, groups, analysis, topology, geometry, categories.*

**6. From close to exact.** Completeness; contractions; Newton's method and Hensel's lemma; power series; $p$-adic numbers; compactness; finite quotients; compactness in logic.
*Fields: analysis, topology, rings, fields, number theory, logic.*

**7. Counting with signs.** Sieving and Möbius inversion; the alternating sum of a polyhedron; homology; total curvature; how many functions a curve carries.
*Fields: combinatorics, topology, geometry, number theory.*

**8. Mirrors.** Regular solids; reflection groups; tilings of the three geometries; roots and Lie algebras; quivers; flags.
*Fields: geometry, groups, other algebra, combinatorics.*

**There is no analysis in the library at all**, and geometry, probability, dynamics and physics wait for it. So the first steps of arc 6 begin early, and slowly: the line has no gaps, repeating a step, the waves a function is made of.

The table of knots supports beginning so. Of its first four inquiries one has its readings and three have most of their atoms. The one joined to most fields, *what does a choice of representatives leave behind?*, is the middle of arc 4, and should come as soon as arc 1 has prepared it.

Arcs 1 to 3 need little and prepare the rest. Arc 4 needs 1 and 3, and arc 5 needs some of 1, 2 and 4. Arc 6 is almost independent, and is how analysis enters. Arcs 7 and 8 come last, because the library has least for them.

### In what order

| Iteration | What is built | What then exists |
|---|---|---|
| 1 | Seven readings of arc 1, in groups, rings and linear algebra | One idea seen in three places |
| 2 | Arc 1 finished, with coverings and field degrees; arcs 2 and 3 begun | The first arc a student can walk from end to end |
| 3 | Arcs 2 to 4, and the first half of 6 | Group theory's trunk; the roots of rings, linear algebra and analysis |
| 4 | Arcs 5 and 6, and whole branches around arcs 1 to 4 | Galois theory with two of its analogues beside it; the first bubbles |
| 5 | Arcs 7 and 8, and the leaves the owner's study asks for | Group theory as a tree a specialist would recognise |
| 6 | Whatever is still empty and wanted | The atlas as it is drawn today |

The sizes, and what must hold before each step, are in [the course of our work](../course-of-work.md).

### What not to begin soon

Forcing, infinity-categories, the classification of finite simple groups, class field theory, the Langlands programme, gauge theory. Each can be told honestly only with long stretches quoted. They belong on the map now, so that one can see where the roads lead, and in the library when their neighbours exist.

## How to change this

Correct a file directly in a pull request and run `python3 tools/atlas.py`, which reports a bridge whose near end is not an inquiry of its field, and lists the far ends that name none. An open far end is allowed: it is an inquiry that somebody needs and nobody has drawn.
