# Complete courses, drawn from one graph

**Status: 24 December 2026. A proposal by Opus 5.6. The owner asked for complete, self-contained courses in group theory, linear algebra, affine geometry, rings and fields, analysis, topology, combinatorics, number theory and category theory with universal algebra, type theory and logic. They are to be built from the bottom up, with dense connections, and no topic is to be forced into one tree. How this file does it has not been ruled on.** It adds to [the plan of levels](../levels/README.md) and replaces nothing there.

## What the plan lacks today

The plan was drawn from the atoms upwards, so it is strong where atoms were written and silent where none were.

1. **Most subjects have no beginning.** Only groups have *First words*. An outline lists statements and no definitions, so nobody saw that the first inquiry of a tree may stand on words it never explains. The plan names 39 of the 1,103 definitions, constructions and objects in the library (integration branch, 24 December 2026), and 38 of these are about groups. The first reading planned for topology begins with maps to a space of two points. Many first definitions do exist and are hard to find: what a topology is stands in `top.limits.continuity`, what a metric is in `top.base.metric`, both without a title and in no outline. Others are missing. Normed spaces occur in 16 atoms, affine spaces and subspaces in 13, uniform convergence in 106, and a search found no definition of any of them.
2. **Nothing checks that a course is self-contained.** The order comes from which proof cites which statement. A word that is used and never defined leaves no trace there.
3. **Bridges are few and uneven.** Of 2,130 traced links between readings, 671 cross from one tree to another. But only 46 readings are written as bridges, and 25 pairs among the owner's subjects have none. Rings and fields, rings and numbers, fields and numbers, and analysis and topology are four of them, although many proofs cross there.

## Four changes

**1. A course is a way through the graph, not a part of it.** An inquiry is stored in one file, as a book stands on one shelf, and that place says nothing about what it is. A course is a file `<name>.yaml` in this folder that lists inquiries from any tree, in an order that respects their needs. The same inquiry may be in five courses. *Torsors* belongs to groups, affine geometry, Galois theory, coverings and differential equations, and nobody has to choose. The site should show an inquiry with all the courses it is in and all it touches, and should not name one of them as its home.

**2. Every subject gets its first words.** Two to four inquiries that begin with secondary school mathematics and the habit of proof, and end where the present plan begins. They are the first thing to build. [The assignment](../../commissions/first-words/README.md) lists them.

**3. Self-contained is something a program can test.** A course names what it assumes. Every other word that its readings use must be defined in a reading that comes earlier, in this course. The atoms already say what they need (`requires`), so the test follows those links and names each one that leads outside. A definition that is used and not linked has to be found by a reader. The tool is not written yet.

**4. General ideas from the first page.** Each subject begins in the setting where its first theorems are true, with the familiar case as the first example. Analysis begins with distance and not with the line. Linear algebra meets modules when division is first used. Six ideas run through the first words of every subject, each named when it is met:

| Idea | First met as | Met again as |
|---|---|---|
| Torsors: a thing without an origin | the solutions of $Ax=b$; the points of a plane | cosets, antiderivatives, isomorphisms between two objects, Galois extensions, coverings |
| Fibres and quotients | the parts of a set on which a map is constant | cosets, ideals, quotient spaces, congruences of any algebra |
| Universal properties | a product known by the maps into it | free objects, polynomial rings, tensor products, completions |
| Closure, and two orders that answer each other | the subspace spanned by a set | closed sets, deduction, Galois theory, ideals and their zeros |
| Duality | measuring a vector | characters, points and functions, opposite orders and categories |
| From places to the whole | a function given on pieces | sheaves, localisation, primes one at a time |

A bridge is written where a theorem carries something across. Where two things are only alike, the page says so. There is no quota.

## The order of building

| Step | What | Condition |
|---|---|---|
| 1 | First words of every subject: the atoms that are missing and the designs | can start now, since neither depends on how a page looks |
| 2 | A sample of four readings outside group theory, for the owner | can start now |
| 3 | The readings of all first words, [lane by lane](../../commissions/first-readings/README.md) | allowed by the owner on 25 December 2026, once the first words are designed. The independent review follows in batches |
| 4 | The inquiries that rest directly on them, with the bridges between them | step 3 went well |
| 5 | Onwards, the next ring each time | as before |

Each ring is finished in all subjects before the next, so that every new page has neighbours to be joined to.

## The sample

Four readings, chosen because each strains the form in another way. The first pages on groups showed only that the form works for finite things that can be counted.

| Reading | Subject | What it tests |
|---|---|---|
| What is left of distance when only the open sets are kept? | Topology | A page whose main work is a definition |
| When does repeating a step lead to a solution? | Analysis | Estimates and limits, where an answer is not a whole number |
| What does a product know of its factors? | Category theory | Diagrams, and an abstract idea on a first meeting |
| What can one do with points when none of them is zero? | Affine geometry | A subject rarely taught, begun at its general level |

The entries on uniform fibres that receive full pages at the same time are the other half of the sample.

## What a later change costs

| Change | Cost | Why |
|---|---|---|
| Colours, type, layout, where notes and drills stand, the style of lines in pictures | Low | Text, drills and pictures name roles, and the site gives each role its look. All 91 figures draw with classes or variables and none has a colour of its own. |
| A new way to choose drills for a reader | Low | Each drill carries marks for its purpose, its needs and the wrong belief behind a wrong answer. |
| A new mark on every drill, a new field in every design | Middling | A pass over all files. The mathematics does not change, so it needs no new certificate. |
| A convention, such as a symbol or the side on which maps are composed | High | It sits in the prose, the drills, the pictures and the certificates. Settle these before scaling. |
| The statement of an atom that many readings tell in their own words | Grows with every reading | `tools/lint_atom_edits.py` lists the readings, and each must be read again. |
| How a page teaches | High | The page is written again, and its new claims are certified and reviewed again. |

So the sample should settle conventions and teaching. The look can wait.
