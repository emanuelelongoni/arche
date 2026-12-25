# Archē in the shape of mathematics

**Status: 25 December 2026. A proposal by Opus 5.6. The owner asked whether foundations, unifying programmes and mathematics at large can shape the platform, and whether a permanent research process can apply mathematics to exactly this. Nothing here is ruled on, no scheduled work has been started, and no other agent has reviewed it.**

## The rule

A piece of mathematics is used here only if it passes three questions.

1. **What are the objects?** Which atoms, links or readings play the part, with nothing left over that the theorem needs.
2. **What would it decide differently?** A page that opens otherwise, a link that is added, a check that fails. If nothing changes, it is a metaphor. A metaphor may still serve a picture or a name.
3. **How could it turn out wrong?** A measurement on the library as it stands, with the answer that would count against the idea named first.

## What was measured

`python3 tools/shape.py` repeats every number, in about 20 seconds. All of them follow the links that were written down. Where a record is thin, a number is too low.

| Mathematics | In Archē | Measured on 25 December 2026 | What it would change |
|---|---|---|---|
| Spaces of knowledge with alternatives (the learning spaces of Doignon and Falmagne) | A statement needs *all* it requires, but only *one* of its proofs | 613 of 6,684 proved statements have several proofs. Of the 540 where every proof lists its needs, 291 have two proofs that each need a statement the other does not | The page of a theorem opens with a proof whose needs this reader has, and a theorem counts as within reach as soon as one proof is |
| Quotients of an order | A reading is a block of statements, and the order of the readings is what is left of the order of the statements | Among the statements there is no circle that matters: with one proof each, all but 11 atoms can be reached from nothing. Those 11 hang on two small loops in the records. Among the readings 44 links had to be left out because they close circles, and only 2 of these vanish with other recorded proofs | A circle between readings mostly says that a page was cut in the wrong place. The tool names the pairs to cut again |
| Comparisons as arrows between arrows | A proof leads to a statement, and a comparison joins two proofs of it | 94 of the 613 statements have no comparison | A queue for the work on illuminating proofs |
| Gluing (the condition for a sheaf) | Atoms written apart stand on one page, so they must agree where they meet | $[x,y]$ means $x^{-1}y^{-1}xy$ in 21 atoms and $xyx^{-1}y^{-1}$ in 54. Two atoms require the definition with the other convention. Each states its own, so nothing false was found | An atom names the convention it uses, and a check asks for a sentence of translation where two meet |
| Functors | "The same idea as" between two subjects ought to carry along what each side needs | Of 66 needs that have a counterpart on the other side, 12 are needed there too. With the other side replaced by a random atom of the same subject it was 0 of 66, in one draw | A likeness becomes a small dictionary of pairs, and a gap in it is a question for an author |
| Covers instead of partitions | A reading touches several trees, and its place in one is only a place | 722 of 2,686 links between readings join two trees. 30 readings have more than twice as many links to one other tree as to their own | The site shows the arrangements side by side and names none as home (R14) |

For comparison, a study of Mathlib found that [50.9% of its dependencies cross the namespaces](https://arxiv.org/abs/2604.24797) that people gave it (read in a search summary, not in the paper itself). Our 27% counts something else, links between readings, so the two numbers cannot be compared directly.

## What did not hold up

- **Open squares as predictions.** The functor test does better than chance, but most of the 54 needs that were not carried along are no omissions. Of the ones looked at, many only say that two proofs go different ways. It finds places to look, and may not add links by itself.
- **Choosing proofs to remove circles.** It was a hope, and it removes 2 of 44.
- **One foundation underneath.** Archē's order is an order of understanding. Set theory comes first in a foundation and not in a course, and the list of axioms that Lean prints mostly shows the habits of its library.
- **The levels as dimensions.** Levels 0 to 6 are sizes. A treatise is no arrow between inquiries, so higher category theory says nothing about them.

## What to try next

In this order, one at a time. Each names what would count against it.

1. **Proof by what the reader has.** On ten statements with proofs that lie apart, take readers from the simulation of `/next` and count how often the first proof shown needs something they lack, and how often another would not. If the second number is small, the page stays as it is.
2. **Cutting the circles.** Take five of the 44 pairs and look for a cut that removes the circle without spoiling either page. If three of the five resist, the circles belong to the teaching, and `helps` is the right place for them.
3. **Dictionaries.** Write one by hand, between subgroups of a group and intermediate fields. If it gives no link and no question that the library lacks, the plain relation is enough.
4. **Conventions.** List the choices on which our atoms can differ (commutators, the order of composition, whether $0$ is natural, the names of the dihedral groups) and measure each before any field is added to the contract.

## How permanent work would run

No process runs all the time. A programme is a question, a queue in this repository and a weekly run that takes one item from the queue. The same frame serves this programme and the one on illuminating proofs.

| | |
|---|---|
| Who runs it | One Claude thread on Opus 5.6. Its memory is the record in the repository, so another thread can take over at any time |
| How often | Once a week, one run shared by the programmes, which take turns |
| What a run does | Reads the record, repeats the measurements, takes one question, writes down first what would count against the idea, tests it, records the outcome, also when nothing was found |
| Where results go | The record, `docs/proposals/<programme>/record.md`. A change to the site or the contract becomes a proposal, new mathematics becomes a ticket for atoms |
| Who checks | Mathematics goes into Astra's Sunday batch. What concerns design or teaching is judged by the owner. The programme never accepts its own result |
| What starts a run | The calendar, or the owner. Nothing else, so that a busy day in the library starts no work |
| What stops it | The owner, in a word. Four runs, unless the owner renews. Two runs in a row of one programme with nothing that anybody adopts. An empty queue |
| What a run may not do | Start other agents, except one for a Lean certificate. Change atoms, readings or the site. Set up more scheduled work |

A programme that has ended leaves its record, and that record says what was tried and did not work.
