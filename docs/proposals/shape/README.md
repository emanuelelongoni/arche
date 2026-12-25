# Archē in the shape of mathematics

**Status: 25 December 2026. A proposal by Opus 5.6. The owner asked whether foundations, unifying programmes and mathematics at large can shape the platform, and whether a permanent research process can apply mathematics to exactly this. The owner then asked for one run at once and one each month, and the first is in the [record](record.md). None of the changes proposed here is ruled on, and no other agent has reviewed them.**

## The rule

A piece of mathematics is used here only if it passes three questions.

1. **What are the objects?** Which atoms, links or readings play the part, with nothing left over that the theorem needs.
2. **What would it decide differently?** A page that opens otherwise, a link that is added, a check that fails. If nothing changes, it is a metaphor. A metaphor may still serve a picture or a name.
3. **How could it turn out wrong?** A measurement on the library as it stands, with the answer that would count against the idea named first.

## What was measured

`python3 tools/shape.py` repeats every number in this table, in about 20 seconds. All of them follow the links that were written down. Where a record is thin, a number is too low.

| Mathematics | In Archē | Measured on 25 December 2026 | What it would change |
|---|---|---|---|
| Spaces of knowledge with alternatives (the learning spaces of Doignon and Falmagne) | A statement needs *all* it requires, but only *one* of its proofs | 613 of 6,684 proved statements have several proofs. Of the 540 where every proof lists its needs, 291 have two proofs that each need a statement the other does not | The page of a theorem opens with a proof whose needs this reader has, and a theorem counts as within reach as soon as one proof is |
| Quotients of an order | A reading is a block of statements, and the order of the readings is what is left of the order of the statements | Among the statements there is no circle that matters: with one proof each, all but 11 atoms can be reached from nothing. Those 11 hang on two small loops in the records. Among the readings 44 links had to be left out because they close circles, and only 2 of these vanish with other recorded proofs | The two pages are cut again. `tools/shape.py cuts` names the fewest statements to move |
| Comparisons as arrows between arrows | A proof leads to a statement, and a comparison joins two proofs of it | 94 of the 613 statements have no comparison | A queue for the work on illuminating proofs |
| Gluing (the condition for a sheaf) | Atoms written apart stand on one page, so they must agree where they meet | $[x,y]$ means $x^{-1}y^{-1}xy$ in 21 atoms and $xyx^{-1}y^{-1}$ in 54. Two atoms require the definition with the other convention. Each states its own, so nothing false was found | An atom names the convention it uses, and a check asks for a sentence of translation where two meet |
| Functors | "The same idea as" between two subjects ought to carry along what each side needs | Of 66 needs that have a counterpart on the other side, 12 are needed there too. With the other side replaced by a random atom of the same subject it was 0 of 66, in one draw | A likeness names the third thing behind both sides, and a gap on one side is a question for an author |
| Covers instead of partitions | A reading touches several trees, and its place in one is only a place | 722 of 2,686 links between readings join two trees. 30 readings have more than twice as many links to one other tree as to their own | The site shows the arrangements side by side and names none as home (R14) |

For comparison, a study of Mathlib found that [50.9% of its dependencies cross the namespaces](https://arxiv.org/abs/2604.24797) that people gave it (read in a search summary, not in the paper itself). Our 27% counts something else, links between readings, so the two numbers cannot be compared directly.

## What did not hold up

- **Open squares as predictions.** The functor test does better than chance, but most of the 54 needs that were not carried along are no omissions. Of the ones looked at, many only say that two proofs go different ways. It finds places to look, and may not add links by itself.
- **Choosing proofs to remove circles.** It was a hope. It removes 2 of the 44 links that were left out, and it opens 5 of the 44 circles if the link in the other direction may go instead.
- **One foundation underneath.** Archē's order is an order of understanding. Set theory comes first in a foundation and not in a course, and the list of axioms that Lean prints mostly shows the habits of its library.
- **The levels as dimensions.** Levels 0 to 6 are sizes. A treatise is no arrow between inquiries, so higher category theory says nothing about them.

## The runs

[record.md](record.md) says what each run asked, what it found and what comes next. The first run, on 25 December 2026, changed three things on this page:

- **The proof a reader is ready for** passed its test on invented readers and is now a proposal for the site.
- **Circles between readings** are a matter of where the pages are cut. For all 44 there is a cut that opens them, and none of the pages concerned has been written yet.
- **A dictionary between two subjects** should not be a list of pairs. Subgroups and intermediate fields correspond because both describe the same third thing, the transitive actions of a group. A fact about those actions gives a statement on each side.

## How the programme runs

The owner asked on 25 December 2026 for one run at once and then one each month. The research on illuminating proofs is a programme of its own, with a weekly run and its own folder ([pull request 1560](https://github.com/emanuelelongoni/arche/pull/1560)).

| | |
|---|---|
| Who runs it | One Claude thread on Opus 5.6. Its memory is the record, so another thread can take over at any time |
| When | On the 24th of each month at 21:22, Rome time, or when the owner asks |
| What a run does | Looks at what is new in Archē, repeats the measurements, takes one to three questions, writes down first what would count against each idea, tests it, and records the outcome, also when nothing was found |
| Where results go | The record. A change to the site or the contract becomes a proposal to the owner, new mathematics becomes a ticket for atoms |
| Who checks | Mathematics is reviewed by Astra in a batch, once it is written as atoms. What concerns design or teaching is judged by the owner. The programme never accepts its own result |
| What stops it | The owner, in a word. After two runs in a row with nothing that anybody adopts, the report asks whether to go on |
| What a run may not do | Start other agents, except one for a Lean certificate. Change atoms, readings, the plan or the site. Set up more scheduled work |
