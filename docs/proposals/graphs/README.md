# The plan up to an early PhD, as six graphs over one set of pages

A proposal by Opus 5.6, 2 January 2027. Nothing here is decided, nothing changes the plan in [`docs/proposals/levels`](../levels/README.md), and no text may be commissioned from it. The 1,113 new statements were written from memory. No other model and no person has reviewed them, and none has a proof here. Whoever writes a page checks its statements first. "Core first" ([decisions](../../decisions.md)) still says what is written next.

## The answer in short

The live plan holds 500 inquiries of 2,118 readings. This draft adds 196 inquiries to them, and 590 readings. Of these readings 40 go into live inquiries: two fill one that had none (`small-divisors`), the others are light first pages, bridges and one shared first page for "and", the intersection and the greatest common divisor. Of the new inquiries 27 belong to a Bachelor's degree, 98 to a Master's degree, and 71 to the first year of a doctorate.

"Linked" meant several things at once. Here each has its own graph.

| Graph | Points | Lines | It answers |
|---|---|---|---|
| **Nest** | units of the levels 0 to 6 | lies inside | Where am I? |
| **Needs** | readings | must be read first, with choices ("this or that") | What do I have to know? |
| **Echoes** | inquiries | the same idea again | Where have I seen this? |
| **Forces** | problems and readings | this problem made that theory necessary | Why does this exist? |
| **Worlds** | kinds of object, such as groups or spaces | a way to pass from one kind to another | What can I change this into? |
| **Leads** | readings | a question that one leaves open and another takes up | Where may I go now? |

*Leads* was not in the first design. The quests asked for it: a road that somebody walks out of curiosity is not a chain of prerequisites.

Two rules keep them apart.

- **An example is not a prerequisite.** A reading *needs* what its argument uses. It *meets* what it mentions. In a list of links a meeting is marked `~`. Before this rule, the step from one torsor to a family of torsors cost 144 further readings, because coverings are its best example. Now it costs 10.
- **A page needs an idea, not a page.** A need may list several readings, each of which will do. So several good orders are possible without several versions of everything.

## The loop

`(expand • decompose • link)*` is the computation of a least fixed point. *Expand* sets goals. *Decompose* and *link* add what the goals need, and what that needs in turn. Each round can only add, and the levels and the goals are finite, so it ends, and it ends with the smallest plan that holds the goals and is closed under its own needs (the theorem of Knaster and Tarski; for rules of this form, one collects consequences until nothing new follows).

What one wants besides is that the levels agree. The links between inquiries, treatises and trees are therefore never drawn by hand. They are read off the links between readings. So no coarse link can promise what no fine link keeps.

`python3 docs/proposals/graphs/graphs.py` counts what is wrong, by kind. This is what the rounds found.

| Found | Round | What was done |
|---|---|---|
| a new inquiry with the name of a live one; links went silently to the wrong place | 1 | renamed, and every link read against the question it points to |
| about 20 inquiries and readings that the live plan or the library has already | 2 | removed, their users sent to the live pages |
| about ten links to a wrong reading | 2 | corrected |
| examples counted as prerequisites | 3 | about 45 links turned into meetings, and about 47 readings freed from the one before them |
| 85 new inquiries to which nothing led | 4 | each got a lead from an earlier page |
| 25 steps of the first ten quests without a link | 4 | leads |
| a live inquiry without readings; two groups of worlds joined to no other | 4, 5 | filled; joined |
| nothing of these kinds | 6 | |
| seven of ten hidden quests fail, for three common reasons | 7 | see the next section |

Two lists are not empty, and they should not be forced to be.

- **Steep steps** cost more than 30 readings at once. One is left on the twenty quests: from a pattern that repeats to all seventeen patterns (31). Away from the quests there are more: of the new leads that end in mathematics, 139 of 674 cost more than 30 readings, most of them into the topics of a doctorate.
- **Dear entrances.** In six live inquiries even the cheapest page asks for more than 45 others. They are subjects for which I found no honest first sight that is cheaper.

The fixed point is one of structure. It does not say that the mathematics is right, that the choice of topics is good, or that somebody enjoys the road.

## The gate

**37 theory builders** ([gate.txt](source/gate.txt)). For each, one to four readings stand for the central idea. Opus 5.6 chose them. All of them were in the live plan for 4 builders (Galois, Dedekind, Hilbert, Noether), some for 18, none for 15. Now all are there. The roads are long: from 41 readings (Banach) to 452 (Drinfeld).

**Twenty quests** ([quests.txt](source/quests.txt)), four of each kind: one proof opens a theory, early to the top, in another order, from the world, something breaks. Three are Davide's, the others were proposed by the coordinator. They changed the plan in three places that no list of courses had named: folded patterns (`orbifolds`), lists and trees as initial algebras (`data-types`), and the repair of 6 = 2·3 by hand (`repair`).

## The test on the unseen

Ten further quests were held back from the author and walked by another session, with a criterion written down before the first walk. **Three of ten passed.** The walker found no false statement at the stops. The errors were in the links, and seven failures had three causes. Each was then looked for in the whole plan, and not only on the seven roads.

| Cause | What was done in the whole plan |
|---|---|
| Inside a subject the roads are good, and between two subjects the bridge is missing | The script now reads the 3,041 leads of the live designs too, and lists each inquiry of mathematics that leads nowhere or to which nothing leads. Both lists were long and are now empty ([leads-out.txt](source/leads-out.txt)). |
| An example is counted as a need, in live pages too | Needs of live pages that no proof on the page uses became meetings ([doors.txt](source/doors.txt)). One of my earlier proposals there broke a proof, and is withdrawn. |
| A page with a simple start also holds a heavy theorem, so the simple start is dear | Needs belong to a statement and not to a page. 133 needs are used only by some of the atoms of an undesigned page, so the page can open without them, and `walk` says what its last part costs ([last-parts.txt](source/last-parts.txt)). 28 live and 96 new inquiries got a *first sight*: one small true thing, readable early, that shows what the subject is about ([14](source/14-entrances-and-bridges.txt), [15](source/15-first-sights.txt)). |

The first sights changed the middle cost of a new lead from 24 readings to 10.

The ten quests are known now, so that they pass or fail today proves nothing. A second test needs fresh ones.

## What a cost means

Every cost here is a **lower bound**. 207 live readings were listed without needs, nearly all in inquiries that nobody has designed. For the 95 of mathematics [live-needs.txt](source/live-needs.txt) now proposes needs, or says that there are none. Physics is left out, and `walk` prints "at least" when a road passes such a page. The needs of designed pages are not complete either: the atoms say which results their proofs apply, and for 897 of 2,026 live readings with atoms at least one such result has its home on a page that the reading does not need, directly or through others. Some of these are well known to the reader by then, and some are gaps. Only a person or a model with the page open can tell.

## Second doors in the live plan

[doors.txt](source/doors.txt) names links of the live plan that make a road longer than its argument seems to need, each with the reason. 40 links would become meetings. 9 would get a second way. The steepest: how heat spreads needs 74 readings today, and 20 if the waves are checked one by one and the uniqueness comes later. These are suggestions for `docs/proposals/levels`, to be applied one by one by somebody who has the page open.

## Analysis I after topology

[topology-first.md](topology-first.md): of 28 pages, 24 can stand as they are, 4 need a bridge, and none needs a second text. One bridge of five readings (`line-from-spaces`) serves all four.

## Files

- `source/NN-*.txt`: the new units. `@ tree/treatise | title | about`, `# inquiry | stage | core | question | usual names`, `< what the first reading needs`, `- slug | question | statement ;; statement | further links`. Each reading needs the one before it, unless its links begin with `^`. `inquiry.3` is the third reading of an inquiry, `a.1/b.2` a choice, `~a.1` a meeting. `+ inquiry` adds readings to a live inquiry.
- `source/held.txt`: atoms that the library holds already and that a new reading will use.
- `source/worlds.txt`, `forces.txt`, `echoes.yaml`, `leads.txt`, `leads-out.txt`, `gate.txt`, `quests.txt`.
- Proposals about live pages: `source/doors.txt`, `live-needs.txt`, `last-parts.txt`.
- `graphs.py find WORD ...` and `graphs.py walk A.N B.N ...` look things up and say what a road costs.
