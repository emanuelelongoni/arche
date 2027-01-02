# The plan up to an early PhD, as six graphs over one set of pages

A proposal by Opus 5.6, 2 January 2027. Nothing here is decided, nothing changes the plan in [`docs/proposals/levels`](../levels/README.md), and no text may be commissioned from it. The 843 new statements were written from memory. No other model and no person has reviewed them, and none has a proof here. Whoever writes a page checks its statements first. "Core first" ([decisions](../../decisions.md)) still says what is written next.

## The answer in short

The live plan holds 500 inquiries of 2,118 readings. This draft adds 196 inquiries and 456 readings to them, two of which fill a live inquiry that had none (`small-divisors`). Of the new inquiries 27 belong to a Bachelor's degree, 98 to a Master's degree, and 71 to the first year of a doctorate.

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

Two lists are not empty, and they should not be forced to be.

- **Steep steps** cost more than 30 readings at once. Three are left on the twenty quests.
- **Pages that ask before they can be read.** On five steps a page asks a question whose answer lies further down. This works if a unit opens twice, with its question on the way in and the whole page on the way back, as [the proposal on paths](https://github.com/emanuelelongoni/arche/pull/3838) has it.

The fixed point is one of structure. It does not say that the mathematics is right, that the choice of topics is good, or that somebody enjoys the road.

## The gate

**37 theory builders** ([gate.txt](source/gate.txt)). For each, one to four readings stand for the central idea. Opus 5.6 chose them. All of them were in the live plan for 4 builders (Galois, Dedekind, Hilbert, Noether), some for 18, none for 15. Now all are there. The roads are long: from 40 readings (Lawvere) to 502 (Drinfeld).

**Twenty quests** ([quests.txt](source/quests.txt)), four of each kind: one proof opens a theory, early to the top, in another order, from the world, something breaks. Three are Davide's, the others were proposed by the coordinator. They changed the plan in three places that no list of courses had named: folded patterns (`orbifolds`), lists and trees as initial algebras (`data-types`), and the repair of 6 = 2·3 by hand (`repair`).

Ten further quests were held back from the author, as a test on the unseen. Their result belongs in the pull request.

## Second doors in the live plan

[doors.txt](source/doors.txt) names links of the live plan that make a road longer than its argument seems to need, each with the reason. Six links would become meetings. Five would get a second way. The steepest: how heat spreads needs 74 readings today, and 20 if the waves are checked one by one and the uniqueness comes later. These are suggestions for `docs/proposals/levels`, to be applied one by one by somebody who has the page open.

## Analysis I after topology

[topology-first.md](topology-first.md): of 28 pages, 24 can stand as they are, 4 need a bridge, and none needs a second text. One bridge of five readings (`line-from-spaces`) serves all four.

## Files

- `source/NN-*.txt`: the new units. `@ tree/treatise | title | about`, `# inquiry | stage | core | question | usual names`, `< what the first reading needs`, `- slug | question | statement ;; statement | further links`. Each reading needs the one before it, unless its links begin with `^`. `inquiry.3` is the third reading of an inquiry, `a.1/b.2` a choice, `~a.1` a meeting. `+ inquiry` adds readings to a live inquiry.
- `source/held.txt`: atoms that the library holds already and that a new reading will use.
- `source/worlds.txt`, `forces.txt`, `echoes.yaml`, `leads.txt`, `gate.txt`, `quests.txt`, `doors.txt`.
- `graphs.py find WORD ...` and `graphs.py walk A.N B.N ...` look things up and say what a road costs.
