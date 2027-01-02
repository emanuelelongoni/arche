# Several goals at once

A reader can have more than one goal: three subjects, a subject and a theorem, two questions. This page says how the next step is found then. **A journey made at [Find your way](../../../web/app/way/plan.js) has its order from there**, and `/next` follows it step by step, its larger texts included (`left` in `web/lib/study/next.ts`). So a reader never sees two different next steps. That page takes turns by almost the same rules. What is written below holds for goals set at `/next` itself, and for what the connector tells an assistant, which cannot read the journey yet. The rules are in `web/lib/study/goals.ts`, and `web/tests/unit/goals.test.ts` plays them from the first step to the last on the real plan.

## How goals lie to one another

On 28 December 2026 the plan had 442 readings, 13 subjects and 94 inquiries. For each pair the ways to both were compared.

| | nothing in common | less than half of the shorter way | half or more | one inside the other |
|---|---|---|---|---|
| pairs of inquiries (4,371) | 2,505 | 780 | 946 | 140 |

Of the 78 pairs of subjects 20 have nothing in common, and none lies inside another. Linear algebra and analysis share 50 readings, physics and analysis 21 of the 25 that physics needs. So every case occurs.

## The rules

1. **One order.** All goals together are one partial order in which each reading stands once. What was read for one goal is there for the others.
2. **A goal inside another** is a stop on the way. It is reached first and costs nothing.
3. **Turns.** After three readings the goal comes next that waited longest. If at most two readings of the inquiry are left on the way, they are read first (at most five in all), so that none comes back alone much later. A reading that serves several goals counts as a turn for each. A new goal has the next turn.
4. **What is shared comes first** in the turn of a goal, but after three such readings comes one of its own, if one is open.
5. **A goal that rests** takes no turns. What it shares with the others goes on. A goal that is reached takes none either. If all goals rest, nothing new is proposed, and only what was read comes back.
6. **One after the other** is possible too. The goals then come in the reader's order.

## Why these

All orders take equally long until everything is reached, since each reading is read once in all of them. So nothing here saves time except what goals share. The order decides how long a goal waits, how soon one sees something of what one chose, how often one changes the matter, and when the first goal is reached. For 396 mixes of two to five goals, chosen at random:

| | by turns | one after the other |
|---|---|---|
| longest wait of a goal, in readings (median, 9 of 10 below) | 9, 13 | 34, 102 |
| first reading that is only for this goal (median, 9 of 10 below) | 8th, 26th | 31st, 120th |
| steps at which the inquiry changes | 36 % | 37 % |
| the first goal is reached after this part of the whole | 42 % | 40 % |
| a goal is reached after this part, on average | 72 % | 71 % |

The way to one goal already changes the inquiry often, so turns add almost no changes. Stopping after exactly three readings gave a little more changes (38 %) and left single readings behind; finishing an inquiry with three left instead of two gained almost nothing. Without rule 4 one goal in ten waits 42 readings and more for something of its own instead of 26, and with shared readings only as long as there are any, 48.

Research speaks for mixing, but not about this very case. In a meta-analysis of 59 studies mixing kinds of tasks helped (g = 0.42; 0.34 in mathematics), most where the kinds are easily confused ([Brunmair and Richter 2019](https://pubmed.ncbi.nlm.nih.gov/31556629/)). Those are exercises in one session and not whole subjects over months. For subjects in parallel or one after the other we found reports of single universities and no strong comparison. So the reader decides, and turns are only where we begin.

## For whoever builds a page

What the reader said (`Said`): `goal` is the first goal, `also` the others, `rest` those that rest, `turns: "one"` one after the other. Change them with `addGoal` and `dropGoal`, and call `data(goal, ...also)` first, because entries (`atom:`) are fetched.

- How the goals lie to one another, and when each is reached, is worked out by `Plan.make` in `web/app/way/plan.js`.
- `journey(…)`: the one order with its ties; each step says which goals it serves (`for`).
- `pathOf(…, minutes, goal)`: the stations of one of the goals.
- `choose(…)`: the next reading, and as other choices what other goals would bring.
- `scopeOf(d, "goals", …)`: one assessment for all goals.

## Not known

No reader has used this yet. The numbers come from the plan and from invented readers. Whether three goals at once are too many for somebody is for them to feel; the page can say what it means in weeks.
