# The larger texts on a path

A path at `/next` was made of readings only. This page says how the levels above them come in: inquiries, treatises, subject pages, arcs and the pages of the atlas. The owner asked for it on 28 December 2026. The rules are in `web/lib/study/works.ts`, the texts are gathered in `web/lib/works.ts`, and `web/tests/unit/works.test.ts` plays them on the real plan. Written by Opus 5.6; no reader has tried it.

**On a journey made at Find your way** the larger texts have fixed places (`web/app/way/works.js`): an inquiry comes after its main readings, and a treatise after its inquiries. `/next` keeps to that. The moments below are chosen for everybody else. Whether an inquiry should come before its readings on a journey too, as the numbers here suggest, can be decided once its needs are written down.

## What the levels are for somebody who learns

| Text | How long | What it gives that a reading does not | When it gives most |
|---|---|---|---|
| Inquiry in chapters | about 8 sittings of half an hour | one question held until one can answer it, with some thirty tasks | before its readings, because it makes them wanted |
| Treatise | half an hour to an hour | what several inquiries have in common, and where they lead | when one of these inquiries is behind the reader |
| Subject page | 20 to 40 minutes | the subject as a whole, and its history | once one has met something of it |
| Arc | 45 minutes | one idea in several subjects | after inquiries in two subjects |
| Page of the atlas | 75 minutes | one question put to all of mathematics | after three inquiries in at least two subjects |

The measure that makes one path possible: **a chapter of an inquiry takes about as long as a reading.** Of the 72 long inquiries written by 28 December the median has 8 chapters and 10,000 words, so about 29 minutes for a chapter; the median reading is given as 40. (Both are counted from words and tasks and were not timed.) So a chapter can stand in a day where a reading would stand.

## What we found on the plan

**All of it is too much.** The way to all of groups has 76 readings, about 44 hours. Fourteen of its inquiries have a long text, together about 48 hours. So a path must choose.

**The long texts open doors that the readings keep shut.** Whoever wants to know about Sylow's theorems has 24 readings before the first one on them. The long text needs permutations, remainders, primes, and what a group and a subgroup are. With it the question itself begins after 6 readings. Over the 42 inquiries that have both a long text and readings, the reading before one's own question begins shrinks from 5.8 hours in the median (one in ten: over 25) to none (one in ten: over 4). For this count what the texts need was taken from their one line in words by a list of keywords, so the numbers are rough.

## The rules

1. **No larger text is ever necessary.** The way to a goal is the same with and without them. They have no questions with an answer, so having read one says nothing certain about what one can do.
2. **An inquiry that is the goal** begins as soon as what its text needs is there. That is read first. No other larger text comes in between, unless one chose a wider way.
3. **On the way to something else** an inquiry's text comes right before its first reading, and only if the reader can follow it to the end.
4. **Three chapters, three readings.** The chapters belong together, but the way goes on beside them. One long inquiry at a time.
5. **Treatises, subject pages, arcs and atlas pages** come between two inquiries, never in the middle of one, and at the moment given in the table.
6. **Not too many.** Between two larger texts lie at least 12 readings on the direct way, 8 on the way with views and 4 from the ground up. On the direct way to groups, rings, linear algebra and analysis they add 10 to 21 % to the time of the readings, on the way with views 18 to 35 %.
7. **After a long inquiry, some questions about its readings.** What the answers show need not be read again. This is how a long text can save time, and the only way in which it counts as evidence.
8. **"Not this month" puts one off**, and "I have read this" ends it, here and at Find your way. If all goals rest, none is proposed.
9. **What nobody has written down is not guessed.** A text without a list of what it needs is not proposed. The list stands in `library/requires/<level>/<name>.yaml`; until it is there, the links in the `needs` of treatises, subject pages, arcs and atlas pages are used. A need that only one place uses is marked `light` and holds nothing up.

## Cases

| Who | What happens |
|---|---|
| Begins groups from nothing | The text on the laws of a group from the first day, with its readings from the fourth sitting on. "The same number over every point" and the treatise on bells after the inquiries they gather. A second long inquiry, on counting orbits, after 52 readings. |
| Wants to understand Sylow's theorems | Six readings, then chapters 1 to 3, three readings, chapters 4 to 6, three readings, the last chapter. Then the readings that prove everything in detail. |
| Studies groups, linear algebra and analysis at once | 205 readings. The arc on what is best comes once two of the subjects are begun, the page on linear algebra in the middle, and treatises where the subjects meet. |
| Has 30 minutes | A chapter or a reading, not both. With an hour, both. |
| Knows a part already | A text whose needs they have opens at once. Its readings are asked about, not assigned. |
| Studies combinatorics | No larger text yet: none is written for its three inquiries. |

## The evidence, and what it does not say

- Trying a problem before being taught how helps with understanding: g = 0.36 over 53 studies with 166 comparisons, and the other way round for children of about 7 to 11 ([Sinha and Kapur 2021](https://ouci.dntb.gov.ua/works/4KnMgZq7), read in summaries only; the authors developed the method). It speaks for the inquiry before its readings. But our inquiries also explain, so this is an analogy.
- Teaching built round whole tasks does well in a meta-analysis ([Costa, Miranda and Melo 2022](https://link.springer.com/10.1007/s10984-021-09373-y), d = 0.79, read in a summary). Such studies differ much in what they compare with.
- For three chapters in a row, for the distances in rule 6 and for the moments in the table there is no evidence. They are judgements, and a reader may find them wrong.

## Open

- Most long inquiries stand in open pull requests, and none has its list of needs yet. Until then paths get treatises, subject pages, the arc and the atlas page only.
- An inquiry's assignments, meant for work alone at its end, are not on the path yet.
- The map of a path (`journey`) and the coming weeks show readings only.
- Where these texts stand on the new pages is for the navigation to decide. `larger()` gives the text whose turn it is, `open()` all that can be followed now.
