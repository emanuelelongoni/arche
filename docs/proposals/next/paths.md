# A path to something one wants

First version, 25 December 2026, by Opus 5.6. It can be tried at `/next/path`. The owner asked for it: "it's easy enough to recommend one new thing, but a curated path (considering my goals and my background) is what is much more motivating. Think and explore across all sides and dimensions."

## What it does

1. **One chooses a goal.** Four are proposed: one that is near, two ideas that run through several subjects, and one farther away. They depend on what one has, chose to study, worked on lately, and knows from outside mathematics. Or one says in one's own words what one wants to understand, or takes any question, any subject or any reading from the whole list.
2. **The path has at most nine stations.** Each says what it gives to the goal and what one can do after it. What one seems to have lies behind; one station is where one is; the destination stays in sight. Far stations are drawn more coarsely than near ones.
3. **Three ways to compare**, each with its length: *straight there*; *with views*, which adds readings beside the way and something to look at from the stations; *from the ground up*, which takes every question on the way in full.
4. **Every day begins there.** The first reading that `/next` proposes is the next one on the path. What comes back, checks and steps aside stay as they were.
5. **It changes with the reader.** Who says "I know this", answers well, puts something off or chooses another goal sees another path at once. Nothing is closed, and nothing is counted as a success or a failure.

## Any entry of the library as a goal

The owner, 28 December 2026: "I'd like to pick something and say, 'I want to get here', which becomes a learning path to that point. My user account then presents me a journey (a poset) to get there." So a goal may also be `atom:<entry>`, for every theorem, definition, example, technique and problem.

- **The way** consists of the readings that lead there, and then of the entries that no reading shows, each after what it needs, up to the entry itself. What an entry needs is taken from the prerequisites of its statement and of the first proof on its page. If a reading shows the entry, the way ends with that reading.
- **The last stretch** is never estimated: an entry counts as read when the reader says so. While it lasts, `/next` proposes its next entry, and no other goal of some weeks comes between.
- **Where something is missing** the goal says so: which entries on the way have prerequisites that nobody has written down yet, and whether no reading leads there at all.
- **The journey as an order** is given by `journey()` in `web/lib/study/path.ts` for every kind of goal: the steps with their state, and what stands directly on what, with the reason.

`/next/to/<entry>` gives the end of the way to one entry. It is worked out when somebody asks, so nothing about the 20,000 other entries is fetched. On 28 December 2026 the numbers were these:

| | A reading shows it | Readings, then entries | The same, with gaps | Entries only | The same, with gaps |
|---|---:|---:|---:|---:|---:|
| Statements | 1,558 | 1,901 | 3,652 | 17 | 697 |
| Definitions | 306 | 428 | 105 | 19 | 268 |

Half of the last stretches have at most 2 entries, nine in ten at most 18, and the longest has 150. These counts include all kinds of entries.

## Where the words come from

All of them were written beforehand, in this repository, most of them by Opus 5.6. No model runs when a path is made.

- The ten ideas are in [library/paths](../../../library/paths/README.md): "Filling the gaps", "One step, again and again", "One task, one best answer", "Counting without counting", "Known by its measurements", "From shuffling to solids", "What a prime can become", "What a proof is", "Handling the endless", "Before anyone chooses". Each says what it has to do with programming, physics, philosophy or drawing, where that is true.
- For all other goals the reason for a station is the one that the designer of a later reading gave for needing it.

## The dimensions, and what was decided

| Dimension | Decision |
|---|---|
| What a goal is | a question, an idea, a subject, a reading, or one's own words |
| Background in mathematics | what one has is behind one; proposals begin where one knows something |
| Background elsewhere | changes which ideas are proposed, and the sentence that says why |
| Length | in words, from an evening to a season; the minutes are a guess, so no date is given |
| Order | what is needed comes first, and one stays with one matter as long as possible |
| Stability | the way depends on the goal alone; the reader's answers only say where on it one is |
| Detours | offered beside the stations, never needed |
| Arrival | the page says so and proposes four other goals |
| Left out | points, streaks, dates and reminders (rulings R6 to R8 of the vision) |

## Why it is made so

| Choice | Reason |
|---|---|
| Stations, and not only a destination | Children who worked towards near goals learned more arithmetic, trusted themselves more and became interested; a distant goal alone did nothing (Bandura and Schunk, 1981, read in the original). A later meta-analysis on changing habits found no difference between near and distant goals, so this is likely and not certain. |
| Few and short stations | Effort is higher near the beginning and near the end than in the middle (Bonezzi, Brendl and De Angelis, 2011, read in a summary). No replication was found. |
| Four goals and three ways to choose from | Choosing raises intrinsic motivation, most of all with two to four choices (0.61 standard deviations over 12 comparisons), and has no clear effect on learning (Patall, Cooper and Robinson, 2008, read in the original). |
| The map plans, and not a language model | On a test with 2,000 invented learners the best language model made an acceptable path in 29.5% of the cases, and fitting the path to the learner was where all of them failed most (PersonaPath, [arXiv 2609.18861](https://arxiv.org/abs/2609.18861)). |
| A sentence for what one knows from elsewhere | Saying what a subject has to do with one's own aims helped some students in some trials, and others not. It costs little. |

The one trial of paths made for a goal that was found (Pxplore, [arXiv 2510.13215](https://arxiv.org/abs/2510.13215)) had 22 students for one hour. Nothing found here tests this with adults who learn mathematics by proofs.

## What invented readers do with it

`node web/scripts/simulate-paths.mjs` lets readers walk to a goal: 60 of each of two kinds, assessed first, with every goal whose way has at least six readings. The numbers are in [evidence.md](evidence.md). In short, a path in its own order brings more of what the goal asks for than the best next step towards the same goal, with about as many readings. An early version led readers back to one page again and again, because an answer on the page that has just explained it counts only half; now a reading that was read counts as had unless much speaks against it.

## Open

- Whether a path really motivates. Only readers can tell.
- Which of the three ways is worth keeping.
- The ten ideas were not reviewed independently.
- The page `/next/path` does not offer entries of the library as goals yet, nor does it draw the last stretch or the journey. That belongs to the new navigation.
- Entries whose prerequisites were never written down: most statements still have one of them below them.
