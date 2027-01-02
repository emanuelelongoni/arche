# How a text becomes as good as we can make it

*Version 7 of the checklist, 2 January 2027. Opus 5.6 wrote it from the work of the night before, and tried it on a few readings. The owner has not yet ruled on the names used here.*

Three sessions make a text, and only then is it verified. It would be odd to read a lesson five times for mistakes and only once to make it excellent.

| Pass | Who | Asks | Brief |
|---|---|---|---|
| **Draft** | a writer | What is the text? | [draft.md](briefs/draft.md) |
| **Lift** | a second one, who did not write it | How good can this text become? | [lift.md](briefs/lift.md) |
| **Spark** | a third one | Is there something that only this text can have? | [spark.md](briefs/spark.md) |
| *Check* | a fresh reader | Is every sentence true, and is the floor met? | [check.md](briefs/check.md) |

Before a lift there can be a **design** ([design.md](briefs/design.md)): several sessions think of the page anew, and the lift writes it from the best of their ideas.

All of them are Opus 5.6. Each pass is usually shorter than the one before. The check comes last, because each pass brings new sentences and some of these are false. **Astra reads a text only after all three passes** (the owner, 1 January 2027). Lean certificates and the release follow, as [AGENTS.md](../../AGENTS.md) and [docs/releases](../releases/README.md) say.

This page says what the passes are. [Two loops](loops.md) says how often they are repeated: many times for the few pages from which we learn, once for the many that follow, and with a test between the two.

## The way of a text

```mermaid
flowchart TD
  P["Question and place in the plan"] --> G{"Would this be the best page<br/>if every sentence were perfect?"}
  G -- "no, or load 100 and more" --> D["Design: best expositions,<br/>three plans from nothing"]
  G -- yes --> L
  D --> L["Lift, or draft if the text is new:<br/>page, exercises, a problem"]
  L --> S["Spark: what only this text can have"]
  S --> C["Check: solve first, then read.<br/>Is it true? Does it stand?"]
  C -- "stands: again (once)" --> G
  C -- "again, a second time" --> X["Set aside, into training"]
  C -- "stands: yes" --> M["Corrections, read by<br/>somebody else"]
  M --> N["Record and notes"]
  N --> A["Astra: independent review<br/>and Lean certificates"]
  N -. "notes" .-> V["Next version of the checklist,<br/>between two runs"]
  V -.-> L
  A -- "settled" --> K["Desk: the owner reads<br/>and says yes or no"]
  A -- "findings, and small<br/>repairs of its own" --> M
  K -- yes --> O["Online"]
  K -- "no, with a reason" --> G
```

**How they tell each other things.** Nobody passes on an opinion, only files. So each reader is fresh, and a session that ends loses nothing.

| From | To | Through | Not told |
|---|---|---|---|
| the one who leads | each pass | the brief, the ID, the working tree | what the leader thinks of the text |
| the first reader, who is asked about the conception | the lift | its list of what is weak, as places to look at | whether the leader agrees |
| the designers | the lift | one chosen design, as a recommendation. Once it stands, the lift reads the reference pages | |
| lift and spark | the check | the changed files, and the questions without their answers | the reasons for a change |
| the check | the writer | numbered findings, and `STANDS` | |
| every pass | the next session | `library/quality/<id>.yaml` | |
| a finished text | the next version | notes in the same file | |
| Opus | Astra | the record: without a lift and a later spark a text is not offered | that we think it is right |
| Astra | the writer | a review on the pull request, answered there. Small repairs on `codex/revise-pr-<number>`, each read by Opus ([how](../agents/astra-reviews.md#repairs-that-astra-makes-itself)) | |
| Opus and Astra | the owner | the Desk | which page our readers put lowest, until the owner has judged |

## Words

- **Floor**: what every text has. Nobody argues whether an item of the floor applies; if it has a `where`, the text either has such a thing or not.
- **Palette**: ideas that have worked. Nobody has to use one.
- **Lift**: the second pass. We do not say "raise" for it, because `raised:` in the front matter already means the form of 27 December 2026.
- **Design**: the conception of a text, before its sentences. An edit does not change it.
- **Spark**: the one thing that could stand on no other page.
- **Slip** and **short**: a slip is mended in minutes. Short means that the text needs a new thought.
- **Reference**: a text against which others are held.
- **Gate**: a question that must be answered with yes before the next step.
- **Training**, **validation**, **inference**: making the method, testing it on texts that it has not seen, using it.

## Each text finds its narrative in its own mathematics

Nobody tells a writer which form a page should have, how often a form may be used, or which forms others have used (the owner, 2 January 2027: each reading picks its narrative "in its own terms"). A number of that kind is soon met exactly, and then it is a rule of taste with nothing behind it. So begin with the mathematics:

1. What has to become obvious, so that the theorem is no surprise any more? Say it in one sentence, without a story.
2. What could a reader see, do or try so that exactly this happens to them? Often it is a picture, a calculation, an object, a mistake or a plain question, with no story at all.
3. Only now choose the form, and write down **in one sentence why this idea needs it**.

**The test.** Take the frame away: the people, the scene, the contest, the machine. If no step of the argument gets harder to find or to believe, the frame goes. Then put another theorem in its place. If the frame fits that one as well, it is decoration, and it goes too.

The pages that we call references, and the places under `seen` in the checklist, show how good a thing can be. They do not show what it should look like.

Whether pages have grown alike can only be seen from outside. A reader who gets a whole batch says so afterwards ([loops.md](loops.md#validation-does-the-method-work-without-its-makers)), and then each of the pages is put to the test above. What this reader found is not passed on to writers.

## Two tests, because one is not enough

**1. The floor**, in [checklist.yaml](checklist.yaml). It finds what is missing and says what to do. It does not say how good a text is, and the number of its gaps is not a mark. In the trial a draft and its lifted version had nearly the same number of gaps, while blind readers preferred the lifted one every time.

**2. The blind comparison**, by [compare.md](briefs/compare.md). A reader gets two texts and does not know where they come from. Whoever prepares the two takes out the front matter, the IDs, the dates and the comments, and gives the folders names that say nothing. The same reader then says what keeps the better one from being the best there is. Use it only where the answer is open ([when to compare](loops.md#when-to-compare)), and so not for old against new:

- *two new versions*, of two rounds or two designs.
- *text against reference*, to see where a text stands. For now the reference is `dev.prob.chance.one-coin.three-friends`. This choice is the writer's, and the owner has not judged it. Better than the old version is not yet good enough.
- *text against the best exposition that one can find elsewhere*. Copy it for this purpose only, and never into the repository.

## The record

`library/quality/<id of the reading>.yaml` says which passes a text has had, by whom, with which version of the checklist, and in which state of the text. Nobody writes it by hand:

```sh
python3 tools/quality.py note <id> lift --by "Opus 5.6" --says "what is different for the reader now"
python3 tools/quality.py status dev.nt.squares        # what each text has, and what comes next
python3 tools/quality.py files <id>                   # the files that belong to a text
python3 tools/quality.py                              # checks the checklist and all records
```

`note` is the last thing that a pass does, after its last edit. If a run stops halfway, `status` shows where to go on. If a text changes after its check, `status` asks for a new one. A new certificate does not count as a change. The record says what was done and not that the text is good.

## To take one text through all passes

One session leads, and gives each pass to a fresh subagent. It hands over the brief, the ID, the working tree and the place (`python3 tools/quality.py place <id>`), and nothing of its own opinion.

1. Ask the last question of the lift: would this be the best page on its question if every sentence were perfect? A fresh reader answers it. If not, or if many other texts rest on it, begin with the design.
2. Lift, with the exercises and a problem picked or made ([questions.md](questions.md)). Then look at the page yourself. Commit.
3. Spark. Commit.
4. Check. The fresh reader solves first, then reads, then says whether the page stands. If it says `again`, go back to step 1 once, with what it named. `yes` is about the conception, so single places may still block: they are mended first, and only then is the check entered. If it says `yes`, the leading session works in its findings, or has somebody do it, and the things that it says keep the page from being the best, where you agree. What comes in has to earn its place, and what it makes needless goes.
5. Somebody who wrote none of the corrections reads them, each in its place on the page. If one of them changed the argument, the opening or the end, let the page be checked again. Then `note … check --stands yes`, and commit.
6. Note what other texts can learn from this one, as the next section but one says. Commit.
7. Open the pull request as [library/developments/README.md](../../library/developments/README.md) says, with the claims that are new. New mathematics means `mathematics-changed: yes`.

Texts that share no file can go side by side. Two agents that use one server for the site must start it again after changes, because it reads the texts when it starts.

In the trial an older reading of 2,000 to 2,500 words took:

| Pass | Tokens of the subagent | Minutes |
|---|---|---|
| Audit, from the source | 90,000 to 120,000 | 1 to 2 |
| Lift | about 200,000 | 7 to 12 |
| Spark | 135,000 to 160,000 | 4 to 6 |
| Check | about 190,000 | 4 |
| Blind comparison, only where the answer is open | 90,000 to 130,000 | 1 to 2 |
| Design: expositions and three designs | about 560,000 in all | 5, side by side |
| Lift from a new design, with new tools | about 315,000 | 16 |

In test 1 a whole page took 984,000 tokens of subagents without a design and 1,462,000 with one, exercises and a problem included, and 28 to 83 minutes from the claim to the end.

The corrections, a second look at them and the work of the leading session come on top.

## To audit what exists

An audit ([audit.md](briefs/audit.md)) changes nothing and costs about a fifth of a lift, a spark and a check together. It is useful only if it decides what is done next, so do not audit everything first. Take one inquiry at a time, in the order in which readers meet them:

1. Audit each text and enter it: `python3 tools/quality.py note <id> audit --by … --says … --verdicts audit.yaml`.
2. Texts with a `short` get a lift, those with a gap in `pull`, `one-thing` or `why` first. Texts that only have slips get these mended, and then a spark if somebody has a reason to expect one.
3. Read the audits of one inquiry side by side. What is short in many of them is a fault of our way of writing, and belongs in the brief for the draft.

## What one text teaches the others

What works on one page goes into the next version of the checklist (the owner, 1 January 2027: "a resounding yes"). So a text is not finished before its leading session has written down what it taught. `status` asks for it after the check.

```sh
python3 tools/quality.py learned <id> worked --about new --seen-by reader --by "Opus 5.6" --says "…"
python3 tools/quality.py learned <id> failed --about lift --seen-by writer --by "Opus 5.6" --says "…"
python3 tools/quality.py learned <id> nothing --by "Opus 5.6" --says "why nothing"
```

- **worked** is an idea that carried the text and could carry another one. **failed** is a rule, a brief or an idea of ours that misled, cost much for little, or let a fault through. The failures are worth as much.
- `--about` names an item of the checklist, a brief, or `new`.
- `--seen-by` says who noticed it: the **writer** (anybody who worked on the text), a **reader** who did not know where it came from or who checked it, or the **owner**.
- One to three notes, each one or two sentences: what it did for the reader, at which place, and when it would not work. Praise teaches nothing. `nothing` is a good answer.

The notes stand in the record of the text, so sessions that work side by side do not touch the same file. **A session that raises texts never changes the checklist or the briefs.** It writes a note.

**Who decides, and when.** One session, which raises no text at the time, makes the next version. It does so between two runs, or between two tests, and never while a run is going ([loops.md](loops.md)). Only a fault that brings false sentences is mended at once. `python3 tools/quality.py lessons origin/<branch> …` shows all notes that wait, also those on branches that are not merged. It opens the place in the text before it believes a note. Then:

| A note becomes | if |
|---|---|
| an idea in the **palette** | a reader or the owner saw that it worked, in one text, and it could work in another subject |
| a change in a **brief** or in `see` | the same fault or the same waste was noted in two texts |
| an item of the **floor** | its absence hurt at least three texts in two subjects, and a reader or the owner saw it. The owner is told before it binds every text |
| out of the floor or the palette | it misled in two texts, or ten new notes later nobody has used it |
| nothing | otherwise. It goes on waiting, or is turned down with a reason |

`python3 tools/quality.py decide <id>#<number> … --became "3: palette, case-zero"` enters each decision in `decisions.yaml`, also "no, because …". What only the writer saw stays a note until somebody else has seen it too.

## How the checklist changes

Every text moves something along a line from the particular to the universal:

- A **spark** stands in one text. If the idea could help other texts, it enters the **palette**, where it obliges nobody.
- If readers miss an idea of the palette wherever it is absent, it enters the **floor**. The floor has at most twenty items. Beyond that, one has to go for one to come.
- An item of the floor that every text meets, or that auditors read in different ways, is sharpened or goes.
- A kind of fault that a later reader finds again and again, Astra, a beginner or an editor, goes into the item or the brief that should have caught it.

A change of meaning raises `version` by one, and the item gets this number as its `since`. Its `id` stays. A text that was checked with an older version needs only the items that are newer, and `status` names them. Better wording alone raises nothing. Each version gets an entry below, with the evidence for it.

## Versions

**7, 2 January 2027.** The floor is unchanged. Version 6 had met a repetition among our pages with a quota for one form. The owner feared that the quota would be met exactly, while each reading should find its narrative on its own terms. They are right: a quota also puts the form into the head of everybody who reads it. So it is gone, with every other sentence that steered towards a form or away from it. Instead a writer says why the idea needs its form, and the check tries to take the form away. Two ideas of the palette that had kept the clothes of their first page now say only what they do. The owner has read the three pages of test 1 and would put all three online, so nothing else changes.

**6, 2 January 2027.** It comes from test 1: three pages, made by three sessions that had only the documents. No item of the floor is new, and no page has to be checked again.

- *Place.* The owner asked whether the path of a reader informs how texts and exercises are made. It hardly did. `quality.py place <id>` now says what every reader has read before a page and what later readings take from it, and the briefs ask for it. Use what came, deliver what follows.
- *Does our check find what is false?* Three false sentences were hidden in a copy of each page, and fresh readers found all nine. They were lost conditions, "never" and "only if", the kinds that we know. So this says little about faults of other kinds. And each reader also found things in the finished page that the first check had passed, among them a question with a second right answer. One check does not find everything.
- *Astra* makes small repairs itself, and Opus reads each of them (the owner, 2 January 2027). Whether our check goes on looking for false sentences is decided when its list and Astra's, for the same three pages, lie side by side.
- *Gaps in our documents*, each found by a session that had to guess: who reads the reference pages and when, what "stands" means while single places block, who works in the corrections, what the lift is told. They are closed above, in the briefs and in [questions.md](questions.md).
- *Something deleted that something else still used.* A figure, a margin note and an example shared by two tools went in this way, in two of the three texts. The brief for the lift names the three places to look. `quality.py note` refuses a page with a mark whose note is gone.
- *What to watch.* The three pages resemble each other in their form, which nobody had asked for. Version 7 says what follows.

**5, 2 January 2027.** The owner decided that whoever makes a text also picks or makes its exercises and problems, so `ladder` left the trial and is the twentieth item of the floor. The owner also doubted that comparing old and new is worth its price. The record agreed: the new version had won every time. So the comparison is gone from inference, and the check asks its one useful question. The check begins by solving the exercises without seeing the answers.

**4, 2 January 2027.** The floor is unchanged. The owner decided that exercises need no hints and that problems never have them. So [questions.md](questions.md) no longer asks for help that fades, and `ladder`, still on trial, asks that each exercise leaves more to decide. Whoever raises a text takes its hints out, and `tools/lint_readings.py` names those that are left.

**3, 1 January 2027.** The floor is unchanged. The owner had asked what each kind of question is for, and had said that nothing can replace hard problems. [questions.md](questions.md), designed by another session, answers the first. `why` now says how to look: with all folds closed. The page on the sums of two squares had passed its check although the proof of one theorem and the bound of the last column stood only in folds. `ladder`, exercises with less and less help, is **on trial**: it holds for the texts of the three tests only, and the owner judges it there. New are also the two loops ([loops.md](loops.md)) and the recorded comparison.

**2, 1 January 2027.** The floor is unchanged, so nothing that was checked with version 1 has to be checked again. New are the design, the comparison with the best that exists elsewhere, the severe question at its end, and five ideas in the palette. It comes from a second round on `dev.nt.squares.next.fifteen-steps`, after the owner had called its first lift superior but not ne plus ultra.

- *Why the first round fell short.* The text then met nearly all of the floor. But its two theorems were proved by two standard methods that had nothing to do with each other, and no item of the floor asks for that. Editing had improved every part and left the plan as it was.
- *What the second round did.* One session looked for the best expositions, and three designed the page from nothing. Two of the three found, without knowing of each other, a proof of three lines in place of the Chinese remainder theorem. It also says how far out the long gaps lie, which the old page could only quote.
- *Is the result better?* Two blind readers preferred it to the first lift (84 and 82 per cent), one to the best essay on the same question that we could take from the web (93), and one called it about equal to the reference (66, and the first round had 66 as well). All judges were Opus 5.6. The owner has not judged it yet. Until they have, the new page is only in pull request 3826, and the working branch still holds the older one.
- *What the severe question brought.* The reader who preferred the page named eight things that kept it from being the best. Most of them were right, and the last section was written anew because of them, without the page growing.
- *What broke.* The check found one false caption and eleven smaller points, and the reading of the corrections two more false sentences. So the second reading is not a formality.
- *What we do not know.* This is one text. Whether a design is worth its price for every text is open, and so is whether one or two designs would do. Write down what you see.

**1, 1 January 2027.** Made from what the second pass changed in the 37 readings of the night before (pull requests 3775, 3776, 3778, 3779), and from 394 findings of Astra on 36 of them. The trial:

- *Does a lift help?* Six blind comparisons, four of last night's readings and two older ones that were lifted and sparked for the trial. The later version won all six, with 80 to 88 per cent certainty. All judges were Opus 5.6, like the writers, so this needs human readers too. The owner compared one pair, the sums of two squares, and not blindly: "Superior in all respects. Not too long. Superior does not mean ne plus ultra."
- *Is an audit reliable?* Two pairs of auditors worked on the same text without knowing of each other. They agreed on 18 of 18 and on 15 of 18 verdicts, and both pairs named the same best change.
- *Does the floor find real gaps?* A reading about the Gibbs phenomenon never used this name. A page asked a question to which its tool opened on the answer.
- *What was changed?* At first there was only `meets` and `short`, and every text came out short in about ten items, good ones too. So `slip` was added. With it a lifted text had no `short` left at its check.
- *Against the reference* an older reading lost clearly (85 per cent), and after lift and spark it was about equal to it (66 per cent).
- *What the passes broke:* the check of the two readings found one false sentence and twelve places that mislead or do not work, two of them older than the lift. The false sentence, a takeaway, had lost a condition of its theorem. This is the commonest fault in Astra's findings as well, and the item `copies` comes from it.
- *Length.* Both texts grew, one from 2,400 to 3,600 words, and the blind readers found both heavier towards the end. The owner did not find the one on squares too long. So the brief for the lift has no limit any more, and only asks that each part earns its place. The owner has not judged the longer one.
