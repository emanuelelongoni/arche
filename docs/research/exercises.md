<!-- STATE
Report session for ticket #13 (exercises).
History: a first session on Fable 5.2 started 30 November 2026, 17:51 UTC, wrote the plan, launched a sweep (wf_eefaa8cf-950) and was stopped after about 35 minutes at the owner's direction; its notes were lost. Second session (Opus 5.5) from about 18:25 UTC.
Done: sweep batch 1 (wf_e70e1561-82a) and batch 2 (wf_dd46fbf2-f49), 8 agents, no failures; raw notes are in this file's history (commits "sweep batch 1 notes", "sweep batch 2 notes"). First draft written (this version).
Done: completeness critic (ordinary subagent); its inconsistencies corrected in the body.
Done: follow-up reader (ordinary subagent): Sangwin and Jones 2017 and the Kinnear preprint read in full, Ericson 2018 through the dissertation; folded in.
Done: two gap strands (workflow wf_be516b8e-a17), folded in as F15 to F17.
Done: summary rewritten for F1 to F17 (554 words).
Running: the attack, four separate agents (workflow wf_9aa713bb-e1b): findings F1-F6; findings F7-F17; summary, verdicts and criteria; source labels and mathematics.
Next: answer every objection in section 7 and correct the body; one re-check agent; final commit.
-->

# Exercises report

Design question, ticket #13: how are effective exercises made at every level of difficulty, starting with forms that need no judging of written work?

## Summary for the owner

**What was done.** Eleven agents read the research on exercise forms a machine can mark and forms the learner marks (about 135 sources cited, about 25 read in full), and four others attacked the draft (section 7). Almost no study was of adults studying for its own sake, and almost none went beyond a first proof course.

**Findings, and what each means for Archē.**

1. *Machine-marked items score above producing, and a success on them is weaker evidence of producing* (F1; H22, P2). Record the form of each entry; recognising and following can be filled by machine, "can prove" cannot.
2. *Ordering prewritten proof lines was not detectably worse than writing for beginners, and not shown to add to reading* (F2; H12, H20). It took a quarter of the time in the one proof study, but saved no time in a multi-site programming trial. Use it as a cheap check after reading.
3. *For prose facts, wrong options and false statements that learners choose are partly learned; showing the right answer removes most of this* (F3, F4; Q119, Q147). Show it after every choice item. Untested for mathematical statements; one wrong choice is weak evidence of a false belief.
4. *Classification and matching have no controlled support at proof level* (F5; H1, H3, H16): in one undergraduate trial they helped only combined with building and explaining. One non-randomised lead (abstract only) found that proof-validation practice raised proof writing.
5. *No study isolates whether response time adds anything to a mastery rule* (F6; Q91). Very fast answers flag guessing; do not gate mastery on speed without evidence.
6. *Generating examples did not beat reading or classifying in two randomised tests* (F7; H7). A checked example shows one object found.
7. *A proof assistant certifies a closed goal, not the idea, and no controlled study shows better paper proofs* (F9; H20, P8, Q98). Pair any formal item with the step in words.
8. *Self-explanation training improved reading of proofs in controlled studies from one group* (F10; H19, P3). Teach it once, early.
9. *Hints and self-marks are weak evidence about the learner* (F11, F12; H22, Q90, Q118); that a re-asked item is weaker than a new one is our inference (F14).
10. *Any key, generated or hand-made, needs a computed or formal check where one exists; distractors need a person* (F13; P3, P4, Q71). A new item's difficulty needs at least 100 learners to calibrate, so stated confidence will be wide for years.
11. *For adults in online courses, doing items goes with learning far more than reading (observational)* (F15; H19, P2). In one randomised test with undergraduates, practice matched a lecture in under half the time and learners did not see its benefit. Spend sittings mostly on items.
12. *Comparing methods, and trying before being taught, help some learners and harm others* (F16; H3, H18). Compare after one method is known; follow any attempt at a theorem with its full proof.
13. *Defining, conjecturing, posing and "illuminates" have no measured learning at university level* (F17; H1, H7). For choosing a technique, one confounded study of seven students favours naming techniques and prompting the choice.

**Confidence.** Moderate on what each form can measure and on patterns in undergraduates. Low on how well any form teaches proof-level mathematics. None on self-directed adults beyond F15's observations.

**What stays unknown.** Whether any machine-marked form teaches proving beyond a first course; whether any tracks one adult's understanding against an outside criterion (Q108); how to measure unprompted choice of a technique (Q69, Q88).

**Ideas not considered before.** Tables asking for an example for each combination of a theorem's hypotheses show which are needed, though their keys need review. Propositional natural-deduction problems can be generated with guaranteed solutions, tagged by the rules they need. Two valid-looking proofs, one leaving a hypothesis implicit, expose it when compared. A rule counting confusions with near neighbours may serve mastery better than accuracy alone.

## Contents

1. What this report is, and how to read it
2. The ladder of forms
3. Findings
4. What the evidence suggests for a design
5. The case study's questions
6. What was left out, and follow-ups
7. Objections and answers
8. Sources and how they were read
9. How the report was made

## 1. What this report is, and how to read it

### 1.1 Scope

This is a design question, not a field survey. It asks which exercise forms exist, in order of how much judging each needs, what each can and cannot measure of understanding as H1 and H3 define it, and what is known about how well each teaches. Judging written proofs is ticket #12; this report says only what the forms below it cannot reach. Learner models and what a profile may claim belong to field G (#20); this report touches them only where an exercise form decides what evidence exists.

"Measure" here means: what a correct answer is evidence of, and how good that evidence is. "Teach" means: whether doing the exercise improves a later test of the target skill, against a fair comparison. The two are kept apart throughout. A form can teach well and measure badly, or the reverse.

### 1.2 Labels

- **H1–H27** are the vision statement's hypotheses. H1 has three senses, written H1(i) fluency in language and concepts, H1(ii) seeing what it uses and illuminates and what uses and illuminates it, H1(iii) knowing it apart from its near neighbours.
- **P1–P9** are the proposals not yet ruled on, numbered as the case study numbers them: P1 no points or streaks; P2 the profile drawn from ordinary work; P3 no live AI in an ordinary sitting; P4 three content states; P5 one unit, one kind, exercises attached; P6 checkable reasons; P7 hours kept out of view; P8 Archē's own Lean; P9 gaps set build order.
- **Q01–Q165** are the case study's questions. **F1–F17** are this report's findings.
- **"Stored key"** means the answer is compared with a key written when the item was made. **"Computed check"** means a program tests the answer (computer algebra, random evaluation, a property test, an ordering graph). **"Formal checker"** means a proof assistant or a step-checking logic tutor.
- Source keys in square brackets (for example [Poulsen2023]) refer to section 8.

### 1.3 How evidence is graded

Each claim carries a tag in square brackets after it.

- Kind: **C** controlled study (the researchers assigned conditions; "C, quasi" when they assigned intact groups such as sections or successive cohorts, which is weaker); a comparison in which learners chose their own condition is **O**; **O** observation (correlations, logs, surveys, interviews, course reports); **T** expert testimony (a designer's or teacher's account, a narrative review); **I** this report's own inference.
- Who was studied: school pupils; undergraduates, with the course named where it matters; mathematicians; or "other:" with the population named exactly (for example "other: adult crowdworkers").
- Then the hypotheses and proposals it bears on, and the source keys.

Section 8 labels every source by how it was actually read: read in full; read in part (the sections read are recorded in the agents' notes, in this file's history, not repeated here); abstract only; search snippet only; summary only (fetch tool); or known only from another source's account. "From memory, not checked" marks anything an agent stated without a source in hand. No finding rests on such a statement alone, but three citation details are unverified: the population of Butler2010, the authors and journal of SamaniPan2021, and the year of Scheines1994.

## 2. The ladder of forms

The rungs are ordered by how much judging they need. Rungs 0 to 2 need no human and no live AI when the learner acts (P3): everything is written when the item is made. Rung 3 needs only the learner. Rung 4 needs a judge, and is ticket #12's.

| rung | form | how it is marked | what a right answer can be evidence of | what it cannot show | how well it teaches (best evidence) |
|---|---|---|---|---|---|
| 0 | Choose one; true/false; select all (multiple true-false) | stored key | Recognising a true statement among near neighbours, H1(iii), if the wrong options are plausible | Producing a statement or proof; the hard direction of a technique; a single learner's false belief (F1, F4) | For verbal facts, about as good as short answers on average, worse where they differ; wrong options and false statements are partly learned unless the right answer is shown (F3) [C; undergraduates; prose] |
| 0 | Does this proof prove this theorem (converse, contrapositive)? Which implications among these conditions hold? | stored key | Telling a theorem from its converse; which hypotheses are needed, H1(iii) | Why; producing the counterexample (F17) | Used only in small teacher-led teaching experiments (F17) |
| 0 | Compare two proofs or methods: which step uses which hypothesis, which is shorter | stored key on sub-questions | Seeing where two proofs differ, H1(iii), H3 | Carrying out either | School algebra: helps once one method is known, harms novices (F16) |
| 0 | Which technique does this claim need? | stored key | Naming a technique for a stated claim, H3 | Choosing it unprompted, since the item names the choice (F17) | Mixed practice improves later solving of mixed problems in school pupils (F5); naming techniques and prompting choice: one tiny controlled study (F17) |
| 0 | Match, classify, sort into given categories | stored key | Telling structures apart; naming the technique a claim needs, H1(iii), H3 | Producing; individual expertise from free sorts (F5) | Modest in school pupils; alone, worse than ordinary problems in undergraduate chemistry (F5) |
| 0 | Order scrambled lines of a program or proof (Parsons problems, Proof Blocks), with or without distractor lines | dependency graph (any order consistent with the author's graph) | Recognising a valid structure for a given proof; a technique's skeleton | Choosing the method; finding the key step; writing (F1, F2) | Not detectably worse than writing for beginners, often in less time; not shown to beat reading (F2) [C; undergraduates] |
| 0 | Find the first wrong line; is this a proof of this statement? | stored key | Detecting gaps and wrong warrants, H1(iii) | Whether the reason is right; subtle cases, where experts split on the key (F1) | One non-randomised study at proof level (F5, abstract only); erroneous calculations in school mathematics: a delayed benefit (F10) |
| 0 | Proof-comprehension items: which hypothesis is used where, what a step yields, what the method is | stored key | Following a given proof; H1(i)–(ii) for that proof; naming its method (H3) | Writing it; seeing it unprompted (F1) | No study as practice; used as an outcome measure (F10) |
| 1 | Typed expression, set, number | computed check (computer algebra, random evaluation) | The final answer in any equivalent form | The method; whether the answer was hunted by retries (F8) | About as good as paper homework in procedural courses (F8) [C; undergraduates] |
| 1 | Give an object with P but not Q; which statements does this object refute | computed property check; stored key | That the learner can find one such object, H1(iii) | How it was found; the breadth of the learner's examples; properties not decidable for the allowed input (F7) | Null in both randomised tests: against reading worked examples (proof outcome), against classifying (F7) |
| 1 | Convert one representation to another (English to a formula of logic, set notation to a diagram) | computed check when the target is formal | Fluency in the language, H1(i) | A diagram or prose target without a judge (F5) | No learning study at proof level (F5) |
| 1 | Faded or completion example; verify a proposed step; give the first step | stored key or computed check on the gap | The removed step; in school tasks, first-step tests track expertise (F10) | The proof as a whole, unless the gap is the load-bearing step (F10) | Fading helps beginners; gaps in proof examples hurt in one study (F10) |
| 2 | Proof in a proof assistant (Lean, Rocq), in a controlled natural language (Waterproof, Diproche), by clicking (D∃∀duction, Edukera), or in a logic tutor | formal checker | That a stated goal was closed under given definitions and automation | By which idea; whether by guessing; whether the learner can write it on paper (F9) | No controlled study with paper proofs; transfer can fail in course reports (F9) |
| any | Attempt a problem or theorem before being taught | unmarked, or as its rung | Readiness, at best | Learning; most attempts fail by design (F16) | Small benefit if full instruction follows; reverses with more prior knowledge (F16) |
| 3 | Recall then compare with a key; self-grade against criteria; self-explain while reading | the learner | The learner's own judgement; with training, better reading of proofs (F10, F12) | Anything about the mathematics on its own (F12) | Self-explanation training: controlled, proof comprehension (F10); self-grading: modest (F12) |
| 4 | Write a proof; explain; free sort; draw a concept map; define; conjecture; pose a problem | a judge | Production, adaptation, unprompted choice | (ticket #12) | (ticket #12) |

**H1 against the rungs.** For a statement or a proof, rungs 0 and 1 reach H1(i) at the level of recognising and following, and H1(iii) where the item offers the near neighbour or, at rung 1, asks the learner to produce an object that separates them. They reach H1(ii) only as "which hypothesis is used where" for a given proof. For a technique (H3), rung 0 reaches naming it in a shown proof and sorting claims into "follows by it" and "false". Choosing a technique unprompted is reached by unlabelled mixed items with a computed check where the technique yields a computable answer (F5), and by an unlabelled rung-2 item, which cannot show which technique was used (Q98); for techniques whose product is a written proof it needs rung 4 (Q68, Q69, Q88). "Illuminates", the second half of H1(ii), is reached by no form found at any rung (F17).

## 3. Findings

### F1. Machine-marked items score above producing, and a success on them is weaker evidence of producing

When the pieces of an answer are offered, learners score higher than when they must produce it. How closely the two track each other is less clear: the correlations found are moderate (about .55 to .65) but are not corrected for the low reliability of short subscales, and one study found choice and constructed formats correlating about .75 to .79, which its authors read as the same skill measured with partial guessing.

- Proof-ordering items on a discrete-mathematics course were easier than written proofs (difficulty −0.68 against 0.64, p = .003; the authors call them "slightly easier"; the items were not matched by topic or exam) and discriminated about as well (p = .40); the average scores correlated 0.65 with written proofs and 0.75 with the course's other items (the intervals overlap, so which is closer is not settled). One student wrote: "a lot of proof block questions that I would have no clue how to do as a written proof but I got full credit on them through simple process of elimination." The authors conclude the skills assessed are "not dissimilar" and that they are "not yet able to comment on the usefulness of Proof Blocks problems for learning to write proofs." [O; undergraduates (CS discrete mathematics, 325); H22, P2; Poulsen2021]
- A validated multiple-choice test of proof comprehension, given in a UK real-analysis course, had low reliability there (Cronbach's α .53 for 12 items, against above .7 in the US) and a mean of 4.19 of 12; a 7-item subset (α .61) correlated r = .55 with the course grade, a mix of coursework and examination, not a measure of producing proofs (134 students). [O; undergraduates (143); H22; Davies2020] A structural model of 153 students found comprehension with validation, and construction, "highly related" but "separate skills." [O; undergraduates; abstract only; Neuhaus2025] The scouting report dropped a similar claim because it reportedly failed to replicate in a large sample that could not be found again; the point is unresolved.
- For the same prose content, choice formats score higher than short answers (.83 against .72 at practice; 61.0% against 47.2% on a final test). [C; undergraduates; other: mostly medical students; SmithKarpicke2014, vanWijk2024] On 40 paired algebra items for 116 university foundation-programme students, choice items scored 75.7% against 64.7% for constructed answers (ηp² = .47), and the gap was larger for the inverse direction of reversible processes (13.5 points for factorising and solving, against 8.4 for expanding and evaluating; p = .009); 74.1% of students scored higher on choice than on constructed inverse items. The authors infer that options are checked by the direct method, and conclude that "reversible mathematical processes should be assessed using CR or other open-ended item formats." One cohort, one test, no process data. [O, within-subjects comparison of formats; other: university foundation-programme students; SangwinJones2017]
- Scrambled lines carry cues: the author of a study with students past a second programming course judged that hard items "could be nearly entirely solved simply by focusing on data flow," like "edge pieces in a jigsaw puzzle"; no count of students doing so is given. [T; undergraduates; Weinman2022] A colleague of the authors of a STACK proof quiz noted that a test-wise student could find one key because it was "merely the first time the word bounded is used" [T; BickertonSangwin2020]; the authors observed that "in many cases students had the correct answer but gave incorrect reasoning or vice versa." [O; undergraduates (344 first-year responses); BickertonSangwin2020]
- Undergraduates judging whether a short argument is a proof were above chance on clear errors but at chance on logical-chain errors and below chance on structural errors; correct verdicts often came with wrong reasons. [O; undergraduates (66); Sommerhoff2016] Research mathematicians split 7 to 5, 5 to 7 and 6 to 6 on three of six short purported proofs. [O; mathematicians (12) and undergraduates (18); InglisAlcock2012]

**What it means.** A correct answer on rungs 0 and 1 is evidence that the learner recognised or followed, and it is weaker evidence of producing than a correct production. The profile should record the form of the evidence with the entry, as the case study's facets already separate "follow" from "produce" (Q142), and should not let machine-marked successes alone fill "produce." The key of a "is this a proof?" item on a subtle argument needs a human check (P4), since experts disagree. [I; H1, H3, H20, H22, P2, P4]

**Against a hypothesis.** P2, and the stated confidence of H22: a profile drawn from machine-marked ordinary work can fill recognising and following, but it must tag the form of the evidence and cannot by itself fill "produce".

### F2. Ordering prewritten proof lines was not detectably worse than writing them for beginners, often took less time, and was not shown to add to reading

Every learning study of scrambled-line tasks is of beginners: first or second programming courses, or a first discrete-mathematics course. The table gives each controlled study found, as the ticket asks.

| study | design | who | learning measured? | result |
|---|---|---|---|---|
| Poulsen2023 (Proof Blocks vs writing) | randomised, 3 arms, after reading notes on induction; 332 analysed of 451 | undergraduates (CS discrete mathematics) | yes: two written induction proofs, one week later, the same two theorems as pre-test and practice | gains 35.0, 32.4, 33.4 of 100; no difference (χ² = 0.54, p = .76); 11.1 against 43.4 minutes. No reading-only arm; "possibility that the student learning happened entirely from reading" [read in full] |
| PoulsenDistractors (Proof Blocks with misconception distractors) | randomised, 3 arms incl. off-topic Proof Blocks control; 201 analysed | same course | yes: written proofs, one week | gains 25.7 (off-topic), 32.0, 35.0; against control +5.4 (p = .35) and +9.0 (p = .11); distractors doubled time (19.3 against 10.5 min). "A significant amount ... happens from the reading"; underpowered, and the scouting report notes a floor on the test [read in full] |
| Poulsen2024 (reading vs Proof Blocks) | randomised, 3 arms | same course (presumed) | yes | "only Proof Blocks had the smallest learning gains"; reading plus Proof Blocks "marginally better" than reading alone; the author's dissertation abstract adds that students "who write proofs from scratch also learn no more than students just reading the book chapter" [abstract only] |
| ITiCSE2023 (Parsons vs writing, multi-site) | randomised, about 369, 50–70 min | undergraduates (intro Python, 8 sites) | yes: write-code post-test, immediate | 107/400 against 111/400 (p = .60); practice time 1783 s against 1600 s (p = .58), so the time saving did not replicate; post-test near floor [read in part] |
| ITiCSE2023 (distractors) | randomised, 361, 5 sites | same | yes, immediate | 67% against 62% (p = .56) in one subgroup and 76% against 69% (p = .45) in the other; fewer syntax errors with distractors (p = .03, .003) [read in part] |
| Ericson2017 | randomised; Parsons vs fixing vs writing | undergraduates (Python) | yes, pre/post incl. writing | "same learning gains" at about 70% of the time [known only from others' accounts] |
| Ericson2018 | randomised, 4 arms incl. off-task Parsons control; 100 analysed of 126 who returned | undergraduates (CS1) | yes: composite of choice, fix, Parsons and one write-code item; immediate, and isomorphic test a week later | both Parsons arms faster (p = .025); no difference between conditions after correction; only the adaptive arm beat the off-task control (p = .008); the write-code pre-test item near ceiling (8.7–9.4 of 10); the author: "at least part of the learning gain ... was due to repeated practice on the same problems" [read in part, from the author's dissertation chapter on the study] |
| Weinman2021 (faded Parsons) | partly randomised; 43–50 analysed of 237 | undergraduates (CS1) | yes: later writing exercises, about a week | pattern acquisition 43.3% against 33.7% (p < .01); general code writing 27.7% against 28.7% [read in part] |
| Hou2022, Hou2023 (Parsons as optional help inside writing) | randomised; 81 and 89 | undergraduates (second Python course) | yes, immediate | faster practice (19.4 against 23.9 min); post-test higher but not significantly (15.15 against 11.51 of 40, p = .35); Hou2022 found no gain in either arm [read in part; read in full] |
| Smith2024 (distractors) | randomised | undergraduates (CS1) | yes, immediate and one week | +11 points immediate (significant), +10 at one week (not significant); test content not seen [abstract only] |
| Harms2016 (distractors) | controlled | school pupils (about 10–15) | transfer to Parsons puzzles only | no transfer difference (p = .16); +14% time, −26% success [abstract and slides] |
| Tithi2025 (guided Parsons for logic proofs) | two conditions, completers only, 76 | undergraduates (discrete mathematics) | yes: in-tutor proofs | post-test 70.4 against 72.6 (p = .46); rule accuracy better (p = .003); twice the training time [read in part] |
| Haynes2021, HaynesMagyar2022 | within-subjects; 95 in 2022 | undergraduates | no: efficiency and cognitive load on the task only | faster than writing "but not when the solution to the Parsons problem was unusual"; 77% later used the unusual solution when writing [abstract only] |
| Zhi2019 | classroom; randomisation not seen | undergraduates (CS0, blocks) | later assignments only | half the time, "no evidence ... performed worse" [abstract only] |

[C; undergraduates (first courses); H12, H16, H20, P3; sources as in the table]

A systematic review counts "only two randomized controlled studies" comparing Parsons with writing before 2022, both with Python undergraduates, and reports one study in which Parsons helped novices while fixing and writing code "were more beneficial for more advanced students." [T; ITiCSE2022review] One lead in a ticket venue was not followed: Morrison et al. 2016, subgoals in Parsons problems (SIGCSE). The strand searched SIGCSE, ICER, ITiCSE and Koli Calling papers; no paper from ACM Transactions on Computing Education was found or recorded, so whether that journal was covered is not shown.

**What it means.** For a beginner, ordering the lines of a stored proof after reading it is a cheap, machine-markable check that did no detectable harm to later writing, on near, one-week tests of the same theorems; it took a quarter of the time of writing in the one proof study, but the time saving was smaller in two programming studies and absent in the multi-site trial. It was not shown to add to reading. Archē's audience starts after the computational courses (H12) and is meant to stay for years; the hint of expertise reversal (help for beginners, less benefit than writing for more advanced students, in one study known through a review) argues against making it a main exercise past the first course. Paired distractors built from known errors are the variant with any positive signal, and they double the time. [I, built on C; H12, H16, H20]

**Gaps.** No study tested transfer to new theorems, a delay over a week, proofs beyond induction or propositional logic, or adults.

### F3. For verbal material, choosing and producing teach about equally on average, and producing does better where they differ; without the right answer shown, wrong options and false statements are partly learned

- Practising with multiple choice gave large gains over no practice for prose facts a week later (d = 1.24), and differed little from short-answer practice in three of four experiments; short answers came out ahead when initial success was nearly equal and the right answer was shown. [C; undergraduates (372); prose; SmithKarpicke2014] With feedback, short answers did best; without it, multiple choice did. [C; undergraduates; KangMcDermottRoediger2007] In a lecture study with no feedback, short answers gave a testing effect only for easy items and multiple choice gave none. [C; undergraduates (92); GrevingRichter2018]
- A learner who chooses a wrong option tends to reproduce it: 65% of multiple-choice errors reappeared on an immediate recall test and 36% after a week. More options and weaker prior knowledge raised it. [C; undergraduates (72); Fazio2010] Showing the right answer, after each item or at the end of the test, brought intrusions back to baseline. [C; undergraduates; ButlerRoediger2008] Where the text was restudied instead, lures still followed 22% of wrong multiple-choice answers against 8% of wrong short answers. [C; undergraduates; SmithKarpicke2014, Exp. 3]
- Testing transfers to new questions moderately against re-exposure (d = 0.40); initial format was not a significant moderator; transfer to problem solving from worked examples was about nil (d = 0.045), and after correction for publication bias transfer was near zero when no favourable moderator was present. [C, meta-analysis; mostly undergraduates; PanRickard2018]

- Answering true/false about a false statement plants it at a small rate: without feedback, 13–19% of false-tested details intruded at final recall, against about 3% for untested ones; showing the true statement afterwards brought this to 2–4% (still above baseline when the test followed study). [C; undergraduates (408 over three experiments); read in part; JamesStorm2025] Checking truth before being told helped in one of three experiments and was the least efficient condition. [C; undergraduates; read in part; Arcos2023] True/false items are less reliable per item than multiple choice, though more fit in a minute [search snippet only; Frisbie1971]. Against free response, 66% of multiple true-false answers (several statements judged in one item) showed apparent mixed conceptions, against 13% of free responses; the authors warn the format "may overestimate the frequency of particular conceptions." The claim that multiple choice hides such mixtures rests on their unpublished data. [C, measurement; undergraduates (405, biology); read in part; Hubbard2017]

None of these used mathematics beyond facts and concepts.

**What it means.** After every rung-0 item, true/false included, the platform should show the right answer (for a false statement, the true one), and, under P3, a reason written when the item was made. This is the strongest single finding for Q147. Whether a false mathematical statement offered as an option is learned as facts are has not been tested; the case study's practice of decoys built from false claims (3.5) carries that risk. [I, built on C; Q147, P3, H23]

### F4. One chosen wrong option is weak evidence of a specific false belief

This is this report's inference from studies of populations; no study read tested whether one learner's choices of a distractor are consistent across items or agree with an interview. [I, built on O and C]

- Distractors built from interviews map how common a conception is across a population, but "Multiple choice tests based on interview data may do less well at assessing student understanding," and good distractors "can be created only after exhaustive interviews or through open-ended tests." [O; school pupils (1,250); Sadler1998]
- When four physics concept items were given open-ended, correct rates matched multiple choice within 5%, but "a significant percentage of open-ended responses do not correspond to any of the distracters," and wrong-answer analysis "may not be an effective way to determine which parts of the students' conceptual understanding are deficient." [C, measurement (formats randomly assigned); undergraduates (238); RebelloZollman2004]
- In a first-year proof course, on a select-all item asking which properties a bounded sequence has, 24.71% selected exactly the two correct ones (|aₙ| < M, and aₙ < M); 57% ticked an option the authors think may confuse boundedness with convergence: a population pattern a distractor can expose. [O; undergraduates; BickertonSangwin2020]

**What it means for Q119.** Record a chosen wrong option as weak evidence for a named false belief, and require several consistent items or a produced answer before the profile says the learner holds it. Distractors should come from observed wrong answers, not from an author's guess or a language model alone: teachers rated 70% of GPT-4's stems and keys valid but only 37% of its distractors, misconceptions and feedback [O; other: four school teachers and tutors; Lee2024]. [I; Q119, H22, H23]

### F5. Classification, matching and sorting trials: no controlled evidence at proof level; alone they did worse than ordinary problems in one undergraduate trial

This answers the ticket's sentence from scouting 3.1.19.

**Transfer to producing mathematics.** No controlled study was found that shows such trials transfer to producing proof-level mathematics, or track one adult's understanding at that level, in fourteen searches. [I; outcome of the search, section 8.3]
- Kellman's matching module on linear functions (68 pupils, grades 9–10) beat a packet of generation problems on writing equations and graphs (F(1,66) = 21.17); random assignment is not stated and there was no delay. [C, weak; school pupils; KMS2010]
- The one large randomised trial of these modules (about 1,000 grade-6 pupils per cohort) found significant effects of .14 to .48 for the measurement modules and one fractions module in one cohort, while the fractions modules were not significant in three of four estimates; .31 and .21 a year later; and a possible cost to other content (−.19). It is a poster, not peer-reviewed. [C; school pupils; MPDK2016]
- In a randomised, time-equated trial with 117 undergraduates in chemistry, matching trials alone gave lower learning than conventional problems (F(1,109) = 9.34, p = .003); build-and-explain tasks alone did no better than control either; only the combination helped (a post-hoc contrast after an interaction at p = .047). [C; undergraduates (introductory chemistry); RauWu2018] An earlier study by the same author, known here only from the scouting report's account of its abstract, found students with high prior knowledge did best with fluency support alone; it was not read, and the two may not conflict. [Rau2015]
- An algebra module (about 20 to 30 minutes) improved a perceptual same-or-different judgement of equations in 51 undergraduates, almost all of it in the weaker half; the abler half did not reliably beat controls, but they trained briefly on school material and no test compared the halves, so this is not a shown null. No mathematics was produced. [C; undergraduates; BMGK2014]
- The only proof-level lead: a section of abstract algebra with weekly proof-validation practice outscored a control section on proof-writing exam items; two intact sections, not randomised. [C, quasi; undergraduates; abstract only; Powers2010]

**As a measure.** Sorting problems separates experts from novices on average: nine mathematicians sorted by deep structure, nineteen undergraduates by surface, and the students' sort moved toward the experts' after a problem-solving course. [O; mathematicians and undergraduates; SchoenfeldHerrmann1982] In physics, "a large overlap" between introductory and graduate students made sorts a poor individual measure, and free sorts needed faculty raters. [O; undergraduates and graduate students; MasonSingh2016]

**Mixed practice as training in choosing a method.** Interleaving problem types helped grade-7 pupils solve word problems a month later (61% against 38%, d = 0.83, preregistered cluster trial of 54 classes). [C; school pupils; RDHC2020] The meta-analytic effect for mathematics is smaller and varies widely (g = 0.34, I² = 77%). [C, meta-analysis; mostly undergraduates; BrunmairRichter2019] A year-long school trial in Nigeria found no end-of-year effect (0.03 SD) and harm for higher achievers. [C; school pupils; KGLH2023] Two undergraduate studies, on volume formulas and on physics homework, were positive. [C; undergraduates; abstract only; RohrerTaylor2007, SamaniPan2021] Practice scores were worse under interleaving while later learning was better. [C; RDHC2020]

**Converting one representation into another** (scouting 3.2.13). Where the target is formal (a formula of logic, a set expression) the conversion can be marked by a computed check; a logic course's checker has marked translations from English into first-order logic at scale [O; search snippet only; GradeGrinder]. Diagram answers are many-to-one and need constrained input or a judge. [O; undergraduates (26, transition-to-proof); DRBG] At proof level only the difficulty is documented: fewer than 60% of answers converted consistently between set notation, English and diagrams [DRBG], and attempts to unpack calculus statements into predicate logic rarely succeeded (5–8.5%) [O; search snippet only; SeldenSelden1995]. No learning study at proof level was found.

**What it means.** Classification and matching items are cheap and machine-markable, and they directly exercise H1(iii) and the naming of techniques (H3). The evidence does not support using them alone as practice, or as evidence of producing. Pair them with a task that builds one representation from another (rung 1 where the target is formal) and an explanation (self-run at rung 3, or judged). Mixed sets are the one form with controlled evidence of improving later solving of mixed problems; how much of that is training in choosing a method, rather than spacing and retrieval, is not separated, and their practice scores mislead. [I, built on C; H1, H3, H16, H22]

**Against a hypothesis.** H16 takes paths "built with Math Academy's pedagogical principles and others." The interleaving evidence behind such principles is mostly school mathematics and laboratory category learning, with two positive undergraduate studies read only as abstracts; it is heterogeneous, has a year-long null, and none is at proof level. H3's design clause, that every exercise shows where else its techniques appear, would remove the choice that mixed practice trains if the list were shown before the attempt; the evidence favours showing it after (Q69).

### F6. No study shows that response time adds anything to a mastery rule for understanding

This answers the ticket's request on response time.

- No study was found that randomises a response-time part of a mastery criterion against an accuracy-only criterion and measures delayed learning. The one comparison against a scheduler without response times favoured the system using them in both efficiency and accuracy (.827 against .732), but it also differed in algorithm and stopping rule [C; undergraduates (50); MMK2011]. In the later studies, which used the same time criterion in every arm, accuracy was equal or favoured random order [C; undergraduates; MK2014, MBMK2020]; a further study varied spacing only [MMK2016].
- In a trial randomised within matched trios in a statistics course, among the 90 of 168 students who reached mastery, adding a speed aim to the same amount of practice added no detectable benefit on exams of application problems (d = −0.03, 95% CI −0.49 to 0.39) or on retention after five to six months (d = −0.02, CI −0.67 to 0.63). Speed was a practice aim, not a mastery gate. [C; other: Quebec college (cégep) students, mostly in their twelfth year of education; PFG2003]
- In log data, response time on a correct answer says little about the next answer; very fast answers flag guessing. Adding response times changed who was declared to have mastered a skill more than the choice of learner model did, and nobody showed which declaration is more valid. [O; school pupils; P2018, PR2018, PE]
- A review found "sparse empirical evidence" that building response rate improves retention or generalisation. [T; abstract only; PD2004]
- A rule that added a confusion criterion (a signal-detection measure, d′) to the standard accuracy-and-time rule saved practice without loss of accuracy; both rules kept the same time limit, there were 20 learners per arm, and a programming error affected retirement. Whether it works without the time criterion is untested. [C; undergraduates (skin-lesion images); MSK2023]

**What it means for Q91.** No study isolates whether a speed criterion adds anything to a mastery rule for understanding; the evidence neither supports nor refutes it. Store time; use very fast answers to discount a success as a likely guess; do not make speed a condition of "held" without evidence that it adds validity. Counting confusions with near neighbours fits H1(iii) and has one small supporting study, in which a time limit was also kept. Speed rules would also reward haste, against P1's spirit. [I, built on C and O; Q91, H22, P1]

### F7. Generating examples or counterexamples: a checked example shows one object found; generating did not help proving in the one randomised test

- Fifty-three mathematics undergraduates (years 2–4, four universities) were randomly given twelve example-generation tasks on a new concept or the same examples worked; on four proofs about the concept straight after, the difference was d = −0.13 (95% CI −0.66 to 0.42). Earlier support rested on "just seven students." [C; undergraduates; read in full; Iannone2011] In a second study of nine students interviewed, 82% of generation attempts were trial and error, and students "did not necessarily check that the function they had selected did indeed satisfy the given properties." [O; undergraduates (9); Iannone2011]
- In a randomised comparison with 143 incoming undergraduates in an online course, generating examples of increasing, decreasing and bounded sequences did no better than classifying given ones on later questions the same week (d = 0.10 in favour of classifying, 95% interval −0.22 to 0.43); doing generation first helped somewhat (d = −0.28 over both studies, 264 students, "tentative"). No proofs and no delay were tested. [C; undergraduates; read in full as the 2021 preprint; Kinnear2022]
- Moving example tasks into machine-checked form (four draggable points defining a piecewise-linear function) lowered success on all four tasks and shifted students from reasoning from definitions to trial chains; "the transfer of paper-based example-generation tasks to e-assessment is not neutral." Successive cohorts, not randomised, with several confounds the authors name. [C, quasi (successive cohorts); undergraduates (322 and 333, first-year proof course); Kinnear2024]
- A design proposal asks for an example for each combination of a theorem's hypotheses and conclusion, or the reason none exists; a cell "T T F" (both hypotheses, not the conclusion) would be a counterexample. No evaluation. [T; BickertonSangwin2020] The example cells can be machine-checked only where the property is decidable for a restricted input form, which changes the task (Kinnear2024); the why-none cells need a choice item or a judge [I]. The source's own commentary misreads its table: it calls one hypothesis (bounded) necessary for the truth of the theorem and the other (increasing) merely what makes the proof work, yet its own row F T F, (−1)ⁿ, shows that dropping "increasing" also falsifies it. Rows with one hypothesis false and the conclusion false show that hypothesis is needed (here both are); empty rows with the conclusion true show what the conclusion implies (convergent implies bounded). Keys built from such tables need mathematical review (P4). [I; checked against the source]

**What it means.** A property-checked example is cheap evidence that the learner can find one object of a kind, which serves H1(iii) and the "where it fails" facet of a technique. It does not show how the object was found or how broad the learner's examples are, and the input format needed for checking changes the task. The claim that generating examples teaches proving is unsupported; with a confidence interval this wide it is not refuted either. H7 (making definitions and conjectures practised as proofs are) gets no support here; no controlled study of conjecturing as an exercise was read (see F17). [I, built on C; H1, H7]

### F8. Typed answers checked by computer algebra: reliable for short answers, about as good as paper homework, and open to answer-hunting

- Equivalence is checked by simplification or by evaluating at random points; the designer of STACK reports these work "very well indeed on the limited range of expressions which arise as answers to typical assessments," while zero-equivalence is undecidable in general. Documented failures: syntax errors marked wrong ("it said wrong, wrong all the time when it was the syntax"), notation, unexpected forms under a form test, sample points near singularities, and bugs in the questions. No study measuring machine-against-human disagreement was found. [T; Sangwin2012, STACKdocs, NumbasDocs; O; Swanbom2016]
- On learning: no difference against written homework in a randomised crossover in statistics [C; undergraduates (184); TutorWeb2014], in an engineering statics quasi-experiment [C, quasi; other: engineering undergraduates; Swanbom2016], and in calculus overall +8 of 200 with no difference within subgroups and section confounds [C, quasi (sections assigned "somewhat random"); undergraduates (1,175); WeibelHirsch2002].
- Students "make several attempts until they get correct, and then are sometimes not so aware of what they actually did" (translated from German); tasks simplified to reduce complaints drifted from creative to imitative reasoning while self-reported learning rose from about 40% to almost 80%. [O; other: engineering undergraduates (surveys of about 1,500); Ronning2018]

**What it means for Q76.** Computer-algebra equivalence with randomised parameters is good enough for typed answers that are short formulas, sets and numbers; sampling needs authored ranges; method is invisible. Limit or record retries, since unlimited checking turns practice into hunting. [I, built on T and O; Q76, P3, H22]

### F9. A proof assistant certifies that a goal was closed, not how; no controlled study shows it improves paper proofs

- No study was found that assigns learners to a proof assistant or not and measures paper proofs; a 2025 survey calls evaluation "still at its debut." The closest compared 16 active users of Waterproof, 18 inactive users and 46 controls in other teachers' groups; activity within the Waterproof groups was self-selected. Active users wrote more explicit paper proofs (more witnesses and signposted cases), and in a mixed model controlling for a pre-test and school grade, more Waterproof exercises went with higher quiz grades, not significantly (p ≈ 0.1). [O; undergraduates (first-year, Utrecht); Otte2026; T; Survey2025]
- Two volunteer comparisons of Lean users found better exams and tidier proofs: 18 Lean users against 139 on an exam (partial η² = .06 after adjusting for an early test) and 7 against 29 on one scored proof [Thoma2021]; 5 against about 50 on an exam (p = .04) [Zurich2025]. Both checked early scores and found no initial gap; Thoma and Iannone attribute the gain to extra voluntary workshop time. Self-selection on motivation remains possible; that is this report's caution, not the authors'. [O; undergraduates]
- Course reports show transfer can fail: in one course Coq items scored 78–100% and a textbook proof from scratch 38%; in the redesigned next course the same kind of task reached 53%, and the authors partly blame exam timing [O; undergraduates (CS); Bohne2018]. A click-based design was followed by the weakest paper-exam induction scores of the semesters charted, with differing exam questions; the next deployment, which made students write steps, was a graduate class, so it cannot show recovery [O; undergraduates and graduate students; Keenan2026].
- Learners close goals without understanding: "I write the code that will work even if I don't know why it will work" [O; undergraduates (2); Iannone2025DIME]; 48% in one deployment said they could finish by "clicking randomly" [Keenan2026]. Automation accepts proofs "without including some important intermediate steps" and rejects some correct ones. [T; Wemmenhove2024, Massot2024] Only 19% of 127 respondents said they could locate errors from a natural-language checker's messages. [O, self-report; other: first-semester trainee teachers; Carl2022]
- The only controlled studies are inside sentential-logic tutors, comparing interface or hint designs, with in-tutor outcomes. [C; undergraduates; Scheines1994, Cody2018, Cody2021]

**What it means.** A formal checker is the one machine judge of a produced proof (rung 2), so it matters for H20 and Q93, but its pass is evidence that a goal was closed in a tool, not that the learner can prove the theorem on paper or knows which idea closed it (Q98). The pass presupposes skill in the tool's language (Q127). Exercises should block automation and guessing paths, and a written step or explanation should accompany the formal one. [I, built on O and T; H20, H22, P8, Q98, Q127]

**Against a hypothesis.** H20's "recognises its techniques": a formal pass does not reveal the idea used, and automation can close goals without the learner's steps, so recognising technique needs more than the checker's verdict. The weak transfer to paper bears on whether practice in a checker teaches (H19, P8), not on H20.

### F10. Worked, faded and erroneous examples, comprehension items and self-explanation: one controlled proof-level result, for reading

- **Self-explanation training** before reading proofs improved comprehension of a new proof: d = 0.95 in a randomised lab study (76), d = 0.41 in a lecture and 0.35 after 20 days on a different proof (107, allocated by student-ID parity). Proof writing was not measured; all three studies are from one group, and no independent replication was found in one search and a title scan of 185 citing works. [C; undergraduates (mathematics, Loughborough); Hodds2014] A heavier scaffold from the same group gave worse retention. [C; undergraduates; abstract only; Roy2017] Across subjects, prompted self-explanation gives g = .55; multiple-choice prompts, the machine-markable variant, g = .24, not significant (two studies). [C, meta-analysis; mixed; Bisra2018] With practice time equated, adults on a calculus task showed no difference in post-test accuracy from menu or language-model-fed self-explanation; the open-ended condition with live model feedback (which P3 excludes) gave better explanations on one transfer problem type (d = 0.44), with fewer problems practised. [C; other: adult crowdworkers (92); Chen2026]
- **Worked examples** help novices on well-structured procedures, and the benefit disappears or reverses with experience. [T, reviews of C; other: trade apprentices, engineering undergraduates, school pupils; Kalyuga2003, Kalyuga2007]
- **Fading and completion.** Slow fading suits low prior knowledge and fast fading high (engineering students, second-hand). Fill-in gaps inside heuristic proof examples harmed learning to prove, by drawing attention to geometry facts and away from proving. [T; Renkl2023, account of a grade-8 study] Kalyuga's first-step and step-verification tests correlated .71 to .92 with full tests in school algebra, geometry and kinematics, at a fraction of the testing time. [T, review; school pupils; Kalyuga2007]
- **Erroneous examples** ("find and fix the error") gave no immediate effect and a delayed one (d = .27 to .62, absent in one of two schools; the studies share samples, so they are not independent replications) in sixth-grade decimals [C; school pupils; McLaren2015, Richey2019]; a 2025 review counts 9 of 21 comparisons against correct examples positive (only 2 in mathematics) and 11 null, while contrasting erroneous with correct examples was positive in 9 of 12 (8 in mathematics; compare F16). In the mathematics studies reviewed, errors sat in calculations, figures or worked problems; none was in a proof (this report's reading of the review's list). [T, review; mixed; Dieterich2025]

- **Feedback.** Immediate, flagged and on-demand feedback each beat none in a college programming tutor; explanatory feedback beat yes-or-no in a geometry proof tutor; delayed feedback that let learners find their own errors beat immediate feedback in a spreadsheet tutor [T, a review's accounts of controlled studies; undergraduates and school pupils; KoedingerAleven2007]. Correct-answer feedback hurt young children who had already been taught a correct strategy [C; school pupils (grades 2–3); read in part; FyfeRittleJohnson2015].

**What it means.** For proofs, the strongest machine-free lever found is a short generic training in self-explaining while reading, which needs no per-proof AI (P3) and is learner-run (rung 3). Comprehension items marked by a stored key can then check reading (rung 0). A completion item measures what fills its gap, so the gap must be the load-bearing step or the method, not a routine fact (Q74). Worked examples should give way to problems as the profile shows experience (H18, H23). [I, built on C and T; H1, H16, H18, H19, P3, Q74]

### F11. Hints and assistance are informative about items and weak, confounded evidence about learners

- Adding hint counts, attempts and time to right-or-wrong raised the variance explained in an end-of-year test from .566 to .659, in sample, for grade-8 pupils. [O; school pupils (417); Feng2006]
- But 68% of hint levels before the last were viewed for under one second, a hint followed three errors only 34% of the time, and raw hint frequency correlated negatively with gains (a selection effect). Training better help-seeking changed behaviour, not learning; "we are not aware of any true experimental studies" isolating on-demand hints. [T, review; mostly school pupils; Aleven2016]
- Scores that count assistance improved estimates of items and skills but not of students, "because students may produce Assistance Scores for motivational and metacognitive reasons." [O; tutor datasets; Rachatasumrit2021]
- In a propositional-logic proof tutor, next-step hints beat subgoal hints on an unaided in-tutor post-test; there was no no-hint arm. [C; undergraduates (discrete mathematics); Cody2021] Across consecutive semesters, the same kind of tutor with next-step hints improved learning over the version without them. [C, quasi; undergraduates; known only from Aleven2016's account; Stamper2011]

**What it means for Q118.** Hints written when a unit is made, or computed from earlier learners' solution paths, fit P3. A hinted attempt should be stored with the hint level reached and used to calibrate the item, and given low weight in the learner's entry. [I, built on O; Q118, H22, P3]

### F12. Marking one's own work teaches a little and measures poorly; it improves when the key is broken into units

- Self-grading raised later test scores modestly (g = 0.34) in school studies, with 12 of 44 effects negative; consistency with outside marks ranged r = .2 to .8, and collapsed where self-marks counted toward a grade. [T, review; school pupils to undergraduates; Andrade2019]
- In a university analysis course, "53% of the students awarded themselves the full 10 marks" on a self-marked exercise, and weak students inflated most; the self-marked average (about 75%) and the teacher-marked average on other exercises (about 53%) come from different tasks, which the authors warn are not comparable; no data were reported for its one proof task. [O; undergraduates (45); Beumann2018]
- Giving standards broken into idea units improved calibration on later texts. [C; other: 127 university students learning definitions; Nederhand2018]

**What it means for Q90.** P1 removes one reason to inflate (no grade is at stake), but weak learners overrate themselves without one. If self-comparison is used for a proof, give a key broken into required steps, record it as the learner's report, and measure the learner's calibration against machine-marked items rather than let it raise the entry. No study of self-marking proofs was found. [I, built on C and O; Q90, H22, P1]

**Against a hypothesis.** H22 starts the profile "from what the learner reports": self-reports are inflated, worst for weak learners, so a starting profile built on them must be checked against marked work and carry low confidence.

### F13. Generated items and keys can be trusted only with a check; the difficulty of a new item cannot be well predicted

This answers the ticket's provisional note from scouting 3.2.18 in part.

- With a computed check, generated keys can be trusted: algebra identities kept only if they pass four to six random evaluations [T, system paper; Singh2012]; propositional natural-deduction problems generated valid by construction and indexed by the set of inference rules they need [T, system paper; Ahmed2013]. A check covers keys, not distractors or fitness for purpose. Running tests on a code model's programming exercises showed only 51 of 165 had a solution and tests that agreed. [O; no learners; Sarsa2022]
- In a 2026 work-in-progress study of a self-revising pipeline grounded in professional items, 2 or 3 of 78 language-model calculus items per model had fatal flaws ("a missing or duplicated key, or an ill-posed function"), against 1 of 26 professional items; the model items were summative-ready far less often (26% and 10% against 58%), and two expert reviewers agreed on that verdict only 49% of the time. [O; no learners; Tang2026] Distractors were the weak part (F4). [Lee2024]
- Predicting difficulty from an item's text explains about a fifth of the variance for mathematics items (R² ≈ 0.19). [O; school items; Benedetto2023] Calibrating difficulty from answers (an Elo rating) needs "at least 100 students" per item, by the author's analysis and experience. [T; Pelanek2016] Tian and Choi take variation between template siblings as given; their simulation shows that ignoring it is harmless for long tests but biases extreme estimates. [T, simulation; Tian2023] No generation paper read measured variant difficulty on learners.

**What it means for Q71.** Generate when a unit is made (P3); check every key, generated or hand-made, by computation or a formal checker where one exists; have a person review distractors and anything without a check (P4). The one comparison found does not separate a checked model pipeline from professional writers on key errors.

**Against a hypothesis.** H22's "stated confidence": for an audience of few learners per item (Q109), an item's difficulty will stay uncertain for years, so stated confidence will be wide for a long time. [I, built on O and T; Q71, Q109, H8, H22, P3, P4]

### F14. Practice and measurement pull apart: re-asked items, cued items and multi-target items

- The transfer benefit of testing is largest (d = 0.78) when the final test asks for the same response as practice and practice involved elaborated retrieval, and smallest (d = 0.21) when neither holds, about zero after correction for publication bias; for new application and inference questions it is d = 0.32; rephrasing practice questions did not beat identical repetition for transfer. [C, meta-analysis; mostly undergraduates; PanRickard2018; Butler2010 known only from its account] That a re-asked item partly measures memory of its answer is this report's inference; no study testing it was found. [I; Q163]
- On wrong answers to items that exercise several skills, knowledge-tracing models were at chance in naming the failed skill (AUC ≈ 0.5). [O; undergraduates (CS1 programming); Shi2024]
- Under interleaving, practice scores fell while later learning rose (F5); with scrambled lines, practice success rose without later gains (Hou2023, F2). Performance during practice is a poor guide to learning in both directions. [C; school pupils (grade 7) and undergraduates; RDHC2020, Hou2023]

**What it means for Q86, Q87, Q163.** One stream of practice can carry measurement only if each attempt records its cue level and whether the item, or a variant of it, was met before. A review that re-asks an item measures less than a new variant; variants need their own calibration (F13). An item meant to move one technique's entry should isolate that technique, or the content of the wrong answer must be read to assign blame. [I, built on C and O; Q86, Q87, Q163, H3, H22]

**Against a hypothesis.** P2: because practice performance misleads in both directions, a profile drawn only from ordinary work needs each attempt's cue level recorded and some uncued items, which P2 may count as an examination by another name (Q78).

### F15. For adults studying online, doing items goes with learning far more than reading or watching (observational); in one randomised laboratory test with undergraduates, practice matched a lecture in under half the time, and learners did not see its benefit

This is the evidence nearest to Archē's audience, and it is observational.

- In a psychology MOOC, one standard deviation more practice activity went with 0.44 SD higher quiz scores, about six times the association of watching or reading (about 0.065), in a causal-search model with pre-test as covariate; "Our data ... is correlational in character." Doing alone did not produce top final-exam scores (16%); doing with watching did better (31%); "the declarative content ... appears important, on top of lots of learning by doing." [O; other: adult MOOC learners (939 who took the final); read in full; Koedinger2015]
- In a self-paced online-university economics course, within-unit doing predicted exam scores (0.11 SD per SD; t = 11.6) after controlling for doing elsewhere; reading did not. Two of the three authors work for the courseware's vendor. [O; other: adult online-university students (3,120); read in full; VanCampenhout2021] Out-of-school youth in Uganda showed the same pattern (0.37 SD). [O; other: out-of-school youth (234); read in part; Butler2025]
- Randomised: with new test items, sixteen practice problems with feedback matched a 13.8-minute lecture video on a statistics topic (d = .12, not significant) in 6.7 against 15.1 minutes; judgements of learning were slightly lower after practice, not significantly (d = −.15, p = .15); practice "undermined interest for those who were less confident" (an interaction with baseline confidence). [C; undergraduates (338, introductory psychology course, one online session); read in full; Asher2024] A crowdworker study in the same paper found d = 1.03 against no instruction, but on the practised items themselves; practice did not raise judgements of learning, and 70% chose lecture plus practice as the best preparation, practice alone the least. [C; other: adult crowdworkers (132); Asher2024]
- Learners who did more different practice activities, rather than repeating one, did better. [O; other: online-course students; abstract only; CarvalhoVaried]

**What it means.** The hours of H19 should be spent mostly on items, with exposition kept beside them, not replaced. Self-directed adults may not see the benefit of practice, which matters for H19's freedom to choose what to study. That ordinary practice data predicted exam results supports P2 in direction, for recognition-level courses (but see F14). None of this is mathematics or proof. [I, built on O and C; H16, H19, P2, P5]

### F16. Comparing two methods, and trying before being taught: both help under conditions, and both can harm a learner who knows too little or too much

**Comparing.** In school algebra, comparing two solution methods side by side raised pupils' flexibility (and sometimes procedural knowledge) more than studying them one after another, held at a month in one study, harmed novices who knew neither method, and showed no effect in a year-long trial where teachers seldom used the materials. [C; school pupils; read in part, the authors' own account; RittleJohnsonStarDurkin2017] A meta-analysis of case comparisons gives d = .60, largest when the principle is stated after the comparison and testing is immediate; some controls had no study at all, which inflates it. [C, meta-analysis; mixed; read in part; Alfieri2011] At proof level only a design case was found: two proofs that an isomorphism preserves commutativity, one starting in each group, of which one leaves its use of surjectivity implicit; the authors report from prior research that most students accept both, and in a pilot with four majors comparison led the students to locate the needed hypothesis. [T; undergraduates (4); read in part; Melhuish]

**Trying first.** The productive-failure group's meta-analysis reports g = 0.36 for problem solving followed by instruction over the reverse [C, meta-analysis; known only from its authors' later account; SinhaKapur2021]. In a randomised study with undergraduates, trying first helped students with less prior knowledge on near transfer and instruction first helped those with more (η²p = .019 and .033), with no far-transfer difference in either. [C; undergraduates (367 and 138, biology and biochemistry); read in part; He2025] Unassisted discovery loses to explicit teaching (d = −0.38 over 108 studies). [T, review relaying a meta-analysis; EvansDietrich2022] No study of attempting a theorem before its proof was found.

**What it means.** A comparison item (two proofs, two methods; "which step uses which hypothesis, which is shorter") is cheap to key and fits H1(iii) and H3, but belongs after one method is known, with the principle stated after it (P3: written at authoring). For H18, an attempt at a theorem before its proof should be followed by the full proof; the benefit is likely small and may reverse for an experienced learner or for very complex material, which is an inference for proof-level mathematics. [I, built on C; H1, H3, H5, H6, H18]

**Against a hypothesis.** H18 read as unaided discovery: unassisted discovery loses to explicit teaching, and trying first reversed for learners with more prior knowledge. H18 holds, on this evidence, only as an attempt followed by full instruction.

### F17. Definitions, conjectures, problem posing, choosing a technique, converses and connections: the forms are described, the learning is unmeasured, and the machine-markable versions measure something shallower

- **Definitions.** "Many students do not use definitions the way mathematicians do, even when the students can correctly state and explain the definitions": stating a definition is not evidence of using it. The defining activities proposed were never tested. [O; undergraduates (group theory, 8 interviewed); read in full; EdwardsWard2004] The one possibly controlled study of writing one's own definition could not be opened. [search snippet only; AlcockSimpson2017]
- **Conjectures and hypothesis items.** Asked to place implications among a list of conditions, prove the true ones and refute the false, 26 of 30 third-year students cited the lecture's results, but "only three students gave the counterexamples"; the rest ignored the converse directions. [O; undergraduates (third-year, 30); read in part; PawlaschykWegner2019] Pattern-based conjectures are often left unjustified. [O; undergraduates and school pupils; read in part; EllisLockwood2022]
- **Problem posing.** A 2022 review quotes a 2015 verdict that "there are relatively few empirical studies that systematically document this effect" and then reports later quasi-experiments, mostly positive (school pupils, and chemistry and physics students), concluding that teaching through posing "has strong theoretical and empirical support"; one elementary-school comparison found a solving group improved more at posing than a posing group. None is at proof level. Success "is much harder to determine," so posed problems are coded by people. [T, reviews; school pupils and other: science undergraduates; read in part; Cai2022, CaiKoichu2022]
- **Choosing a technique.** Four undergraduates taught five named heuristics, practised in blocks and prompted to consult the list, all outscored three who saw the same solved problems unlabelled (p = 1/35); the controls did not transfer induction at all; "they must be taught not only how to use the strategies, but when." Conditions are confounded. [C; undergraduates (7); read in part; Schoenfeld1979] In integration, choosing the method is the weakest part of first-year students' work. [O; undergraduates (35); read in part; DurajPepkolaj]
- **Converse and contrapositive.** Eight of twelve students without a proof course first accepted a proof of the converse as proving a theorem; novices also reject proofs by contraposition. [O; undergraduates (12; 8 and 4); read in part; Tucci2023, Ruiz2023] A "does this proof prove this theorem?" item is key-markable and probes this directly. Such items were used as instructional tasks in small teacher-led teaching experiments, where pairs of students came to see converse independence and contrapositive equivalence [O; undergraduates; read in part by an attacking agent; Roh2023], but never as key-marked practice against a control.
- **Connections.** In school science, fill-in-the-map items reached near-ceiling scores and correlated only r = .46 with drawing a concept map freely, which "better reflected differences among students' knowledge." [O, measurement study; school pupils (152); read in part; RuizPrimo2000] No mathematics study was found.

**What it means.** H7's forms and the "illuminates" half of H1(ii) have no measured learning behind them at university level, and their machine-markable versions (yes/no on definitions, fill-in maps, which-implication items) capture recognition, not the activity. The counterexample half of "prove or refute" items is machine-checkable (F7). Besides mixed practice (F5), the only controlled support for explicit technique choice (H3) is the study of seven students from 1979, which favours naming techniques and prompting the choice. [I, built on O and C; H1, H3, H7, H18, Q32, Q35]

## 4. What the evidence suggests for a design

This section is this report's inference throughout [I]. It is offered for the synthesis, not as a finding.

1. **Use rungs 0 and 1 to check reading and to train discrimination; do not let them stand for producing a proof.** Every entry names the form of its evidence (Q143). "Produce a proof" is filled from rung 4, and from rung 2 only as "produced formally"; "produce an example" may be filled from rung-1 property-checked items. (F1, F2, F5, F7, F9)
2. **After every choice item, show the right answer** (F3, Q147), **and a reason written at authoring** (the reason rests on weaker, second-hand evidence on explanatory feedback, F10, and on P3).
3. **Build distractors from observed wrong answers; treat one choice as weak evidence of a belief.** (F4, Q119)
4. **Mark ordering items against a dependency graph, so that every order consistent with it passes; review the graph as a key (P4), and use one graph per route where a proof has several.** (F2, Q75)
5. **Pair classification or matching with a construct-and-explain task**: the construction at rung 1 where the target is formal, the explanation self-run (rung 3) or judged (rung 4), since menu explanations are weak (F10). (F5)
6. **Do not make speed a condition of mastery without evidence; discount very fast correct answers.** (F6, Q91)
7. **Use tables of hypothesis combinations and "P but not Q" items for H1(iii) and for where a technique fails, knowing they show one object found.** (F7)
8. **If proof assistants are used, block automation that skips the step being taught, and ask for the step in words** (self-compared at rung 3 or judged at rung 4). (F9)
9. **Teach self-explaining once, early, and check reading with several comprehension items per proof**, since one is weak evidence (F1). (F10)
10. **Generate variants only with a check of their keys; treat a variant's difficulty as unknown and pool evidence across its family; review with variants rather than re-asked items.** (F13, F14)
11. **Spend most of a sitting on items, with exposition beside them, and vary the activities.** (F15)
12. **Set comparison items after one method is known, and state the principle after.** (F16)
13. **If a learner tries a theorem first, show the full proof after the attempt.** (F16, H18)

## 5. The case study's questions

"Answers" means the evidence settles the question for Archē's purposes. "In part" means it narrows the options or rules one out. "Bears, no evidence found" means the question is about exercises but no study bearing on it was found. "Does not bear" means this field has nothing to say. Blocking questions are in bold.

| Q | short form | verdict | evidence |
|---|---|---|---|
| **Q32** | evidence that a learner sees a connection unprompted | in part | No machine-marked form found reaches unprompted seeing; sorting shows structure-seeing at group level only (F5); fill-in connection maps hit a ceiling and correlate .46 with free maps (F17, school science); translating when told is measurable (case study item 11). Option (b) needs a judge. |
| Q35 | is "illuminates" distinct, and what is evidence of it | bears, no evidence found | No form or study found measures it (F17). |
| Q43 | may a key rest on a witness out of reach | in part | For facts, showing the right answer, even on trust, removes most intrusions of a chosen wrong option (F3); whether an unshown reason matters for a mathematical key is untested. No evidence chooses among options (a) to (d). |
| Q67 | repeats, non-instances and spacing for a technique | in part | Interleaving improves later mixed solving in school pupils, heterogeneous, null at a year (F5); comparing methods helps once one is known (F16); doing more different activities was associated with better outcomes (observational, abstract only; F15). Nothing at proof level. Worked examples give way with experience (F10). |
| Q68 | how to spend unseen instances | in part | A success on a re-asked item is weaker evidence than one on a new variant (F14, inference); variants' difficulty is uncertain (F13); generation by rule set exists for propositional logic (F13). The allocation itself is not settled. |
| Q69 | "where else" lists against unprompted measurement | in part | Interleaving evidence (F5) and one tiny undergraduate study (F17) favour withholding a technique's name until after the attempt: option (a). |
| Q70 | who certifies a "does not apply" key | in part | Experts disagree even on whether short arguments are proofs (F1), so a single expert review does not certify an applicability key; this favours option (a), decoys that are false claims only. No evidence on technique boundaries. |
| Q71 | trusting generated variants and keys | in part | Keys can be trusted where a computed or formal check exists; distractors need a person; one comparison found a checked model pipeline about as error-prone as professional writers; variants differ in difficulty (F13, F4). |
| Q74 | what to fade in a proof example | in part | Gaps on routine facts in proof examples hurt; fading speed by prior knowledge (F10). Order of removal for proofs untested. |
| Q75 | key of an ordering item with several orders | in part | Tools implement option (b): a dependency graph accepts every order consistent with it, with edit-distance partial credit (Poulsen2022partial, STACKproof), and an optional-blocks extension handles alternative routes (OptionalBlocks2025, instructors' reports only). Correctness moves into the graph, which needs review like a key; authoring cost is one graph per route. |
| Q76 | checking a typed formula or set | in part | Equivalence to a stored formula is well handled by computer algebra and random evaluation, on designer testimony; no error-rate study (F8). Answers that must satisfy a property, such as a closed set whose projection is not closed, need a property check or constrained input, which changes the task (F7). The case study's example is not covered. |
| **Q77** | what "stated confidence" is | in part | Few learners per item make difficulty calibration slow (at least 100 per item, F13); hinted and re-asked attempts weaken evidence (F11, F14). |
| **Q78** | review probes and implicit review | in part | Whether using a unit keeps it is field A's question; no evidence was found here. On probes as ordinary work: practice performance misleads, so a profile from ordinary work needs some uncued items (F14), which bears on whether probes are an examination by another name. |
| Q86 | practice and measurement as one stream | in part | Cues, options, hints and re-asks change what an attempt measures (F1, F11, F14); practice scores mislead (F5). Option (a), with cue level recorded, is workable; how much weight a cued attempt gets is not settled. |
| Q87 | blame on a failed multi-target item | in part | Models cannot name the failed skill (F14). Supports option (b) or (d). |
| Q90 | may a self-assessed item move an entry | in part | Self-marks inflate, especially for weak learners; idea-unit keys improve calibration (F12). Supports option (b). |
| Q91 | are time and hints evidence | in part | Time: no study isolates its value in a mastery rule; very fast answers flag guessing; the one confusion-counting rule also kept a time limit (F6). Hints: informative about items, confounded about learners (F11). |
| **Q93** | who judges a written answer | in part | A formal checker judges only a formal proof, narrowly (F9). Option (b): self-comparison inflates, worst for weak learners, and a key broken into steps helps calibration (F12). Option (e): unjudged forms can carry most practice (F2, F15) but cannot stand for producing a proof (F1), so (e) leaves "produce" unmeasured. The rest is ticket #12. |
| Q98 | what a passing formal item shows | in part | Only that a goal was closed; learners close goals by guessing or automation (F9), which favours option (b) or (c); neither is tested. |
| **Q108** | outside criterion for the profile | in part | The validity studies found (proof-ordering against written proofs, comprehension tests against course grades, practice data against exams) are the kind of outside check Q108 asks for; they show moderate agreement (F1, F15). None is of self-directed adults. |
| Q109 | enough learners per item for pooled estimates | in part | Difficulty calibration needs at least 100 learners per item, and text-based prediction explains about a fifth of the variance (F13); for this audience, option (d) means years. |
| Q118 | help for a stuck learner, and what it records | in part | Hints authored or computed in advance fit P3; next-step hints helped in logic-proof tutors; hinted attempts are weak evidence about the learner (F11). |
| Q119 | recording a false belief | in part | One distractor choice is weak evidence (F4). |
| Q120 | exercise as its own thing with several targets | in part | Models cannot assign blame on multi-target items (F14); either isolate targets per item or record targets with a blame rule; the evidence does not choose. |
| Q127 | does a learner write Lean | in part | Tool skill is a barrier and gains did not reliably reach paper (F9). |
| Q142 | facets per kind of unit | in part | Machine-marked forms separate "follow" from "produce" in what they can show (F1), which supports facets that distinguish them. |
| Q143 | is how an answer was judged a recorded dimension | in part | The evidence from each rung means different things (F1, F9, F12), which supports option (a), a separate scale. |
| Q147 | what the learner is shown after an answer | in part | Show the right answer (F3); immediate and end-of-test feedback both work for facts; explanatory and delayed feedback did better in tutors, known second-hand; feedback hurt young children who already had a strategy (F10). |
| Q163 | may review repeat an item | in part | A repeated success is weaker evidence than a new variant (F14, inference, untested). |

Questions in 5.11 on judging written proofs (Q89, Q94–Q97, Q116, Q126) belong to ticket #12. Q72 and Q73 are data-model questions this field does not bear on.

## 6. What was left out, and follow-ups

**Left out, by scope.** How written proofs and other open work are judged, including comparative judgement, peer assessment and rubrics for self-marking proofs (ticket #12). Learner models and what a profile may claim (field G). Spacing, cumulative review and whether using a unit keeps it, which Q67, Q78 and Q163 need (field A, #14). Motivation and the absence of rewards (field I).

**Left out, for want of sources read.**
- Problem posing, conjecturing and making definitions (H7): one gap strand found descriptions and no learning measures; the one possibly controlled study of defining (Alcock and Simpson 2017) could not be opened.
- Automatic generation of proof exercises beyond propositional logic, and the HCI and games work on generated progressions (for example Andersen, Gulwani and Popović 2013): not searched.
- The ACM Transactions on Computing Education, named in the ticket, is not shown to have been searched (F2).
- Several sources that matter could not be opened and are flagged in section 8.4 for the owner to fetch.

**Proposed follow-ups.**
1. For field B and this ticket: a search for any learning study of exercise forms beyond a first proof course (second-year analysis, algebra, topology).
2. For a prototype: whether machine-marked items predict a mathematician's blind judgement of the same adult learners (Q108), using the forms of section 2.
3. For field G: how much weight a cued, hinted or re-asked attempt should carry, tested on Archē's own logs once they exist.
4. For this ticket: search HCI and games venues (CHI, CHI PLAY, FDG, AIIDE) for generated progressions and difficulty, and ACM Transactions on Computing Education for Parsons and Proof Blocks studies.
5. For the owner: fetch the blocked sources in section 8.4, above all Poulsen et al. 2024 and Powers et al. 2010, which decide whether proof ordering and proof validation add anything to reading.

## 7. Objections and answers

(To be written after the attack.)

## 8. Sources and how they were read

### 8.1 How to read this section

Each source cited above is listed once, with how it was actually read by the agent that used it. Where two agents read a source differently, the fuller reading is given and the other noted. "Kind; who" repeats the grade used in the findings. Downloads were made with `curl` into a scratch directory outside the repository and their text extracted with `pdftotext` or Python; nothing was compiled or run from them. Full citations, URLs and quotes are in the agents' notes, which were folded into the interim versions of this file on its branch (commits "sweep batch 1 notes" and "sweep batch 2 notes").

### 8.2 Sources that carry findings

**Scrambled lines and proof items (F1, F2)**

| key | source | how read | kind; who |
|---|---|---|---|
| Poulsen2023 | Poulsen, Gertner, Cosman, West, Herman. Efficiency of learning from Proof Blocks versus writing proofs. SIGCSE 2023; arXiv 2211.09609 | read in full (a second agent read it in part) | C; undergraduates (CS discrete mathematics, 332) |
| PoulsenDistractors | Poulsen, Chen, Gertner, Cosman, West, Herman. Measuring the impact of distractors on student learning gains while using Proof Blocks. SIGCSE TS 2025; arXiv 2311.00792 v1 | read in full (preprint; arm sizes inconsistent between its tables) | C; undergraduates (201) |
| Poulsen2024 | Poulsen et al. Disentangling the learning gains from reading a book chapter and completing Proof Blocks problems. SIGCSE 2024, doi 10.1145/3626252.3630831 | abstract only | C; undergraduates |
| Poulsen2021 | Poulsen, Viswanathan, Herman, West. Evaluating Proof Blocks problems as exam questions. ICER 2021 | read in part (results, discussion, limitations) | O; undergraduates (325) |
| Poulsen2022partial | Poulsen, Kulkarni, Herman, West. Efficient feedback and partial credit grading for Proof Blocks problems. arXiv 2204.04196 | read in part | T (algorithm); no learners |
| STACKproof | STACK documentation: assessing Parsons problems and proofs | read in part | T |
| ITiCSE2023 | Ericson et al. Multi-institutional multi-national studies of Parsons problems. ITiCSE-WGR 2023 | read in part (designs, results tables, conclusion) | C; undergraduates (8 sites) |
| ITiCSE2022review | Ericson, Denny, Prather et al. Parsons problems and beyond: systematic literature review. ITiCSE-WGR 2022 | read in part | T (review) |
| Ericson2017 | Ericson, Margulieux, Rick. Solving Parsons problems versus fixing and writing code. Koli Calling 2017 | known only from other sources' accounts | C; undergraduates |
| Ericson2018 | Ericson, Foley, Rick. Evaluating the efficiency and effectiveness of adaptive Parsons problems. ICER 2018; and Ericson's 2018 Georgia Tech dissertation, ch. 6 | paper: abstract only; dissertation chapter on the same design read in full (the chapter does not cite the paper, so identical numbers are not confirmed) | C; undergraduates (CS1, 100 analysed of 126) |
| Weinman2021 | Weinman, Fox, Hearst. Improving instruction of programming patterns with faded Parsons problems. CHI 2021 | read in part | C; undergraduates (CS1) |
| Weinman2022 | Weinman. Designing exercises to teach programming patterns. Berkeley tech. report EECS-2022-257, ch. 3 | read in part | O; undergraduates |
| Hou2022 | Hou, Ericson, Wang. Using adaptive Parsons problems to scaffold write-code problems. ICER 2022 | read in part | C; undergraduates (81) |
| Hou2023 | Hou, Ericson, Wang. Parsons problems to scaffold code writing. Koli Calling 2023 and short version | short version read in full; long version read in part | C; undergraduates (89) |
| Smith2024 | Smith IV, Poulsen, Emeka et al. Distractors make you pay attention. ICER 2024 | abstract only | C; undergraduates (CS1) |
| Harms2016 | Harms, Chen, Kelleher. Distractors in Parsons problems decrease learning efficiency for young novice programmers. ICER 2016 | abstract only, plus the authors' slides | C; school pupils |
| Zhi2019 | Zhi, Chi, Barnes, Price. Evaluating the effectiveness of Parsons problems for block-based programming. ICER 2019 | abstract only | C; undergraduates |
| Haynes2021, HaynesMagyar2022 | Haynes, Ericson. Problem-solving efficiency and cognitive load for adaptive Parsons problems vs. writing the equivalent code. CHI 2021; Haynes-Magyar, Ericson. The impact of solving adaptive Parsons problems with common and uncommon solutions. Koli Calling 2022 | abstract only (both) | C (within-subjects); undergraduates |
| OptionalBlocks2025 | Oakeson, Smith, Winder, Poulsen. Parsons problems with optional blocks (2025; venue not recorded) | read in part (by an attacking agent) | T (instructors' reports) |
| Tithi2025 | Tithi, Tian, Chi, Barnes. Guided Parsons problems for learning logic with subgoals. CSEDM 2025; arXiv 2505.04712 | read in part | C; undergraduates (76) |
| Davies2020 | Davies, Alcock, Jones. Comparative judgement, proof summaries and proof comprehension. Educational Studies in Mathematics 2020 | read in part | O; undergraduates (143) |
| Neuhaus2025 | Neuhaus, Sommerhoff, Rach, Ufer. Proof comprehension, proof validation, and proof construction. IJSME 2025 | abstract only | O; undergraduates (153) |
| MejiaRamos2012 | Mejia-Ramos, Fuller, Weber, Rhoads, Samkoff. An assessment model for proof comprehension in undergraduate mathematics. ESM 79(1) 2012 | read in part | T; mathematicians interviewed (9) |
| Sommerhoff2016 | Sommerhoff, Ufer, Kollar. Proof validation aspects and cognitive student prerequisites. PME 40, 2016 | read in part | O; undergraduates (66) |
| InglisAlcock2012 | Inglis, Alcock. Expert and novice approaches to reading mathematical proofs. JRME 43(4) 2012 | read in part | O; undergraduates (18) and mathematicians (12) |
| BickertonSangwin2020 | Bickerton, Sangwin. Practical online assessment of mathematical proof. arXiv 2006.01581; IJMEST 2021 | read in full | O; undergraduates (344 responses) |
| Powers2010 | Powers, Craviotto, Grassl. Impact of proof validation on proof writing in abstract algebra. IJMEST 41(4) 2010 | abstract only (a second agent saw a snippet only) | C (quasi: two intact sections); undergraduates |
| Roh2023 | Roh, Eckman, Dawkins, Tucci, Ruiz. Teaching experiments on validating proofs of converses and contrapositives. RUME 25, 2023 (NSF PAR 10464331) | read in part (by an attacking agent) | O; undergraduates |

**Choosing against producing, wrong options, transfer (F3, F4, F14)**

| key | source | how read | kind; who |
|---|---|---|---|
| SmithKarpicke2014 | Smith, Karpicke. Retrieval practice with short-answer, multiple-choice, and hybrid tests. Memory 22(7) 2014 | read in full | C; undergraduates (372), prose |
| KangMcDermottRoediger2007 | Kang, McDermott, Roediger. Test format and corrective feedback modify the effect of testing on long-term retention. EJCP 19 2007 | read in part | C; undergraduates |
| ButlerRoediger2008 | Butler, Roediger. Feedback enhances the positive effects and reduces the negative effects of multiple-choice testing. Memory & Cognition 36(3) 2008 | read in part | C; undergraduates (72) |
| Fazio2010 | Fazio, Agarwal, Marsh, Roediger. Memorial consequences of multiple-choice testing on immediate and delayed tests. Memory & Cognition 38(4) 2010 | read in part | C; undergraduates (72) |
| GrevingRichter2018 | Greving, Richter. Examining the testing effect in university teaching. Frontiers in Psychology 9 2018 | read in part | C; undergraduates (92) |
| vanWijk2024 | van Wijk et al. The battle of question formats. BMC Medical Education 24 2024 | read in part | C; other: bachelor and master students, mostly medical (45) |
| PanRickard2018 | Pan, Rickard. Transfer of test-enhanced learning: meta-analytic review and synthesis. Psychological Bulletin 144(7) 2018 | read in part (read by two agents) | C (meta-analysis); mostly undergraduates |
| Butler2010 | Butler. Repeated testing produces superior transfer of learning relative to repeated studying. JEP:LMC 36(5) 2010 | known only from another source's account (PanRickard2018) | C; undergraduates (from memory, not checked) |
| SangwinJones2017 | Sangwin, Jones. Asymmetry in student achievement on multiple-choice and constructed-response items in reversible mathematics processes. ESM 94(2) 2017 | read in full (follow-up reader, open-access PDF) | O (within-subjects format comparison); other: university foundation-programme students (116) |
| Sadler1998 | Sadler. Psychometric models of student conceptions in science. JRST 35(3) 1998 | read in part | O; school pupils (1,250) |
| RebelloZollman2004 | Rebello, Zollman. The effect of distracters on student performance on the Force Concept Inventory. Am. J. Physics 72(1) 2004 | read in part | O; undergraduates (238) |
| Lee2024 | Lee, Smith, Woodhead, Lan. Math multiple choice question generation via human–large language model collaboration. arXiv 2405.00864 | read in part | O; other: four school teachers and tutors |
| Shi2024 | Shi, Barnes, Chi, Price. Evaluating multi-knowledge component interpretability of deep knowledge tracing models in programming. EDM 2024 | read in part | O; undergraduates (CS1) |

**Classification, sorting, interleaving, representations, response time (F5, F6)**

| key | source | how read | kind; who |
|---|---|---|---|
| KMS2010 | Kellman, Massey, Son. Perceptual learning modules in mathematics. Topics in Cognitive Science 2(2) 2010 | read in part (all three studies) | C (weak); school pupils |
| MPDK2016 | Massey, Porter, Desimone, Kellman. Efficacy study of perceptual learning technology in mathematics education. IES poster 2016 | read in part (one-page poster, partly truncated) | C; school pupils |
| BMGK2014 | Bufford, Mettler, Geller, Kellman. The psychophysics of algebra expertise. CogSci 2014 | read in part | C; undergraduates (51) |
| RauWu2018 | Rau, Wu. Combining instructional activities for sense-making and perceptual-induction processes. Cognition and Instruction 36(4) 2018 | read in part | C; undergraduates (117, chemistry) |
| RauMatthews2017 | Rau, Matthews. How to make "more" better? ZDM 49 2017 | read in part | T; school pupils in studies reviewed |
| SchoenfeldHerrmann1982 | Schoenfeld, Herrmann. Problem perception and knowledge structure in expert and novice mathematical problem solvers. JEP:LMC 1982 (read from the 1980 ERIC report) | read in part (poor OCR; tables illegible) | O and C (quasi); mathematicians (9) and undergraduates (19) |
| MasonSingh2016 | Mason, Singh. Assessing expertise in introductory physics using categorization task. arXiv 1602.08781 | read in part | O; undergraduates and graduate students |
| RDHC2020 | Rohrer, Dedrick, Hartwig, Cheung. A randomized controlled trial of interleaved mathematics practice. J. Educ. Psych. 2020 | read in part | C; school pupils (54 classes) |
| BrunmairRichter2019 | Brunmair, Richter. Similarity matters: a meta-analysis of interleaved learning. Psychological Bulletin 2019 | read in part | C (meta-analysis); mostly undergraduates |
| KGLH2023 | Kremer, Gray-Lobe, de Laat, van der Haar. A year of desirable difficulties. NBER WP 31853 | read in part (abstract, introduction, design) | C; school pupils (62 schools) |
| RohrerTaylor2007 | Rohrer, Taylor. The shuffling of mathematics problems improves learning. Instructional Science 2007 | abstract only (the case study read it in full) | C; undergraduates |
| Rau2015 | Rau. Enhancing undergraduate chemistry learning by helping students make connections among multiple graphical representations. Chem. Educ. Res. Pract. 16(3) 2015 | known only from the scouting report's account of its abstract | C; undergraduates (chemistry) |
| SamaniPan2021 | Interleaved practice in undergraduate physics, 2021 (PMC8589969; authors and journal not verified) | abstract only | C; undergraduates |
| DRBG | Dawkins, Roh, Bruner, Gonzalez. Student use of three representations of set relationships in transition-to-proof courses | read in part | O; undergraduates (26) |
| SeldenSelden1995 | Selden, Selden. Unpacking the logic of mathematical statements. ESM 29 1995 | search snippet only | O; undergraduates |
| GradeGrinder | Barker-Plummer, Cox and colleagues. Grade Grinder corpus studies | search snippet only | O; other: logic-course students |
| MMK2011 | Mettler, Massey, Kellman. Improving adaptive learning technology through the use of response times. CogSci 2011 | read in part | C; undergraduates (50) and school pupils |
| MK2014 | Mettler, Kellman. Adaptive response-time-based category sequencing in perceptual learning. Vision Research 99 2014 | read in part | C; undergraduates (54) |
| MMK2016 | Mettler, Massey, Kellman. A comparison of adaptive and fixed schedules of practice. JEP:General 145(7) 2016 | read in part | C; undergraduates (72) |
| MBMK2020 | Mettler, Burke, Massey, Kellman. Comparing adaptive and random spacing schedules during learning to mastery criteria. CogSci 2020 | read in part | C; undergraduates (96) |
| MSK2023 | Mettler, Massey, Kellman et al. Adaptive perceptual learning and signal detection theory in skin cancer screening. CogSci 2023 | read in part | C; undergraduates |
| PFG2003 | Péladeau, Forget, Gagné. Effect of paced and unpaced practice on skill application and retention. AERJ 40(3) 2003 | read in part | C; other: Quebec college (cégep) students (90 of 168 analysed) |
| PR2018 | Pelánek, Řihák. Analysis and design of mastery learning criteria. New Review of Hypermedia and Multimedia 2018 | read in part | O; school pupils |
| P2018 | Pelánek. Exploring the utility of response times and wrong answers for adaptive learning. L@S 2018 | read in full | O; school pupils |
| PE | Pelánek, Effenberger. Beyond binary correctness: classification of students' answers. UMUAI (manuscript) | read in part | O; school pupils |
| PD2004 | Doughty, Chase, O'Shields. Effects of rate building on fluent performance. The Behavior Analyst 27(1) 2004 | abstract only | T (review) |

**Computed checks and examples (F7, F8)**

| key | source | how read | kind; who |
|---|---|---|---|
| Iannone2011 | Iannone, Inglis, Mejia-Ramos, Simpson, Weber. Does generating examples aid proof production? ESM 77(1) 2011 | read in full | C; undergraduates (53) |
| Kinnear2022 | Kinnear. Comparing example generation with classification in the learning of new mathematics concepts. RME 2022/23 | read in full as the EdArXiv preprint of November 2021 (OSF); the published version was blocked and its numbers may differ | C; undergraduates (143 and 121) |
| Kinnear2024 | Kinnear, Iannone, Davies. Student approaches to generating mathematical examples: comparing e-assessment and paper-based tasks. ESM 2024 | read in full (figures not seen) | C, quasi (successive cohorts); undergraduates (655) |
| Sangwin2012 | Sangwin. Computer aided assessment of mathematics using STACK. ICME-12 2012 | read in full | T |
| STACKdocs, NumbasDocs | STACK "Answer tests"; Numbas "Mathematical expression" documentation | read in full; read in part | T |
| Swanbom2016 | Swanbom, Moller, Evans, Reeves. Online homework for statics using WeBWorK. ASEE 2016 | read in full (tables were images, not read) | C (quasi); other: engineering undergraduates |
| WeibelHirsch2002 | Weibel, Hirsch. WeBWorK effectiveness in Rutgers calculus. Web report 2002 | read in part | C, quasi (sections); undergraduates |
| TutorWeb2014 | Jonsdottir, Stefansson. Using an online learning environment to teach an undergraduate statistics course: the tutor-web. arXiv 1407.0308 | read in full | C; undergraduates (184) |
| Ronning2018 | Rønning. Methoden zur Studentenaktivierung in der Ingenieursausbildung. BzMU 2018 | read in part (German; agent's translation) | O; other: engineering undergraduates |

**Formal checkers (F9)**

| key | source | how read | kind; who |
|---|---|---|---|
| Survey2025 | Tran Minh, Gonnord, Narboux. Proof assistants for teaching: a survey. EPTCS 419; arXiv 2505.13472 | read in full | T (survey) |
| Otte2026 | Otte, Bos, Commelin, Portegies. The educational proof assistant Waterproof in an introductory proof course. arXiv 2606.26809 | main text read in full | O (activity self-selected within groups); undergraduates (80) |
| Thoma2021 | Thoma, Iannone. Learning about proof with the theorem prover Lean: the abundant numbers task. IJRUME 8 (online 2021, issue 2022) | read in full | O; undergraduates |
| Zurich2025 | Bottoni, Cattaneo, Sacikara. Teaching "Foundations of Mathematics" with the Lean theorem prover. arXiv 2501.03352 | read in part | O; undergraduates |
| Bohne2018 | Bohne, Kreitz. Learning how to prove: from the Coq proof assistant to textbook style. EPTCS 267 2018 | read in part | O; undergraduates (CS) |
| Keenan2026 | Keenan, Kheterpal, Jeannin, Omar. Hazel Prover. arXiv 2608.23309 | read in part | O; undergraduates and graduate students |
| Iannone2025DIME | Iannone, Thoma. "It feels like sort of cheating ...". Digital Experiences in Mathematics Education 12 2026 | read in part | O; undergraduates (2) |
| Wemmenhove2024 | Wemmenhove et al. Waterproof: educational software for learning how to write mathematical proofs. EPTCS 400 | read in part | O and T; undergraduates |
| Massot2024 | Massot. Teaching mathematics using Lean and controlled natural language. ITP 2024 | read in part | T |
| Carl2022 | Carl, Lorenzen, Schmitz. Natural language proof checking in introduction to proof classes: Diproche. EPTCS 354 | read in part | O; other: first-semester trainee teachers (228) |
| Scheines1994 | Scheines, Sieg. Computer environments for proof construction (year not verified; the paper cites a 1993 companion report) | read in part | C (matched groups); undergraduates |
| Cody2018 | Cody, Mostafavi, Barnes. Influence of hint type on problem solving behavior in a logic proof tutor. AIED 2018 | read in full | C; undergraduates |
| Cody2021 | Cody, Maniktala, Lytle, Chi, Barnes. The impact of looking further ahead. arXiv 2102.05741 | read in part | C; undergraduates (114 analysed) |
| Stamper2011 | Stamper, Eagle, Barnes, Croy. Experimental evaluation of automatic hint generation for a logic tutor. AIED 2011 | known only from another source's account (Aleven2016) and a snippet | C, quasi (consecutive semesters); undergraduates |

**Examples, self-explanation, hints, self-marking (F10, F11, F12)**

| key | source | how read | kind; who |
|---|---|---|---|
| Hodds2014 | Hodds, Alcock, Inglis. Self-explanation training improves proof comprehension. JRME 45(1) 2014 | read in part (two agents; Experiments 1 and 3 in full) | C; undergraduates (mathematics) |
| Roy2017 | Roy, Inglis, Alcock. Multimedia resources designed to support learning from written proofs. ESM 2017 (one agent cited it as Roy et al. 2010 through Hodds2014; treated here as the same study, not checked) | abstract only (the case study read it in full) | C; undergraduates |
| Bisra2018 | Bisra, Liu, Nesbit, Salimi, Winne. Inducing self-explanation: a meta-analysis. Ed. Psych. Review 30 2018 | read in part | C (meta-analysis); mixed |
| Chen2026 | Chen et al. Practice less, explain more. arXiv 2604.00142 | read in part | C; other: adult crowdworkers (92) |
| Kalyuga2003 | Kalyuga, Ayres, Chandler, Sweller. The expertise reversal effect. Ed. Psychologist 38(1) 2003 | read in part | T (review); other: trade apprentices, school pupils |
| Kalyuga2007 | Kalyuga. Expertise reversal effect and its implications for learner-tailored instruction. Ed. Psych. Review 19 2007 | read in part | T (review); school pupils, engineering undergraduates |
| Renkl2023 | Renkl. Using worked examples for ill-structured learning content. APA e-book chapter 2023 | read in part | T |
| McLaren2015 | McLaren, Adams, Mayer. Delayed learning effects with erroneous examples. IJAIED 25 2015 | read in part | C; school pupils (390) |
| Richey2019 | Richey et al. More confusion and frustration, better learning. Computers & Education 139 2019 | read in part | C; school pupils (598) |
| Dieterich2025 | Dieterich, Rumann, Rodemer. Conditions for effective learning from erroneous examples: a systematic review. Ed. Psych. Review 37 2025 | read in part | T (review); mixed |
| KoedingerAleven2007 | Koedinger, Aleven. Exploring the assistance dilemma in experiments with Cognitive Tutors (manuscript; Ed. Psych. Review 19, 2007) | read in part (feedback, hints, worked examples) | T (review of controlled studies); undergraduates and school pupils |
| FyfeRittleJohnson2015 | Fyfe, Rittle-Johnson. Feedback both helps and hinders learning: the causal role of prior knowledge. J. Educ. Psych. 2015 | read in part (abstract, introduction, participants) | C; school pupils (grades 2–3) |
| Feng2006 | Feng, Heffernan, Koedinger. Addressing the testing challenge with a web-based e-assessment system that tutors as it assesses. WWW 2006 | read in part | O; school pupils (417) |
| Aleven2016 | Aleven, Roll, McLaren, Koedinger. Help helps, but only so much. IJAIED 26 2016 | read in part | T (review); mostly school pupils |
| Rachatasumrit2021 | Rachatasumrit, Koedinger. Toward improving student model estimates through assistance scores. EDM 2021 | read in part | O; tutor datasets |
| Andrade2019 | Andrade. A critical review of research on student self-assessment. Frontiers in Education 4 2019 | read in part | T (review); school pupils to undergraduates |
| Beumann2018 | Beumann, Wegner. An outlook on self-assessment of homework assignments in higher mathematics education. arXiv 1707.05688 | read in full | O; undergraduates |
| Nederhand2018 | Nederhand, Tabbers, Abrahimi, Rikers. Improving calibration over texts by providing standards. J. Cognitive Psych. 2018 | read in part | C; other: university students learning definitions (127) |

**Generation and difficulty (F13)**

| key | source | how read | kind; who |
|---|---|---|---|
| Singh2012 | Singh, Gulwani, Rajamani. Automatically generating algebra problems. AAAI 2012 | read in full | T (system); no learners |
| Ahmed2013 | Ahmed, Gulwani, Karkare. Automatically generating problems and solutions for natural deduction. IJCAI 2013 | read in full | T (system); no learners |
| Sarsa2022 | Sarsa, Denny, Hellas, Leinonen. Automatic generation of programming exercises and code explanations with large language models. ICER 2022 | read in part | O; no learners |
| Tang2026 | Tang, Li, Patz. Self-revising agents as item writers. AIME-Con 2026 works in progress | read in part | O; no learners |
| Benedetto2023 | Benedetto. A quantitative study of NLP approaches to question difficulty estimation. arXiv 2305.10236; and Benedetto et al., survey, ACM Computing Surveys 55(9) 2023 | read in part (both) | O; school items |
| Pelanek2016 | Pelánek. Applications of the Elo rating system in adaptive educational systems. Computers & Education 98 2016 | read in part | T (review and simulation) |
| Tian2023 | Tian, Choi. Item model parameter variations in adaptive testing with automatically generated items. Applied Psych. Measurement 2023 | read in part | T (simulation) |

**Gap strands: doing against reading, true/false, comparison, trying first, definitions and techniques (F3, F15, F16, F17)**

| key | source | how read | kind; who |
|---|---|---|---|
| Koedinger2015 | Koedinger, Kim, Jia, McLaughlin, Bier. Learning is not a spectator sport: doing is better than watching for learning from a MOOC. L@S 2015 | read in full | O; other: adult MOOC learners |
| VanCampenhout2021 | Van Campenhout, Johnson, Olsen. The doer effect: replicating findings that doing causes learning. eLmL 2021 | read in full | O; other: adult online-university students (3,120) |
| Butler2025 | Butler, Borchers et al. Does the doer effect exist beyond WEIRD populations? LAK 2025; arXiv 2412.20923 | read in part | O; other: out-of-school youth, Uganda (234) |
| Asher2024 | Asher, Sana, Koedinger, Carvalho. Students can learn more efficiently when lectures are replaced with practice opportunities and feedback (venue not checked) | read in full | C; undergraduates (338, introductory psychology course) and other: adult crowdworkers (132) |
| CarvalhoVaried | Carvalho, McLaughlin, Koedinger. Varied practice testing is associated with better learning outcomes in self-regulated online learning (venue not checked) | abstract only | O; other: online-course students |
| JamesStorm2025 | James, Storm. Sorry, am I intruding? Behavioral Sciences 15(8) 2025 | read in part | C; undergraduates |
| Arcos2023 | Arcos, Hausman, Storm. Are you sure? Truth-checking as a learning activity. QJEP 2023 | read in part | C; undergraduates |
| Hubbard2017 | Hubbard, Potts, Couch. How question types reveal student thinking. CBE-Life Sciences Education 16(2) 2017 | read in part | C (measurement); undergraduates (405) |
| Frisbie1971 | Frisbie. Comparative reliabilities and validities of true-false and multiple-choice tests. Dissertation, Michigan State, 1971 (title approximate) | search snippet only | C (per snippet) |
| RittleJohnsonStarDurkin2017 | Rittle-Johnson, Star, Durkin. The power of comparison in mathematics instruction. In Mathematical Cognition and Learning vol. 3, 2017 | read in part (the authors' account of their own studies) | C; school pupils |
| Alfieri2011 | Alfieri, Nokes, Schunn. Aligning the structural components across learning tasks of case comparisons. SREE 2011 (ERIC ED528947); early version of the 2013 Educational Psychologist meta-analysis | read in part | C (meta-analysis); mixed |
| Melhuish | Melhuish, Lew, Hicks. Comparing student proofs to explore a structural property in abstract algebra (c. 2020; venue not checked) | read in part | T (design case); undergraduates (4) |
| SinhaKapur2021 | Sinha, Kapur. When problem solving followed by instruction works. Review of Educational Research 91(5) 2021 | known only from its authors' later account (Kapur et al. 2022) | C (meta-analysis) |
| He2025 | He, Fiorella, Lemons. Does instruction-first or problem-solving-first depend on learners' prior knowledge? Ed. Psych. Review 37 2025 | read in part | C; undergraduates (505) |
| EvansDietrich2022 | Evans, Dietrich. Inquiry-based mathematics education: a call for reform in tertiary education seems unjustified. arXiv 2206.12149 | read in part | T (critical review) |
| EdwardsWard2004 | Edwards, Ward. Surprises from mathematics education research: student (mis)use of mathematical definitions. American Mathematical Monthly 111(5) 2004 | read in full | O; undergraduates |
| AlcockSimpson2017 | Alcock, Simpson. Interactions between defining, explaining and classifying. ESM 2017 | search snippet only | possibly C; undergraduates |
| PawlaschykWegner2019 | Pawlaschyk, Wegner. Engaging students in conjecturing through homework in real analysis and differential equations. arXiv 1707.09851 | read in part | O; undergraduates (30) |
| EllisLockwood2022 | Ellis, Lockwood, Ozaltun-Celik. Empirical re-conceptualization. J. Math. Behavior 65 2022 | read in part | O; school pupils and undergraduates |
| Cai2022 | Cai. What research says about teaching mathematics through problem posing. Éducation & didactique 16(3) 2022 | read in part | T (review) |
| CaiKoichu2022 | Cai, Koichu, Rott, Zazkis, Jiang. Mathematical problem posing: task variables, processes, and products. PME 45 research forum 2022 | read in part | T |
| Schoenfeld1979 | Schoenfeld. Explicit heuristic training as a variable in problem-solving performance. JRME 10(3) 1979 | read in part | C; undergraduates (7) |
| DurajPepkolaj | Duraj, Pepkolaj. Diagnostic analysis of students' errors in integral calculus (conference paper) | read in part | O; undergraduates (35) |
| Tucci2023 | Tucci, Dawkins, Roh, Eckman, Ruiz. Explanations and justifications regarding converse independence. RUME 25, 2023 | read in part | O; undergraduates (12) |
| Ruiz2023 | Ruiz, Roh, Eckman, Dawkins, Tucci. Differences in students' beliefs and knowledge regarding mathematical proof. RUME 25, 2023 | read in part | O; undergraduates |
| RuizPrimo2000 | Ruiz-Primo. On the use of concept maps as an assessment tool in science. REDIE 2(1) 2000 | read in part | O (measurement); school pupils |

### 8.3 Searches and reading, in numbers

Eight sweep agents recorded 171 source records (some sources twice, by two strands) and used 107 web searches. By their own labels: 20 read in full, 102 read in part, 28 abstract only, 14 search snippet only, 7 known only from another source's account or from memory. Two gap strands added 40 records and 31 searches; a follow-up reader used 9 searches and read two of seven blocked sources in full and one through its author's dissertation.

### 8.4 Sources that matter and could not be read

The owner may wish to fetch these; each would sharpen a finding.

| source | why it matters | what blocked it |
|---|---|---|
| Poulsen et al. 2024, Disentangling the learning gains (doi 10.1145/3626252.3630831) | The only design isolating proof ordering from reading (F2) | ACM challenge page; dissertation PDF 403; an archived copy exists (web.archive.org) but its download was refused by this session's permission system |
| Ericson, Margulieux, Rick 2017 (doi 10.1145/3141880.3141895) and the published Ericson, Foley, Rick 2018 (doi 10.1145/3230977.3231000) | The first randomised comparisons of Parsons problems with writing (F2); 2018 read only through the dissertation | closed; ACM challenge page; archived copies exist (web.archive.org) but their download was refused by this session's permission system |
| Smith IV et al. 2024, Distractors make you pay attention (doi 10.1145/3632620.3671114) | The only positive distractor result; test content unknown (F2) | ACM challenge page; archived copy's download refused, as above |
| Powers, Craviotto, Grassl 2010 (doi 10.1080/00207390903564603) | The only proof-level lead that a validation exercise improves proof writing (F5) | publisher blocked |
| Rau 2015, Chemistry Education Research and Practice 16(3) | One of the ticket's three named leads for classification trials; may qualify RauWu2018 (F5) | not located; known only from the scouting report's account of its abstract |
| Rau 2017, Educational Psychology Review 29(4) | Review of when multiple representations help (F5) | paywall |
| Hilbert, Renkl, Kessler, Reiss 2008, Learning and Instruction 18 | Heuristic proof examples; gaps harmful (F10) | not found open |
| Butler 2010, JEP:LMC 36(5) | Same against rephrased items for transfer (F14) | closed |
| Knobelsdorf et al. 2017, ICER; Stamper et al. 2011, AIED | Transfer from Coq to paper; the one hints-versus-none logic-tutor study (F9, F11) | closed; snippet only |
| Sangwin, Köcher 2016, Computers & Education 94 | Share of exam tasks that can be marked automatically (F8) | challenge page |
| Sinharay, Johnson 2008, International Journal of Testing 8(3) | Measured difficulty variation within item families (F13) | not opened |
| Sinha, Kapur 2021, Review of Educational Research 91(5) | The meta-analysis behind trying first (F16); its bias-corrected g = 0.87 needs checking | not opened |
| Alcock, Simpson 2017, ESM, doi 10.1007/s10649-016-9709-4 | The only possibly controlled study of writing one's own definition (F17, H7) | open copies behind challenge pages |
| Selden, Selden 1995, ESM 29 | The 5% and 8.5% figures for unpacking statements into logic (F5) | challenge page |
| Brabec, Pan, Bjork, Bjork 2021, Ed. Psych. Review 33 | The main review of true/false testing (F3) | 403 |

## 9. How the report was made

(Draft; completed at the end.)

- **Two sessions.** A first session on Fable 5.2 ran for about 35 minutes on 30 November 2026 (from 17:51 UTC). It read the brief and the source reports, wrote the plan this report keeps (the five rungs and the eleven strands, merged here into eight), and launched a source sweep. It was stopped at the owner's direction that all report sessions run on Opus 5.5; its sweep notes were lost. This session, on Opus 5.5, began at about 18:25 UTC, kept the plan and redid the sweep.
- **Sweep.** Eight agents, one per strand, in two batches of four (Workflow runs wf_e70e1561-82a and wf_dd46fbf2-f49): scrambled-line program tasks; proof ordering, validation and comprehension items; choosing against producing; classification, representation conversion and response time; machine-marked university mathematics and example generation; worked, faded and erroneous examples, self-explanation, hints and feedback; proof assistants and structured checkers; problem generation, difficulty prediction, practice against measurement and self-assessment. Each searched, downloaded, extracted and read, and returned structured notes.
- **Completeness check and follow-up.** A completeness critic (an ordinary subagent) read the notes against the ticket and the case study's questions and listed gaps and inconsistencies; those were corrected in the body. A follow-up reader tried seven blocked sources and read two in full and one through its author's dissertation. Two gap strands (Workflow run wf_be516b8e-a17; a first launch, wf_75864d57-27c, ran no agents because the strands had not yet been added to the script) covered doing against reading for adults online, true/false items, comparing methods, trying first, and the forms of H7, technique choice, converse items and connections.
- **Draft.** Written by the main session from the notes.
- **An incident.** One gap agent's shell mistake put five downloaded files into the repository's working tree; the agent moved them out within a minute, nothing was staged or committed, and the tree was checked clean before the next commit.
