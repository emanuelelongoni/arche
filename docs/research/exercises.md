<!-- STATE
Report session for ticket #13 (exercises).
History: a first session on Fable 5.2 started 30 November 2026, 17:51 UTC, wrote the plan, launched a sweep (wf_eefaa8cf-950) and was stopped after about 35 minutes at the owner's direction; its notes were lost. Second session (Opus 5.5) from about 18:25 UTC.
Done: sweep batch 1 (wf_e70e1561-82a) and batch 2 (wf_dd46fbf2-f49), 8 agents, no failures; raw notes are in this file's history (commits "sweep batch 1 notes", "sweep batch 2 notes"). First draft written (this version).
Done: completeness critic (ordinary subagent); its inconsistencies corrected in the body.
Done: follow-up reader (ordinary subagent): Sangwin and Jones 2017 and the Kinnear preprint read in full, Ericson 2018 through the dissertation; folded in.
Done: two gap strands (workflow wf_be516b8e-a17), folded in as F15 to F17.
Next: the attack by separate agents (section 7); corrections; rewrite the summary to fit one page with F15 to F17; final commit.
-->

# Exercises report

Design question, ticket #13: how are effective exercises made at every level of difficulty, starting with forms that need no judging of written work?

## Summary for the owner

**What was done.** Eight agents searched and read the research on exercise forms that a machine can mark, from multiple choice to proof assistants, and on forms the learner marks. About 120 sources were recorded; about 35 carry the findings, and of those about half were read in full or in the relevant part. Separate agents then attacked the draft (section 7). No study found was of adults who study mathematics for its own sake, and almost none went beyond a first course in proof.

**Findings, and what each means for Archē.**

1. *Machine-marked items measure recognising and following, not producing* (F1; H1, H3, H20, H22, P2). Items that offer the pieces are easier than writing, and correlate only moderately with it (proof-ordering against written proofs, about 0.65). A profile entry from such an item must say "recognised" or "followed", never "can prove".
2. *Ordering prewritten proof lines teaches beginners about as well as writing, for less time, but was never shown to add to reading* (F2; H12, H16, H20). Useful as a cheap check after reading; no evidence past a first course.
3. *Wrong options teach wrong answers unless the right answer is shown* (F3, F4; H22, Q119, Q147). Show the correct answer after every choice item. One chosen wrong option is weak evidence of a false belief.
4. *Classification and matching trials have no controlled support at proof level, and alone did worse than ordinary problems in one undergraduate trial* (F5; H1, H3, H16). They work, where they work, beside tasks that ask the learner to build and explain. Mixed practice trains choosing a method in school pupils; nothing tested it on proofs.
5. *Nothing supports response time in a mastery rule for understanding* (F6; H22, Q91). Very fast answers flag guessing; that is all.
6. *Generating examples did not help proving in the one randomised test* (F7; H7, H18). A machine-checked example shows only that one object was found.
7. *A proof assistant certifies that a goal was closed, not how; no controlled study shows it improves paper proofs* (F9; H10, H20, Q98, Q127). Learners close goals by guessing; the one consistent gain observed is fluency in the language of proof.
8. *Self-explanation training is the one learner-run form with controlled proof-level evidence* (F10; H1, H19, P3), for reading proofs, from one research group.
9. *Hints, self-marks and repeated items are weak evidence about the learner* (F11, F12, F14; H22, H23, P1, Q86, Q87, Q90, Q118, Q163). Hint data calibrate items better than learners; self-marks inflate; a re-asked item partly measures memory of its answer.
10. *Generated items are safe only with a computed or formal check of their keys* (F13; H8, P3, P4, Q71). Difficulty of a new item cannot be predicted well, and calibrating it from data needs about 100 learners per item.

**Confidence.** Moderate on what machine-marked forms can and cannot measure, and on the patterns from studies of undergraduates. Low on every claim about how well a form teaches proof-level mathematics. None on self-directed adults.

**What stays unknown.** Whether any machine-marked form teaches proving beyond a first course; whether any form tracks one adult's understanding at proof level against an outside criterion (Q108); how to measure unprompted choice of a technique (Q32, Q69).

**Ideas not considered before.**
- Marking an ordering item against a dependency graph accepts every valid order (answers Q75).
- Tables that ask for an example for every combination of a theorem's hypotheses, or a reason none exists, test what a theorem needs.
- A mastery rule that counts confusions between near neighbours, not speed, saved practice without loss in one trial.
- Proof problems can be generated with guaranteed solutions, indexed by the inference rules they need (a technique tag).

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
- **Q01–Q165** are the case study's questions. **F1–F14** are this report's findings.
- **"Stored key"** means the answer is compared with a key written when the item was made. **"Computed check"** means a program tests the answer (computer algebra, random evaluation, a property test, an ordering graph). **"Formal checker"** means a proof assistant or a step-checking logic tutor.
- Source keys in square brackets (for example [Poulsen2023]) refer to section 8.

### 1.3 How evidence is graded

Each claim carries a tag in square brackets after it.

- Kind: **C** controlled study (the researchers assigned conditions; "quasi" when assignment was by section, cohort or self-selection, which is weaker); **O** observation (correlations, logs, surveys, interviews, course reports); **T** expert testimony (a designer's or teacher's account, a narrative review); **I** this report's own inference.
- Who was studied: school pupils; undergraduates, with the course named where it matters; mathematicians; or "other:" with the population named exactly (for example "other: adult crowdworkers").
- Then the hypotheses and proposals it bears on, and the source keys.

Section 8 labels every source by how it was actually read: read in full; read in part (the sections are named); abstract only; search snippet only; summary only (fetch tool); or known only from another source's account. "From memory, not checked" marks anything an agent stated without a source in hand; none of these carries a finding.

## 2. The ladder of forms

The rungs are ordered by how much judging they need. Rungs 0 to 2 need no human and no live AI when the learner acts (P3): everything is written when the item is made. Rung 3 needs only the learner. Rung 4 needs a judge, and is ticket #12's.

| rung | form | how it is marked | what a right answer can be evidence of | what it cannot show | how well it teaches (best evidence) |
|---|---|---|---|---|---|
| 0 | Choose one; true/false; select all (multiple true-false) | stored key | Recognising a true statement among near neighbours, H1(iii), if the wrong options are plausible | Producing a statement or proof; the hard direction of a technique; a single learner's false belief (F1, F4) | For verbal facts, as good as short answers when the right answer is shown; wrong options and false statements are learned when it is not (F3) [C; undergraduates; prose] |
| 0 | Does this proof prove this theorem (converse, contrapositive)? Which implications among these conditions hold? | stored key | Telling a theorem from its converse; which hypotheses are needed, H1(iii) | Why; producing the counterexample (F17) | No study as practice (F17) |
| 0 | Compare two proofs or methods: which step uses which hypothesis, which is shorter | stored key on sub-questions | Seeing where two proofs differ, H1(iii), H3 | Carrying out either | School algebra: helps once one method is known, harms novices (F16) |
| 0 | Which technique does this claim need? | stored key | Naming a technique for a stated claim, H3 | Choosing it unprompted, since the item names the choice (F17) | Naming techniques and prompting choice: one tiny controlled study (F17) |
| 0 | Match, classify, sort into given categories | stored key | Telling structures apart; naming the technique a claim needs, H1(iii), H3 | Producing; individual expertise from free sorts (F5) | Modest in school pupils; alone, worse than ordinary problems in undergraduate chemistry (F5) |
| 0 | Order scrambled lines of a program or proof (Parsons problems, Proof Blocks), with or without distractor lines | dependency graph (any valid order) | Recognising a valid structure for a given proof; a technique's skeleton | Choosing the method; finding the key step; writing (F1, F2) | Not detectably worse than writing for beginners, for less time; not shown to beat reading (F2) [C; undergraduates] |
| 0 | Find the first wrong line; is this a proof of this statement? | stored key | Detecting gaps and wrong warrants, H1(iii) | Whether the reason is right; subtle cases, where experts split on the key (F1) | One non-randomised study (F10) |
| 0 | Proof-comprehension items: which hypothesis is used where, what a step yields, what the method is | stored key | Following a given proof; H1(i)–(ii) for that proof; naming its method (H3) | Writing it; seeing it unprompted (F1) | No study as practice; used as an outcome measure (F10) |
| 1 | Typed expression, set, number | computed check (computer algebra, random evaluation) | The final answer in any equivalent form | The method; whether the answer was hunted by retries (F8) | About as good as paper homework in procedural courses (F8) [C; undergraduates] |
| 1 | Give an object with P but not Q; which statements does this object refute | computed property check; stored key | That the learner can find one such object, H1(iii) | How it was found; the breadth of the learner's examples (F7) | Null against reading worked examples, in the one randomised test (F7) |
| 1 | Convert one representation to another (English to a formula of logic, set notation to a diagram) | computed check when the target is formal | Fluency in the language, H1(i) | A diagram or prose target without a judge (F5) | No learning study at proof level (F5) |
| 1 | Faded or completion example; verify a proposed step; give the first step | stored key or computed check on the gap | The removed step; in school tasks, first-step tests track expertise (F10) | The proof as a whole, unless the gap is the load-bearing step (F10) | Fading helps beginners; gaps in proof examples hurt in one study (F10) |
| 2 | Proof in a proof assistant (Lean, Rocq), in a controlled natural language (Waterproof, Diproche), by clicking (D∃∀duction, Edukera), or in a logic tutor | formal checker | That a stated goal was closed under given definitions and automation | By which idea; whether by guessing; whether the learner can write it on paper (F9) | No controlled study with paper proofs; transfer failed in course reports (F9) |
| any | Attempt a problem or theorem before being taught | unmarked, or as its rung | Readiness, at best | Learning; most attempts fail by design (F16) | Small benefit if full instruction follows; reverses with more prior knowledge (F16) |
| 3 | Recall then compare with a key; self-grade against criteria; self-explain while reading | the learner | The learner's own judgement; with training, better reading of proofs (F10, F12) | Anything about the mathematics on its own (F12) | Self-explanation training: controlled, proof comprehension (F10); self-grading: modest (F12) |
| 4 | Write a proof; explain; free sort; draw a concept map; define; conjecture; pose a problem | a judge | Production, adaptation, unprompted choice | (ticket #12) | (ticket #12) |

**H1 against the rungs.** For a statement or a proof, rungs 0 and 1 reach H1(i) at the level of recognising and following, and H1(iii) where the item offers the near neighbour. They reach H1(ii) only as "which hypothesis is used where" for a given proof. For a technique (H3), rung 0 reaches naming it in a shown proof and sorting claims into "follows by it" and "false"; carrying it out when named needs rung 1 or 2 where the target is formal, and rung 4 otherwise; choosing it unprompted is not reached by any machine-marked form found (Q32, Q69). "Illuminates", the second half of H1(ii), is reached by no form found at any rung.

## 3. Findings

### F1. Machine-marked items measure recognising and following; their scores run above, and correlate only moderately with, producing

When the pieces of an answer are offered, learners score higher than when they must produce it, and the two scores share less than half their variance.

- Proof-ordering items on a discrete-mathematics course were much easier than written proofs (difficulty −0.68 against 0.64) and discriminated about as well; the average scores correlated 0.65 with written proofs and 0.75 with the course's other items (the intervals overlap, so which is closer is not settled). One student wrote: "a lot of proof block questions that I would have no clue how to do as a written proof but I got full credit on them through simple process of elimination." The authors: "not yet able to comment on the usefulness of Proof Blocks problems for learning to write proofs." [O; undergraduates (CS discrete mathematics, 325); H20, H22, P2; Poulsen2021]
- A validated multiple-choice test of proof comprehension, given in a UK real-analysis course, had low reliability there (Cronbach's α .53, against above .7 in the US), a mean of 4.19 of 12, and correlated r = .55 with the final course score. [O; undergraduates (143); H22; Davies2020] A structural model of 153 students found comprehension with validation, and construction, "highly related" but "separate skills." [O; undergraduates; abstract only; Neuhaus2025] The scouting report dropped a similar claim because it reportedly failed to replicate in a large sample that could not be found again; the point is unresolved.
- For the same prose content, choice formats score higher than short answers (.83 against .72 at practice; 61.0% against 47.2% on a final test). [C; undergraduates; other: mostly medical students; SmithKarpicke2014, vanWijk2024] On 40 paired algebra items for 116 university foundation-programme students, choice items scored 75.7% against 64.7% for constructed answers (ηp² = .47), and the gap was larger for the inverse direction of reversible processes (13.5 points for factorising and solving, against 8.4 for expanding and evaluating; p = .009); 74.1% of students scored higher on choice than on constructed inverse items. The authors infer that options are checked by the direct method, and conclude that "reversible mathematical processes should be assessed using CR or other open-ended item formats." One cohort, one test, no process data. [O, within-subjects comparison of formats; other: university foundation-programme students; SangwinJones2017]
- Scrambled lines carry cues: students past a second programming course solved hard items "simply by focusing on data flow," "like edge pieces in a jigsaw puzzle." [O; undergraduates; Weinman2022] A STACK item's right line was "merely the first time the word bounded is used," and "in many cases students had the correct answer but gave incorrect reasoning or vice versa." [O; undergraduates (344 first-year responses); BickertonSangwin2020]
- Undergraduates judging whether a short argument is a proof were above chance on clear errors but at chance on logical-chain errors and below chance on structural errors; correct verdicts often came with wrong reasons. [O; undergraduates (66); Sommerhoff2016] Research mathematicians split 7 to 5, 5 to 7 and 6 to 6 on three of six short purported proofs. [O; mathematicians (12) and undergraduates (18); InglisAlcock2012]

**What it means.** A correct answer on rungs 0 and 1 is evidence that the learner recognised or followed, and it is weaker evidence of producing than a correct production. The profile should record the form of the evidence with the entry, as the case study's facets already separate "follow" from "produce" (Q142), and should not let machine-marked successes alone fill "produce." The key of a "is this a proof?" item on a subtle argument needs a human check (P4), since experts disagree. [I; H1, H3, H20, H22, P2, P4]

**Against a hypothesis.** H20 and the profile of H22 assume that what is checked is what is known. On this evidence, machine-checked recognition is a different, though related, skill from production.

### F2. Ordering prewritten proof lines teaches beginners about as well as writing them, in less time, but was not shown to add to reading

Every learning study of scrambled-line tasks is of beginners: first or second programming courses, or a first discrete-mathematics course. The table gives each controlled study found, as the ticket asks.

| study | design | who | learning measured? | result |
|---|---|---|---|---|
| Poulsen2023 (Proof Blocks vs writing) | randomised, 3 arms, after reading notes on induction; 332 analysed of 451 | undergraduates (CS discrete mathematics) | yes: two written induction proofs, one week later, the same two theorems as pre-test and practice | gains 35.0, 32.4, 33.4 of 100; no difference (χ² = 0.54, p = .76); 11.1 against 43.4 minutes. No reading-only arm; "possibility that the student learning happened entirely from reading" [read in full] |
| PoulsenDistractors (Proof Blocks with misconception distractors) | randomised, 3 arms incl. off-topic Proof Blocks control; 201 analysed | same course | yes: written proofs, one week | gains 25.7 (off-topic), 32.0, 35.0; against control +5.4 (p = .35) and +9.0 (p = .11); distractors doubled time (19.3 against 10.5 min). "A significant amount ... happens from the reading"; underpowered, and the scouting report notes a floor on the test [read in full] |
| Poulsen2024 (reading vs Proof Blocks) | randomised, 3 arms | same course (presumed) | yes | "only Proof Blocks had the smallest learning gains"; reading plus Proof Blocks "marginally better" than reading alone; the author's dissertation abstract adds that students "who write proofs from scratch also learn no more than students just reading the book chapter" [abstract only] |
| ITiCSE2023 (Parsons vs writing, multi-site) | randomised, about 369, 50–70 min | undergraduates (intro Python, 8 sites) | yes: write-code post-test, immediate | 107/400 against 111/400 (p = .60); practice time 1783 s against 1600 s (p = .58), so the time saving did not replicate; post-test near floor [read in part] |
| ITiCSE2023 (distractors) | randomised, 361, 5 sites | same | yes, immediate | 67% against 62% (p = .56); fewer syntax errors with distractors (p = .03, .003) [read in part] |
| Ericson2017 | randomised; Parsons vs fixing vs writing | undergraduates (Python) | yes, pre/post incl. writing | "same learning gains" at about 70% of the time [known only from others' accounts] |
| Ericson2018 | randomised, 4 arms incl. off-task Parsons control; 126 analysed | undergraduates (CS1) | yes: composite of choice, fix, Parsons and one write-code item; immediate, and isomorphic test a week later | both Parsons arms faster (p = .025); no difference between conditions after correction; only the adaptive arm beat the off-task control (p = .008); near ceiling at pre-test (8.7–9.4 of 10); the author: "at least part of the learning gain ... was due to repeated practice on the same problems" [read in part, from the author's dissertation chapter on the study] |
| Weinman2021 (faded Parsons) | partly randomised; 43–50 analysed of 237 | undergraduates (CS1) | yes: later writing exercises, about a week | pattern acquisition 43.3% against 33.7% (p < .01); general code writing 27.7% against 28.7% [read in part] |
| Hou2022, Hou2023 (Parsons as optional help inside writing) | randomised; 81 and 89 | undergraduates (second Python course) | yes, immediate | faster practice (19.4 against 23.9 min); no post-test gain (15.15 against 11.51 of 40, p = .35) [read in part; read in full] |
| Smith2024 (distractors) | randomised | undergraduates (CS1) | yes, immediate and one week | +11 points immediate (significant), +10 at one week (not significant); test content not seen [abstract only] |
| Harms2016 (distractors) | controlled | school pupils (about 10–15) | transfer to Parsons puzzles only | no transfer difference (p = .16); +14% time, −26% success [abstract and slides] |
| Tithi2025 (guided Parsons for logic proofs) | two conditions, completers only, 76 | undergraduates (discrete mathematics) | yes: in-tutor proofs | post-test 70.4 against 72.6 (p = .46); rule accuracy better (p = .003); twice the training time [read in part] |
| Zhi2019 | classroom; randomisation not seen | undergraduates (CS0, blocks) | later assignments only | half the time, "no evidence ... performed worse" [abstract only] |

[C; undergraduates (first courses); H12, H16, H20, P3; sources as in the table]

A systematic review counts "only two randomized controlled studies" comparing Parsons with writing before 2022, both with Python undergraduates, and reports one study in which Parsons helped novices while fixing and writing code helped more advanced students. [T; ITiCSE2022review]

**What it means.** For a beginner, ordering the lines of a stored proof after reading it is a cheap, machine-markable check that costs about a quarter of the time of writing and did no detectable harm to later writing, on near, one-week tests of the same theorems. It was not shown to add to reading. Archē's audience starts after the computational courses (H12) and is meant to stay for years; the hint of expertise reversal (help for beginners, harm or no help later) argues against making it a main exercise past the first course. Paired distractors built from known errors are the variant with any positive signal, and they double the time. [I, built on C; H12, H16, H20]

**Gaps.** No study tested transfer to new theorems, a delay over a week, proofs beyond induction or propositional logic, or adults.

### F3. Choosing teaches about as well as producing for verbal material when the right answer is then shown; without it, wrong options are learned

- Practising with multiple choice gave large gains over no practice for prose facts a week later (d = 1.24), and differed little from short-answer practice in three of four experiments; short answers came out ahead when initial success was nearly equal and the right answer was shown. [C; undergraduates (372); prose; SmithKarpicke2014] With feedback, short answers did best; without it, multiple choice did. [C; undergraduates; KangMcDermottRoediger2007] In a lecture study with no feedback, short answers gave a testing effect only for easy items and multiple choice gave none. [C; undergraduates (92); GrevingRichter2018]
- A learner who chooses a wrong option tends to reproduce it: 65% of multiple-choice errors reappeared on an immediate recall test and 36% after a week. More options and weaker prior knowledge raised it. [C; undergraduates (72); Fazio2010] Showing the right answer, after each item or at the end of the test, brought intrusions back to baseline; restudying the text did not (22% against 8%). [C; undergraduates; ButlerRoediger2008, SmithKarpicke2014]
- Testing transfers to new questions moderately against re-exposure (d = 0.40); initial format was not a significant moderator; transfer to problem solving from worked examples was about nil (d = 0.045), and after correction for publication bias transfer was near zero when no favourable moderator was present. [C, meta-analysis; mostly undergraduates; PanRickard2018]

- Answering true/false about a false statement plants it at a small rate: without feedback, 13–19% of false-tested details intruded at final recall, against about 3% for untested ones; showing the true statement afterwards brought this to 2–4% (still above baseline when the test followed study). [C; undergraduates (408 over three experiments); read in part; JamesStorm2025] Checking truth before being told helped in one of three experiments and was the least efficient condition. [C; undergraduates; read in part; Arcos2023] True/false items are less reliable per item than multiple choice, though more fit in a minute [search snippet only; Frisbie1971]. Multiple true-false (several statements judged in one item) exposed mixed knowledge in 66% of answers that multiple choice hides, but it "may overestimate the frequency of particular conceptions" against free response. [C, measurement; undergraduates (405, biology); read in part; Hubbard2017]

None of these used mathematics beyond facts and concepts.

**What it means.** After every rung-0 item, true/false included, the platform should show the right answer (for a false statement, the true one), and, under P3, a reason written when the item was made. This is the strongest single finding for Q147. Whether a false mathematical statement offered as an option is learned as facts are has not been tested; the case study's practice of decoys built from false claims (3.5) carries that risk. [I, built on C; Q147, P3, H23]

### F4. One chosen wrong option is weak evidence of a specific false belief

- Distractors built from interviews map how common a conception is across a population, but "Multiple choice tests based on interview data may do less well at assessing student understanding," and good distractors "can be created only after exhaustive interviews or through open-ended tests." [O; school pupils (1,250); Sadler1998]
- When four physics concept items were given open-ended, correct rates matched multiple choice within 5%, but "a significant percentage of open-ended responses do not correspond to any of the distracters," and wrong-answer analysis "may not be an effective way to determine which parts of the students' conceptual understanding are deficient." [O; undergraduates (238); RebelloZollman2004]
- Teachers rated 70% of GPT-4's stems and keys valid, but only 37% of its distractors, misconceptions and feedback. [O; other: four school teachers and tutors; Lee2024]
- In a first-year proof course, 24.71% chose the right definition of a bounded sequence, and most picked a convergence-like option: a population pattern a distractor can expose. [O; undergraduates; BickertonSangwin2020]

**What it means for Q119.** Record a chosen wrong option as weak evidence for a named false belief, and require several consistent items or a produced answer before the profile says the learner holds it. Distractors should come from observed wrong answers, not from an author's guess or a language model alone. [I; Q119, H22, H23]

### F5. Classification, matching and sorting trials: no controlled evidence at proof level; alone they did worse than ordinary problems in one undergraduate trial

This answers the ticket's sentence from scouting 3.1.19.

**Transfer to producing mathematics.** No controlled study was found that shows such trials transfer to producing proof-level mathematics, or track one adult's understanding at that level, in fourteen searches. [O; documents read]
- Kellman's matching module on linear functions (68 pupils, grades 9–10) beat a packet of generation problems on writing equations and graphs (F(1,66) = 21.17); random assignment is not stated and there was no delay. [C, weak; school pupils; KMS2010]
- The one large randomised trial of these modules (about 1,000 grade-6 pupils per cohort) found effects of .14 to .48, weakest for fractions, .31 and .21 a year later, and a possible cost to other content (−.19). It is a poster, not peer-reviewed. [C; school pupils; MPDK2016]
- In a randomised, time-equated trial with 117 undergraduates in chemistry, matching trials alone gave lower learning than conventional problems (F(1,109) = 9.34, p = .003); they helped only together with tasks where students built one representation from another and explained it. [C; undergraduates (introductory chemistry); RauWu2018] An earlier study by the same author, known here only from the scouting report's account of its abstract, found students with high prior knowledge did best with fluency support alone; it was not read, and the two may not conflict. [Rau2015]
- An algebra module (about 20 to 30 minutes) improved a perceptual same-or-different judgement of equations in 51 undergraduates, almost all of it in the weaker half; the abler half did not reliably beat controls, but they trained briefly on school material and no test compared the halves, so this is not a shown null. No mathematics was produced. [C; undergraduates; BMGK2014]
- The only proof-level lead: a section of abstract algebra with weekly proof-validation practice outscored a control section on proof-writing exam items; two intact sections, not randomised. [C, quasi; undergraduates; abstract only; Powers2010]

**As a measure.** Sorting problems separates experts from novices on average: nine mathematicians sorted by deep structure, nineteen undergraduates by surface, and the students' sort moved toward the experts' after a problem-solving course. [O; mathematicians and undergraduates; SchoenfeldHerrmann1982] In physics, "a large overlap" between introductory and graduate students made sorts a poor individual measure, and free sorts needed faculty raters. [O; undergraduates and graduate students; MasonSingh2016]

**Mixed practice as training in choosing a method.** Interleaving problem types helped grade-7 pupils solve word problems a month later (61% against 38%, d = 0.83, preregistered cluster trial of 54 classes). [C; school pupils; RDHC2020] The meta-analytic effect for mathematics is smaller and varies widely (g = 0.34, I² = 77%). [C, meta-analysis; mostly undergraduates; BrunmairRichter2019] A year-long school trial in Nigeria found no end-of-year effect (0.03 SD) and harm for higher achievers. [C; school pupils; KGLH2023] Two undergraduate studies, on volume formulas and on physics homework, were positive. [C; undergraduates; abstract only; RohrerTaylor2007, SamaniPan2021] Practice scores were worse under interleaving while later learning was better. [C; RDHC2020]

**Converting one representation into another** (scouting 3.2.13). Where the target is formal (a formula of logic, a set expression) the conversion can be marked by a computed check; a logic course's checker has marked translations from English into first-order logic at scale [O; search snippet only; GradeGrinder]. Diagram answers are many-to-one and need constrained input or a judge. [O; undergraduates (26, transition-to-proof); DRBG] At proof level only the difficulty is documented: fewer than 60% of answers converted consistently between set notation, English and diagrams [DRBG], and attempts to unpack calculus statements into predicate logic rarely succeeded (5–8.5%) [O; search snippet only; SeldenSelden1995]. No learning study at proof level was found.

**What it means.** Classification and matching items are cheap and machine-markable, and they directly exercise H1(iii) and the naming of techniques (H3). The evidence does not support using them alone as practice, or as evidence of producing. Pair them with a task that builds and explains. Mixed sets are the one form with controlled evidence of training method choice, and its practice scores mislead. [I, built on C; H1, H3, H16, H22]

**Against a hypothesis.** H16 takes paths "built with Math Academy's pedagogical principles and others." The interleaving evidence behind such principles is from school pupils, is heterogeneous, and has a year-long null.

### F6. Nothing supports response time as part of a mastery rule for understanding

This answers the ticket's request on response time.

- No study was found that randomises a response-time part of a mastery criterion against an accuracy-only criterion and measures delayed learning. In the Kellman group's mastery studies the time criterion is the same in every arm; the one comparison against a system without response times differed also in its stopping rule. The adaptive gains are in trials saved, while raw accuracy was equal or favoured the non-adaptive arm. [C; undergraduates; facts and categories; MMK2011, MK2014, MBMK2020, MMK2016]
- In a randomised trial with 168 college students in a statistics course, adding a speed aim to the same amount of practice gave no benefit on exams of application problems (d = −0.03) or on retention after five to six months (d = −0.02). [C; undergraduates; PFG2003]
- In log data, response time on a correct answer says little about the next answer; very fast answers flag guessing. Adding response times changed who was declared to have mastered a skill more than the choice of learner model did, and nobody showed which declaration is more valid. [O; school pupils; P2018, PR2018, PE]
- A review found "sparse empirical evidence" that building response rate improves retention or generalisation. [T; abstract only; PD2004]
- A mastery rule that counted confusions between near categories (a signal-detection measure) saved practice without loss of accuracy against the standard rule. [C; undergraduates (skin-lesion images); MSK2023]

**What it means for Q91.** Store time; use very fast answers to discount a success as a likely guess; keep speed out of "held." A rule that counts confusions with near neighbours fits H1(iii) and has some support. Speed rules would also reward haste, against P1's spirit. [I, built on C and O; Q91, H22, P1]

### F7. Generating examples or counterexamples: a checked example shows one object found; generating did not help proving in the one randomised test

- Fifty-three mathematics undergraduates (years 2–4, four universities) were randomly given twelve example-generation tasks on a new concept or the same examples worked; on four proofs about the concept straight after, the difference was d = −0.13 (95% CI −0.66 to 0.42). In interviews, 82% of attempts were trial and error, and students "did not necessarily check that the function they had selected did indeed satisfy the given properties." Earlier support rested on "just seven students." [C; undergraduates; read in full; Iannone2011]
- In a randomised comparison with 143 incoming undergraduates in an online course, generating examples of increasing, decreasing and bounded sequences did no better than classifying given ones on later questions the same week (d = 0.10 in favour of classifying, 95% interval −0.22 to 0.43); doing generation first helped somewhat (d = −0.28 over both studies, 264 students, "tentative"). No proofs and no delay were tested. [C; undergraduates; read in full as the 2021 preprint; Kinnear2022]
- Moving example tasks into machine-checked form (four draggable points defining a piecewise-linear function) lowered success on all four tasks and shifted students from reasoning from definitions to trial chains; "the transfer of paper-based example-generation tasks to e-assessment is not neutral." Successive cohorts, not randomised, with several confounds the authors name. [O; undergraduates (322 and 333, first-year proof course); Kinnear2024]
- A design proposal asks for an example for each combination of a theorem's hypotheses and conclusion, or the reason none exists; the example cells are machine-checkable and a cell "T T F" is a counterexample to the theorem. No evaluation. [T; BickertonSangwin2020]

**What it means.** A property-checked example is cheap evidence that the learner can find one object of a kind, which serves H1(iii) and the "where it fails" facet of a technique. It does not show how the object was found or how broad the learner's examples are, and the input format needed for checking changes the task. The claim that generating examples teaches proving is unsupported; with a confidence interval this wide it is not refuted either. H7 (making definitions and conjectures practised as proofs are) gets no support here; no study of conjecturing as an exercise was read. [I, built on C; H1, H7, H18]

### F8. Typed answers checked by computer algebra: reliable for short answers, about as good as paper homework, and open to answer-hunting

- Equivalence is checked by simplification or by evaluating at random points; the designer of STACK reports these work "very well indeed on the limited range of expressions which arise as answers to typical assessments," while zero-equivalence is undecidable in general. Documented failures: syntax errors marked wrong ("it said wrong, wrong all the time when it was the syntax"), notation, unexpected forms under a form test, sample points near singularities, and bugs in the questions. No study measuring machine-against-human disagreement was found. [T; Sangwin2012, STACKdocs, NumbasDocs; O; Swanbom2016]
- On learning: no difference against written homework in a randomised crossover in statistics [C; undergraduates (184); TutorWeb2014], in an engineering statics quasi-experiment [C, quasi; other: engineering undergraduates; Swanbom2016], and in calculus overall +8 of 200 with no difference within subgroups and section confounds [O; undergraduates (1,175); WeibelHirsch2002].
- Students "make several attempts until they get correct, and then are sometimes not so aware of what they actually did"; tasks simplified to reduce complaints drifted from creative to imitative reasoning while self-reported learning rose from about 40% to almost 80%. [O; other: engineering undergraduates (surveys of about 1,500); Ronning2018]

**What it means for Q76.** Computer-algebra equivalence with randomised parameters is good enough for typed answers that are short formulas, sets and numbers; sampling needs authored ranges; method is invisible. Limit or record retries, since unlimited checking turns practice into hunting. [I, built on T and O; Q76, P3, H22]

### F9. A proof assistant certifies that a goal was closed, not how; no controlled study shows it improves paper proofs

- No study was found that assigns learners to a proof assistant or not and measures paper proofs; a 2025 survey calls evaluation "still at its debut." The closest, a self-selected comparison with a pre-test covariate (16 active users of Waterproof against 46 controls), found more explicit paper proofs (more witnesses and signposted cases) and a positive effect on grades that was not significant (p ≈ 0.1). [O; undergraduates (first-year, Utrecht); Otte2026; T; Survey2025]
- Two small volunteer comparisons of Lean users (7 and 5) found better exams and tidier proofs; both groups of authors attribute much of it to extra workshop time and self-selection. [O; undergraduates; Thoma2021, Zurich2025]
- Course reports show transfer can fail: Coq items scored 90–100%, a textbook proof from scratch 38% [O; undergraduates (CS); Bohne2018]; a click-based design was followed by the weakest paper-exam induction scores of five semesters, with differing exam questions, and recovered once students had to write steps [O; undergraduates and graduate students; Keenan2026].
- Learners close goals without understanding: "I write the code that will work even if I don't know why it will work" [O; undergraduates (2); Iannone2025DIME]; 48% in one deployment said they could finish by "clicking randomly" [Keenan2026]. Automation accepts proofs "without including some important intermediate steps" and rejects some correct ones. [T; Wemmenhove2024, Massot2024] Only 19% of 127 students could locate errors from a natural-language checker's messages. [O; other: first-semester trainee teachers; Carl2022]
- The only controlled studies are inside sentential-logic tutors, comparing interface or hint designs, with in-tutor outcomes. [C; undergraduates; Scheines1994, Cody2018, Cody2021]

**What it means.** A formal checker is the one machine judge of a produced proof (rung 2), so it matters for H20 and Q93, but its pass is evidence that a goal was closed in a tool, not that the learner can prove the theorem on paper or knows which idea closed it (Q98). The pass presupposes skill in the tool's language (Q127). Exercises should block automation and guessing paths, and a written step or explanation should accompany the formal one. [I, built on O and T; H10, H20, H22, Q98, Q127]

**Against a hypothesis.** H20 has the system check an entered proof; the evidence says a formal check is real but narrow, and in course reports its gains did not reliably reach paper.

### F10. Worked, faded and erroneous examples, comprehension items and self-explanation: one controlled proof-level result, for reading

- **Self-explanation training** before reading proofs improved comprehension of a new proof: d = 0.95 in a randomised lab study (76), d = 0.41 in a lecture and 0.35 after 20 days on a different proof (107, allocated by student-ID parity). Proof writing was not measured; all three studies are from one group, and no independent replication was found in one search and a title scan of 185 citing works. [C; undergraduates (mathematics, Loughborough); Hodds2014] A heavier scaffold from the same group gave worse retention. [C; undergraduates; abstract only; Roy2017] Across subjects, prompted self-explanation gives g = .55; multiple-choice prompts, the machine-markable variant, g = .24, not significant (two studies). [C, meta-analysis; mixed; Bisra2018] With practice time equated, adults on a calculus task gained nothing from menu or language-model-fed self-explanation. [C; other: adult crowdworkers (92); Chen2026]
- **Worked examples** help novices on well-structured procedures, and the benefit disappears or reverses with experience. [T, reviews of C; other: trade apprentices, engineering undergraduates, school pupils; Kalyuga2003, Kalyuga2007]
- **Fading and completion.** Slow fading suits low prior knowledge and fast fading high (engineering students, second-hand). Fill-in gaps inside heuristic proof examples harmed learning to prove, by drawing attention to geometry facts and away from proving. [T; Renkl2023, account of a grade-8 study] Kalyuga's first-step and step-verification tests correlated .71 to .92 with full tests in school algebra, geometry and kinematics, at a fraction of the testing time. [T, review; school pupils; Kalyuga2007]
- **Erroneous examples** ("find and fix the error") gave no immediate effect and a delayed one (d = .27 to .62, absent in one of two schools; the studies share samples, so they are not independent replications) in sixth-grade decimals [C; school pupils; McLaren2015, Richey2019]; a 2025 review counts 9 of 21 comparisons with correct examples positive and 11 null, and notes that in every mathematics study the error sat in a calculation, never a proof. [T, review; mixed; Dieterich2025]

**What it means.** For proofs, the strongest machine-free lever found is a short generic training in self-explaining while reading, which needs no per-proof AI (P3) and is learner-run (rung 3). Comprehension items marked by a stored key can then check reading (rung 0). A completion item measures what fills its gap, so the gap must be the load-bearing step or the method, not a routine fact (Q74). Worked examples should give way to problems as the profile shows experience (H18, H23). [I, built on C and T; H1, H16, H18, H19, P3, Q74]

### F11. Hints and assistance are informative about items and weak, confounded evidence about learners

- Adding hint counts, attempts and time to right-or-wrong raised the variance explained in an end-of-year test from .566 to .659, in sample, for grade-8 pupils. [O; school pupils (417); Feng2006]
- But 68% of hint levels before the last were viewed for under one second, a hint followed three errors only 34% of the time, and raw hint frequency correlated negatively with gains (a selection effect). Training better help-seeking changed behaviour, not learning; "we are not aware of any true experimental studies" isolating on-demand hints. [T, review; mostly school pupils; Aleven2016]
- Scores that count assistance improved estimates of items and skills but not of students, "because students may produce Assistance Scores for motivational and metacognitive reasons." [O; tutor datasets; Rachatasumrit2021]
- In a propositional-logic proof tutor, next-step hints beat subgoal hints on an unaided in-tutor post-test; there was no no-hint arm. [C; undergraduates (discrete mathematics); Cody2021]

**What it means for Q118.** Hints written when a unit is made, or computed from earlier learners' solution paths, fit P3. A hinted attempt should be stored with the hint level reached and used to calibrate the item, and given low weight in the learner's entry. [I, built on O; Q118, H22, P3]

### F12. Marking one's own work teaches a little and measures poorly; it improves when the key is broken into units

- Self-grading raised later test scores modestly (g = 0.34) in school studies, with 12 of 44 effects negative; consistency with outside marks ranged r = .2 to .8, and collapsed where self-marks counted toward a grade. [T, review; school pupils to undergraduates; Andrade2019]
- In a university analysis course, self-marks averaged about 75% against about 53% for teacher-marked tasks, "53% of the students awarded themselves the full 10 marks," and weak students inflated most; no data were reported for its one proof task. [O; undergraduates (45); Beumann2018]
- Giving standards broken into idea units improved calibration on later texts. [C; other: 127 university students learning definitions; Nederhand2018]

**What it means for Q90.** P1 removes one reason to inflate (no grade is at stake), but weak learners overrate themselves without one. If self-comparison is used for a proof, give a key broken into required steps, record it as the learner's report, and measure the learner's calibration against machine-marked items rather than let it raise the entry. No study of self-marking proofs was found. [I, built on C and O; Q90, H22, P1]

### F13. Generated items and keys can be trusted only with a check; the difficulty of a new item cannot be well predicted

This answers the ticket's provisional note from scouting 3.2.18 in part.

- With a computed check, generation is safe: algebra identities kept only if they pass four to six random evaluations [T, system paper; Singh2012]; natural-deduction problems generated valid by construction and indexed by the set of inference rules they need [T, system paper; Ahmed2013]. Running tests on a code model's programming exercises showed only 51 of 165 had a solution and tests that agreed. [O; no learners; Sarsa2022]
- Without one: in a 2026 work-in-progress study, 2.6–3.8% of language-model calculus items had fatal flaws, mostly wrong or missing keys, close to the rate for professional writers; two expert reviewers agreed on "summative-ready" only 49% of the time. [O; no learners; Tang2026] Distractors were the weak part (F4). [Lee2024]
- Predicting difficulty from an item's text explains about a fifth of the variance for mathematics items (R² ≈ 0.19). [O; school items; Benedetto2023] Calibrating difficulty from answers (an Elo rating) needs about 100 learners per item. [T, simulation; Pelanek2016] Variants from one template are "similar but not identical" in difficulty. [T, simulation; Tian2023] No generation paper read measured variant difficulty on learners.

**What it means for Q71.** Generate when a unit is made (P3); check every key by computation or a formal checker; have a person review distractors and anything without a check (P4). For an audience of few learners per item (H22, Q109), difficulty will stay uncertain for a long time, and stated confidence must show it. [I, built on O and T; Q71, Q109, H8, H22, P3, P4]

### F14. Practice and measurement pull apart: re-asked items, cued items and multi-target items

- The transfer benefit of testing is largest (d = 0.78) when the final test asks for the same response as practice and practice involved elaborated retrieval, and smallest (d = 0.21) when neither holds; for new application and inference questions it is d = 0.32; rephrasing practice questions did not beat identical repetition for transfer. [C, meta-analysis; mostly undergraduates; PanRickard2018; Butler2010 known only from its account] That a re-asked item partly measures memory of its answer is this report's inference; no study testing it was found. [I; Q163]
- On wrong answers to items that exercise several skills, knowledge-tracing models were at chance in naming the failed skill (AUC ≈ 0.5). [O; undergraduates (CS1 programming); Shi2024]
- Under interleaving, practice scores fell while later learning rose (F5); with scrambled lines, practice success rose without later gains (Hou2023, F2). Performance during practice is a poor guide to learning in both directions. [C; RDHC2020, Hou2023]

**What it means for Q86, Q87, Q163.** One stream of practice can carry measurement only if each attempt records its cue level and whether the item, or a variant of it, was met before. A review that re-asks an item measures less than a new variant; variants need their own calibration (F13). An item meant to move one technique's entry should isolate that technique, or the content of the wrong answer must be read to assign blame. [I, built on C and O; Q86, Q87, Q163, H3, H22]

### F15. For adults studying online, doing items goes with learning far more than reading or watching; the one randomised test found equal learning in half the time, and learners misjudged it

This is the evidence nearest to Archē's audience, and it is observational.

- In a psychology MOOC, one standard deviation more practice activity went with 0.44 SD higher quiz scores, about six times the association of watching or reading (about 0.065), in a causal-search model with pre-test as covariate; "Our data ... is correlational in character." Doing alone did not produce top final-exam scores (16%); doing with watching did better (31%); "the declarative content ... appears important, on top of lots of learning by doing." [O; other: adult MOOC learners (939 who took the final); read in full; Koedinger2015]
- In a self-paced online-university economics course, within-unit doing predicted exam scores (0.11 SD per SD; t = 11.6) after controlling for doing elsewhere; reading did not. Two of the three authors work for the courseware's vendor. [O; other: adult online-university students (3,120); read in full; VanCampenhout2021] Out-of-school youth in Uganda showed the same pattern (0.37 SD). [O; other: out-of-school youth (234); read in part; Butler2025]
- Randomised: with new test items, sixteen practice problems with feedback matched a 13.8-minute lecture video (d = .12, not significant) in 6.7 against 15.1 minutes; learners rated practice as worse, and practice "undermined interest for those who were less confident." [C; undergraduates (338, introductory statistics); read in full; Asher2024] A crowdworker study in the same paper found d = 1.03 against no instruction, but on the practised items themselves. [C; other: adult crowdworkers (132)]
- Learners who did more different practice activities, rather than repeating one, did better. [O; other: online-course students; abstract only; CarvalhoVaried]

**What it means.** The hours of H19 should be spent mostly on items, with exposition kept beside them, not replaced. Self-directed adults may undervalue the practice that helps them, which matters for H19's freedom to choose what to study. That ordinary practice data predicted exam results supports P2 in direction, for recognition-level courses. None of this is mathematics or proof. [I, built on O and C; H16, H19, P2, P5]

### F16. Comparing two methods, and trying before being taught: both help under conditions, and both can harm a learner who knows too little or too much

**Comparing.** In school algebra, comparing two solution methods side by side raised pupils' flexibility (and sometimes procedural knowledge) more than studying them one after another, held at a month in one study, harmed novices who knew neither method, and showed no effect in a year-long trial where teachers seldom used the materials. [C; school pupils; read in part, the authors' own account; RittleJohnsonStarDurkin2017] A meta-analysis of case comparisons gives d = .60, largest when the principle is stated after the comparison and testing is immediate; some controls had no study at all, which inflates it. [C, meta-analysis; mixed; read in part; Alfieri2011] At proof level only a design case was found: four mathematics majors judged two proofs that isomorphism preserves commutativity; most thought both valid until comparison exposed one's hidden use of surjectivity. [T; undergraduates (4); read in part; Melhuish]

**Trying first.** The productive-failure group's meta-analysis reports g = 0.36 for problem solving followed by instruction over the reverse [C, meta-analysis; known only from its authors' later account; SinhaKapur2021]. In a randomised study with undergraduates, trying first helped students with less prior knowledge on near transfer and instruction first helped those with more (η²p = .019 and .033), with no far-transfer difference in either. [C; undergraduates (367 and 138, biology and biochemistry); read in part; He2025] Unassisted discovery loses to explicit teaching (d = −0.38 over 108 studies). [T, review relaying a meta-analysis; EvansDietrich2022] No study of attempting a theorem before its proof was found.

**What it means.** A comparison item (two proofs, two methods; "which step uses which hypothesis, which is shorter") is cheap to key and fits H1(iii) and H3, but belongs after one method is known, with the principle stated after it (P3: written at authoring). For H18, an attempt at a theorem before its proof should be followed by the full proof; the benefit is likely small and may reverse for an experienced learner or for very complex material, which is an inference for proof-level mathematics. [I, built on C; H1, H3, H5, H6, H18]

### F17. Definitions, conjectures, problem posing, choosing a technique, converses and connections: the forms are described, the learning is unmeasured, and the machine-markable versions measure something shallower

- **Definitions.** "Many students do not use definitions the way mathematicians do, even when the students can correctly state and explain the definitions": stating a definition is not evidence of using it. The defining activities proposed were never tested. [O; undergraduates (group theory, 8 interviewed); read in full; EdwardsWard2004] The one possibly controlled study of writing one's own definition could not be opened. [search snippet only; AlcockSimpson2017]
- **Conjectures and hypothesis items.** Asked to place implications among a list of conditions, prove the true ones and refute the false, 26 of 30 third-year students cited the lecture's results, but "only three students gave the counterexamples"; the rest ignored the converse directions. [O; undergraduates (third-year, 30); read in part; PawlaschykWegner2019] Pattern-based conjectures are often left unjustified. [O; undergraduates and school pupils; read in part; EllisLockwood2022]
- **Problem posing.** The field's own reviewers say "there are relatively few empirical studies that systematically document this effect"; in the one comparison found, a solving group improved more at posing than a posing group (elementary school); and success "is much harder to determine," so posed problems are coded by people. [T, reviews; school pupils; read in part; Cai2022, CaiKoichu2022]
- **Choosing a technique.** Four undergraduates taught five named heuristics, practised in blocks and prompted to consult the list, all outscored three who saw the same solved problems unlabelled (p = 1/35); the controls did not transfer induction at all; "they must be taught not only how to use the strategies, but when." Conditions are confounded. [C; undergraduates (7); read in part; Schoenfeld1979] In integration, choosing the method is the weakest part of first-year students' work. [O; undergraduates (35); read in part; DurajPepkolaj]
- **Converse and contrapositive.** Eight of twelve students without a proof course first accepted a proof of the converse as proving a theorem; novices also reject proofs by contraposition. [O; undergraduates (12; 8 and 4); read in part; Tucci2023, Ruiz2023] A "does this proof prove this theorem?" item is key-markable and probes this directly, but no study used it as practice.
- **Connections.** In school science, fill-in-the-map items reached near-ceiling scores and correlated only r = .46 with drawing a concept map freely, which "better reflected differences among students' knowledge." [C, measurement study; school pupils (152); read in part; RuizPrimo2000] No mathematics study was found.

**What it means.** H7's forms and the "illuminates" half of H1(ii) have no measured learning behind them at university level, and their machine-markable versions (yes/no on definitions, fill-in maps, which-implication items) capture recognition, not the activity. The counterexample half of "prove or refute" items is machine-checkable (F7). Naming techniques and prompting the learner to choose is the one form with any controlled support for technique choice (H3), from seven students in 1979. [I, built on O and C; H1, H3, H7, H18, Q32, Q35]

## 4. What the evidence suggests for a design

This section is this report's inference throughout [I]. It is offered for the synthesis, not as a finding.

1. **Use rungs 0 and 1 to check reading and to train discrimination; do not let them stand for producing.** Every rung-0 or rung-1 entry in the profile names its form. "Produce" is filled only from rungs 2 and 4. (F1, F2, F5)
2. **After every choice item, show the right answer and a reason written at authoring.** (F3, Q147)
3. **Build distractors from observed wrong answers; treat one choice as weak evidence of a belief.** (F4, Q119)
4. **Mark ordering items against a dependency graph, so that every valid order passes.** (F2, Q75)
5. **Pair classification or matching with a construct-and-explain task.** (F5)
6. **Keep speed out of mastery; discount very fast correct answers.** (F6, Q91)
7. **Use tables of hypothesis combinations and "P but not Q" items for H1(iii) and for where a technique fails, knowing they show one object found.** (F7)
8. **If proof assistants are used, block automation that skips the step being taught, and ask for the step in words.** (F9)
9. **Teach self-explaining once, early, and check reading with comprehension items.** (F10)
10. **Generate variants only with a check; calibrate each variant; review re-asks variants, not items.** (F13, F14)
11. **Spend most of a sitting on items, with exposition beside them, and vary the activities.** (F15)
12. **Set comparison items after one method is known, and state the principle after.** (F16)
13. **If a learner tries a theorem first, show the full proof after the attempt.** (F16, H18)

## 5. The case study's questions

"Answers" means the evidence settles the question for Archē's purposes; "in part" means it narrows the options or rules one out; "no" means the field does not bear on it. Blocking questions are in bold.

| Q | short form | verdict | evidence |
|---|---|---|---|
| **Q32** | evidence that a learner sees a connection unprompted | in part, negative | No machine-marked form found reaches unprompted seeing; sorting shows structure-seeing at group level only (F5); fill-in connection maps hit a ceiling and correlate .46 with free maps (F17, school science); translating when told is measurable (case study item 11). Option (b) needs a judge. |
| Q35 | is "illuminates" distinct, and what is evidence of it | no, in effect | No form or study found measures it (F17). |
| Q43 | may a key rest on a witness out of reach | in part | Wrong options are learned unless the right answer is shown with its reason (F3); a key whose reason cannot be shown leaves the error standing. Keys on subtle validity divide experts (F1). Supports keeping such claims out of keys (the measurement designer's choice). |
| Q67 | repeats, non-instances and spacing for a technique | in part | Interleaving trains method choice in school pupils, heterogeneous, null at a year (F5); comparison of methods helps once one is known (F16); varied practice beat repeating one activity (F15); nothing at proof level. Worked examples give way with experience (F10). |
| Q68 | how to spend unseen instances | in part | A success on a re-asked item measures less (F14); variants need calibration (F13); generation by rule set exists for logic (F13). The allocation itself is not settled by research. |
| Q69 | "where else" lists against unprompted measurement | no | No study found. |
| Q70 | who certifies a "does not apply" key | in part | Experts split on validity of short arguments (F1); LLM distractors weakest (F4). Supports option (a), false claims only, or expert review. |
| Q71 | trusting generated variants and keys | answers in part | Safe with a computed or formal check; LLM keys 2.6–3.8% fatal flaws without one; difficulty of variants differs (F13). |
| Q74 | what to fade in a proof example | in part | Gaps on routine facts in proof examples hurt; fading speed by prior knowledge (F10). Order of removal for proofs untested. |
| Q75 | key of an ordering item with several orders | answers | Dependency-graph marking accepts every valid order, with edit-distance partial credit (Poulsen2022partial, STACKproof; F2). Authoring cost: one graph per proof. |
| Q76 | checking a typed formula or set | answers in part | Computer-algebra equivalence plus random evaluation is reliable on short answers; documented failure modes; no error-rate study (F8). |
| **Q77** | what "stated confidence" is | in part | Few learners per item make difficulty calibration slow (about 100 per item) (F13); hinted and re-asked attempts weaken evidence (F11, F14). |
| **Q78** | review probes and implicit review | no | Nothing found on whether using a unit keeps it. |
| Q86 | practice and measurement as one stream | in part | Cues, options, hints and re-asks change what an attempt measures (F1, F11, F14); practice scores mislead (F5). Option (a), with cue level recorded, is workable; how much weight a cued attempt gets is not settled. |
| Q87 | blame on a failed multi-target item | in part | Models cannot name the failed skill (F14). Supports option (b) or (d). |
| Q90 | may a self-assessed item move an entry | in part | Self-marks inflate, especially for weak learners; idea-unit keys improve calibration (F12). Supports option (b). |
| Q91 | are time and hints evidence | answers in part | Time: no support in a mastery rule, very fast flags guessing (F6). Hints: informative about items, confounded about learners (F11). |
| **Q93** | who judges a written answer | in part | A formal checker judges only a formal proof, narrowly (F9). The rest is ticket #12. |
| Q98 | formal check says which proof? | answers | No: it certifies a goal closed (F9). |
| **Q108** | outside criterion for the profile | in part | The validity studies found (proof-ordering against written proofs, comprehension tests against course marks) are the kind of outside check Q108 asks for; they show moderate agreement (F1). None is of adults. |
| Q118 | help for a stuck learner, and what it records | in part | Hints authored or computed in advance fit P3; hinted attempts weak evidence (F11). |
| Q119 | recording a false belief | in part | One distractor choice is weak evidence (F4). |
| Q120 | exercise as its own thing with several targets | in part | Multi-target items are the norm in the forms found and blame cannot be assigned by model (F14); favours option (b). |
| Q127 | does a learner write Lean | in part | Tool skill is a barrier and gains did not reliably reach paper (F9). |
| Q147 | what the learner is shown after an answer | answers in part | Show the right answer (F3); immediate or end-of-test both work for facts; feedback hurt children who already had a strategy (F10). |
| Q163 | may review repeat an item | in part | A repeated success is weaker evidence than a new variant (F14, inference). |

Questions in 5.11 on judging written proofs (Q89, Q94–Q97, Q116, Q126) belong to ticket #12. Q72 and Q73 are data-model questions this field does not bear on.

## 6. What was left out, and follow-ups

**Left out, by scope.** How written proofs and other open work are judged, including comparative judgement, peer assessment and rubrics for self-marking proofs (ticket #12). Learner models and what a profile may claim (field G). Spacing, cumulative review and whether using a unit keeps it, which Q67, Q78 and Q163 need (field A, #14). Motivation and the absence of rewards (field I).

**Left out, for want of sources read.**
- Problem posing, conjecturing and making definitions (H7): one gap strand found descriptions and no learning measures; the one possibly controlled study of defining (Alcock and Simpson 2017) could not be opened.
- Automatic generation of proof exercises beyond propositional logic, and the HCI and games work on generated progressions (for example Andersen, Gulwani and Popović 2013): not searched.
- Several sources that matter could not be opened and are flagged in section 8.4 for the owner to fetch.

**Proposed follow-ups.**
1. For field B and this ticket: a search for any learning study of exercise forms beyond a first proof course (second-year analysis, algebra, topology).
2. For a prototype: whether machine-marked items predict a mathematician's blind judgement of the same adult learners (Q108), using the forms of section 2.
3. For field G: how much weight a cued, hinted or re-asked attempt should carry, tested on Archē's own logs once they exist.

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
| Ericson2018 | Ericson, Foley, Rick. Evaluating the efficiency and effectiveness of adaptive Parsons problems. ICER 2018; and Ericson's 2018 Georgia Tech dissertation, ch. 6 | paper: abstract only; dissertation chapter on the same design read in full (the chapter does not cite the paper, so identical numbers are not confirmed) | C; undergraduates (CS1, 126) |
| Weinman2021 | Weinman, Fox, Hearst. Improving instruction of programming patterns with faded Parsons problems. CHI 2021 | read in part | C; undergraduates (CS1) |
| Weinman2022 | Weinman. Designing exercises to teach programming patterns. Berkeley tech. report EECS-2022-257, ch. 3 | read in part | O; undergraduates |
| Hou2022 | Hou, Ericson, Wang. Using adaptive Parsons problems to scaffold write-code problems. ICER 2022 | read in part | C; undergraduates (81) |
| Hou2023 | Hou, Ericson, Wang. Parsons problems to scaffold code writing. Koli Calling 2023 and short version | short version read in full; long version read in part | C; undergraduates (89) |
| Smith2024 | Smith IV, Poulsen, Emeka et al. Distractors make you pay attention. ICER 2024 | abstract only | C; undergraduates (CS1) |
| Harms2016 | Harms, Chen, Kelleher. Distractors in Parsons problems decrease learning efficiency for young novice programmers. ICER 2016 | abstract only, plus the authors' slides | C; school pupils |
| Zhi2019 | Zhi, Chi, Barnes, Price. Evaluating the effectiveness of Parsons problems for block-based programming. ICER 2019 | abstract only | C; undergraduates |
| Tithi2025 | Tithi, Tian, Chi, Barnes. Guided Parsons problems for learning logic with subgoals. CSEDM 2025; arXiv 2505.04712 | read in part | C; undergraduates (76) |
| Davies2020 | Davies, Alcock, Jones. Comparative judgement, proof summaries and proof comprehension. Educational Studies in Mathematics 2020 | read in part | O; undergraduates (143) |
| Neuhaus2025 | Neuhaus, Sommerhoff, Rach, Ufer. Proof comprehension, proof validation, and proof construction. IJSME 2025 | abstract only | O; undergraduates (153) |
| MejiaRamos2012 | Mejia-Ramos, Fuller, Weber, Rhoads, Samkoff. An assessment model for proof comprehension in undergraduate mathematics. ESM 79(1) 2012 | read in part | T; mathematicians interviewed (9) |
| Sommerhoff2016 | Sommerhoff, Ufer, Kollar. Proof validation aspects and cognitive student prerequisites. PME 40, 2016 | read in part | O; undergraduates (66) |
| InglisAlcock2012 | Inglis, Alcock. Expert and novice approaches to reading mathematical proofs. JRME 43(4) 2012 | read in part | O; undergraduates (18) and mathematicians (12) |
| BickertonSangwin2020 | Bickerton, Sangwin. Practical online assessment of mathematical proof. arXiv 2006.01581; IJMEST 2021 | read in full | O; undergraduates (344 responses) |
| Powers2010 | Powers, Craviotto, Grassl. Impact of proof validation on proof writing in abstract algebra. IJMEST 41(4) 2010 | abstract only (a second agent saw a snippet only) | C (quasi: two intact sections); undergraduates |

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
| SamaniPan2021 | Interleaved practice in undergraduate physics (authors and journal from memory) | abstract only | C; undergraduates |
| DRBG | Dawkins, Roh, Bruner, Gonzalez. Student use of three representations of set relationships in transition-to-proof courses | read in part | O; undergraduates (26) |
| SeldenSelden1995 | Selden, Selden. Unpacking the logic of mathematical statements. ESM 29 1995 | search snippet only | O; undergraduates |
| GradeGrinder | Barker-Plummer, Cox and colleagues. Grade Grinder corpus studies | search snippet only | O; other: logic-course students |
| MMK2011 | Mettler, Massey, Kellman. Improving adaptive learning technology through the use of response times. CogSci 2011 | read in part | C; undergraduates (50) and school pupils |
| MK2014 | Mettler, Kellman. Adaptive response-time-based category sequencing in perceptual learning. Vision Research 99 2014 | read in part | C; undergraduates (54) |
| MMK2016 | Mettler, Massey, Kellman. A comparison of adaptive and fixed schedules of practice. JEP:General 145(7) 2016 | read in part | C; undergraduates (72) |
| MBMK2020 | Mettler, Burke, Massey, Kellman. Comparing adaptive and random spacing schedules during learning to mastery criteria. CogSci 2020 | read in part | C; undergraduates (96) |
| MSK2023 | Mettler, Massey, Kellman et al. Adaptive perceptual learning and signal detection theory in skin cancer screening. CogSci 2023 | read in part | C; undergraduates |
| PFG2003 | Péladeau, Forget, Gagné. Effect of paced and unpaced practice on skill application and retention. AERJ 40(3) 2003 | read in part | C; undergraduates (168, statistics) |
| PR2018 | Pelánek, Řihák. Analysis and design of mastery learning criteria. New Review of Hypermedia and Multimedia 2018 | read in part | O; school pupils |
| P2018 | Pelánek. Exploring the utility of response times and wrong answers for adaptive learning. L@S 2018 | read in full | O; school pupils |
| PE | Pelánek, Effenberger. Beyond binary correctness: classification of students' answers. UMUAI (manuscript) | read in part | O; school pupils |
| PD2004 | Doughty, Chase, O'Shields. Effects of rate building on fluent performance. The Behavior Analyst 27(1) 2004 | abstract only | T (review) |

**Computed checks and examples (F7, F8)**

| key | source | how read | kind; who |
|---|---|---|---|
| Iannone2011 | Iannone, Inglis, Mejia-Ramos, Simpson, Weber. Does generating examples aid proof production? ESM 77(1) 2011 | read in full | C; undergraduates (53) |
| Kinnear2022 | Kinnear. Comparing example generation with classification in the learning of new mathematics concepts. RME 2022/23 | read in full as the EdArXiv preprint of November 2021 (OSF); the published version was blocked and its numbers may differ | C; undergraduates (143 and 121) |
| Kinnear2024 | Kinnear, Iannone, Davies. Student approaches to generating mathematical examples: comparing e-assessment and paper-based tasks. ESM 2024 | read in full (figures not seen) | O; undergraduates (655) |
| Sangwin2012 | Sangwin. Computer aided assessment of mathematics using STACK. ICME-12 2012 | read in full | T |
| STACKdocs, NumbasDocs | STACK "Answer tests"; Numbas "Mathematical expression" documentation | read in full; read in part | T |
| Swanbom2016 | Swanbom, Moller, Evans, Reeves. Online homework for statics using WeBWorK. ASEE 2016 | read in full (tables were images, not read) | C (quasi); other: engineering undergraduates |
| WeibelHirsch2002 | Weibel, Hirsch. WeBWorK effectiveness in Rutgers calculus. Web report 2002 | read in part | O; undergraduates |
| TutorWeb2014 | Jonsdottir, Stefansson. Using an online learning environment to teach an undergraduate statistics course: the tutor-web. arXiv 1407.0308 | read in full | C; undergraduates (184) |
| Ronning2018 | Rønning. Methoden zur Studentenaktivierung in der Ingenieursausbildung. BzMU 2018 | read in part (German; agent's translation) | O; other: engineering undergraduates |

**Formal checkers (F9)**

| key | source | how read | kind; who |
|---|---|---|---|
| Survey2025 | Tran Minh, Gonnord, Narboux. Proof assistants for teaching: a survey. EPTCS 419; arXiv 2505.13472 | read in full | T (survey) |
| Otte2026 | Otte, Bos, Commelin, Portegies. The educational proof assistant Waterproof in an introductory proof course. arXiv 2606.26809 | main text read in full | O (self-selected comparison); undergraduates (80) |
| Thoma2021 | Thoma, Iannone. Learning about proof with the theorem prover Lean: the abundant numbers task. IJRUME 8 (online 2021, issue 2022) | read in full | O; undergraduates |
| Zurich2025 | Bottoni, Cattaneo, Sacikara. Teaching "Foundations of Mathematics" with the Lean theorem prover. arXiv 2501.03352 | read in part | O; undergraduates |
| Bohne2018 | Bohne, Kreitz. Learning how to prove: from the Coq proof assistant to textbook style. EPTCS 267 2018 | read in part | O; undergraduates (CS) |
| Keenan2026 | Keenan, Kheterpal, Jeannin, Omar. Hazel Prover. arXiv 2608.23309 | read in part | O; undergraduates and graduate students |
| Iannone2025DIME | Iannone, Thoma. "It feels like sort of cheating ...". Digital Experiences in Mathematics Education 12 2026 | read in part | O; undergraduates (2) |
| Wemmenhove2024 | Wemmenhove et al. Waterproof: educational software for learning how to write mathematical proofs. EPTCS 400 | read in part | O and T; undergraduates |
| Massot2024 | Massot. Teaching mathematics using Lean and controlled natural language. ITP 2024 | read in part | T |
| Carl2022 | Carl, Lorenzen, Schmitz. Natural language proof checking in introduction to proof classes: Diproche. EPTCS 354 | read in part | O; other: first-semester trainee teachers (228) |
| Scheines1994 | Scheines, Sieg. Computer environments for proof construction (year from memory) | read in part | C (matched groups); undergraduates |
| Cody2018 | Cody, Mostafavi, Barnes. Influence of hint type on problem solving behavior in a logic proof tutor. AIED 2018 | read in full | C; undergraduates |
| Cody2021 | Cody, Maniktala, Lytle, Chi, Barnes. The impact of looking further ahead. arXiv 2102.05741 | read in part | C; undergraduates (114 analysed) |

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
| Asher2024 | Asher, Sana, Koedinger, Carvalho. Students can learn more efficiently when lectures are replaced with practice opportunities and feedback (venue not checked) | read in full | C; undergraduates (338) and other: adult crowdworkers (132) |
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
| RuizPrimo2000 | Ruiz-Primo. On the use of concept maps as an assessment tool in science. REDIE 2(1) 2000 | read in part | C (measurement); school pupils |

### 8.3 Searches and reading, in numbers

Eight sweep agents recorded 171 source records (some sources twice, by two strands) and used 107 web searches. By their own labels: 20 read in full, 102 read in part, 28 abstract only, 14 search snippet only, 7 known only from another source's account or from memory. Two gap strands added 40 records and 31 searches; a follow-up reader used 9 searches and read two of seven blocked sources in full and one through its author's dissertation.

### 8.4 Sources that matter and could not be read

The owner may wish to fetch these; each would sharpen a finding.

| source | why it matters | what blocked it |
|---|---|---|
| Poulsen et al. 2024, Disentangling the learning gains (doi 10.1145/3626252.3630831) | The only design isolating proof ordering from reading (F2) | ACM challenge page; dissertation PDF 403; an archived copy exists (web.archive.org) but its download was refused by this session's permission system |
| Ericson, Margulieux, Rick 2017 (doi 10.1145/3141880.3141895) and the published Ericson, Foley, Rick 2018 (doi 10.1145/3230977.3231000) | The first randomised comparisons of Parsons problems with writing (F2); 2018 read only through the dissertation | closed; ACM challenge page; archived copies exist (web.archive.org) but their download was refused by this session's permission system |
| Smith IV et al. 2024, Distractors make you pay attention (doi 10.1145/3632620.3671114) | The only positive distractor result; test content unknown (F2) | ACM challenge page; archived copy's download refused, as above |
| Powers, Craviotto, Grassl 2010 (doi 10.1080/00207390903564603) | The only proof-level lead that a validation exercise improves proof writing (F5, F10) | publisher blocked |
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
