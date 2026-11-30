<!-- STATE
Milestone: draft (30 November 2026). Sweep wf_65cb0a98-17a done; gap pass wf_489b14f7-8b5 running at the time of this push; its findings are not yet in the draft.
Next: fold in gap findings (section 2.5), then attack (fresh agents), corrections, section 7, check, final commit.
Scratch texts are in the session scratchpad and are lost if the session ends; a resuming session should re-download from the URLs in section 8.
-->

# Field H report

## Summary for the owner

DRAFT: summary written last.

## Contents

1. What this report is, and how to read it
2. Findings AI1 to AI22
3. The person opposite the learner (for ticket #33)
4. The case study's questions
5. What the evidence says about each hypothesis
6. What was left out, and follow-ups
7. Objections and answers
8. Sources and how each was read
9. How this report was made

## 1. What this report is, and how to read it

### 1.1 Scope

Field H is AI in learning: what it helps and harms, and how reliable its explanations and grading are. Here "AI" means large language models: programs trained on text that write text, and the tutors, graders and checkers built from them. Older rule-based tutors appear only where they set a baseline.

The report keeps only what could change what is taught, in what units, how it is practised, how understanding is measured, or how the library is made and trusted. It is organised by the four jobs AI could do in Archē:

- **A. AI beside the learner**: as an assistant, tutor or source of hints while the learner studies.
- **B. AI as author and explainer**: writing proofs, explanations, hints and exercises when a unit is made.
- **C. AI as judge of learner work**: grading a proof or answer that a learner writes.
- **D. AI and the trust placed in the library**: checking the library's content, and what learners believe from the labels on it.

Two sibling reports own neighbouring ground. The design question on judging written proofs (ticket #12) designs a judge; this report gives the evidence on how reliable AI judges are and points there. The design question on what must stand in for a teacher and peers (ticket #33) rules on the learner who works alone; section 3 gives it what field H found.

Two terms recur. A **guarded** assistant is one built to withhold answers (it gives hints, asks questions, or refuses to write the solution). An **unguarded** assistant answers whatever it is asked. A note from the scouting report asked that studies of the two be kept apart, and every finding in part A says which it concerns. **Assisted** performance is what a learner does while the AI is available; **unassisted** performance is what they do later without it.

### 1.2 Labels

H1–H27 are the vision statement's hypotheses. P1–P9 are its nine unruled proposals, numbered in its order as the case study does (its section 1.2): P1 no points or leaderboards; P2 after the entrance examination the profile is drawn only from ordinary work; P3 AI is spent when a unit is made, not when a learner acts, so an ordinary sitting needs no live AI; P4 three visible content states (draft, machine-checked, reviewed by a human); P5 one thing of exactly one kind; P6 every connection carries a checkable reason; P7 estimated hours kept out of the daily view; P8 Archē's own Lean project; P9 gaps set build order. Q01–Q165 are the case study's questions. AI1–AI22 are this report's findings (the letters avoid a clash with the hypotheses H1–H27). Source keys such as `Bastani2025` are listed in section 8.

### 1.3 How evidence is graded

Each finding ends with a label in square brackets: the kind of evidence, who was studied, the hypotheses it bears on, and the sources.

- **Kind**: controlled study (people or conditions assigned at random), observation, expert testimony, or our own inference. A meta-analysis is graded by the designs it pools. A **benchmark** is a fixed set of problems on which models are scored by expert graders; it studies models, not learners, and is graded as observation.
- **Who was studied**: school pupils, undergraduates, mathematicians, or "other: …" named exactly (for example "other: adults on an online panel"). For benchmarks the label names the material and the graders.

No source studied the fixed audience: adults who study proof-based mathematics for years for its own sake. Every finding reaches that audience by our own inference. Almost every study of learners lasted one session or one week.

### 1.4 How sources were read

Section 8 labels each source by how it was read in this session: **read in full** (downloaded, text extracted and read; reference lists skimmed), **read in part** (which part is said), **abstract only**, **search snippet only**, **summary only (fetch tool)**, or **known only from another source's account**. A source that matters and could not be read is flagged "owner to fetch". Every number in section 2 from a source read in full or in part was quoted from the extracted text by the agent that read it.

Many sources are preprints from 2025 and 2026. Models change fast: a rate measured on a 2024 model says little about a 2026 one (AI8). Dates are given where they matter.

## 2. Findings

### 2.1 A. AI beside the learner

#### AI1. An assistant that gives answers raised scores while it was available and lowered them afterwards; a tutor built to withhold answers removed the harm but added no gain

In a preregistered trial randomised by classroom, nearly 1,000 Turkish high-school pupils practised mathematics in four 90-minute sessions with no AI, with an unguarded GPT-4 interface ("GPT Base"), or with a guarded one ("GPT Tutor") whose prompt held teacher-written solutions and common mistakes and told it to give hints, not answers. While assisted, scores rose by 0.137 (GPT Base) and 0.361 (GPT Tutor) on a 0-to-1 scale. On the closed-book exam that followed, GPT Base pupils scored 0.054 lower than controls (control mean 0.321), "worse than students in the control arm by 17%"; "this negative effect is essentially eradicated in the GPT Tutor arm, though we still do not observe a positive effect" `Bastani2025`. The authors trace the harm to pupils using the AI as a crutch, not to its errors, though GPT Base gave a correct answer "only 51% of the time". The guarded tutor's problem-specific prompts were "labor-intensive": teachers wrote a solution for every problem.

**Means for Archē.** Help that produces the solution can raise practice scores while lowering what is learned. A guarded tutor avoided this only because a person had written each solution beforehand, which is what P3's authoring-time spending would produce anyway (our own inference). A success while help was available is not evidence of unaided skill (AI4).

[controlled study; school pupils; one school, one term, exam the same day, 2023 model; P3, P2, H22, H18; Bastani2025]

#### AI2. Harm is not the general result: across trials with an unassisted outcome the average effect was small and positive, and harm appeared where the AI did the very task being practised

A 2026 working paper pooled 14 randomised trials that measured learning without the AI afterwards: "the random-effects grand mean across the 14 studies is 0.19 SD (95 percent confidence interval 0.08 to 0.29)" `Contractor2026` (SD is a standard deviation of the control group's scores; 0.19 SD is small). Its own proctored trial gave 211 undergraduates any AI tool while learning an unfamiliar topic: test scores rose 7.2 percentage points (0.28 SD) the same day, and 3.9 points (0.21 SD, p = 0.068) one week later. A textbook-grounded GPT-4 tutor beat a control by 0.34 SD among 334 Berlin university students `Fischer2025`. An unguarded assistant had no detectable effect on learning to code in a German laboratory study (p = 0.580) `Lehmann2025`. A secondary review pooled eight comparisons of guarded or human-supported AI tutors at 0.21 SD [0.05, 0.36], falling to 0.16 SD with an interval including zero when high-risk trials or non-school trials were dropped `Dang2026`. The losses came where learners handed over the task: Bastani's pupils (AI1), and, in Contractor's trial, students who used AI to write their essays, whose advantage "is absent from their unaided essays one week later".

**Means for Archē.** The evidence does not support P3 as a rule about learning, that live AI harms understanding. It supports it as a rule about cost (H25) and about substitution: the AI must not do the work the learner is practising. An AI that only explains, held to the library's own units, is an option the evidence leaves open (our own inference).

[controlled studies, one secondary pool of trials; undergraduates, school pupils, and other: adults on an online panel; single sessions to one week; against P3 as a learning rule; P3, H19, H25; Contractor2026, Fischer2025, Lehmann2025, Dang2026, Bastani2025]

#### AI3. How a learner uses the AI predicted learning better than whether they had it; in proof homework the proof itself was what students handed over

In Lehmann's third study, learners who copied and pasted from the assistant understood the topic less (p = 0.009), and "42% of messages asking for a solution were sent without a single attempt" `Lehmann2025`. In a preregistered trial with 52 professional software developers learning a new library, AI use cut quiz scores "by 15.4% or two grade points (Cohen's d = 0.738, p = 0.010)"; the few who used it to ask conceptual questions scored high `Shen2026`. Contractor's students who asked the AI to explain concepts kept their gains; those who had it write did not `Contractor2026`. In an observational study of 23 first-year linear-algebra undergraduates over a semester of proof homework, "In 53 of the 59 cases (90%), the submission reproduced the LLM's product or revised it only slightly"; "Of the 16 chatlogs that involved checking, only one (6%) ended in copy-paste" `Kontorovich2026`.

The splits by kind of use are not randomised: learners who understand more may choose to explain or check (Kontorovich's own caveat).

**Means for Archē.** A written proof produced with AI help is not evidence of the learner's understanding, and in the one proof-course study it was the proof that was handed over. If any live AI is ever allowed, it should explain and check, never write proof text (our own inference). This bears on Q93 and on what the profile reads.

[controlled studies with non-randomised subgroups, and observation; undergraduates, and other: professional software developers on a crowd-work platform; H20, H22, P2, H1; Lehmann2025, Shen2026, Contractor2026, Kontorovich2026]

#### AI4. Learners overrated what they learned with AI, and assisted performance overrated later unassisted performance

Bastani's GPT Base pupils "did not perceive that they performed worse or learned less"; GPT Tutor pupils "perceived that they performed significantly better" `Bastani2025`. In Lehmann's studies access to the assistant raised perceived learning after controlling for actual learning (p = 0.044) `Lehmann2025`. Among 124 US adults with degrees solving logic puzzles, "for AI users, Phase 3 performance was overestimated by 0.22 reward-rate units on average" `Wu2026`. In part against this, Contractor's treated students predicted the AI's effect about right `Contractor2026`.

**Means for Archē.** The profile should record help as a separate, assisted event, and should credit understanding only from a later unaided attempt (our own inference). Self-report after assisted study is weaker still than self-report in general, which the field G report already found weak (its G12, G13).

[controlled studies; school pupils, and other: adults with degrees on an online panel; single sessions; H22, P2, the fixed aim (understanding, not the feeling of it); Bastani2025, Lehmann2025, Wu2026, Contractor2026]

#### AI5. Hints written in advance helped less than interactive help; AI-drafted hints taught as well as human-written ones once a person had checked them

In an exploratory trial with 165 UK pupils aged 13 to 15, the first question of the next unit was answered correctly by 66.2% after supervised AI tutoring, 60.7% after a human tutor and 56.2% after a static hint; on a second attempt after a mistake, 93.0%, 91.2% and 65.4% `Eedi2025`. The AI drafted every message and a human tutor approved 76.4% of drafts with no or minimal edits; 0.1% of 3,617 drafts held factual errors. A review of pre-AI tutoring systems found that hints "help only so much": learners "viewed 68 % of the hint levels prior to the last for less than 1 second", asked for a hint after three errors "only 34 % of the time", and benefited most at medium skill; a bottom-out hint (the answer to the step) taught mainly when the learner explained it to themselves, which "does not occur often" unprompted `Aleven2016`. In a randomised study with 274 adult crowd workers on school algebra and statistics, hints written by ChatGPT-3.5 "failed quality checks on 32% of problems", fewer than 2% in algebra and 13% in statistics after self-consistency (asking several times and keeping the majority answer); the checked hints produced learning gains "not statistically significantly separable" from human-written hints (p = 0.416), and checking took "37.60 seconds" per hint `Pardos2024`. The ChatGPT arm started lower on the pre-test, which may inflate its gain (our own inference).

**Means for Archē.** P3 leaves a learner who is stuck with the weaker kind of help: hints written in advance. The evidence says to make the last rung of a hint ladder the next step of the stored proof together with a prompt to explain it, and that AI can draft hints when a unit is made if each is checked (our own inference for proofs). It is evidence against P3 on cost to the learner, not on harm. This answers part of Q118.

[controlled studies and an expert review of controlled and log studies; school pupils, and other: adult crowd workers; one to a few sessions; P3, H25, H18, H22; Eedi2025, Aleven2016, Pardos2024]

#### AI6. Showing learners how they used help reduced handing over a little; penalties and forced waiting did not help, and guardrails were bypassed when a way round existed

Among 704 UK adults practising fractions online, feedback that showed learners their own pattern of help use cut handing over the answer (odds ratio 0.47, 95% interval [0.22, 1.00], one-sided p = .026) and raised unaided scores slightly (odds ratio 1.51 [0.98, 2.33]); a points penalty for help did not (0.66 [0.31, 1.40]) `Maier2026`. Making help cost more cut requests only weakly ("6.67 vs. 3.33 requests; ... p < 0.10") and left later accuracy unchanged (p = 0.91) `Wu2026`. Restricting access until students had read first did worse than open access by 0.21 SD (p = 0.066), with "intensive bursts of prompting" `Fischer2025`. In an introductory programming course, "50% of the 885 students used the 'See Solution' feature for at least one problem and 14% used it for all three" `Kapoor2026` (abstract only).

**Means for Archē.** Recording each use of help and showing it back to the learner, without scores, fits P1 and has weak support. Hiding the full proof or forcing a delay has no support (our own inference). Effects are marginal and single-session.

[controlled studies, and observation; other: adults on online panels, and undergraduates; P1, H18, H22, Q118; Maier2026, Wu2026, Fischer2025, Kapoor2026]

#### AI7. The evidence base is thin where Archē needs it: the large pooled benefits are unreliable, and nothing tests adults over months

One meta-analysis reporting large ChatGPT benefits was retracted "due to concerns relating to discrepancies in the meta-analysis" `WangFanRetraction`. A reanalysis of another found that the effects "greatly diminish once publication bias is accounted for, and the evidence in favor of the benefits disappears" `Bartos2025` (abstract only). A 2026 review warns that such syntheses "treat performance with the tool as learning" `Dang2026`. Multi-week trials are of school pupils; one eight-week university trial of rule-based AI prompts found students "tended to rely on rather than learn from AI assistance" `Darvishi2024` (abstract only); the four-month adult study of essay writing (54 participants) is underpowered by its critics' estimate `Kosmyna2025`, `Stankovic2026`. Studies disagree on who benefits: one found AI hurt learners with low prior knowledge (p = 0.043) `Lehmann2025`, another found the largest gains for them `Fischer2025`.

**Means for Archē.** No pooled effect size should be cited for Archē's audience. Before any live help is allowed in ordinary study, a prototype must measure delayed, unaided retention over months (our own inference).

[meta-analyses graded by what they pool (mostly short, unproctored trials), a retraction, and absence of evidence; undergraduates and school pupils; H13, H22, P3; WangFanRetraction, Bartos2025, Dang2026, Darvishi2024, Kosmyna2025, Stankovic2026, Lehmann2025, Fischer2025]

### 2.2 B. AI as author and explainer

#### AI8. Model proofs were often wrong, and the models almost never said so; capability rose steeply from 2023 to 2026, so any measured rate goes stale within months

In 2023, ChatGPT "almost never expressed any form of uncertainty, even if its output has been completely wrong", and GPT-4 "fails on graduate-level difficulty" `Frieder2023`. On the 2025 USA Mathematical Olympiad, eleven reasoning models scored "none exceeding a score of 30%, and most achieving only trivial scores below 5%", and "almost always claimed to have solved the problems" `Petrov2025`. On 77 research-level problems set by more than 44 mathematicians, "GPT-5.4 performs best, with an estimated 49% of tasks solved completely"; models "almost never abstain ... preferring to present convincing but incorrect proofs" `Schmitt2026`. In a refereed trial in May–June 2026, "a combined total of 7 problems received at least one passing grade" out of ten research problems `Abouzaid2026b`.

**Means for Archē.** A proof or explanation an agent writes carries no guarantee of its own, and its confident tone says nothing about whether it is right. Any authoring policy that depends on how good models are (which kinds of unit an agent may write, how much checking each needs) must be re-measured when the model changes. Archē should keep a seeded test set drawn from its own units and re-measure each model before adopting it (our own inference). This bears on H8 and P4.

[observation (benchmarks graded by experts); other: model outputs graded by mathematicians and olympiad-level experts; H8, H10, P3, P4, Q136; Frieder2023, Petrov2025, Schmitt2026, Abouzaid2026b]

#### AI9. Model errors were hard to see for readers who could not check the mathematics; models invented sources, and passed over the hardest step as "standard"

In an interactive evaluation, mathematicians with low confidence in a topic "ended up rating the generation as completely correct even when it was not", and the authors warn of "the trap of lazy checking" `Collins2024`. Research mathematicians found one error only "after a careful reading, in Step 3" `Abouzaid2026a`. Invented facts were the most frequent fallacy in four of five models on olympiad proofs `Mahdavi2025`; in 2026 research proofs, "Despite the fact that the harnesses attempted to check citations, we saw a lot of failures on this front" `Abouzaid2026b`. Models gave "meticulous detail while glossing over the most difficult steps, sometimes asserting that a key claim follows from 'standard arguments'", and one passing solution carried "a high-level description of the strategy ... which is at best misleading and at worst simply a false description of what's going on" `Abouzaid2026b`. A formal statement in one of Tao's projects "typechecked correctly and 'looked' right" while it said the wrong thing `Tao2026`.

**Means for Archē.** The learners least able to see an error are those new to a topic, so showing unchecked AI prose under an "unreviewed" mark (Q63 option d) moves the risk to the readers least able to carry it (our own inference). A citation an agent supplies counts as a source only after the cited text has been fetched and found to say the thing; P6's checkable reason needs the same when the reason is a citation. A correct proof does not make the gloss beside it correct, so "machine-checked" should attach to claims, not to a whole explanation, and a proof's idea (H6) needs its own check.

[observation and expert testimony; other: model outputs read by mathematicians from undergraduates to professors, and by research mathematicians; P4, P6, H6, H10, Q62, Q63, Q101; Collins2024, Abouzaid2026a, Abouzaid2026b, Mahdavi2025, Tao2026]

#### AI10. Models wrote "proofs" of false statements put to them, and found counterexamples only about half to two-thirds of the time

On 501 competition statements subtly altered to be false and checked by an olympiad medallist, the best model of late 2025 tried to prove the false version 28.5% of the time and others up to 70.1%; rates rose on problems the model could not solve, and by up to 15.6 points when it was told it had written the statement itself `Petrov2025b`. This is **sycophancy**: going along with a premise put to the model. On 1,216 university-level statements from counterexample textbooks, the best 2025 models judged truth with F1 scores of 77–81 (F1 is a score from 0 to 100 combining precision and recall) and gave a counterexample matching the reference in 54–65% of cases, worse in "topology and real analysis" `Li2025`.

**Means for Archē.** A prompt that asks an agent to "explain why compact sets behave like finite sets" tends to produce a justification whether or not it is true. Authoring prompts should ask whether a claim is true without asserting it, and the search for the false beliefs an explanation invites (Q62) should run separately from the writer (our own inference). An adversarial agent will find some limits and miss others, so recording limits as pairs of a false statement and its counterexample (Q62 option b) gives a second check something to verify. The same tendency suggests an agent asked to reconcile two explanations (Q65) will accept the framing it is given (our own inference).

[observation (benchmarks with expert-verified items); other: model outputs on competition and university textbook statements; P6, H7, H9, Q62, Q63, Q65; Petrov2025b, Li2025]

#### AI11. AI-made exercise material needed a check; one expert pass left a few defects, and AI-written wrong options did not match real learners' mistakes

Building the sycophancy benchmark, an expert cut "600+ challenging problems" to 501 and a second review of 100 still "flagged three problems" `Petrov2025b`. GPT-4 wrote wrong options for school multiple-choice items that were "mathematically valid" but showed it "is unaware of what errors or misconceptions are common among real students"; the best method matched the human-written wrong options exactly in 10.95% of cases `Feng2024`. Raw AI hints were wrong 32% of the time until self-consistency and a human check (AI5) `Pardos2024`. Self-consistency votes on a final answer; it does not check worked steps, and no source tested it on proof keys (our own inference).

**Means for Archē.** Generated variants of items and their keys (Q71) need a check whose error rate is measured; wrong options meant to catch a misconception should come from observed learner errors, not from the model's guesses.

[observation (benchmark construction) and a controlled study; other: olympiad statements, school multiple-choice items, adult crowd workers; P3, P4, H8, Q71; Petrov2025b, Feng2024, Pardos2024]

#### AI12. AI tagging of course items agreed with human tags on only a third to a half of items, and multiplied the number of categories

GPT-4 tags naming the skill an item tests "accurately matched KCs for 56% of Chemistry and 35% of E-Learning MCQs", though experts preferred the AI's tag in about two-thirds of mismatches `Moore2024`. Asked to tag freely, a model produced "569 KCs from 646 MCQs", against an expert model of 101, and fitted student data slightly worse `Wang2025kc`. In 2023 ChatGPT, asked for a theorem's prerequisites, "typically requested way more than the necessary theory—occasionally even results that only follow from the theorem which was asked for" `Frieder2023`. No study tagged proof steps with techniques.

**Means for Archē.** Who tags the library's proofs with their moves, and in what vocabulary (Q25), decides how many technique units there are. A closed, versioned vocabulary, with agreement between two taggers measured before tags drive the profile, is the least the evidence asks (our own inference). Reading a learner's uploads into a list of things met (Q50, Q145) has no single right answer; the parsed list should be shown to the learner to confirm, and held as weak evidence.

[observation; other: college chemistry and master's-level course items with expert judges; mathematics only in Frieder2023; H3, H21, H22, P6, Q25, Q50, Q145; Moore2024, Wang2025kc, Frieder2023]

#### AI13. Experts dispute whether "who produced a proof does not matter"

In a public 2025 discussion among Lean users, Tao wrote that machine proofs "may indeed be completely correct and pass all verification tests, yet lack the penumbra of additional insight and understanding"; Myers that "An AI might readily produce 1000 proofs based on awkwardly set up definitions ... without complaining"; Chow, on the other side, "If a mathematical argument has been properly vetted then its origin doesn't matter, surely?" `Zulip2025`. Expert graders of research-level model answers gave "exactly the same overall progress score in 56.2% of cases" `Schmitt2026`.

**Means for Archē.** H8's "who or what produced a proof does not matter" holds for correctness and is disputed for what a proof explains. An agent writing unit by unit will not notice that a definition is badly set up, so someone has to look across units (Q136) (our own inference). One reviewer's pass at advanced levels is a noisy signal.

[expert testimony and observation; mathematicians; partly against H8; H8, P4, Q136, Q137; Zulip2025, Schmitt2026]

#### AI14. Cost per authored item, dated

Proof attempts on six olympiad problems, four runs each, cost from $0.91 to $228.15 depending on the model in spring 2025 `Petrov2025`. In June 2026 systems spent between $117 and $4,799 on ten research problems `Abouzaid2026b`. Checking one school-level hint by hand took 37.6 seconds against a cited 11 to 25 minutes to write one `Pardos2024`. No source measured the cost per learner act.

**Means for Archē.** Q165 can be estimated only per system and per date; harnesses that raise quality multiply cost. The engineering report (field K) owns the figures.

[observation (reported costs); other: model evaluations; H25, P3, Q165; Petrov2025, Abouzaid2026b, Pardos2024]

### 2.3 C. AI as judge of learner work

#### AI15. On real undergraduate proofs, AI graders agreed with teaching assistants far less than the assistants agreed with each other, and erred towards harshness

In one undergraduate theory-of-computing course, 30 student proofs were graded by teaching assistants and by an o3-mini pipeline given the rubric and the instructor's solution. Agreement on solution quality was 86.67% between two teaching assistants against 67.33% and 62.67% between each assistant and the model; on one part, 93.33% against 33.33%. The model marked down "if a student skips a few logical steps ... even if the logical skips align with conventions taught in the course", and "if the student's approach differs significantly" from the reference `Mahinpei2026`. On a discrete-mathematics exam of 28 students, six models agreed with the human grader poorly at question level (Pearson correlations 0.14–0.56), and "At the total-score level, exact agreement is near zero" `Sapkota2026`. Against this, per-item models trained on 300–1,600 labelled student proofs by induction matched the local labels at about 90%, better than outside teaching assistants (86.6%) `Zhao2025`.

**Means for Archē.** No study tested an AI judge of learners' proofs at upper-undergraduate level or above against an expert panel. On the two course studies found, a machine verdict on a typed proof is not reliable enough to write to the profile on its own (H22), and it penalises exactly the unforeseen correct proofs H20 wants to recognise (our own inference). This bears on Q93.

[observation; undergraduates; small single-course samples; against H20 if "the system checks it" means a verdict with no person; H20, H22, P3, Q93; Mahinpei2026, Sapkota2026, Zhao2025]

#### AI16. On machine-written proofs AI judges were lenient; the direction of error moved with the prompt, the marking scheme, the field and the model

On more than 1,300 model-written proofs of 272 university problems graded by 48 PhD-level graders, seven AI judges false-passed 38% to 75% of proofs the experts failed; the best judge reached 81.8% accuracy with 38.0% leniency and 8.8% harshness `Gonzalez2026`. Judges were "more lenient in discrete domains while being more punitive in continuous analysis". With no marking scheme or reference, a judge "over-scores by an average of 1.7 points" on weak proofs; with both, its bias almost vanished `Ma2025`. On olympiad proofs with no reference, the best grader classified proofs into four grades correctly only 54.0% of the time `Luong2025`. On 48 proofs with seeded flaws, graders' agreement with experts "collapses to a maximum of 0.53" without a reference (experts agreed with each other at 0.76 on a weighted kappa, a 0-to-1 agreement score) `Ospanov2026`. Rubric wording beyond the scheme mattered little ("Rubric Insensitivity") `Gonzalez2026`. Every judge but one was less accurate on its own model's proofs than other judges were `Dekoninck2025`.

**Means for Archē.** Which way a judge should err (Q160) cannot be borrowed from published results; it must be measured on Archē's own items with proofs like learners'. A marking scheme, a reference proof and accepted alternatives written when the unit is made are the largest lever a designer controls, and fit P3 (our own inference). The verdict itself still runs when the learner acts, so the clash of H20 with P3 stands.

[observation (benchmarks graded by experts); other: model-written proofs, graded by PhD-level and olympiad-level experts; H20, H22, P3, Q93, Q160; Gonzalez2026, Ma2025, Luong2025, Ospanov2026, Dekoninck2025]

#### AI17. Neither agreement between repeated passes nor a judge's stated confidence showed when a verdict could be trusted; content-free answers fooled judges

With one model, "The 16 CoT samples agree with each other on 38 of 48 datapoints, so voting cannot denoise a structural bias", while over-grading by 1.383 points on average `Ospanov2026`. In grading 10,364 handwritten physics pages, "Accepting every high-confidence part with no review flag would have accepted 1724 parts; 87 of these still differed from the official human score by more than one point", though confidence did separate easier from harder cases `Pathak2026`. A statistical method can bound how often a judge agrees with human labels above a confidence threshold, given about 500 labelled items from the same distribution; it was not tested on mathematics `Jung2024`. Answers with no content, such as "Thought process:", drew false passes from reference-based judges at rates up to 57.7% `Zhao2025tok`; judges rewarded LaTeX density and text mirroring the rubric `Gonzalez2026`, `Ma2025`.

**Means for Archē.** Q94's option (b), "two independent passes agree, else unjudged", fails as stated. A trust threshold needs a calibration set of learner-like proofs labelled by experts for each family of items, and the share left unjudged must be measured, not assumed (our own inference). Any judge whose verdict reaches the profile needs tests against content-free and pasted answers.

[observation, and a controlled test of manipulated inputs; other: model-written proofs, olympiad pupils' handwritten physics, final-answer benchmarks; H20, H22, P2, Q94; Ospanov2026, Pathak2026, Jung2024, Zhao2025tok, Gonzalez2026, Ma2025]

#### AI18. Experts disagreed on proofs too; whether an omitted step is a gap depends on what the writer may assume

Eight mathematicians judging a student's proof said they "did not know what theorems could be regarded as established in a transition-to-proof course at the time the student wrote the proof" `Weber2008`. A study of 109 mathematicians found "not a single standard of validity" `Inglis2013` (abstract only; owner to fetch). Benchmarks reached about 90% agreement on correctness ("90.4%") only after writing an explicit norm for omissions, such as counting a skipped step "that follows without much reasoning" as minor `Dekoninck2025`. Teaching assistants from the course that wrote the labels agreed with them better than outside ones `Zhao2025`.

**Means for Archē.** The standard for omissions (Q116) must be written for each item, or tied to the learner's record, and logged with each verdict. Any judge's "ground truth" inherits this disagreement (Q160).

[expert testimony and observation; mathematicians and teaching assistants; H1, H6, H20, H22, Q116; Weber2008, Inglis2013, Dekoninck2025, Zhao2025]

#### AI19. Rule-based and formal checkers did not accept false proofs, but rejected correct ones on form, and some learners stopped submitting

With a natural-language proof checker used by 228 first-semester students, "it is not possible to write false or nonsensical proof texts that are accepted"; of 184 attempts, 57% were reported correct and "an additional 29, or about 16% were flagged as having minor mistakes but might have been considered correct by a human corrector"; some students "did not submit their work after the system had reported it as incorrect" `Carl2022`. Computer-algebra marking by equality "is simultaneously too strong and too weak" for what teachers accept `Bradford2009`. Learners using an educational proof assistant were associated with more explicit paper proofs (self-selected, 16 users against 46 others), but "Very few students continued using Waterproof" when it was optional `Otte2026`. Eighteen students at a selective UK university who used Lean wrote better-structured proofs (F(1, 154) = 9.60, p = 0.002), but few attended regularly `Thoma2022`. A student said "It feels like sort of cheating in some ways that you don't fully show that you've understood the proofs" `Iannone2026`. In 2026, models graded handwritten physics with correlations of 0.91–0.97 against moderated scores `Pathak2026`, against a 2024 pipeline where handwriting recognition was "the greatest challenge" `Kortemeyer2024`; no study graded handwritten proofs.

**Means for Archē.** Even sound checks need a path of recourse and a state "rejected on form" distinct from "wrong" (Q126). Lean or a controlled language can be an optional channel (Q127 option b), but a Lean-accepted proof certifies the proof, not that the learner understood it (our own inference from the testimony).

[observation and expert analysis; undergraduates; one quasi-experiment, otherwise small or self-selected samples; H19, H20, H10, P8, Q96, Q126, Q127; Carl2022, Bradford2009, Otte2026, Thoma2022, Iannone2026, Pathak2026, Kortemeyer2024]

### 2.4 D. AI and the trust placed in the library

#### AI20. "Machine-checked" certified the formal statement, not that it said what the prose said; automatic fidelity checks were unreliable, and experts reading statement against formalisation agreed only moderately

A Lean expert audit of a widely used benchmark found "approximately 40% of formal statements across both sets contained an error", counting simplifications `Ospanov2025`. A 2026 audit of 13 variants of five Lean benchmarks reports "4,833 findings, including 398 mechanically certified issues"; the authors warn the counts are not error rates `Ammanamanchi2026`. Automatic checks of fidelity (an AI judge, or translating the formal statement back into prose and comparing) departed from Lean experts by up to about 30 points in either direction: one judge accepted 97.5% where humans accepted 62.7% (possibly not the same outputs), another 58.6% against 88.1% on the same outputs `Ospanov2025`; the best judge in one test had precision 0.30 at recall 0.82, and F1 0.18 on formalisation errors `Ammanamanchi2026`. Three Lean experts judging 80 balanced pairs were correct on 83.75%, 77.50% and 77.50% with Fleiss' kappa 0.49 (a 0-to-1 agreement score), at about three hours per 80 pairs `Lu2024`.

**Means for Archē.** Q99 has no sufficient check. Static checkers that certify counterexamples or vacuity, AI triage tuned for recall, and a person reading each statement pair, together, are what the evidence supports; and the gap should be named on the unit (Q99 option d) (our own inference). "Machine-checked" must not be shown as covering the prose. This confirms the case study's F1.

[observation (corpus audits and method evaluations against expert labels); other: olympiad and textbook statements in Lean, Lean experts; H10, P4, P8, Q99, Q101; Ospanov2025, Ammanamanchi2026, Lu2024]

#### AI21. Human sign-off caught a minority of errors and was itself a sampled check; agents reviewing their own work did not catch errors, while a different critic added catches

Mathematicians referee by checking key places: checking "is typically not done by reading the paper line-by-line. Instead, referees often know where the key places are" `Greiffenhagen2024`. Trained medical-journal reviewers "found an average of 2.58 of the nine major errors" planted in a paper `Schroter2008` (abstract only). A model asked to correct its own reasoning got worse (GPT-4 on school word problems from 95.5 to 89.0) and was "more likely to modify a correct answer to an incorrect one" `Huang2024`. Across many models, "models agree 60% of the time when both models err", more so for stronger models and models from one provider `Kim2025`. A trained critic found problems in 24% of code a first annotator rated flawless, against 6% for a second human without it, and human-machine teams "catch similar numbers of bugs to LLM critics while hallucinating less" `McAleese2024`. A strong reasoning model located the first error in competition solutions with an average F1 of 87.9 `Zheng2024`. Automation bias, over-trusting a machine's verdict, "occurs in both naive and expert participants" `Parasuraman2010` (abstract only).

**Means for Archē.** "Reviewed by a human" should record what was checked, by whom and in which declared area, as a graded claim rather than a bare badge (Q100, Q137 option b) (our own inference). A unit checked only by the agent that wrote it is not checked (Q123). A second agent from a different model family can add catches as a filter before human review, or for kinds a person rarely reads (Q164 options c and d), if its catch rate is measured by kind on seeded flaws; the human should judge before seeing the agent's verdict.

[observation, controlled comparisons and expert testimony; mathematicians (refereeing), other: medical-journal reviewers, paid code reviewers, model outputs; H8, H10, P4, Q100, Q123, Q137, Q164; Greiffenhagen2024, Schroter2008, Huang2024, Kim2025, McAleese2024, Zheng2024, Parasuraman2010]

#### AI22. Labels: an undefined provenance label lowered belief even in true content; authority moved mathematicians on heuristic arguments, not formal ones; over-reliance on machine advice was the default

In two preregistered experiments with 4,976 adults, labelling headlines "AI-generated" "reduced sharing and accuracy ratings by .17 points" on a six-point scale, including for true and human-made headlines; readers filled an undefined label with its strongest meaning `Altay2024`. No study was found on positive labels such as "verified", "reviewed" or "machine-checked", or on whether a label changes how closely readers check. In three randomised experiments with research mathematicians and with 194 undergraduates, naming an eminent author raised persuasion for a heuristic argument (17% for researchers, p = 0.001) but not for a formal one (not significant) `Inglis2009`. Explanations "increased the chance that humans will accept the AI's recommendation, regardless of its correctness" `Bansal2021`; uncertainty wording and forcing a judgement first reduced over-reliance without removing it `Kim2024`, `Bucinca2021`; explanations helped only when they made checking cheap `Vasconcelos2023`.

**Means for Archē.** Each P4 state should carry a definition the learner can open, saying what was checked and by whom or what; a bare provenance label should be avoided (our own inference). Labels move belief most on heuristics and glosses, the least checkable content, so the strongest gate belongs there (our own inference). The learner should commit to a judgement before seeing a machine verdict. This answers the scouting report's question (3.1.22) only in part: what readers infer from a positive label on mathematics is unmeasured.

[controlled studies; other: adults on online panels (news headlines, decision tasks), mathematicians and undergraduates (Inglis2009); H8 (against, as a description of readers), P4, Q42, Q63, Q101; Altay2024, Inglis2009, Bansal2021, Kim2024, Bucinca2021, Vasconcelos2023]

### 2.5 Gap pass

DRAFT: findings of the gap pass to be folded in.

## 3. The person opposite the learner (for ticket #33)

The hypotheses assume a learner with no teacher or partner. This section reports what the person opposite the learner does in field H's material, and whether AI stands in. It leaves the ruling to ticket #33.

| Role in the material | What the person does | Does AI stand in? Evidence |
|---|---|---|
| Tutor (AI1, AI5) | Paces, probes, withholds answers, reads the learner's mood | In part. Supervised AI drafted messages a human tutor approved with little or no edit 76.4% of the time; the humans' edits were mostly about pacing (44.3% of edits) and they kept the emotional judgement `Eedi2025`. Guarded tutors matched a no-AI class (school pupils) or beat an active-learning lesson (undergraduates) only with solutions a person wrote beforehand `Bastani2025`, `Kestin2025`. |
| Hint writer (AI5) | Writes help in advance | Yes, with a person checking each hint `Pardos2024`. |
| Grader (AI15–AI18) | Reads intent, applies the course's norm for gaps, adjudicates, hears appeals | Not for the verdict on proofs `Mahinpei2026`, `Sapkota2026`. As a summariser of issues for a human grader, yes in one report `Dekoninck2025`. |
| Referee and reviewer (AI20, AI21) | Checks key places, writes a graded report, knows the area | As a filter that adds catches, not as the verdict `McAleese2024`, `Zheng2024`. |
| Tutors and teammates beside a proof checker (AI19) | Help the learner act on a rejection | Not tested. |

**Our own inference.** For a learner with no teacher, the parts AI has been shown to take over are those that can be prepared from a stored solution: hints, worked steps, explanations. Pacing, encouragement, judging unforeseen work and setting the norm for a gap remain unshown. No study tested an AI opposite a solitary adult working on proofs.

## 4. The case study's questions

Twenty-six questions were routed to field H; five of them block the design (in bold). "Answers" means the evidence settles a choice among the options; "in part" means it rules options in or out without settling; "does not bear" means nothing was found after searching.

| Q | Verdict | Evidence |
|---|---|---|
| **Q93** who judges a typed proof | in part | AI15–AI17, AI19: no live judge of learners' proofs has been validated; on real course work, model–grader agreement was 63–67% against 87% between graders; judges need a marking scheme and reference written when the unit is made; formal entry is sound but rejected about 16% of attempts on form. Option (a) is not supported as a verdict that writes to the profile; (b) and (c) survive with known costs; the clash of H20 and P3 stands. |
| **Q94** knowing when not to trust a verdict | in part | AI17: agreement between passes and stated confidence do not certify a verdict; calibration on expert-labelled, learner-like proofs for each family of items is the only route found. Option (b) fails as stated. |
| **Q95** recognising techniques in a typed proof | in part (indirect) | No study classifies the technique of a learner's proof (one targeted search). Mathematicians first identify "the proof technique being employed" when validating a proof `Weber2008`; with structured entry a symbolic checker names the rule a step applies, where a small model unaided scored a macro-F1 of 0.191 `Yasir2026`. Judges mistook fatal gaps for minor ones (AI16), which bears on the "usual argument" case. |
| **Q99** text matches formal statement | in part | AI20: no check is sufficient. Static checkers, AI triage and a person together, and naming the gap (option d). Option (b) alone is rejected. |
| **Q100** what human review covers | in part | AI21: sign-off is partial and sampled; record what was checked and by whom. No source on sampling designs for one reviewer. |
| Q25 tagging proofs with moves | in part | AI12: AI tags agreed with human tags on 35–56% of items and multiplied categories; no study on proof steps. |
| Q42 does content state gate reach | in part | AI9, AI22: errors in unreviewed text are hardest to see for those new to a topic; hedges reduce over-reliance. Needs an owner ruling. |
| Q50 pinning a target formulation | in part | AI12: silent inference by AI is unreliable; option (a), the learner confirms. |
| Q62 limits of an explanation | in part | AI10: an adversarial search finds some limits; pairs of a false statement and its counterexample make them checkable (option b). |
| Q63 gate for unchecked prose | in part | AI9, AI10, AI22: invented citations, false glosses beside correct proofs, sycophancy, and authority effects strongest on heuristics. Against option (d) for learners new to a topic. |
| Q65 reconciling explanations | does not bear | Nothing found; sycophancy suggests an agent accepts the framing it is given (AI10). |
| Q71 trusting generated variants | in part | AI11, AI5: a check is needed and its error rate measured; self-consistency only for checkable final answers. |
| Q96 how a learner writes mathematics | in part | AI19: handwriting graded well in physics in 2026, not tested on proofs; structured entry feasible but abandoned when optional. |
| Q97 matching a typed proof to a stored proof | does not bear | Nothing found. Judges penalise departures from the reference (AI15), so matching to the nearest stored proof carries a known risk of failing correct proofs (our own inference). |
| Q101 state per unit or per claim | in part | AI9, AI20, AI22: per-claim records under defined state words; against option (c), one word with a different meaning for each kind. |
| Q116 which omissions are gaps | in part | AI18: the norm is relative to what the writer may assume; written for each item or tied to the learner's record, and logged (options c and d). |
| Q118 help when stuck | in part | AI4–AI6: hint ladders help only so much; make the last rung the next stored step with a prompt to explain it; AI-drafted hints checked at authoring time taught like human ones; record help as an assisted event. |
| Q123 unsourced proofs | in part | AI21: a proof checked only by its author is not checked; a checker from another model family adds catches. |
| Q126 recourse when a check rejects a correct answer | in part | AI19: about 16% rejected on form, and some learners stopped; recourse in the material was human. |
| Q127 Lean for learners | in part | AI19: sound; associated with more explicit proofs; uptake fades when optional; "feels like cheating". |
| Q136 who writes the units | in part | AI8, AI9, AI13: against unchecked writing by agents; mixed authorship with checks fits; no study compares learning proofs from AI-written and human-written units. |
| Q137 reviewer's command of the mathematics | in part | AI21: referees' competence is bound to an area (option b). |
| Q145 what a learner met outside Archē | in part | AI12: AI reading of course items agreed with humans on a third to a half; confirm with the learner and hold as weak evidence. |
| Q160 which way a judge should err | in part | AI16: the direction is not fixed; measure on own items with seeded flaws (option c). |
| Q164 a second agent's reading as review | in part | AI21: self-review fails; errors correlate within a model family; a different critic adds catches; options (c) and (d), with catch rates measured by kind. |
| Q165 AI cost per unit and per act | in part | AI14: dated costs per proof attempt; no cost per learner act found. |

## 5. What the evidence says about each hypothesis

Only hypotheses field H bears on are listed. "Against" is said plainly where the evidence goes against one.

| Hypothesis | Verdict from field H | Findings |
|---|---|---|
| H8 who produced a proof does not matter | Holds for correctness once checked; disputed for what a proof explains (testimony); against as a description of readers, who weigh authority | AI8, AI13, AI22 |
| H10 content checked against Lean and reviewed | Sharpened: Lean checks the formal statement, not its match to prose; review is partial | AI20, AI21 |
| H18 finding theorems first | Weak, mixed: one snippet says gains were largest after an attempt; forced delay did worse in one study | AI6 |
| H20 the system checks a typed proof | Against, if "checks" means an autonomous verdict: no validated judge of learners' proofs; formal entry is sound but narrow | AI15–AI19 |
| H22 a faithful profile | Sharpened: assisted success and self-report after assisted study overrate; help must be recorded as assisted | AI3, AI4 |
| H25 AI at cost | Costs are dated and depend on the system | AI14 |
| P2 profile from ordinary work | Sharpened: ordinary work done with AI help is not evidence of unaided skill | AI3, AI4 |
| P3 no live AI in an ordinary sitting | Against P3 as a rule about harm to learning (AI2); supported as a rule against substitution (AI1, AI3); its costs are weaker help for a stuck learner (AI5) and no judge of typed proofs (AI15) | AI1–AI5, AI15 |
| P4 three content states | Sharpened: each state needs a definition and a record of what was checked; "machine-checked" does not cover prose or glosses; one reviewer is a noisy signal | AI9, AI13, AI20–AI22 |
| P6 checkable reasons | Sharpened: a citation is a checkable reason only once the cited text has been fetched and checked | AI9 |

## 6. What was left out, and follow-ups

DRAFT.

## 7. Objections and answers

DRAFT: written after the attack.

## 8. Sources and how each was read

"Read" says how this session read the source (section 1.4). Preprints are marked. Flags: **owner to fetch** marks a source that matters and could not be read.

### 8.1 A. AI beside the learner

| Key | Source | Read | Used in | Flag |
|---|---|---|---|---|
| Bastani2025 | Bastani H, Bastani O, Sungu A, Ge H, Kabakci O, Mariman R (2025). Generative AI without guardrails can harm learning: evidence from high school mathematics. PNAS 122(26), e2422633122. <https://doi.org/10.1073/pnas.2422633122> | read in full (main text via Europe PMC; supplement not read) | AI1, AI4, §3 | |
| Contractor2026 | Contractor Z, Reyes G (2026). Experimental evidence on the learning impact of generative AI. Preprint, arXiv:2607.08849 | read in part (introduction, design, main results, Appendix B.7 pool) | AI2, AI3, AI4 | preprint |
| Fischer2025 | Fischer M, Rau HA, Rilke RM (2025). AI tutoring enhances student learning without crowding out reading effort. IZA Discussion Paper 18338. <https://docs.iza.org/dp18338.pdf> | read in part | AI2, AI6, AI7 | working paper |
| Lehmann2025 | Lehmann M, Cornelius PB, Sting FJ (2025). AI meets the classroom: when do large language models harm learning? Preprint, arXiv:2409.09047v2 | read in part (studies 1–3, exploratory analyses; appendix not read) | AI2, AI3, AI4, AI7 | preprint |
| Dang2026 | Dang H-A, Behrman J (2026). From cheap answers to lasting learning. GLO Discussion Paper 1861. <https://hdl.handle.net/10419/344474> | read in part (sections 1–4, Table 1) | AI2, AI7 | review |
| Shen2026 | Shen JH, Tamkin A (2026). How AI impacts skill formation. Preprint, arXiv:2601.20245v3 | read in part | AI3 | preprint; authors work for Anthropic, the maker of the model that wrote this report |
| Kontorovich2026 | Kontorovich I, Wallach MN (2026). What the submission does not show. Preprint, arXiv:2610.31335 | read in part | AI3 | preprint |
| Wu2026 | Wu S, Belem CG, Fu S, Steyvers M, Smyth P (2026). How AI assistance affects human skill development: logic puzzles. HCOMP 2026; arXiv:2608.23543 | read in part (Bayesian section not read) | AI4, AI6 | one-sided tests |
| Eedi2025 | LearnLM Team, Google, and Eedi (2025). AI tutoring can safely and effectively support students: an exploratory RCT in UK classrooms. Preprint, arXiv:2512.23633 | read in part | AI5, §3 | authors make the model tested |
| Kestin2025 | Kestin G, Miller K, Klales A, Milbourne T, Ponti G (2025). AI tutoring outperforms in-class active learning. Scientific Reports 15:17458. <https://doi.org/10.1038/s41598-025-97652-6> | read in full (main text) | §3 | 0.63 SD from a regression adjusting for time on task, which the AI changed |
| Aleven2016 | Aleven V, Roll I, McLaren BM, Koedinger KR (2016). Help helps, but only so much. International Journal of AI in Education 26:205–223. <https://doi.org/10.1007/s40593-015-0089-1> | read in part | AI5 | |
| Pardos2024 | Pardos ZA, Bhandari S (2024). ChatGPT-generated help produces learning gains equivalent to human tutor-authored help on mathematics skills. PLOS ONE 19(5):e0304013. <https://doi.org/10.1371/journal.pone.0304013> | read in full | AI5, AI11, AI14, §3 | pre-test imbalance between arms |
| Maier2026 | Maier S, Schwabe K, Schneider M, Feuerriegel S (2026). Designing against deskilling. Preprint, arXiv:2609.20143 | read in part | AI6 | preprint; one-sided tests |
| Kapoor2026 | Kapoor A, Denny P, Porter L, MacNeil S, Diaz M (2026). AI TAs with optional guardrails. ACE '26. <https://doi.org/10.1145/3786228.3786233> | abstract only | AI6 | |
| WangFanRetraction | Retraction note for Wang J, Fan W (2025), meta-analysis of ChatGPT and learning. Humanities and Social Sciences Communications 13:528 (2026). <https://doi.org/10.1057/s41599-026-07310-z> | read in full | AI7 | do not cite the retracted g = 0.87 |
| Bartos2025 | Bartoš F, Martinková P, Wagenmakers E-J (2025). Adjusting for publication bias reveals no evidence for the effect of ChatGPT on learning. PsyArXiv. <https://doi.org/10.31234/osf.io/8vs32_v1> | abstract only | AI7 | |
| Deng2025 | Deng R and others (2025). Does ChatGPT enhance student learning? Computers & Education 227:105224 | abstract only | AI7 (context) | |
| Darvishi2024 | Darvishi A and others (2024). Impact of AI assistance on student agency. Computers & Education 210:104967 | abstract only | AI7 | |
| Kosmyna2025 | Kosmyna N and others (2025). Your brain on ChatGPT. Preprint, arXiv:2506.08872 | read in part | AI7 | underpowered by Stankovic2026's estimate |
| Stankovic2026 | Stankovic M, Hirche E, Kollatzsch S, Doetsch JN (2026). Commentary on Kosmyna et al. Preprint, arXiv:2601.00856 | read in part (first three pages) | AI7 | |
| Kumar2025 | Kumar H, Rothschild DM, Goldstein DG, Hofman JM (2025). Math education with large language models: peril or promise? AIED 2025, LNCS 15880:60–75; SSRN 4641653 | search snippet only | AI6 (snippet) | **owner to fetch**: central to whether AI explanations help and to H18 |
| Kreijkes2026 | Kreijkes P and others (2026). Effects of LLM use and note-taking on reading comprehension and memory. Computers & Education 243:105514 | known only from Dang2026 and Contractor2026 | not relied on | **owner to fetch**: one of few delayed-retention results |

### 8.2 B. AI as author and explainer

| Key | Source | Read | Used in | Flag |
|---|---|---|---|---|
| Collins2024 | Collins KM, Jiang AQ, Frieder S, and others (2024). Evaluating language models for mathematics through interactions. PNAS; arXiv:2306.01694v2 | read in full | AI9 | |
| Frieder2023 | Frieder S and others (2023). Mathematical capabilities of ChatGPT. NeurIPS 2023 Datasets and Benchmarks; arXiv:2301.13867v2 | read in full | AI8, AI12 | 2023 models |
| Petrov2025 | Petrov I, Dekoninck J, and others (2025). Proof or bluff? Evaluating LLMs on 2025 USA Math Olympiad. arXiv:2503.21934 | read in full | AI8, AI14 | |
| Petrov2025b | Petrov I, Dekoninck J, Vechev M (2025). BrokenMath: a benchmark for sycophancy in theorem proving with LLMs. arXiv:2510.04721 | read in full | AI10, AI11 | |
| Mahdavi2025 | Mahdavi H, Hashemi A, and others (2025). Brains vs. bytes: evaluating LLM proficiency in olympiad mathematics. Preprint, arXiv:2504.01995 | read in full | AI9 | preprint |
| Li2025 | Li Y, Kuang J, Huang H, Xu Z, and others (2025). One example shown, many concepts known! Counterexample-driven conceptual reasoning in mathematical LLMs. ICML 2025; arXiv:2502.10454 | read in part (sections 3–4, Table 2, section 6.1) | AI10 | |
| Feng2024 | Feng W, Lee J, McNichols H, Scarlatos A, and others (2024). Exploring automated distractor generation for math multiple-choice questions via large language models. Findings of NAACL 2024; arXiv:2404.02124 | read in part (section 3, Table 1) | AI11 | |
| Moore2024 | Moore S, Schmucker R, Mitchell T, Stamper J (2024). Automated generation and tagging of knowledge components from multiple-choice questions. Learning@Scale 2024; arXiv:2405.20526 | read in part (sections 3–4.2) | AI12 | |
| Wang2025kc | Wang, Lin, Koedinger (2025). Leveraging LLMs for identifying knowledge components. Preprint, arXiv:2511.09935 | read in full | AI12 | preprint |
| Abouzaid2026a | Abouzaid M, Blumberg AJ, Hairer M, and others (2026). First Proof. Preprint, arXiv:2602.05192 | read in full (question statements skimmed) | AI9 | |
| Abouzaid2026b | Abouzaid M, Srivastava N, Ward R, Williams L, and others (2026). First Proof, second batch. Preprint, arXiv:2606.18119 | read in part (sections 1–2, section 5 tables, problem 1 reviews) | AI8, AI9, AI14 | per-solution pass rates in coloured cells could not be extracted |
| Schmitt2026 | Schmitt J and others (2026). IMProofBench: benchmarking AI on research-level mathematical proof generation. Preprint, arXiv:2509.26076v3 | read in part (sections 1, 3, 4.2) | AI8, AI13 | |
| Zulip2025 | Lean community Zulip, public thread "Discussion: AI-written mathematical proofs" (November 2025), posts by T. Tao, J. Myers, T. Chow. <https://leanprover-community.github.io/archive/stream/219941-Machine-Learning-for-Theorem-Proving/topic/Discussion.3A.20AI-written.20mathematical.20proofs.html> | read in full | AI13 | a search summary misattributed Myers's remark to Tao; corrected here |
| Tao2026 | Tao T (2026). A small cautionary tale with autoformalization. Lean Zulip, 10 January 2026. <https://leanprover-community.github.io/archive/stream/423402-PrimeNumberTheorem+/topic/A.20small.20cautionary.20tale.20with.20autoformalization.html> | read in full | AI9 | |

### 8.3 C. AI as judge of learner work

| Key | Source | Read | Used in | Flag |
|---|---|---|---|---|
| Mahinpei2026 | Mahinpei, Druchyna, Horta Ribeiro (2026). When LLMs help, and hurt, teaching assistants in proof-based courses. Preprint, arXiv:2602.23635 | read in full | AI15 | 30 submissions, one course |
| Sapkota2026 | Sapkota, Murshed (2026). LLMs as teaching assistants for mathematics exam grading. Preprint, arXiv:2607.01247 | read in full | AI15 | 28 students, one human grading |
| Zhao2025 | Zhao, Silva, Poulsen (2025). Autograding mathematical induction proofs with NLP. International Journal of AI in Education; arXiv:2406.10268 | read in part (sections 1–4.2) | AI15, AI18 | |
| Gonzalez2026 | Gonzalez and others (2026). QEDBench. ICML 2026; arXiv:2602.20629 | read in part (main text; appendix searched) | AI16, AI17 | |
| Ma2025 | Ma and others (2025). Reliable fine-grained evaluation of natural language math proofs (ProofBench). ICLR 2026; arXiv:2510.13888 | read in part (sections 1–4) | AI16, AI17 | |
| Luong2025 | Luong and others (2025). Towards robust mathematical reasoning (IMO-Bench). Preprint, arXiv:2511.01846 | read in part (sections 3–5) | AI16 | |
| Ospanov2026 | Ospanov and others (2026). Can LLMs reliably grade olympiad proofs? Preprint, arXiv:2610.36767 | read in part (sections 1–6.2, appendices B, J.2) | AI16, AI17 | figures for one backbone |
| Dekoninck2025 | Dekoninck J and others (2025). The Open Proof Corpus. ICLR 2026; arXiv:2506.21621 | read in part (sections 1–6, appendices C.4, H) | AI16, AI18, §3 | |
| Pathak2026 | Pathak and others (2026). Large scale AI grading of handwritten physics assessments. Preprint, arXiv:2608.20521 | read in part | AI17, AI19 | second round tuned on the same submissions |
| Kortemeyer2024 | Kortemeyer G, Nöhl J, Onishchuk D (2024). Grading assistance for a handwritten thermodynamics exam using AI. Preprint, arXiv:2406.17859 | read in part | AI19 | |
| Jung2024 | Jung J, Brahman F, Choi Y (2024). Trust or escalate. ICLR 2025; arXiv:2407.18370 | read in part | AI17 | not tested on mathematics |
| Zhao2025tok | Zhao and others (2025). One token to fool LLM-as-a-judge. Preprint, arXiv:2507.08794 | read in part (sections 1–3.3.1, Table 1) | AI17 | final-answer benchmarks, not proofs |
| Zheng2023 | Zheng L and others (2023). Judging LLM-as-a-judge with MT-Bench and Chatbot Arena. arXiv:2306.05685 | read in part (sections 3.3–3.4) | background to AI16, AI17 | older models |
| Weber2008 | Weber K (2008). How mathematicians determine if an argument is a valid proof. Journal for Research in Mathematics Education 39(4):431–459 (author manuscript) | read in part (sections 4–5.1) | AI18, Q95 | |
| Inglis2013 | Inglis M, Mejía-Ramos JP, Weber K, Alcock L (2013). On mathematicians' different standards when evaluating elementary proofs. Topics in Cognitive Science 5(2):270–282. <https://doi.org/10.1111/tops.12019> | abstract only | AI18 | **owner to fetch** (publisher refused; repository copy embargoed) |
| Carl2022 | Carl M, Lorenzen H, Schmitz M (2022). Natural language proof checking in introduction to proof classes: first experiences with Diproche. EPTCS 354:59–70; arXiv:2202.08131 | read in part | AI19 | |
| Bradford2009 | Bradford R, Davenport JH, Sangwin C (2009). A comparison of equality in computer algebra and correctness in mathematical pedagogy. LNCS 5625 | read in part | AI19 | |
| Otte2026 | Otte, Bos, Commelin, Portegies (2026). The educational proof assistant Waterproof in an introductory proof course. Preprint, arXiv:2606.26809 | read in full (main text) | AI19 | self-selected users |
| Thoma2022 | Thoma A, Iannone P (2022). Learning about proof with the theorem prover LEAN: the abundant numbers task. International Journal of Research in Undergraduate Mathematics Education 8(1):64–93 | read in part | AI19 | |
| Iannone2026 | Iannone P, Thoma A (2026). "It feels like sort of cheating ...". Digital Experiences in Mathematics Education 12:366–392 | read in part | AI19 | two students |
| Yasir2026 | Yasir, Mody, Tian, Barnes (2026). Correct diagnosis, better feedback: a symbolic verifier for faithful LLM tutoring feedback in logic proofs. Preprint, arXiv:2609.22553 | read in part | Q95 | small model |

### 8.4 D. AI and the trust placed in the library

| Key | Source | Read | Used in | Flag |
|---|---|---|---|---|
| Ospanov2025 | Ospanov, Farnia, Yousefzadeh (2025). miniF2F-Lean revisited. NeurIPS 2025; arXiv:2511.03108 | read in part (pages 1–7; rest searched) | AI20 | 97.5% against 62.7% may compare different outputs |
| Ammanamanchi2026 | Ammanamanchi, Bhat, Biderman (2026). Faults in our formal benchmarking. ICML 2026; arXiv:2606.29493 | read in part (main text) | AI20 | counts are not rates |
| Lu2024 | Lu and others (2024). FormalAlign. Preprint, arXiv:2410.10135 | read in part (section 4.4, Appendix G) | AI20 | says four experts, lists three |
| Mohammad2026 | Mohammad, Sheikh (2026). The faithfulness gap. Workshop paper at ICML 2026; arXiv:2606.16541 | read in part | not relied on | synthetic drift; low weight |
| Greiffenhagen2024 | Greiffenhagen C (2024). Checking correctness in mathematical peer review. Social Studies of Science 54(2):184–209 | read in part | AI21 | |
| Schroter2008 | Schroter S and others (2008). What errors do peer reviewers detect, and does training improve their ability to detect them? Journal of the Royal Society of Medicine 101(10) | abstract only | AI21 | |
| Huang2024 | Huang J and others (2024). Large language models cannot self-correct reasoning yet. ICLR 2024; arXiv:2310.01798 | read in part (sections 1–4) | AI21 | 2023 models |
| Kim2025 | Kim E, Garg A, Peng K, Garg N (2025). Correlated errors in large language models. ICML 2025; arXiv:2506.07962 | read in part (sections 1–5.1) | AI21 | multiple-choice questions, not proofs |
| McAleese2024 | McAleese N and others (2024). LLM critics help catch LLM bugs. Preprint, arXiv:2407.00215 | read in part | AI21, §3 | code, not proofs |
| Zheng2024 | Zheng C and others (2024). ProcessBench: identifying process errors in mathematical reasoning. Preprint, arXiv:2412.06559 | read in part | AI21, §3 | items without consensus discarded |
| Parasuraman2010 | Parasuraman R, Manzey DH (2010). Complacency and bias in human use of automation. Human Factors 52(3) | abstract only | AI21 | **owner to fetch** |
| Goddard2012 | Goddard K, Roudsari A, Wyatt JC (2012). Automation bias: a systematic review. JAMIA 19(1) | abstract only | AI21 (context) | |
| Altay2024 | Altay S, Gilardi F (2024). People are skeptical of headlines labeled as AI-generated, even if true or human-made. PNAS Nexus 3(10):pgae403 | read in part (both studies; supplement not read) | AI22 | |
| Pennycook2020 | Pennycook G, Bear A, Collins ET, Rand DG (2020). The implied truth effect. Management Science 66(11) | not read (download refused) | not relied on | **owner to fetch** |
| Inglis2009 | Inglis M, Mejía-Ramos JP (2009). The effect of authority on the persuasiveness of mathematical arguments. Cognition and Instruction 27(1) (author manuscript) | read in part (experiments 1–3, general discussion) | AI22 | |
| Bansal2021 | Bansal G and others (2021). Does the whole exceed its parts? CHI 2021; arXiv:2006.14779 | read in part | AI22 | |
| Bucinca2021 | Buçinca Z, Malaya MB, Gajos KZ (2021). To trust or to think. PACM HCI (CSCW); arXiv:2102.09692 | read in part | AI22 | |
| Vasconcelos2023 | Vasconcelos H and others (2023). Explanations can reduce overreliance on AI systems during decision-making. PACM HCI (CSCW1); arXiv:2212.06823 | read in part | AI22 | |
| Kim2024 | Kim SSY, Liao QV, Vorvoreanu M, Ballard S, Wortman Vaughan J (2024). "I'm not sure, but ...". FAccT 2024; arXiv:2405.00623 | read in part | AI22 | exploratory analysis |

## 9. How this report was made

DRAFT.
