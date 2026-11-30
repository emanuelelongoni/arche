<!-- STATE
Milestone: full draft with gap pass folded in (30 November 2026, about 21:20 UTC). Sweep wf_65cb0a98-17a and gap pass wf_489b14f7-8b5 done.
Next: attack running (wf_c9391f17-abf, six agents), then corrections, section 7, section 9, check, final commit.
Scratch texts are in the session scratchpad and are lost if the session ends; a resuming session should re-download from the URLs in section 8.
-->

# Field H report

## Summary for the owner

**What was done.** Eight agents searched, downloaded and read about 110 sources on AI in learning; one critic looked for gaps. Separate agents then attacked the draft (section 7). No source studied the fixed audience. Almost every study of learners lasted one session or one week; one was in a proof course.

**Findings, what each means, and confidence.**

1. **AI that does the practised task harms learning; a guard on its own adds nothing** (AI1–AI3, AI7). Unguarded answers cut later exam scores by 17% in one school trial. Across 14 trials the average was small and positive. Guarded tutors removed harm but added no learning, and prompt-only guards leaked. *Means:* argue P3 on substitution and cost, not on general harm; no live help may write proof text. *Confidence:* medium for short horizons; nothing beyond a week.
2. **Assisted success and self-report overrate learning** (AI3, AI4). In proof homework, 90% of submissions reproduced the model's work. *Means:* record help as assisted; credit understanding only from later unaided work (H22, P2). *Confidence:* medium.
3. **Help written in advance is the P3 route, and it has support** (AI5, AI6). Explanations shown after an attempt helped adults more than bare answers; AI-drafted hints needed a check (32% failed). *Means:* hint ladders ending in the next stored step plus a prompt to explain it; show learners their help use, with no penalty. *Confidence:* medium for school-level material, low for proofs.
4. **The nearest-population evidence shows no gain** (AI8). In the one randomised proof-course study, AI raised homework but not the unaided exam; offering AI to voluntary adults online lowered engagement. *Means:* supports P3; a prototype must track engagement. *Confidence:* low to medium.
5. **AI-written mathematics carries no guarantee and errors hide from novices** (AI12–AI15). Models argue for false statements put to them, invent citations, and call the hard step "standard"; capability changes within months. *Means:* neutral authoring prompts, an independent check, per-claim states, and a seeded test set re-run for each model. *Confidence:* high for the pattern, low for any rate.
6. **No AI judge of learners' proofs has been validated** (AI19–AI23). Graders agreed with teaching assistants 63–67% against 87%; error direction moves with setup; agreement between passes does not certify; prose cannot yet be turned into Lean. *Against* H20 as an autonomous verdict. *Confidence:* medium.
7. **"Machine-checked" and "reviewed" claim less than they seem** (AI24, AI25). Fidelity of formal statements to prose has no sufficient check; review is partial; self-review fails. *Confidence:* medium to high.
8. **Labels shape belief, not checking** (AI26, AI27). Bare state words are not understood; unlabelled items read as checked; mathematicians often trust published proofs unchecked; novices validate poorly whatever the label. *Means:* defined, per-claim states; close reading driven by tasks. *Against* H8 as a description of readers. *Confidence:* medium for belief, none measured for reading closeness.

**What stays unknown.** Anything over months; adults learning proofs with AI; how reliably AI judges learners' proofs; recognising techniques in typed proofs (Q95, no study); what a positive label does to how closely learners read.

**Ideas not considered before.** Write authoring prompts as neutral true-or-false questions, since models argue for claims put to them. Turn subtly falsified statements into "find the flaw" exercises. Give every claim an explicit state, including "not checked". Offer a one-click "I think this step is wrong" on every unit. Let the review of a learner's attempt against a stored proof, prepared in advance, be the main AI-made help. Use what a formal proof cites as a mechanical signal of its technique.

## Contents

1. What this report is, and how to read it
2. Findings AI1 to AI27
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

H1–H27 are the vision statement's hypotheses. P1–P9 are its nine unruled proposals, numbered in its order as the case study does (its section 1.2): P1 no points or leaderboards; P2 after the entrance examination the profile is drawn only from ordinary work; P3 AI is spent when a unit is made, not when a learner acts, so an ordinary sitting needs no live AI; P4 three visible content states (draft, machine-checked, reviewed by a human); P5 one thing of exactly one kind; P6 every connection carries a checkable reason; P7 estimated hours kept out of the daily view; P8 Archē's own Lean project; P9 gaps set build order. Q01–Q165 are the case study's questions. AI1–AI27 are this report's findings (the letters avoid a clash with the hypotheses H1–H27). Source keys such as `Bastani2025` are listed in section 8.

### 1.3 How evidence is graded

Each finding ends with a label in square brackets: the kind of evidence, who was studied, the hypotheses it bears on, and the sources.

- **Kind**: controlled study (people or conditions assigned at random), observation, expert testimony, or our own inference. A meta-analysis is graded by the designs it pools. A **benchmark** is a fixed set of problems on which models are scored by expert graders; it studies models, not learners, and is graded as observation.
- **Who was studied**: school pupils, undergraduates, mathematicians, or "other: …" named exactly (for example "other: adults on an online panel"). For benchmarks the label names the material and the graders.

No source studied the fixed audience: adults who study proof-based mathematics for years for its own sake. Every finding reaches that audience by our own inference. Almost every study of learners lasted one session or one week.

### 1.4 How sources were read

Section 8 labels each source by how it was read in this session: **read in full** (downloaded, text extracted and read; reference lists skimmed), **read in part** (which part is said), **abstract only**, **search snippet only**, **summary only (fetch tool)**, or **known only from another source's account**. A source that matters and could not be read is flagged "owner to fetch". Every number in section 2 from a source read in full or in part was quoted from the extracted text by the agent that read it.

Many sources are preprints from 2025 and 2026. Models change fast: a rate measured on a 2024 model says little about a 2026 one (AI12). Dates are given where they matter.

## 2. Findings

### 2.1 A. AI beside the learner

#### AI1. An assistant that gave answers raised scores while it was available and lowered them afterwards; a tutor built to withhold answers removed the harm but added no gain

In a preregistered trial randomised by classroom, nearly 1,000 Turkish high-school pupils practised mathematics in four 90-minute sessions with no AI, with an unguarded GPT-4 interface ("GPT Base"), or with a guarded one ("GPT Tutor") whose prompt held teacher-written solutions and common mistakes and told it to give hints, not answers. While assisted, scores rose by 0.137 (GPT Base) and 0.361 (GPT Tutor) on a 0-to-1 scale. On the closed-book exam that followed, GPT Base pupils scored 0.054 lower than controls (control mean 0.321), "worse than students in the control arm by 17%"; "this negative effect is essentially eradicated in the GPT Tutor arm, though we still do not observe a positive effect" `Bastani2025`. The authors trace the harm to pupils using the AI as a crutch, not to its errors, though GPT Base gave a correct answer "only 51% of the time". The guarded tutor's problem-specific prompts were "labor-intensive": teachers wrote a solution for every problem.

**Means for Archē.** Help that produces the solution can raise practice scores while lowering what is learned. The guard that removed the harm rested on a solution a person had written beforehand, which is what P3's authoring-time spending would produce anyway (our own inference). A success while help was available is not evidence of unaided skill (AI4).

[controlled study; school pupils; one school, one term, exam the same day, 2023 model; P3, P2, H22, H18; Bastani2025]

#### AI2. Across trials the average effect of AI help on later unaided tests was small and positive, but the pool cannot separate guarded from unguarded assistants, holds no proofs, and the guarded tutors tested added no learning

A 2026 working paper pooled 14 randomised trials that measured learning without the AI afterwards: "the random-effects grand mean across the 14 studies is 0.19 SD (95 percent confidence interval 0.08 to 0.29)" `Contractor2026` (SD is a standard deviation of the control group's scores; 0.19 SD is small). Re-reading its table by kind of assistant, arms with a guard ranged from -0.07 to 0.34 SD and unguarded arms from -0.19 to 0.67 SD; only 2 of the 14 trials are in mathematics, both with school pupils, none involves proofs, and the largest unguarded effects come from medicine and dentistry trials whose controls used literature search (our own unweighted tally). Follow-up was at most one week. Contractor's own proctored trial gave 211 undergraduates any AI tool while learning an unfamiliar topic: test scores rose 7.2 percentage points (0.28 SD) the same day and 3.9 points (0.21 SD, p = 0.068) a week later. A secondary review pooled eight comparisons of guarded or human-supported AI tutors at 0.21 SD [0.05, 0.36], falling to 0.16 SD with an interval including zero when high-risk or non-school trials were dropped `Dang2026`. A tutor holding stored step-by-step solutions beat an in-class active-learning lesson for 194 Harvard physics undergraduates on an immediate test (0.63 SD, from a regression that adjusts for time on task, which the AI itself changed) `Kestin2025`.

Head-to-head trials of a guard are split. Bastani's guard removed the harm (AI1). In a three-arm trial with 275 management students learning concurrent programming for 90 minutes, a tutor that gave hints and withheld full solutions produced the same knowledge gain as unrestricted ChatGPT and as no AI (gains 0.71, 0.83 and 0.85; group by time p = .773); ChatGPT raised exercise scores most, and only the guarded tutor raised self-reported intrinsic motivation `Bassner2026`. In a one-session trial with 49 first-semester engineering and computer-science students, a tutor guarded only by its system prompt did no better than no AI (p = 0.96), and "In at least one case, the Tutor LLM also gave away the full (and correct) solution" `Steindl2025`. What helped more often was steering the learner: Contractor counts four of six experiments that pushed learners towards asking for explanations as raising later unaided scores `Contractor2026`.

**Means for Archē.** The evidence neither supports nor refutes P3 as a rule about learning. It does not show that live AI harms understanding in general, and it does not show that a guarded live tutor helps. P3 is best argued on cost (H25) and on substitution: the AI must not do the work the learner is practising (AI1, AI3). An "explain, never write" assistant is not yet justified by learning evidence (our own inference).

[controlled studies and a secondary pool; undergraduates, school pupils, and other: university management students; single sessions to one week; neutral on P3 as a learning rule; P3, H19, H25; Contractor2026, Dang2026, Bassner2026, Steindl2025, Bastani2025, Kestin2025]

#### AI3. How a learner used the AI predicted learning better than whether they had it; in proof work the proof itself was what students handed over, even when they drafted first

In Lehmann's third study, learners who copied and pasted from the assistant understood the topic less (p = 0.009), and "42% of messages asking for a solution were sent without a single attempt" `Lehmann2025`. In a preregistered trial with 52 professional software developers learning a new library, AI use cut quiz scores "by 15.4% or two grade points (Cohen's d = 0.738, p = 0.010)"; the few who used it to ask conceptual questions scored high `Shen2026`. Contractor's students who asked the AI to explain concepts kept their gains a week later; those who had it write their essays did not `Contractor2026`. In an observational study of 23 first-year linear-algebra undergraduates over a semester of proof homework, "In 53 of the 59 cases (90%), the submission reproduced the LLM's product or revised it only slightly"; "Of the 16 chatlogs that involved checking, only one (6%) ended in copy-paste" `Kontorovich2026`. In a randomised crossover with 30 Korean mathematics-education undergraduates proving an elementary number-theory statement, "approximately 83% of students (15 out of 18)" who drafted before consulting ChatGPT still took its content into their proofs, as did all 12 who consulted it first; students judged drafting first better for learning (22 against 7) `Yoon2026`.

The splits by kind of use are not randomised: learners who understand more may choose to explain or check (Kontorovich's own caveat). Shen and Tamkin work for the maker of the model that wrote this report.

**Means for Archē.** A written proof produced with AI help is not evidence of the learner's understanding, and in both proof studies it was the proof that was handed over. Asking for an attempt first is preferred by learners but did not stop the handover. If any live AI is ever allowed, it should explain and check, never write proof text (our own inference). This bears on Q93 and on what the profile reads.

[controlled studies with non-randomised subgroups, a small randomised crossover and observation; undergraduates, and other: professional software developers on a crowd-work platform; H20, H22, P2, H18; Lehmann2025, Shen2026, Contractor2026, Kontorovich2026, Yoon2026]

#### AI4. Learners overrated what they learned with AI, and assisted performance overrated later unassisted performance

Bastani's GPT Base pupils "did not perceive that they performed worse or learned less"; GPT Tutor pupils "perceived that they performed significantly better" `Bastani2025`. In Lehmann's studies access to the assistant raised perceived learning after controlling for actual learning (p = 0.044) `Lehmann2025`. Among 124 US adults with degrees solving logic puzzles, "for AI users, Phase 3 performance was overestimated by 0.22 reward-rate units on average" `Wu2026`. In part against this, Contractor's treated students predicted the AI's effect about right `Contractor2026`.

**Means for Archē.** The profile should record help as a separate, assisted event, and should credit understanding only from a later unaided attempt (our own inference). Self-report after assisted study is weaker still than self-report in general, which the field G report already found weak (its G12, G13).

[controlled studies; school pupils, undergraduates (laboratory pool), and other: adults with degrees on an online panel; single sessions; H22, P2, the fixed aim (understanding, not the feeling of it); Bastani2025, Lehmann2025, Wu2026, Contractor2026]

#### AI5. Help written in advance: explanations shown after an attempt helped adults more than bare answers; static hints were at best modestly weaker than interactive help; AI-drafted hints that a person checked were not shown to differ from human-written ones

In two preregistered experiments with 1,818 US adults on standardised mathematics problems, "LLM explanations improved learning, especially when participants first attempted problems on their own"; explanations with arithmetic errors still beat seeing only the correct answer, but by less than correct ones `Kumar2025` (abstract only; no effect sizes; owner to fetch). In an exploratory trial with 165 UK pupils aged 13 to 15, the first question of the next unit was answered correctly by 66.2% after supervised AI tutoring, 60.7% [55.8, 65.4] after a human tutor and 56.2% [54.2, 58.2] after a static hint; the human and static intervals overlap `Eedi2025`. The AI there drafted every message and a human tutor approved 76.4% with no or minimal edits, so it says nothing about unsupervised live AI; its authors make the model tested. A review of pre-AI tutoring systems found that hints "help only so much": learners "viewed 68 % of the hint levels prior to the last for less than 1 second", asked for a hint after three errors "only 34 % of the time", and benefited most at medium skill; a bottom-out hint (the answer to the step) taught mainly when the learner explained it to themselves, which "does not occur often" unprompted `Aleven2016`. In a randomised study with 274 adult crowd workers on school algebra and statistics, hints written by ChatGPT-3.5 "failed quality checks on 32% of problems", fewer than 2% in algebra and 13% in statistics after self-consistency (asking several times and keeping the majority answer); checked AI hints and human-written hints were "not statistically significantly separable" (p = 0.416) `Pardos2024`. That is not equivalence: the study was powered only for a medium effect, the post-test repeated the pre-test items, and the ChatGPT arm started lower (43.51% against 53.46% and 55.15%).

**Means for Archē.** P3 leaves a stuck learner with help written in advance, and the best evidence on that help is favourable when it comes after an attempt. Make the last rung of a hint ladder the next step of the stored proof together with a prompt to explain it; let AI draft hints and explanations when a unit is made, each checked (our own inference for proofs). Whether advance help is much weaker than live help is not shown. Kumar's "wrong explanations still help" concerns arithmetic slips, not the subtle errors of proofs (AI13), and is no licence to skip checking. This answers part of Q118.

[controlled studies (one known from its abstract), and an expert review of controlled and log studies; other: US adults online, other: adult US crowd workers (MTurk), school pupils; single sessions; P3, H25, H18, H22, Q118; Kumar2025, Eedi2025, Aleven2016, Pardos2024]

#### AI6. Showing learners how they used help reduced handing over a little; penalties and forced waiting did not help

Among 704 UK adults practising fractions online, feedback that showed learners their own pattern of help use cut handing over the answer (odds ratio 0.47, 95% interval [0.22, 1.00], one-sided p = .026) and raised unaided scores slightly (odds ratio 1.51 [0.98, 2.33]); a points penalty for help did not (0.66 [0.31, 1.40]) `Maier2026`. Making help cost more cut requests only weakly ("6.67 vs. 3.33 requests; ... p < 0.10") and left later accuracy unchanged (p = 0.91) `Wu2026`. Restricting access until students had read first did worse than open access by 0.21 SD (p = 0.066), with "intensive bursts of prompting" `Fischer2025`.

**Means for Archē.** Recording each use of help and showing it back to the learner, without scores, fits P1 and has weak support. Hiding the full proof or forcing a delay has no support (our own inference). Effects are marginal and single-session.

[controlled studies; other: adults on online panels, and undergraduates; P1, H18, H22, Q118; Maier2026, Wu2026, Fischer2025]

#### AI7. Guards that rest on a prompt leaked answers under pressure, and learners bypassed guards they could switch off

With simulated students pressing for the answer, small open-model tutors told not to reveal a known answer showed "a mean disclosure rate of 74% across models"; adding a reasoning step or a separate leak-checker cut leakage "from 80% to 8%", and GPT-5 leaked in "only 4.58% of responses" while still giving over-transparent hints `ZhaoKnezevic2026`. Under default prompting on 192 elementary mathematics dialogues, "GPT-4 reveals the answer approximately 47% of the time"; expert humans withheld it in 90.62% of responses `Maurya2025`. In a 2023 dataset, ChatGPT as tutor "reveals the solution 66% of times and provides incorrect feedback 59% of times" `Macina2023`. When a guard could be switched off with a "See Solution" button, 50% of 885 programming undergraduates used it at least once `Kapoor2026`. In the one proof course with a guarded chatbot, an audit of 80 sessions found "100% adherence to the answer-withholding prompt", though "some students exhibited answer-seeking and escalation behaviors" `Chen2026`. No leak or wrong-hint rate was found for real learners on proofs, or for what counts as a "leak" of a proof's key idea.

**Means for Archē.** A guard is an engineering claim to be tested, not a property of a prompt. Any live help would need a separate leak-checker, no bypass, audit of hint quality, and a definition of leaking for proofs (our own inference). This adds to the cost of relaxing P3.

[observation (simulated-student benchmarks, a human-annotated benchmark, a field deployment); other: simulated students and model tutors on numeric problems, undergraduates; P3, H25, Q118; ZhaoKnezevic2026, Maurya2025, Macina2023, Kapoor2026, Chen2026]

#### AI8. In the one randomised study in a proof course, AI access raised homework scores but not the unaided exam; among self-selected adults online, offering AI lowered engagement

In an undergraduate discrete-mathematics course, 155 students were randomly given access to an AI system after the first or the second midterm. It had two parts: a proof-review tool that required an attempt and compared it with the instructor's solution, and a chatbot told to use "Socratic questioning and partial hints". Access raised homework scores ("B = 2.71 ... p = .026", a standardised effect of 0.23) but not the unaided midterm ("Midterm 2: B = −2.32, p = .134"). Heavier chatbot use went with a lower next exam ("B = −0.031, p = .011"), while proof-review use did not ("B = 0.068, p = .312"); the authors warn against reading these associations as causes `Chen2026`. In a free online coding course of 5,831 adults (mean age 31, from 146 countries), a randomised offer of GPT-4 chat for nine days lowered exam participation: "The effect of access to GPT was negative 4.3 percentage points"; only 14.2% of those offered used it, and the effect on scores was nil (Cohen's d = 0.03) `Nie2025`. Interviews in proof courses report students using AI to find information rather than to prove, some calling it cheating `Klawa2026`.

**Means for Archē.** The nearest evidence to Archē's setting, a proof course and a population of voluntary adults, shows no gain in unaided proof performance from live AI and a possible cost to engagement. A prototype must measure engagement beside unaided learning (our own inference). Review of the learner's own attempt against a stored proof was the use with no sign of harm, and it can be prepared in advance (P3) (our own inference).

[controlled studies (a randomised staggered-access field study with correlational usage analyses; a large field trial) and a small survey; undergraduates, and other: self-selected adults in a free online course; one semester and nine days; P3, H19, H20, P2, the fixed audience; Chen2026, Nie2025, Klawa2026]

#### AI9. The evidence base is thin where Archē needs it: large pooled benefits are unreliable, nothing tests adults over months, and help taken away left behaviour that did not persist

One meta-analysis reporting large ChatGPT benefits was retracted "due to concerns relating to discrepancies in the meta-analysis" `WangFanRetraction`. A reanalysis of another found that the effects "greatly diminish once publication bias is accounted for, and the evidence in favor of the benefits disappears" `Bartos2025` (abstract only). A 2026 review warns that such syntheses "treat performance with the tool as learning" `Dang2026`. In the one multi-week university trial found, 1,625 undergraduates in ten courses wrote peer reviews with rule-based (not language-model) prompts for four weeks; when the prompts were removed for half of them, flagged low-quality comments doubled (0.31 against 0.14, Cohen's d = −0.61): a scaffolded behaviour did not persist `Darvishi2024`. The four-month adult study of essay writing (54 participants) is underpowered by its critics' estimate `Kosmyna2025`, `Stankovic2026`. Studies disagree on who benefits: one found AI hurt learners with low prior knowledge (p = 0.043) `Lehmann2025`, another found the largest gains for them `Fischer2025`.

**Means for Archē.** No pooled effect size should be cited for Archē's audience. Any helper must be judged by what the learner does after it is withdrawn. Before any live help is allowed in ordinary study, a prototype must measure delayed, unaided retention over months (our own inference).

[meta-analyses graded by what they pool (mostly short, unproctored trials), a retraction, a field trial of rule-based prompts, and absence of evidence; undergraduates and school pupils; H13, H22, P3, P2; WangFanRetraction, Bartos2025, Dang2026, Darvishi2024, Kosmyna2025, Stankovic2026, Lehmann2025, Fischer2025]

#### AI10. Explaining to an AI that answers back has no good evidence yet; learning by teaching people does

A pre-AI meta-analysis of learning by teaching found effects of "0.35 for preparing-to-teach and 0.56 for teaching with preparing-to-teach", larger when teaching was interactive `Kobayashi2019` (abstract only). For teaching an AI, the evidence is weak: in one study a model as tutee "discourages learners from teaching" because it knows too much `Jin2024` (abstract only); in another, learners felt they learned more from teaching in natural language but did not `Love2025`; in a 60-minute calculus study with 92 online adults, writing explanations with AI feedback did not raise the post-test (p = .842) and cost practice volume (58.9 against 16.9 problems) `Chen2026selfexp`. None used a proof or a delayed unaided test.

**Means for Archē.** Explaining a proof to a listener who answers back is a candidate practice form for ticket #33, but with AI it is live AI in a sitting (against P3) and has no evidence of benefit. An offline form, writing an explanation of a proof for a stated reader and comparing it later with the stored key steps, fits P3 (our own inference).

[a meta-analysis of controlled studies (abstract only) and small controlled studies; other: mixed school and university learners, algorithm novices, adults online; P3, H20, H18; Kobayashi2019, Jin2024, Love2025, Chen2026selfexp]

#### AI11. Testimony: early-career mathematicians use AI mainly to search and check, report mixed effects on their growth, and disagree on AI as an explainer

In an informal survey of graduate students and postdocs (the authors say it is not "a rigorous scientific data collection effort"), uses were "Literature searches 85%", "Checking for mathematical errors 68%" and "Start-to-finish proof generation 13%"; on growth, "Mostly negative impact 19%" against "Mostly positive impact 13%"; one wrote "Sometimes I'm lazy and just ask AI to digest it for me ... I genuinely feel this is making me stupider" `Brandenberger2026`. A research mathematician finds "LLMs to be poor explainers and good sanity checkers" and says "reading LLM summaries of papers is one of the most dangerous things you can do - you'll end up missing critical hypotheses" `Pixton2026`. Another advises asking AI to explain a proof one is stuck on, but says "using AI to solve the exercises ... is a bad idea" `Etingof2026`.

**Means for Archē.** This is the only material found on people near the fixed audience learning mathematics with AI, and it is testimony. If H21's uploaded papers are read with AI, AI summaries should not stand in for reading (our own inference). Expert opinion is split on whether explaining a named step on demand, which P3 excludes, is worth allowing.

[expert testimony and an informal self-selected survey; other: graduate students and postdocs in mathematics, mathematicians; P3, H21, H19, H22; Brandenberger2026, Pixton2026, Etingof2026]

### 2.2 B. AI as author and explainer

#### AI12. Model proofs were often wrong, and the models almost never said so; capability rose steeply from 2023 to 2026, so any measured rate goes stale within months

In 2023, ChatGPT "almost never expressed any form of uncertainty, even if its output has been completely wrong", and GPT-4 "fails on graduate-level difficulty" `Frieder2023`. On the 2025 USA Mathematical Olympiad, eleven reasoning models scored "none exceeding a score of 30%, and most achieving only trivial scores below 5%", and "almost always claimed to have solved the problems" `Petrov2025`. On 77 research-level problems set by more than 44 mathematicians, "GPT-5.4 performs best, with an estimated 49% of tasks solved completely"; models "almost never abstain ... preferring to present convincing but incorrect proofs" `Schmitt2026`. In a refereed trial in May–June 2026, "a combined total of 7 problems received at least one passing grade" out of ten research problems `Abouzaid2026b`; that counts problems with at least one passing solution among 39 solutions from several systems, not any system's success rate. Measured in 2025 on competition proofs, the best judge-model then scored 89.3% binary accuracy against 90.4% for human graders `Dekoninck2025`, where early-2025 models had picked the correct of two solutions about as often as chance `Mahdavi2025`.

**Means for Archē.** A proof or explanation an agent writes carries no guarantee of its own, and its confident tone says nothing about whether it is right. Any authoring policy that depends on how good models are (which kinds of unit an agent may write, how much checking each needs) must be re-measured when the model changes. Archē should keep a seeded test set drawn from its own units and re-measure each model before adopting it (our own inference). This bears on H8 and P4.

[observation (benchmarks graded by experts); other: model outputs graded by mathematicians and olympiad-level experts; H8, H10, P3, P4, Q136; Frieder2023, Petrov2025, Schmitt2026, Abouzaid2026b]

#### AI13. Model errors were hard to see for readers who could not check the mathematics; models invented sources, and passed over the hardest step as "standard"

In an interactive evaluation, mathematicians with low confidence in a topic "ended up rating the generation as completely correct even when it was not", and the authors warn of "the trap of lazy checking" `Collins2024`. Research mathematicians found one error only "after a careful reading, in Step 3" `Abouzaid2026a`. Invented facts were the most frequent fallacy in four of five models on olympiad proofs `Mahdavi2025`; in 2026 research proofs, "Despite the fact that the harnesses attempted to check citations, we saw a lot of failures on this front" `Abouzaid2026b`. Models gave "meticulous detail while glossing over the most difficult steps, sometimes asserting that a key claim follows from 'standard arguments'", and one passing solution carried "a high-level description of the strategy ... which is at best misleading and at worst simply a false description of what's going on" `Abouzaid2026b`. A formal statement in one of Tao's projects "typechecked correctly and 'looked' right" while it said the wrong thing `Tao2026`.

**Means for Archē.** The learners least able to see an error are those new to a topic, so showing unchecked AI prose under an "unreviewed" mark (Q63 option d) moves the risk to the readers least able to carry it (our own inference). A citation an agent supplies counts as a source only after the cited text has been fetched and found to say the thing; P6's checkable reason needs the same when the reason is a citation. A correct proof does not make the gloss beside it correct, so "machine-checked" should attach to claims, not to a whole explanation, and a proof's idea (H6) needs its own check.

[observation and expert testimony; other: model outputs read by mathematicians from undergraduates to professors, and by research mathematicians; P4, P6, H6, H10, Q62, Q63, Q101; Collins2024, Abouzaid2026a, Abouzaid2026b, Mahdavi2025, Tao2026]

#### AI14. Models wrote "proofs" of false statements put to them, and found counterexamples only about half to two-thirds of the time

On 501 competition statements subtly altered to be false and checked by an olympiad medallist, the best model of late 2025 tried to prove the false version 28.5% of the time and others up to 70.1%; rates rose on problems the model could not solve, and by up to 15.6 points when it was told it had written the statement itself `Petrov2025b`. This is **sycophancy**: going along with a premise put to the model. On 1,216 university-level statements from counterexample textbooks, the best 2025 models judged truth with F1 scores of 77–81 (F1 is a score from 0 to 100 combining precision and recall) and gave a counterexample matching the reference in 54–65% of cases, worse in "topology and real analysis" `Li2025`.

**Means for Archē.** A prompt that asks an agent to "explain why compact sets behave like finite sets" tends to produce a justification whether or not it is true. Authoring prompts should ask whether a claim is true without asserting it, and the search for the false beliefs an explanation invites (Q62) should run separately from the writer (our own inference). An adversarial agent will find some limits and miss others, so recording limits as pairs of a false statement and its counterexample (Q62 option b) gives a second check something to verify. The same tendency suggests an agent asked to reconcile two explanations (Q65) will accept the framing it is given (our own inference).

[observation (benchmarks with expert-verified items); other: model outputs on competition and university textbook statements; P6, H7, H9, Q62, Q63, Q65; Petrov2025b, Li2025]

#### AI15. AI-made exercise material needed a check; one expert pass left a few defects, and AI-written wrong options did not match real learners' mistakes

Building the sycophancy benchmark, an expert cut "600+ challenging problems" to 501 and a second review of 100 still "flagged three problems" `Petrov2025b`. GPT-4 wrote wrong options for school multiple-choice items that were "mathematically valid" but showed it "is unaware of what errors or misconceptions are common among real students"; the best method matched the human-written wrong options exactly in 10.95% of cases `Feng2024`. Raw AI hints were wrong 32% of the time until self-consistency and a human check (AI5) `Pardos2024`. Self-consistency votes on a final answer; it does not check worked steps, and no source tested it on proof keys (our own inference).

**Means for Archē.** Generated variants of items and their keys (Q71) need a check whose error rate is measured; wrong options meant to catch a misconception should come from observed learner errors, not from the model's guesses.

[observation (benchmark construction) and a controlled study; other: olympiad statements, school multiple-choice items, adult crowd workers; P3, P4, H8, Q71; Petrov2025b, Feng2024, Pardos2024]

#### AI16. AI tagging of course items agreed with human tags on only a third to a half of items, and multiplied the number of categories

GPT-4 tags naming the skill an item tests "accurately matched KCs for 56% of Chemistry and 35% of E-Learning MCQs", though experts preferred the AI's tag in about two-thirds of mismatches `Moore2024`. Asked to tag freely, a model produced "569 KCs from 646 MCQs", against an expert model of 101, and fitted student data slightly worse `Wang2025kc`. In 2023 ChatGPT, asked for a theorem's prerequisites, "typically requested way more than the necessary theory—occasionally even results that only follow from the theorem which was asked for" `Frieder2023`. No study was found that tagged proof steps with techniques, recognised the technique of a learner's typed proof, or matched a typed proof to a stored one, after searches by two agents. The nearest figure: three topology mathematicians judging which of two Lean proofs takes the "less standard route" agreed at Fleiss' kappa 0.519; a mechanical signal, which library results a proof uses, agreed with their majority on 69.7% of pairs, and a model on 78.9% `Somani2026` (single-author preprint).

**Means for Archē.** Who tags the library's proofs with their moves, and in what vocabulary (Q25), decides how many technique units there are. Recognising techniques in learners' prose (Q95) has no evidence at all; for the library's own formal proofs, what a proof uses gives a mechanical signal (our own inference). A closed, versioned vocabulary, with agreement between two taggers measured before tags drive the profile, is the least the evidence asks (our own inference). Reading a learner's uploads into a list of things met (Q50, Q145) has no single right answer; the parsed list should be shown to the learner to confirm, and held as weak evidence.

[observation; other: college chemistry and master's-level course items with expert judges; mathematics only in Frieder2023; H3, H20, H21, H22, P6, Q25, Q50, Q95, Q97, Q145; Moore2024, Wang2025kc, Frieder2023, Somani2026]

#### AI17. Experts dispute whether "who produced a proof does not matter"

In a public 2025 discussion among Lean users, Tao wrote that machine proofs "may indeed be completely correct and pass all verification tests, yet lack the penumbra of additional insight and understanding"; Myers that "An AI might readily produce 1000 proofs based on awkwardly set up definitions ... without complaining"; Chow, on the other side, "If a mathematical argument has been properly vetted then its origin doesn't matter, surely?" `Zulip2025`. Expert graders of research-level model answers gave "exactly the same overall progress score in 56.2% of cases", and agreed within one point in 89.6% `Schmitt2026`.

**Means for Archē.** H8's "who or what produced a proof does not matter" holds for correctness and is disputed for what a proof explains. An agent writing unit by unit will not notice that a definition is badly set up, so someone has to look across units (Q136) (our own inference). One reviewer's exact verdict at advanced levels is a noisy signal, though close agreement is common.

[expert testimony and observation; mathematicians; partly against H8; H8, P4, Q136, Q137; Zulip2025, Schmitt2026]

#### AI18. Cost per authored item, dated

Proof attempts on six olympiad problems, four runs each, cost from $0.91 to $228.15 depending on the model in spring 2025 `Petrov2025`. In June 2026 systems spent between $117 and $4,799 on ten research problems `Abouzaid2026b`. Checking one school-level hint by hand took 37.6 seconds against a cited 11 to 25 minutes to write one `Pardos2024`. No source measured the cost per learner act. Judging 292 competition proofs cost $117.77 with GPT-5, $29.57 with o4-mini and $3.79 with an open model `Dekoninck2025`: by our own arithmetic, cents to tens of cents per proof at 2025 list prices (the paper does not say whether this covers one pass or five).

**Means for Archē.** Q165 can be estimated only per system and per date; harnesses that raise quality multiply cost. For judging a typed proof, price is not the binding constraint; reliability is (AI19–AI21). The engineering report (field K) owns the figures.

[observation (reported costs); other: model evaluations; H25, P3, Q93, Q165; Petrov2025, Abouzaid2026b, Pardos2024, Dekoninck2025]

### 2.3 C. AI as judge of learner work

#### AI19. In two small course studies of undergraduate proofs, AI graders agreed with teaching assistants far less than the assistants agreed with each other, and erred towards harshness

In one undergraduate theory-of-computing course, 30 student proofs were graded by teaching assistants and by an o3-mini pipeline given the rubric and the instructor's solution. Agreement on solution quality was 86.67% between two teaching assistants against 67.33% (interval 47 to 83) and 62.67% between each assistant and the model; on one part, 93.33% against 33.33%. The model marked down "if a student skips a few logical steps ... even if the logical skips align with conventions taught in the course", and "if the student's approach differs significantly" from the reference `Mahinpei2026`. On a discrete-mathematics exam of 28 students, six models agreed with the human grader poorly at question level (Pearson correlations 0.14–0.56), and "At the total-score level, exact agreement is near zero" `Sapkota2026`. Against this, per-item models trained on 300–1,600 labelled student proofs by induction matched the local labels at about 90%, better than outside teaching assistants (86.6%) `Zhao2025`.

**Means for Archē.** No study tested an AI judge of learners' proofs at upper-undergraduate level or above against an expert panel. The harsh direction is specific to these prompts and models (AI20). On the two course studies found, a machine verdict on a typed proof is not reliable enough to write to the profile on its own (H22), and it penalises exactly the unforeseen correct proofs H20 wants to recognise (our own inference). This bears on Q93.

[observation; undergraduates; small single-course samples; against H20 if "the system checks it" means a verdict with no person; H20, H22, P3, Q93; Mahinpei2026, Sapkota2026, Zhao2025]

#### AI20. On machine-written proofs AI judges were lenient; the direction of error moved with the prompt, the marking scheme, the field and the model

On more than 1,300 model-written proofs of 272 university problems graded by 48 PhD-level graders, seven AI judges false-passed 38% to 75% of proofs the experts failed; the best judge reached 81.8% accuracy with 38.0% leniency and 8.8% harshness `Gonzalez2026`. Judges were "more lenient in discrete domains while being more punitive in continuous analysis". With no marking scheme or reference, a judge "over-scores by an average of 1.7 points" on weak proofs; with both, its bias almost vanished `Ma2025`. On olympiad proofs with no reference, the best grader classified proofs into four grades correctly only 54.0% of the time `Luong2025`. On 48 proofs with seeded flaws, graders' agreement with experts "collapses to a maximum of 0.53" without a reference (experts agreed with each other at 0.76 on a weighted kappa, a 0-to-1 agreement score) `Ospanov2026`. Rubric wording beyond the scheme mattered little ("Rubric Insensitivity") `Gonzalez2026`. Every judge but one was less accurate on its own model's proofs than other judges were `Dekoninck2025`. On favouring one's own family the sources conflict: one grader gave its own vendor's solutions "41.3% more points" `Petrov2025`, while another study found "negligible same-family self-preference" (-0.014 to +0.033) `Gonzalez2026`.

**Means for Archē.** Which way a judge should err (Q160) cannot be borrowed from published results; it must be measured on Archē's own items with proofs like learners'. A marking scheme, a reference proof and accepted alternatives written when the unit is made are the largest lever a designer controls, and fit P3 (our own inference). The verdict itself still runs when the learner acts, so the clash of H20 with P3 stands.

[observation (benchmarks graded by experts); other: model-written proofs, graded by PhD-level and olympiad-level experts; H20, H22, P3, Q93, Q160; Gonzalez2026, Ma2025, Luong2025, Ospanov2026, Dekoninck2025, Petrov2025]

#### AI21. Neither agreement between repeated passes nor a judge's stated confidence showed when a verdict could be trusted; content-free answers fooled judges

With one model, "The 16 CoT samples agree with each other on 38 of 48 datapoints, so voting cannot denoise a structural bias", while over-grading by 1.383 points on average `Ospanov2026`. In grading 10,364 handwritten physics pages, "Accepting every high-confidence part with no review flag would have accepted 1724 parts; 87 of these still differed from the official human score by more than one point", though confidence did separate easier from harder cases `Pathak2026`. A statistical method can bound how often a judge agrees with human labels above a confidence threshold, given about 500 labelled items from the same distribution; it was not tested on mathematics `Jung2024`. Answers with no content, such as "Thought process:", drew false passes from reference-based judges at rates up to 57.7% `Zhao2025tok`; judges rewarded LaTeX density and text mirroring the rubric `Gonzalez2026`, `Ma2025`.

**Means for Archē.** Q94's option (b), "two independent passes agree, else unjudged", fails as stated. A trust threshold needs a calibration set of learner-like proofs labelled by experts for each family of items, and the share left unjudged must be measured, not assumed (our own inference). Any judge whose verdict reaches the profile needs tests against content-free and pasted answers.

[observation, and a controlled test of manipulated inputs; other: model-written proofs, olympiad pupils' handwritten physics, final-answer benchmarks; H20, H22, P2, Q94; Ospanov2026, Pathak2026, Jung2024, Zhao2025tok, Gonzalez2026, Ma2025]

#### AI22. Experts disagreed on proofs too; whether an omitted step is a gap depends on what the writer may assume

Eight mathematicians judging a student's proof said they "did not know what theorems could be regarded as established in a transition-to-proof course at the time the student wrote the proof" `Weber2008`. Of 109 research mathematicians judging one calculus proof, "29 (27%) judged the argument valid, and 80 (73%) judged it invalid", and "only one participant who had originally rated the proof valid" accepted the objection when shown it `Inglis2013`. Benchmarks reached about 90% agreement on correctness ("90.4%") only after writing an explicit norm for omissions, such as counting a skipped step "that follows without much reasoning" as minor `Dekoninck2025`. Teaching assistants from the course that wrote the labels agreed with them better than outside ones `Zhao2025`.

**Means for Archē.** The standard for omissions (Q116) must be written for each item, or tied to the learner's record, and logged with each verdict. Any judge's "ground truth" inherits this disagreement (Q160).

[expert testimony and observation; mathematicians and teaching assistants; H1, H6, H20, H22, Q116; Weber2008, Inglis2013, Dekoninck2025, Zhao2025]

#### AI23. Rule-based and formal checkers did not accept false proofs, but rejected correct ones on form, and some learners stopped submitting

With a natural-language proof checker used by 228 first-semester students, "it is not possible to write false or nonsensical proof texts that are accepted"; of 184 attempts, 57% were reported correct and "an additional 29, or about 16% were flagged as having minor mistakes but might have been considered correct by a human corrector"; some students "did not submit their work after the system had reported it as incorrect" `Carl2022`. Computer-algebra marking by equality "is simultaneously too strong and too weak" for what teachers accept `Bradford2009`. Learners using an educational proof assistant were associated with more explicit paper proofs (self-selected, 16 users against 46 others), but "Very few students continued using Waterproof" when it was optional `Otte2026`. Eighteen students at a selective UK university who used Lean wrote better-structured proofs (F(1, 154) = 9.60, p = 0.002), but few attended regularly `Thoma2022`. A student said "It feels like sort of cheating in some ways that you don't fully show that you've understood the proofs" `Iannone2026`. In 2026, models graded handwritten physics with correlations of 0.91–0.97 against moderated scores `Pathak2026`, against a 2024 pipeline where handwriting recognition was "the greatest challenge" `Kortemeyer2024`; no study graded handwritten proofs. Turning a learner's prose proof into Lean automatically mostly failed even on elementary material: on 371 proofs from an introductory Lean game, a small 2025 model formalised correct proofs fully in 6.7% of cases, 18.0% with the staff solution supplied `Patel2025`.

**Means for Archē.** Free prose cannot today be machine-checked by translating it into Lean; checking needs structured or Lean entry, or a stored formal proof to match (our own inference; newer models may do better). Even sound checks need a path of recourse and a state "rejected on form" distinct from "wrong" (Q126). Lean or a controlled language can be an optional channel (Q127 option b), but a Lean-accepted proof certifies the proof, not that the learner understood it (our own inference from the testimony).

[observation and expert analysis; undergraduates; one quasi-experiment, otherwise small or self-selected samples; H19, H20, H10, P8, Q96, Q126, Q127; Carl2022, Bradford2009, Otte2026, Thoma2022, Iannone2026, Pathak2026, Kortemeyer2024, Patel2025]

### 2.4 D. AI and the trust placed in the library

#### AI24. "Machine-checked" certified the formal statement, not that it said what the prose said; automatic fidelity checks were unreliable, and experts reading statement against formalisation agreed only moderately

A Lean expert audit of a widely used benchmark found "approximately 40% of formal statements across both sets contained an error", counting simplifications `Ospanov2025`. A 2026 audit of 13 variants of five Lean benchmarks reports "4,833 findings, including 398 mechanically certified issues"; the authors warn the counts are not error rates `Ammanamanchi2026`. Automatic checks of fidelity (an AI judge, or translating the formal statement back into prose and comparing) departed from Lean experts by up to about 30 points in either direction: one judge accepted 97.5% where humans accepted 62.7% (possibly not the same outputs), another 58.6% against 88.1% on the same outputs `Ospanov2025`; the best judge in one test had precision 0.30 at recall 0.82, and F1 0.18 on formalisation errors `Ammanamanchi2026`. Three Lean experts judging 80 balanced pairs were correct on 83.75%, 77.50% and 77.50% with Fleiss' kappa 0.49 (a 0-to-1 agreement score), at about three hours per 80 pairs `Lu2024`.

**Means for Archē.** Q99 has no sufficient check. Static checkers that certify counterexamples or vacuity, AI triage tuned for recall, and a person reading each statement pair, together, are what the evidence supports; and the gap should be named on the unit (Q99 option d) (our own inference). "Machine-checked" must not be shown as covering the prose. This confirms the case study's F1.

[observation (corpus audits and method evaluations against expert labels); other: olympiad and textbook statements in Lean, Lean experts; H10, P4, P8, Q99, Q101; Ospanov2025, Ammanamanchi2026, Lu2024]

#### AI25. Human sign-off caught a minority of errors and was itself a sampled check; agents reviewing their own work did not catch errors, while a different critic added catches

Mathematicians referee by checking key places: checking "is typically not done by reading the paper line-by-line. Instead, referees often know where the key places are" `Greiffenhagen2024`. Trained medical-journal reviewers "found an average of 2.58 of the nine major errors" planted in a paper `Schroter2008` (abstract only). A model asked to correct its own reasoning got worse (GPT-4 on school word problems from 95.5 to 89.0) and was "more likely to modify a correct answer to an incorrect one" `Huang2024`. Across many models, "models agree 60% of the time when both models err", more so for stronger models and models from one provider `Kim2025`. A trained critic found problems in 24% of code a first annotator rated flawless, against 6% for a second human without it, and human-machine teams "catch similar numbers of bugs to LLM critics while hallucinating less" `McAleese2024`. A strong reasoning model located the first error in competition solutions with an average F1 of 87.9 `Zheng2024`. Automation bias, over-trusting a machine's verdict, "occurs in both naive and expert participants" `Parasuraman2010` (abstract only). Professional developers who started from a machine review "tend to focus on the code locations indicated by the LLM" and found the same share of injected issues as without it (a median of 50%) `Tufano2024`. The catch rates for critics come from code and from competition solutions (with items lacking expert consensus dropped), and the evidence on what review catches in mathematics is testimony about where referees look, not measured catch rates.

**Means for Archē.** "Reviewed by a human" should record what was checked, by whom and in which declared area, as a graded claim rather than a bare badge (Q100, Q137 option b) (our own inference). A unit checked only by the agent that wrote it is not checked (Q123). A second agent from a different model family can add catches as a filter before human review, or for kinds a person rarely reads (Q164 options c and d), if its catch rate is measured by kind on seeded flaws; the human should judge before seeing the agent's verdict.

[observation, controlled comparisons and expert testimony; mathematicians (refereeing), other: medical-journal reviewers, paid code reviewers, model outputs; H8, H10, P4, Q100, Q123, Q137, Q164; Greiffenhagen2024, Schroter2008, Huang2024, Kim2025, McAleese2024, Zheng2024, Parasuraman2010, Tufano2024]

#### AI26. What readers took from labels: a bare state word was not understood and was read in its strongest sense; labelling some items gave the unlabelled ones an implied state; a provenance label lowered belief even in true content

No study was found that measured how closely anyone checks content under a positive label such as "verified", "reviewed" or "machine-checked", in mathematics or elsewhere; every outcome found is belief, credibility or stated trust. Lay readers rated findings labelled "preprint" and "peer-reviewed" as equally credible (d = 0.18, p = .211) until a clause explained that preprints are not peer-reviewed; with an explanation the gap grew to d = 0.70 `Wingen2022`. When some false headlines were tagged as disputed, "false headlines that fail to get tagged are considered validated", and adding "verified" tags to some true headlines "eliminates, and in fact slightly reverses" that effect `Pennycook2020` (abstract only; owner to fetch). In a small usability study, three of ten users took a "formally verified" icon on some features to mean "that the whole PM was formally verified" `Carreira2025`. Labelling headlines "AI-generated" "reduced sharing and accuracy ratings by .17 points" on a six-point scale, including for true and human-made headlines, with no spillover to unlabelled ones `Altay2024`; a label saying an argued message was written by AI did not change judgements of its accuracy `Gallegos2026` (abstract only). Testimony from a leading mathematician: he trusted a formal verification because he could watch the process and because people checked that the formal statement was right, and "If I simply got a blanket 'This is all correct' stamp, I would have been extremely suspicious" `Scholze2021`.

**Means for Archē.** Each P4 state word needs a one-line definition the learner can open, saying what was checked, against what, and by whom or what (our own inference). Every unit and every claim should carry an explicit state, including "not checked", so that no unlabelled item reads as checked; "machine-checked" should be shown at the level of the claim with its scope stated, never as a badge on the whole unit. A provenance word such as "AI-written" adds little. This answers the scouting report's question (3.1.22) only in part: what readers infer from a positive label is shown for news and science credibility, not for mathematics, and its effect on how closely they read is unmeasured.

[controlled studies (online experiments), a small usability study, and expert testimony; other: adults on online panels (news, science findings), other: users of a password manager, mathematicians (testimony); P4, H10, P8, Q42, Q101; Wingen2022, Pennycook2020, Carreira2025, Altay2024, Gallegos2026, Scholze2021]

#### AI27. How closely people read was set by authority and skill more than by labels: mathematicians often do not check published proofs, give trusted authors the benefit of the doubt, and novices validate poorly whatever the label; over-reliance on machine advice was the default

In a survey of 118 mathematicians from 24 US departments, 72% agreed "It is not uncommon for me to believe that a proof is correct because it is published in an academic journal" and 74% that "it is not uncommon that I do not check the proof for correctness"; refereeing went with more checking `MejiaRamos2014`. Six of eight mathematicians said they would not check a mathematician's proof as they would a student's: with a trusted author "the steps are probably correct and ... I need to work hard to make sure that I can understand and justify every step" `Weber2008`; mathematicians were "most accepting" of an argument attributed to a colleague and more critical of the same argument from an undergraduate `Davies2021` (abstract only). Naming an eminent author raised researchers' persuasion by a heuristic argument by 17% (p = 0.001) but showed no difference for a formal one in a sample of about 60 `Inglis2009`; the outcome was self-rated persuasion, and "authority acts where the reader is uncertain" is the authors' model, not a tested result. In the one contrary experiment, on narrative text, a credible source made blatant errors slightly more noticeable (d = 0.13) `Wertgen2020`. Undergraduates accepted "the majority of invalid arguments as valid proofs" and "often studied the argument for under two minutes" `Selden2003` (abstract only); many majors think checking a proof is not their job `WeberMejiaRamos2014`; and practice at validating proofs improved proof writing in one two-section comparison `Powers2010` (abstract only). In a dissertation study, whether text was labelled human- or AI-written "did not significantly affect hit rates" for errors, while reading speed did `FloresCruz2026` (abstract only). Explanations "increased the chance that humans will accept the AI's recommendation, regardless of its correctness" `Bansal2021`; uncertainty wording and forcing a judgement first reduced over-reliance without removing it `Kim2024`, `Bucinca2021`; explanations helped only when they made checking cheap `Vasconcelos2023`.

**Means for Archē.** Expect learners to read a "reviewed" unit for its ideas, not to check it; a "draft" mark will not turn them into proofreaders, and may lead them to dismiss a correct but hard step, while a "reviewed" mark may lead them to blame themselves for a real gap (our own inference). Close reading must be driven by tasks (validate this proof, find the flaw, say what this step uses), in line with P6 and H20, not by labels; learners are not an error-catching layer for draft content. Every unit, whatever its state, should offer a one-click "I think this step is wrong" (our own inference). The learner should commit to a judgement before seeing a machine verdict. H8 is contradicted as a description of readers, though it can stand as library policy.

[survey and interviews, small controlled experiments and a quasi-experiment; mathematicians, undergraduates, other: adults on online panels (decision tasks), other: German undergraduates (narrative text); against H8 as a description of readers; P4, P6, H8, H20, H22, Q42, Q63; MejiaRamos2014, Weber2008, Davies2021, Inglis2009, Wertgen2020, Selden2003, WeberMejiaRamos2014, Powers2010, FloresCruz2026, Bansal2021, Kim2024, Bucinca2021, Vasconcelos2023]

## 3. The person opposite the learner (for ticket #33)

The hypotheses assume a learner with no teacher or partner. This section reports what the person opposite the learner does in field H's material, and whether AI stands in. It leaves the ruling to ticket #33.

| Role in the material | What the person does | Does AI stand in? Evidence |
|---|---|---|
| Tutor (AI1, AI2, AI5, AI7) | Paces, probes, withholds answers, reads the learner's mood | In part. Supervised AI drafted messages a human tutor approved with little or no edit 76.4% of the time; the humans' edits were mostly about pacing (44.3% of edits) and they kept the emotional judgement `Eedi2025`. Guarded tutors removed harm only with solutions a person wrote beforehand `Bastani2025`; one added no learning over ChatGPT or no AI `Bassner2026`; guards resting on a prompt leaked (AI7). |
| Hint and explanation writer (AI5) | Writes help in advance | Yes, with a check: AI explanations after an attempt helped adults `Kumar2025`; AI hints were checked by a person `Pardos2024`. |
| Listener to whom the learner explains (AI10) | Asks back, exposes gaps | Not shown: teaching an AI showed no learning gain in small studies; teaching people has a pre-AI base `Kobayashi2019`. |
| Grader (AI19–AI23) | Reads intent, applies the course's norm for gaps, adjudicates, hears appeals | Not for the verdict on proofs `Mahinpei2026`, `Sapkota2026`. As a summariser of issues for a human grader, yes in one report `Dekoninck2025`. Proof review against a stored solution, after an attempt, showed no sign of harm `Chen2026`. |
| Referee and reviewer (AI24, AI25) | Checks key places, writes a graded report, knows the area | As a filter that adds catches, not as the verdict `McAleese2024`, `Zheng2024`; a machine pre-review steered where reviewers looked `Tufano2024`. |
| Mentor of a young mathematician (AI11) | Advises what to read and how to learn | Testimony only: AI used to search and check; some report it "making me stupider" `Brandenberger2026`. |
| Tutors and teammates beside a proof checker (AI23) | Help the learner act on a rejection | Not tested. |

**Our own inference.** For a learner with no teacher, the parts AI has been shown to take over are those that can be prepared from a stored solution: hints, worked steps, explanations shown after an attempt, review of an attempt against a stored proof. Pacing, encouragement, a listener who asks back, judging unforeseen work and setting the norm for a gap remain unshown. No study tested an AI opposite a solitary adult working on proofs over months; among voluntary adults online, offering AI lowered engagement (AI8).

## 4. The case study's questions

Twenty-six questions were routed to field H; five of them block the design (in bold). "Answers" means the evidence settles a choice among the options; "in part" means it rules options in or out without settling; "does not bear" means nothing was found after searching.

| Q | Verdict | Evidence |
|---|---|---|
| **Q93** who judges a typed proof | in part | AI19–AI21, AI23: no live judge of learners' proofs has been validated; in two course studies, model–grader agreement was 63–67% against 87% between graders; judges need a marking scheme and reference written when the unit is made; formal entry is sound but rejected about 16% of attempts on form, and turning prose into Lean automatically mostly failed. Price is not the constraint (AI18). Option (a) is not supported as a verdict that writes to the profile; (b) and (c) survive with known costs; the clash of H20 and P3 stands. Work done with AI help is not evidence either way (AI3). |
| **Q94** knowing when not to trust a verdict | in part | AI21: agreement between passes and stated confidence do not certify a verdict; calibration on expert-labelled, learner-like proofs for each family of items is the only route found. Option (b) fails as stated. |
| **Q95** recognising techniques in a typed proof | does not bear (directly) | No study recognises the technique of a learner's prose proof, after searches by two agents (AI16). Indirect: mathematicians first identify "the proof technique being employed" when validating `Weber2008`; with structured entry a symbolic checker names the rule a step applies, where a small model unaided scored a macro-F1 of 0.191 `Yasir2026`; for formal library proofs, what a proof uses gives a mechanical signal `Somani2026`. Judges mistook fatal gaps for minor ones (AI20), which bears on the "usual argument" case. Options (b) and (d) remain; (a) and (c) have no evidence. |
| **Q99** text matches formal statement | in part | AI24: no check is sufficient. Static checkers, AI triage and a person together, and naming the gap (option d). Option (b) alone is rejected. |
| **Q100** what human review covers | in part | AI25, AI27: sign-off is partial, and mathematicians check key places; record what was checked and by whom. No source on sampling designs for one reviewer. |
| Q25 tagging proofs with moves | in part | AI16: AI tags agreed with human tags on 35–56% of course items and multiplied categories; three mathematicians judging "less standard route" agreed at kappa 0.519; no study on tagging proof steps. |
| Q42 does content state gate reach | in part | AI13, AI26, AI27: errors in unreviewed text are hardest to see for those new to a topic, and labels do not make learners check. Needs an owner ruling. |
| Q50 pinning a target formulation | in part | AI16: silent inference by AI is unreliable; option (a), the learner confirms. |
| Q62 limits of an explanation | in part | AI14: an adversarial search finds some limits; pairs of a false statement and its counterexample make them checkable (option b). |
| Q63 gate for unchecked prose | in part | AI13, AI14, AI26, AI27: invented citations, false glosses beside correct proofs, sycophancy, authority effects, and novices who do not check. Against option (d) for learners new to a topic. |
| Q65 reconciling explanations | does not bear | Nothing found; sycophancy suggests an agent accepts the framing it is given (AI14). |
| Q71 trusting generated variants | in part | AI15, AI5: a check is needed and its error rate measured; self-consistency only for checkable final answers. |
| Q96 how a learner writes mathematics | in part | AI23: handwriting graded well in physics in 2026, not tested on proofs; structured entry feasible but abandoned when optional; prose cannot yet be turned into Lean reliably. |
| Q97 matching a typed proof to a stored proof | does not bear | Nothing found (AI16). Judges penalise departures from the reference (AI19), so matching to the nearest stored proof carries a known risk of failing correct proofs (our own inference). |
| Q101 state per unit or per claim | in part | AI13, AI24, AI26: per-claim records under defined state words, with every claim's state explicit; against option (c), one word with a different meaning for each kind. |
| Q116 which omissions are gaps | in part | AI22: the norm is relative to what the writer may assume; written for each item or tied to the learner's record, and logged (options c and d). |
| Q118 help when stuck | in part | AI4–AI7: explanations after an attempt helped adults; hint ladders help only so much; make the last rung the next stored step with a prompt to explain it; AI-drafted help checked at authoring time; record help as an assisted event and show its use back. Live help at cost (option c) would need a tested guard (AI7) and has shown no gain in unaided proof performance (AI8). |
| Q123 unsourced proofs | in part | AI25: a proof checked only by its author is not checked; a checker from another model family adds catches. |
| Q126 recourse when a check rejects a correct answer | in part | AI23: about 16% rejected on form, and some learners stopped; recourse in the material was human. Every unit should accept a learner's report of a suspected error (AI27). |
| Q127 Lean for learners | in part | AI23: sound; associated with more explicit proofs; uptake fades when optional; "feels like cheating". |
| Q136 who writes the units | in part | AI12, AI13, AI17: against unchecked writing by agents; mixed authorship with checks fits; no study compares learning proofs from AI-written and human-written units. |
| Q137 reviewer's command of the mathematics | in part | AI25: referees' competence is bound to an area (option b). |
| Q145 what a learner met outside Archē | in part | AI16: AI reading of course items agreed with humans on a third to a half; confirm with the learner and hold as weak evidence. |
| Q160 which way a judge should err | in part | AI20: the direction is not fixed; measure on own items with seeded flaws (option c). |
| Q164 a second agent's reading as review | in part | AI25: self-review fails; errors correlate within a model family; a different critic adds catches (in code and competition maths); options (c) and (d), with catch rates measured by kind and the human judging before seeing the agent's verdict. |
| Q165 AI cost per unit and per act | in part | AI18: dated costs per proof attempt; judging one proof costs cents to tens of cents; no cost per learner act otherwise found. |

## 5. What the evidence says about each hypothesis

Only hypotheses field H bears on are listed. "Against" is said plainly where the evidence goes against one.

| Hypothesis | Verdict from field H | Findings |
|---|---|---|
| H8 who produced a proof does not matter | Holds for correctness once checked; disputed for what a proof explains (testimony); against as a description of readers, who weigh authority | AI12, AI17, AI27 |
| H10 content checked against Lean and reviewed | Sharpened: Lean checks the formal statement, not its match to prose; review is partial and area-bound | AI24, AI25 |
| H18 finding theorems first | Supported weakly: explanations helped most after an attempt (abstract only); an attempt first did not stop handover; forced delay did worse in one study | AI3, AI5, AI6 |
| H19 hours spent in Archē, interface out of the way | Caution: offering live AI lowered engagement among voluntary adults online | AI8 |
| H20 the system checks a typed proof | Against, if "checks" means an autonomous verdict: no validated judge of learners' proofs, no recognition of techniques, and prose cannot yet be turned into Lean reliably; formal or structured entry is sound but narrow | AI16, AI19–AI23 |
| H21 uploaded papers and notes | Sharpened: AI reading of uploads is unreliable and AI summaries are said to miss hypotheses; confirm with the learner | AI11, AI16 |
| H22 a faithful profile | Sharpened: assisted success and self-report after assisted study overrate; help must be recorded as assisted | AI3, AI4, AI9 |
| H25 AI at cost | Costs are dated and depend on the system; judging a proof is cheap, reliability is the constraint | AI18 |
| P1 no points | Supported weakly: a points penalty for help did not work; showing help use back did a little | AI6 |
| P2 profile from ordinary work | Sharpened: ordinary work done with AI help is not evidence of unaided skill | AI3, AI4, AI8 |
| P3 no live AI in an ordinary sitting | Neither supported nor refuted as a rule about learning (AI2); supported as a rule against substitution (AI1, AI3) and by the nearest-population evidence (AI8); its costs are help limited to what was written in advance (AI5) and no judge of typed proofs (AI19); relaxing it would need tested guards (AI7) | AI1–AI8, AI19 |
| P4 three content states | Sharpened: each state needs a definition and a record of what was checked; every claim needs an explicit state; "machine-checked" does not cover prose or glosses; labels do not make readers check | AI13, AI17, AI24–AI27 |
| P6 checkable reasons | Sharpened: a citation is a checkable reason only once the cited text has been fetched and checked | AI13 |

## 6. What was left out, and follow-ups

**Left out, by choice.** AI in school mathematics in low-income settings (trials in Nigeria, Ghana and Sierra Leone), whose whole-programme effects cannot be separated from the AI's. Tutor-coaching tools for human tutors. Brain-imaging claims. Self-report surveys of knowledge workers. Benchmarks scored on final answers only, since they overstate proof ability. The engineering cost of AI per learner act, which field K owns. The design of a judge, which ticket #12 owns.

**Not found, after searching.** A controlled study of graduate students or adult self-learners using AI to learn proofs; any study in real analysis, abstract algebra or linear algebra with an unaided outcome; any study with a delayed test beyond one week in the age of language models; any study of AI judging learners' proofs at upper-undergraduate level against an expert panel; recognition of techniques in a learner's proof; matching a typed proof to a stored one; agreement between people tagging proof steps; how closely anyone reads under a positive label; sampling designs for one reviewer; leak or wrong-hint rates of a guarded tutor with real learners on proofs; a first-person account of learning a field mainly with AI.

**Sources the owner should fetch** (each matters and could not be read): Kumar2025 (effect sizes of AI explanations and of incorrect ones), Kreijkes2026 (one of few delayed-retention results), Pennycook2020 (implied truth), Davies2021 (authorship and proof evaluation, the closest analogue to a "reviewed" label), Parasuraman2010 (automation bias), Kobayashi2019 (learning by teaching).

**Follow-ups proposed** (each a candidate question for a later round):

1. *A seeded test set from Archē's own units* (for field K and ticket #12): proofs and glosses with planted flaws (a removed step, an inverted quantifier, a named but unexecuted argument, a false gloss beside a correct proof), labelled by two experts, to measure each model as author, checker and judge before it is trusted for a kind of unit. Every rate in parts B and C goes stale within months (AI12).
2. *A prototype trial over months with adults* (for field I and ticket #33): advance-written help against help plus live explanation of a named step, with delayed unaided tests and engagement as outcomes. No such trial exists.
3. *A label experiment on mathematics* (for field G): whether "machine-checked", "reviewed" or "draft", with and without a definition, changes how often learners find a planted error.
4. *Technique recognition* (for fields E and M): whether what a formal proof uses can tag the library's proofs with techniques, and what agreement two human taggers reach on a fixed vocabulary.
5. *Read in full the sources flagged above*, Kumar2025 first.

## 7. Objections and answers

DRAFT: written after the attack.

## 8. Sources and how each was read

"Read" says how this session read the source (section 1.4). Preprints are marked. Flags: **owner to fetch** marks a source that matters and could not be read.

### 8.1 A. AI beside the learner

| Key | Source | Read | Used in | Flag |
|---|---|---|---|---|
| Bastani2025 | Bastani H, Bastani O, Sungu A, Ge H, Kabakci O, Mariman R (2025). Generative AI without guardrails can harm learning: evidence from high school mathematics. PNAS 122(26), e2422633122. <https://doi.org/10.1073/pnas.2422633122> | read in full (main text via Europe PMC; supplement not read) | AI1, AI4, §3 | |
| Contractor2026 | Contractor Z, Reyes G (2026). Experimental evidence on the learning impact of generative AI. Preprint, arXiv:2607.08849 | read in part (introduction, design, main results, Appendix B.7 pool) | AI2, AI3, AI4 | preprint |
| Fischer2025 | Fischer M, Rau HA, Rilke RM (2025). AI tutoring enhances student learning without crowding out reading effort. IZA Discussion Paper 18338. <https://docs.iza.org/dp18338.pdf> | read in part | AI2, AI6, AI9 | working paper |
| Lehmann2025 | Lehmann M, Cornelius PB, Sting FJ (2025). AI meets the classroom: when do large language models harm learning? Preprint, arXiv:2409.09047v2 | read in part (studies 1–3, exploratory analyses; appendix not read) | AI2, AI3, AI4, AI9 | preprint |
| Dang2026 | Dang H-A, Behrman J (2026). From cheap answers to lasting learning. GLO Discussion Paper 1861. <https://hdl.handle.net/10419/344474> | read in part (sections 1–4, Table 1) | AI2, AI9 | review |
| Shen2026 | Shen JH, Tamkin A (2026). How AI impacts skill formation. Preprint, arXiv:2601.20245v3 | read in part | AI3 | preprint; authors work for Anthropic, the maker of the model that wrote this report |
| Kontorovich2026 | Kontorovich I, Wallach MN (2026). What the submission does not show. Preprint, arXiv:2610.31335 | read in part | AI3 | preprint |
| Wu2026 | Wu S, Belem CG, Fu S, Steyvers M, Smyth P (2026). How AI assistance affects human skill development: logic puzzles. HCOMP 2026; arXiv:2608.23543 | read in part (Bayesian section not read) | AI4, AI6 | one-sided tests |
| Eedi2025 | LearnLM Team, Google, and Eedi (2025). AI tutoring can safely and effectively support students: an exploratory RCT in UK classrooms. Preprint, arXiv:2512.23633 | read in part | AI5, §3 | authors make the model tested |
| Kestin2025 | Kestin G, Miller K, Klales A, Milbourne T, Ponti G (2025). AI tutoring outperforms in-class active learning. Scientific Reports 15:17458. <https://doi.org/10.1038/s41598-025-97652-6> | read in full (main text) | AI2 | 0.63 SD from a regression adjusting for time on task, which the AI changed |
| Aleven2016 | Aleven V, Roll I, McLaren BM, Koedinger KR (2016). Help helps, but only so much. International Journal of AI in Education 26:205–223. <https://doi.org/10.1007/s40593-015-0089-1> | read in part | AI5 | |
| Pardos2024 | Pardos ZA, Bhandari S (2024). ChatGPT-generated help produces learning gains equivalent to human tutor-authored help on mathematics skills. PLOS ONE 19(5):e0304013. <https://doi.org/10.1371/journal.pone.0304013> | read in full | AI5, AI15, AI18, §3 | pre-test imbalance between arms |
| Maier2026 | Maier S, Schwabe K, Schneider M, Feuerriegel S (2026). Designing against deskilling. Preprint, arXiv:2609.20143 | read in part | AI6 | preprint; one-sided tests |
| Kapoor2026 | Kapoor A, Denny P, Porter L, MacNeil S, Diaz M (2026). Exploring student behaviors and motivations using AI TAs with optional guardrails. ACE '26; arXiv:2504.11146v1 | read in part (arXiv v1, sections 3.3–4.2; version of record not read) | AI7 | observational |
| WangFanRetraction | Retraction note for Wang J, Fan W (2025), meta-analysis of ChatGPT and learning. Humanities and Social Sciences Communications 13:528 (2026). <https://doi.org/10.1057/s41599-026-07310-z> | read in full | AI9 | do not cite the retracted g = 0.87 |
| Bartos2025 | Bartoš F, Martinková P, Wagenmakers E-J (2025). Adjusting for publication bias reveals no evidence for the effect of ChatGPT on learning. PsyArXiv. <https://doi.org/10.31234/osf.io/8vs32_v1> | abstract only | AI9 | |
| Deng2025 | Deng R and others (2025). Does ChatGPT enhance student learning? Computers & Education 227:105224 | abstract only | AI9 (context) | |
| Darvishi2024 | Darvishi A, Khosravi H, Sadiq S, Gašević D, Siemens G (2024). Impact of AI assistance on student agency. Computers & Education 210:104967 | read in part (repository copy; design and results; read in the gap pass after the sweep saw only the abstract) | AI9 | rule-based prompts, not a language model |
| Kosmyna2025 | Kosmyna N and others (2025). Your brain on ChatGPT. Preprint, arXiv:2506.08872 | read in part | AI9 | underpowered by Stankovic2026's estimate |
| Stankovic2026 | Stankovic M, Hirche E, Kollatzsch S, Doetsch JN (2026). Commentary on Kosmyna et al. Preprint, arXiv:2601.00856 | read in part (first three pages) | AI9 | |
| Kumar2025 | Kumar H, Rothschild DM, Goldstein DG, Hofman JM (2025). Math education with large language models: peril or promise? AIED 2025, LNCS 15880:60–75. <https://doi.org/10.1007/978-3-031-98459-4_5> | abstract only (publisher page; 2023 version's abstract and a talk transcript also read) | AI5 | **owner to fetch**: no effect sizes seen; central to P3 and H18 |
| Kreijkes2026 | Kreijkes P and others (2026). Effects of LLM use and note-taking on reading comprehension and memory. Computers & Education 243:105514 | known only from Dang2026 and Contractor2026 | not relied on | **owner to fetch**: one of few delayed-retention results |
| Bassner2026 | Bassner P, Lenk-Ostendorf B, Beinstingel R, Wasner T, Krusche S (2026). Less stress, better scores, same learning. Computers and Education: AI 10:100537 | read in part (design, results, Tables 4–6, limitations; repository copy) | AI2 | 39% attrition; coding |
| Steindl2025 | Steindl S and others (2025). On the effectiveness of prompt-moderated LLMs for math tutoring at the tertiary level. Findings of EMNLP 2025 | read in part (sections 3, 6, 9, appendix D) | AI2 | n = 49; the reported p = 0.046 pools exercise and exam |
| Yoon2026 | Yoon H, Lee Y, Lee K, Kwon ON (2026). Before or after? Timing of students' interaction with generative AI in proving. ZDM | read in part (sections 4–5, Tables 4–5) | AI3 | qualitative outcome |
| ZhaoKnezevic2026 | Zhao J, Knežević M, Käser T (2026). Evaluating answer leakage robustness of LLM tutors against adversarial student attacks. Preprint, arXiv:2604.18660 | read in part | AI7 | simulated students; leaks judged by a model checked on 30 examples |
| Maurya2025 | Maurya KK, Srivatsa KVA, Petukhova K, Kochmar E (2025). Unifying AI tutor evaluation (MRBench). NAACL 2025; arXiv:2412.09416 | read in part | AI7 | |
| Macina2023 | Macina J and others (2023). MathDial. Findings of EMNLP 2023; arXiv:2305.14536 | read in part | AI7 | 2023 models |
| Chen2026 | Chen E, Judicke S, and others, Koedinger K (2026). Chat-based support alone may not be enough. Preprint, arXiv:2602.18807v2 (earlier version arXiv:2509.16778) | read in full (v2) | AI7, AI8, §3 | the v1 claim of a final-exam gain is contradicted in v1 and absent from v2; not used |
| Nie2025 | Nie A and others (2025). The GPT surprise: offering LLM chat in a massive coding class reduced engagement but increased adopters' exam performances. Preprint, arXiv:2407.09975v2 | read in part | AI8 | text and Table 1 disagree on participation; Table 1 used |
| Klawa2026 | Klawa H, Rajpal S, Thomas C (2026). Gen AI in proof-based math courses: a pilot study. Preprint, arXiv:2509.13570v2 | read in part | AI8 | 19 survey responses |
| Kobayashi2019 | Kobayashi K (2019). Learning by preparing-to-teach and teaching: a meta-analysis. Japanese Psychological Research | abstract only | AI10 | **owner to fetch** |
| Jin2024 | Jin H, Lee SH, Shin H, Kim J (2024). Teach AI how to code. CHI 2024 | abstract only | AI10 | |
| Love2025 | Love R, Law E, Cohen PR, Kulić D (2025). Teaching a conversational agent using natural language. International Journal of AI in Education 35 | read in part | AI10 | not a language model |
| Chen2026selfexp | Chen E and others (2026). Practice less, explain more: LLM-supported self-explanation in calculus. Preprint, arXiv:2604.00142v2 | read in part | AI10 | |
| Brandenberger2026 | Brandenberger A, Mularczyk H, Woodruff D (2026). Early career researcher responses to AI in math. Preprint, arXiv:2610.40584v2 | read in part (main text; free-response appendix in part) | AI11, §3 | informal snowball survey |
| Pixton2026 | Pixton A (2026). Large language models in math. Personal note. <https://public.websites.umich.edu/~pixton/llms_in_math_2026.pdf> | read in full | AI11 | testimony |
| Etingof2026 | Etingof P (2026). Use of AI in mathematical research: a guide for young mathematicians. MIT. <https://math.mit.edu/~etingof/aiuse.pdf> | read in part (sections 1, 3, 4) | AI11 | testimony |

### 8.2 B. AI as author and explainer

| Key | Source | Read | Used in | Flag |
|---|---|---|---|---|
| Collins2024 | Collins KM, Jiang AQ, Frieder S, and others (2024). Evaluating language models for mathematics through interactions. PNAS; arXiv:2306.01694v2 | read in full | AI13 | |
| Frieder2023 | Frieder S and others (2023). Mathematical capabilities of ChatGPT. NeurIPS 2023 Datasets and Benchmarks; arXiv:2301.13867v2 | read in full | AI12, AI16 | 2023 models |
| Petrov2025 | Petrov I, Dekoninck J, and others (2025). Proof or bluff? Evaluating LLMs on 2025 USA Math Olympiad. arXiv:2503.21934 | read in full | AI12, AI18 | |
| Petrov2025b | Petrov I, Dekoninck J, Vechev M (2025). BrokenMath: a benchmark for sycophancy in theorem proving with LLMs. arXiv:2510.04721 | read in full | AI14, AI15 | |
| Mahdavi2025 | Mahdavi H, Hashemi A, and others (2025). Brains vs. bytes: evaluating LLM proficiency in olympiad mathematics. Preprint, arXiv:2504.01995 | read in full | AI13 | preprint |
| Li2025 | Li Y, Kuang J, Huang H, Xu Z, and others (2025). One example shown, many concepts known! Counterexample-driven conceptual reasoning in mathematical LLMs. ICML 2025; arXiv:2502.10454 | read in part (sections 3–4, Table 2, section 6.1) | AI14 | |
| Feng2024 | Feng W, Lee J, McNichols H, Scarlatos A, and others (2024). Exploring automated distractor generation for math multiple-choice questions via large language models. Findings of NAACL 2024; arXiv:2404.02124 | read in part (section 3, Table 1) | AI15 | |
| Moore2024 | Moore S, Schmucker R, Mitchell T, Stamper J (2024). Automated generation and tagging of knowledge components from multiple-choice questions. Learning@Scale 2024; arXiv:2405.20526 | read in part (sections 3–4.2) | AI16 | |
| Wang2025kc | Wang, Lin, Koedinger (2025). Leveraging LLMs for identifying knowledge components. Preprint, arXiv:2511.09935 | read in full | AI16 | preprint |
| Abouzaid2026a | Abouzaid M, Blumberg AJ, Hairer M, and others (2026). First Proof. Preprint, arXiv:2602.05192 | read in full (question statements skimmed) | AI13 | |
| Abouzaid2026b | Abouzaid M, Srivastava N, Ward R, Williams L, and others (2026). First Proof, second batch. Preprint, arXiv:2606.18119 | read in part (sections 1–2, section 5 tables, problem 1 reviews) | AI12, AI13, AI18 | per-solution pass rates in coloured cells could not be extracted |
| Schmitt2026 | Schmitt J and others (2026). IMProofBench: benchmarking AI on research-level mathematical proof generation. Preprint, arXiv:2509.26076v3 | read in part (sections 1, 3, 4.2) | AI12, AI17 | |
| Zulip2025 | Lean community Zulip, public thread "Discussion: AI-written mathematical proofs" (November 2025), posts by T. Tao, J. Myers, T. Chow. <https://leanprover-community.github.io/archive/stream/219941-Machine-Learning-for-Theorem-Proving/topic/Discussion.3A.20AI-written.20mathematical.20proofs.html> | read in full | AI17 | a search summary misattributed Myers's remark to Tao; corrected here |
| Tao2026 | Tao T (2026). A small cautionary tale with autoformalization. Lean Zulip, 10 January 2026. <https://leanprover-community.github.io/archive/stream/423402-PrimeNumberTheorem+/topic/A.20small.20cautionary.20tale.20with.20autoformalization.html> | read in full | AI13 | |

| Somani2026 | Somani N (2026). PriorProof: a point-in-time measure of technique novelty for formal proofs. Preprint, arXiv:2607.16997 | read in part | AI16, Q95 | single author; one rater screened out afterwards |

### 8.3 C. AI as judge of learner work

| Key | Source | Read | Used in | Flag |
|---|---|---|---|---|
| Mahinpei2026 | Mahinpei, Druchyna, Horta Ribeiro (2026). When LLMs help, and hurt, teaching assistants in proof-based courses. Preprint, arXiv:2602.23635 | read in full | AI19 | 30 submissions, one course |
| Sapkota2026 | Sapkota, Murshed (2026). LLMs as teaching assistants for mathematics exam grading. Preprint, arXiv:2607.01247 | read in full | AI19 | 28 students, one human grading |
| Zhao2025 | Zhao, Silva, Poulsen (2025). Autograding mathematical induction proofs with NLP. International Journal of AI in Education; arXiv:2406.10268 | read in part (sections 1–4.2) | AI19, AI22 | |
| Gonzalez2026 | Gonzalez and others (2026). QEDBench. ICML 2026; arXiv:2602.20629 | read in part (main text; appendix searched) | AI20, AI21 | |
| Ma2025 | Ma and others (2025). Reliable fine-grained evaluation of natural language math proofs (ProofBench). ICLR 2026; arXiv:2510.13888 | read in part (sections 1–4) | AI20, AI21 | |
| Luong2025 | Luong and others (2025). Towards robust mathematical reasoning (IMO-Bench). Preprint, arXiv:2511.01846 | read in part (sections 3–5) | AI20 | |
| Ospanov2026 | Ospanov and others (2026). Can LLMs reliably grade olympiad proofs? Preprint, arXiv:2610.36767 | read in part (sections 1–6.2, appendices B, J.2) | AI20, AI21 | figures for one backbone |
| Dekoninck2025 | Dekoninck J and others (2025). The Open Proof Corpus. ICLR 2026; arXiv:2506.21621 | read in part (sections 1–6, appendices C.4, H) | AI20, AI22, §3 | |
| Pathak2026 | Pathak and others (2026). Large scale AI grading of handwritten physics assessments. Preprint, arXiv:2608.20521 | read in part | AI21, AI23 | second round tuned on the same submissions |
| Kortemeyer2024 | Kortemeyer G, Nöhl J, Onishchuk D (2024). Grading assistance for a handwritten thermodynamics exam using AI. Preprint, arXiv:2406.17859 | read in part | AI23 | |
| Jung2024 | Jung J, Brahman F, Choi Y (2024). Trust or escalate. ICLR 2025; arXiv:2407.18370 | read in part | AI21 | not tested on mathematics |
| Zhao2025tok | Zhao and others (2025). One token to fool LLM-as-a-judge. Preprint, arXiv:2507.08794 | read in part (sections 1–3.3.1, Table 1) | AI21 | final-answer benchmarks, not proofs |
| Zheng2023 | Zheng L and others (2023). Judging LLM-as-a-judge with MT-Bench and Chatbot Arena. arXiv:2306.05685 | read in part (sections 3.3–3.4) | background to AI20, AI21 | older models |
| Weber2008 | Weber K (2008). How mathematicians determine if an argument is a valid proof. Journal for Research in Mathematics Education 39(4):431–459 (author manuscript) | read in part (sections 4–5.1) | AI22, AI27, Q95 | |
| Inglis2013 | Inglis M, Mejía-Ramos JP, Weber K, Alcock L (2013). On mathematicians' different standards when evaluating elementary proofs. Topics in Cognitive Science 5(2):270–282 (author manuscript). <https://doi.org/10.1111/tops.12019> | read in part (abstract, method, results; found in the gap pass) | AI22 | |
| Carl2022 | Carl M, Lorenzen H, Schmitz M (2022). Natural language proof checking in introduction to proof classes: first experiences with Diproche. EPTCS 354:59–70; arXiv:2202.08131 | read in part | AI23 | |
| Bradford2009 | Bradford R, Davenport JH, Sangwin C (2009). A comparison of equality in computer algebra and correctness in mathematical pedagogy. LNCS 5625 | read in part | AI23 | |
| Otte2026 | Otte, Bos, Commelin, Portegies (2026). The educational proof assistant Waterproof in an introductory proof course. Preprint, arXiv:2606.26809 | read in full (main text) | AI23 | self-selected users |
| Thoma2022 | Thoma A, Iannone P (2022). Learning about proof with the theorem prover LEAN: the abundant numbers task. International Journal of Research in Undergraduate Mathematics Education 8(1):64–93 | read in part | AI23 | |
| Iannone2026 | Iannone P, Thoma A (2026). "It feels like sort of cheating ...". Digital Experiences in Mathematics Education 12:366–392 | read in part | AI23 | two students |
| Yasir2026 | Yasir, Mody, Tian, Barnes (2026). Correct diagnosis, better feedback: a symbolic verifier for faithful LLM tutoring feedback in logic proofs. Preprint, arXiv:2609.22553 | read in part | Q95 | small model |
| Patel2025 | Patel M, Bhattacharyya R, Lu T, Mehta A, Voss N, Norouzi N, Ranade G (2025). LeanTutor: towards a verified AI mathematical proof tutor. AAAI 2026; arXiv:2506.08321 | read in part (sections 5.1–5.3, Table 1) | AI23 | small 2025 model; no learners |

### 8.4 D. AI and the trust placed in the library

| Key | Source | Read | Used in | Flag |
|---|---|---|---|---|
| Ospanov2025 | Ospanov, Farnia, Yousefzadeh (2025). miniF2F-Lean revisited. NeurIPS 2025; arXiv:2511.03108 | read in part (pages 1–7; rest searched) | AI24 | 97.5% against 62.7% may compare different outputs |
| Ammanamanchi2026 | Ammanamanchi, Bhat, Biderman (2026). Faults in our formal benchmarking. ICML 2026; arXiv:2606.29493 | read in part (main text) | AI24 | counts are not rates |
| Lu2024 | Lu and others (2024). FormalAlign. Preprint, arXiv:2410.10135 | read in part (section 4.4, Appendix G) | AI24 | says four experts, lists three |
| Mohammad2026 | Mohammad, Sheikh (2026). The faithfulness gap. Workshop paper at ICML 2026; arXiv:2606.16541 | read in part | not relied on | synthetic drift; low weight |
| Greiffenhagen2024 | Greiffenhagen C (2024). Checking correctness in mathematical peer review. Social Studies of Science 54(2):184–209 | read in part | AI25 | |
| Schroter2008 | Schroter S and others (2008). What errors do peer reviewers detect, and does training improve their ability to detect them? Journal of the Royal Society of Medicine 101(10) | abstract only | AI25 | |
| Huang2024 | Huang J and others (2024). Large language models cannot self-correct reasoning yet. ICLR 2024; arXiv:2310.01798 | read in part (sections 1–4) | AI25 | 2023 models |
| Kim2025 | Kim E, Garg A, Peng K, Garg N (2025). Correlated errors in large language models. ICML 2025; arXiv:2506.07962 | read in part (sections 1–5.1) | AI25 | multiple-choice questions, not proofs |
| McAleese2024 | McAleese N and others (2024). LLM critics help catch LLM bugs. Preprint, arXiv:2407.00215 | read in part | AI25, §3 | code, not proofs |
| Zheng2024 | Zheng C and others (2024). ProcessBench: identifying process errors in mathematical reasoning. Preprint, arXiv:2412.06559 | read in part | AI25, §3 | items without consensus discarded |
| Parasuraman2010 | Parasuraman R, Manzey DH (2010). Complacency and bias in human use of automation. Human Factors 52(3) | abstract only | AI25 | **owner to fetch** |
| Goddard2012 | Goddard K, Roudsari A, Wyatt JC (2012). Automation bias: a systematic review. JAMIA 19(1) | abstract only | AI25 (context) | |
| Altay2024 | Altay S, Gilardi F (2024). People are skeptical of headlines labeled as AI-generated, even if true or human-made. PNAS Nexus 3(10):pgae403 | read in part (both studies; supplement not read) | AI26 | |
| Pennycook2020 | Pennycook G, Bear A, Collins ET, Rand DG (2020). The implied truth effect. Management Science 66(11) | abstract only (downloads refused) | AI26 | **owner to fetch**: effect sizes |
| Inglis2009 | Inglis M, Mejía-Ramos JP (2009). The effect of authority on the persuasiveness of mathematical arguments. Cognition and Instruction 27(1) (author manuscript) | read in part (experiments 1–3, general discussion) | AI27 | |
| Bansal2021 | Bansal G and others (2021). Does the whole exceed its parts? CHI 2021; arXiv:2006.14779 | read in part | AI27 | |
| Bucinca2021 | Buçinca Z, Malaya MB, Gajos KZ (2021). To trust or to think. PACM HCI (CSCW); arXiv:2102.09692 | read in part | AI27 | |
| Vasconcelos2023 | Vasconcelos H and others (2023). Explanations can reduce overreliance on AI systems during decision-making. PACM HCI (CSCW1); arXiv:2212.06823 | read in part | AI27 | |
| Kim2024 | Kim SSY, Liao QV, Vorvoreanu M, Ballard S, Wortman Vaughan J (2024). "I'm not sure, but ...". FAccT 2024; arXiv:2405.00623 | read in part | AI27 | exploratory analysis |
| Tufano2024 | Tufano R and others (2024). Deep learning-based code reviews: a paradigm shift or a double-edged sword? Preprint, arXiv:2411.11401 | read in part | AI25, §3 | 29 developers |
| Wingen2022 | Wingen T, Berkessel JB, Dohle S (2022). Caution, preprint! Advances in Methods and Practices in Psychological Science 5(1) (accepted manuscript) | read in part (studies 1, 2, 4, 5) | AI26 | |
| Carreira2025 | Carreira C, Ferreira JF, Mendes A, Christin N (2025). Are users more willing to use formally verified password managers? Preprint, arXiv:2504.02124 | read in part (formative study) | AI26 | 10 interviewees |
| Gallegos2026 | Gallegos IO and others (2026). Labeling messages as AI-generated does not reduce their persuasive effects. PNAS Nexus | abstract only | AI26 | |
| Scholze2021 | Scholze P (2021). Half a year of the Liquid Tensor Experiment: amazing developments. Xena Project blog, and comment of 15 June 2021 | read in part | AI26 | testimony |
| MejiaRamos2014 | Mejía-Ramos JP, Weber K (2014). Why and how mathematicians read proofs: further evidence from a survey study. Educational Studies in Mathematics 85:161–173 (author manuscript) | read in full | AI27 | self-report; reader role confounded with review status |
| WeberMejiaRamos2014 | Weber K, Mejía-Ramos JP (2014). Mathematics majors' beliefs about proof reading. International Journal of Mathematical Education in Science and Technology 45(1):89–103 (author manuscript) | read in part (sections 3–5) | AI27 | Table 1 and text disagree (27% or 23%) |
| WeberMejiaRamos2011 | Weber K, Mejía-Ramos JP (2011). Why and how mathematicians read proofs: an exploratory study. Educational Studies in Mathematics 76(3):329–344 (author manuscript) | read in part | background to AI27 | |
| Davies2021 | Davies B, Miller D, Infante NE (2021). The role of authorial context in mathematicians' evaluations of proof. IJMEST | abstract only | AI27 | **owner to fetch**: closest analogue to a "reviewed" label |
| Wertgen2020 | Wertgen AG, Richter T (2020). Source credibility modulates the validation of implausible information. Memory & Cognition 48:1359–1375 | read in part (experiment 2) | AI27 (contrary) | narrative text |
| Selden2003 | Selden A, Selden J (2003). Validations of proofs considered as texts. Journal for Research in Mathematics Education 34(1) | abstract only | AI27 | 8 students |
| Powers2010 | Powers RA, Craviotto C, Grassl RM (2010). Impact of proof validation on proof writing in abstract algebra. IJMEST 41(4) | abstract only | AI27 | two sections |
| FloresCruz2026 | Flores-Cruz G (2026). Detecting error in AI-generated text: the effects of authorship and word presentation speed. PhD dissertation, University of Central Florida | abstract only | AI27 | |

## 9. How this report was made

DRAFT.
