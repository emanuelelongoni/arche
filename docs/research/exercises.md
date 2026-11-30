<!-- STATE
Report session for ticket #13 (exercises).
History: a first session on Fable 5.2 started 30 November 2026, 17:51 UTC, wrote the plan below, launched a sweep (wf_eefaa8cf-950) and was stopped after about 35 minutes at the owner's direction that report sessions run on Opus 5.5. Its sweep notes were lost; that run id is dead.
Second session (Opus 5.5) started about 18:25 UTC: re-read the brief, vision statement, case study and scouting sections; kept the plan; baseline checks pass (validate 0 errors, pytest 20 passed). WebSearch tested and works.
Done: sweep batch 1 (parsons, proofblocks, format, perceptual; run wf_e70e1561-82a, 4 agents, about 35 minutes, about 1.0M subagent tokens, no failures); its raw notes are folded below as an interim appendix, to be replaced by the draft.
Done: sweep batch 2 (machinemath, worked, formal, generation; run wf_dd46fbf2-f49, 4 agents, about 30 minutes, about 1.1M subagent tokens, no failures); notes folded below.
Running: the first draft, written by the main session from the notes. Batch 2 (machinemath, worked, formal, generation) follows with the same script. Agents write notes to the session scratchpad (lost if the machine is reclaimed); only what is folded into this file survives.
Next: fold each batch's notes into this file and push; then draft, attack by separate agents, corrections, final.
Workflow run ids: wf_e70e1561-82a (sweep batch 1), wf_dd46fbf2-f49 (sweep batch 2).
-->

# Exercises report

Design question, ticket #13: how are effective exercises made at every level of difficulty, starting with forms that need no judging of written work?

This file is a plan only. The report is not yet written.

## Plan

The report will set out exercise forms in order of how much judging each needs:

1. Forms marked by equality with a stored key: select, true or false, match, sort and classify, order scrambled lines, tag steps, find the first wrong line, enter a number.
2. Forms marked by a computed check: a typed formula or set, an example or counterexample checked by its properties, conversion between representations.
3. Forms marked by a formal checker: proof assistants, structured proof editors, controlled natural language.
4. Forms the learner marks: recall then compare, self-explanation, self-grading against criteria.
5. Open work that needs a judge: written proofs, conjectures, definitions. How these are judged is ticket #12; this report says only what the lower forms cannot reach.

For each form: what it can and cannot measure of understanding as H1 and H3 define it, for theorems and for techniques, and what is known about how well it teaches.

Strands of the source sweep (one agent each):

- A. Scrambled-line program tasks (Parsons problems) in computing education: controlled studies, whether learning was measured, who was studied.
- B. Scrambled-line proof tasks (Proof Blocks, STACK) and tests of proof comprehension.
- C. Choosing an answer against producing one: recognition and recall, the testing effect by format, harm done by wrong options.
- D. Classification, matching and sorting trials (perceptual learning modules, problem sorting); response time in mastery rules.
- E. Machine-marked mathematics at university: typed answers, example-generation tasks, counterexamples, how a typed formula is checked.
- F. Exercises that convert one representation into another.
- G. Worked examples, fading, completion, wrong examples and error-finding, self-explanation, feedback and hints.
- H. Proof assistants and structured proof editors used as exercises: whether learning or transfer to paper proofs was measured.
- I. Automatic problem generation and difficulty prediction (AI, HCI and games venues); trust in generated items and keys.
- J. Open work and forms the learner marks: self-assessment, comparative judgement, problem posing, inquiry-based courses.
- K. Practice against measurement: cued items, item reuse, items with several targets, wrong options that point to a false belief.


## Interim appendix: raw sweep notes, batch 1

These are the sweep agents' notes as returned, unedited and not yet checked. They will be replaced by the draft.

## Strand: parsons

**Summary.** Scrambled-line tasks (Parsons problems for code, Proof Blocks for proofs) are fully machine-markable from a stored key or a dependency graph, so they need no live AI (P3). The evidence that they teach is moderate at best, and it comes almost entirely from first-course undergraduates (CS1/CS2 Python; discrete-maths induction) tested immediately or one week later.
- **Versus writing.** In a handful of randomised studies, practising with scrambled lines was not detectably worse than writing for a later write-from-scratch test. That is no significant difference, not a demonstrated equivalence. Several studies had floors or ceilings, or no group that only read.
- **Time saving.** Single-site studies report about 70% of the time, or half, per accounts of Ericson 2017 and the Zhi 2019 abstract. The largest replication, the ITiCSE 2023 multi-institution randomised study (~369 participants), found no time saving: 1783 s vs 1600 s, p=0.58. Its post-test scores were the same (107/400 vs 111/400).
- **Mathematics.** The one direct study is the Proof Blocks RCT (332 discrete-maths undergraduates, one-week delayed written induction proofs). It found equal gains at about a quarter of the time. But a later RCT with an off-topic control suggests most of the gain came from reading the chapter, so neither activity has been shown to add much.
- **Distractors.** The results are mixed and weakly positive:
  - no transfer difference, with more time and lower success, for children (Harms 2016);
  - +11 percentage points immediate and +10 at retention (the latter not significant) for CS1 (Smith 2024, abstract only);
  - not significant, but fewer syntax errors (ITiCSE 2023);
  - +9 points but not significant, at double the time, for Proof Blocks with misconception distractors.
- **As measurement.** Scores correlate highly with writing (Denny 2008; Proof Blocks 0.65). But Proof Blocks correlates more with non-proof exam items (0.75) than with written proofs, micro Parsons discriminate slightly less than writing, and more advanced students reportedly solve by "edge-piece" cues such as data flow.
- **Not shown.** Nothing shows benefit for self-directed adults, for proof-level mathematics beyond induction or propositional logic, for delays beyond a week, or for learners past the novice stage. The review and Weinman's upper-division chapter point to expertise reversal.

Confidence is moderate for "not detectably worse than writing on immediate or one-week tests, for novices". It is low for any time advantage, and low for any distractor effect.

### Answers

- **Q:** Do controlled studies show that Parsons practice teaches writing code as well as writing does, and at what time cost?
  **A:** Partly, and only in a weak sense.

**Learning.** In the randomised studies, novices who practised with Parsons did not score significantly differently on a later write-code test from those who practised writing:
- Ericson 2017 and 2018, per the abstract and others' accounts;
- ITiCSE 2023 p3pt, ~369 participants: 107/400 vs 111/400, p=0.60;
- Weinman 2021 Study 2: 27.7% vs 28.7% code-writing transfer.

This is absence of a detected difference, not shown equivalence. Tests were immediate or about a week later, scores were often near floor or ceiling, and none of these studies had a no-practice control. Studies that offer Parsons as help inside writing (Hou 2022, 2023) raise practice success but show no posttest gain (15.15 vs 11.51 of 40, p=0.349). They test a scaffold, not a replacement.

**Time.** Single-site reports say Parsons take about 70% (Ericson 2017 via Weinman) or about half (Zhi 2019) of the time. But the efficiency did not replicate in the multi-site 2023 study: 1783 s vs 1600 s, p=0.58. The gain also disappears when the Parsons solution is unusual (Haynes & Ericson 2021).

**Proofs.** For proofs (Proof Blocks, induction), one-week written-proof gains were equal at about a quarter of the time (11.1 vs 43.4 min). A later RCT suggests most of the gain came from reading the chapter (off-topic control +25.7 vs +32 to +35, not significant). *(confidence: moderate that Parsons practice is not detectably worse for novices on short-delay tests; low that it saves time; low for anything beyond novices; basis: ITiCSE 2023 (read in part), Poulsen 2023 and the Poulsen distractor RCT (read), Weinman 2021 (read in part), Hou 2022/2023 (read in part). Ericson 2017/2018 and Zhi 2019 are abstract-only or known from other sources' accounts.)*
- **Q:** What do distractor lines do to learning?
  **A:** Distractors reliably cost time and lower success on the practice itself. Harms 2016 found time +14% and success -26% for children. Proof Blocks with distractors took 19.3 vs 10.5 min.

The effects on learning are mixed and mostly not significant:
- Harms 2016, children, transfer by puzzles: no difference (p=.16).
- Smith 2024, CS1 RCT, abstract only: +11 percentage points on the immediate post-test (significant), +10 at one week (not significant).
- ITiCSE 2023 class-exp, 361 students: 67% vs 62% and 76% vs 69%, both not significant, but fewer syntax errors (p=0.03, 0.003).
- Poulsen Proof Blocks, 201 students, written induction proofs after one week: +9 points vs off-topic (p=0.114), against +5.4 without distractors.

The best-supported design is paired or grouped distractors built from known errors or misconceptions, with targeted feedback. This bears on H1(iii), knowing a thing apart from its near neighbours. The 2016 title result does not generalise: it used one distractor type with children. *(confidence: low to moderate; basis: The 2022 review's own caveat on Harms; Smith 2024 abstract; ITiCSE 2023 tables (read in part); Poulsen distractor RCT (read in full).)*
- **Q:** Is solving Parsons or Proof Blocks evidence of ability to write (measurement validity, H22/P2)?
  **A:** Moderately, with caveats.
- Parsons exam scores are 'highly correlated' with code writing (Denny 2008, from others' accounts).
- Proof Blocks discriminate about as well as written proofs (0.95 vs written CI [0.84, 1.32], p=0.40) and correlate 0.65 with them. But they correlate 0.75 with other exam items, so they do not specifically isolate proof writing.
- Micro Parsons are 'slightly lower in discrimination' than writing a line.
- Scrambled lines carry cues. Students who had taken CS2 could solve hard items 'simply by focusing on data flow' (Weinman 2022), and Denny 2008 warned of 'gaming'.

For a profile drawn from ordinary work, a Parsons success should count as weaker evidence of the ability to produce than a correct written solution. The weakness is likely greater for advanced learners, who exploit cues more. *(confidence: moderate; basis: Poulsen 2021 (read in part), Wu & Smith 2024 (read in part), Weinman 2022 ch. 3 (read in part), Denny 2008 (from others' accounts).)*
- **Q:** Does any of this concern proof-level mathematics or adults beyond the first year (H12)?
  **A:** Barely.
- **Mathematics.** The only mathematics evidence is Proof Blocks (discrete-maths induction, early learners) and logic-tutor Parsons variants (propositional logic; Tithi 2025: posttest not significant, p=0.46, rule accuracy significant, double the training time).
- **Learners.** Every learning study is of CS1/CS2 or discrete-maths undergraduates, or of school pupils. There are none of self-directed adults.
- **Advanced learners.** The 2022 review reports Fabic 2017 (from its account): Parsons helped novices, while fix/write helped more advanced students. Weinman's post-CS2 study found cue exploitation. Both point to expertise reversal, which works against using plain scrambled lines as a main exercise past the novice stage. Variants that remove cues (faded lines, paired misconception distractors) are the promising direction, but they are under-tested. *(confidence: moderate (that the evidence does not reach the target population); basis: Population fields of all studies read; 2022 review gap analysis (read in part).)*

### Forms

- **Scrambled lines, no distractors (basic Parsons / Proof Blocks): machine-marked by stored key or dependency DAG** — can: - Whether the learner can recognise a valid order and structure of a given program or proof.
- It correlates with writing (Denny 2008; Proof Blocks r=0.65), with similar IRT discrimination for Proof Blocks.
- It suits statements and proofs where line dependencies define correctness (DAG grading accepts any valid order). | cannot: - Generating the steps, choosing the method, or recalling the needed facts: the lines are given.
- Learners can solve by cues such as data flow and variable names ('edge pieces in a jigsaw puzzle', Weinman 2022).
- Proof Blocks correlate more with non-proof items (0.75) than with written proofs (0.65). | teaching: - Randomised novices: not detectably worse than writing on immediate or one-week write tests (Ericson 2017/2018 accounts; ITiCSE 2023 p3pt, p=0.60; Poulsen 2023, p=0.76).
- Time: savings reported single-site; not replicated multi-site (p=0.58). Proof Blocks about 4x faster.
- Gains may come mostly from accompanying reading (off-topic control +25.7).
- No evidence for advanced or adult learners; possible expertise reversal.
- **Scrambled lines with distractors (paired or mixed), key-marked** — can: Whether the learner can tell the correct line from a near-miss: a common syntax error, or a mathematical misconception such as an unbounded inductive hypothesis or a wrong base case. This is a direct probe of H1(iii). | cannot: Same as basic Parsons. Also, distractor choice is only as good as the designer's catalogue of misconceptions. | teaching: - Mixed. Children: no transfer gain, more time, less success (Harms 2016).
- CS1 RCT: +11 percentage points immediate, significant; +10 at one week, not significant (Smith 2024, abstract).
- Multi-site: not significant, but fewer syntax errors (ITiCSE 2023).
- Proof Blocks: +9 points vs off-topic, not significant, at double the time.
- Paired distractors with explanatory feedback are the variant with any positive signal.
- **Faded Parsons (rearrange plus fill blanks), marked by computed check (unit tests)** — can: Order plus partial production. It removes some cues that plain ordering leaks. | cannot: Full generation; the effect of how much to fade has not been studied. | teaching: - Weinman 2021: better acquisition of programming patterns (techniques, H3) than writing (43.3% vs 33.7%, p<.01).
- General code-writing transfer was the same (27.7% vs 28.7%).
- Small analysed samples (43-50 of 237); self-selected; CS1.
- **Parsons as optional scaffold inside a write-code task (computed check)** — can: Help-seeking and the point at which a learner gets stuck; practice success. | cannot: Independent writing ability while the scaffold is used. | teaching: - Raises practice success and speed: 19.42 vs 23.94 min, p=0.003; practice score 20.98 vs 10.83.
- No posttest gain over unscaffolded writing (p=0.349; Hou 2022 no gain in either arm).
- Low-self-efficacy students benefit most during practice.
- **Micro Parsons (order fragments within one line), key-marked** — can: Syntax and the form of a single statement. | cannot: Program- or proof-level structure. | teaching: - As exam items: similar difficulty to writing a line, 'slightly lower in discrimination' (Wu & Smith 2024).
- Learning evidence (Wu & Ericson regex/SQL) not read here.
- **Guided / chunky Parsons for formal logic proofs in a tutor (computed check of rule applications)** — can: Correct rule application and subgoal decomposition in propositional-logic proofs. | cannot: Informal proof writing; proofs outside the tutor's rule set. | teaching: - Tithi 2025: posttest proof score not significantly different (p=0.46), rule accuracy better (p=.003), training time 1.52 vs 0.81 h.
- Shabrina 2023 (abstract only): marginal gains with explanations.

### Studies

- **[ericson2017]** Ericson, B.J., Margulieux, L.E., Rick, J. (2017). Solving Parsons problems versus fixing and writing code. Koli Calling '17, 20-29. doi:10.1145/3141880.3141895 <https://doi.org/10.1145/3141880.3141895> — *read:* known only from other sources' accounts (ITiCSE 2022 review; Weinman 2022 dissertation; Poulsen et al. 2023; Ericson's 2018 Georgia Tech defence abstract); *kind:* controlled study (randomised, per the 2022 review); *population:* undergraduates (CS1-type, Python); n not seen
  - design: Randomised; Parsons vs fix-code vs write-code practice; pre/post. Per Poulsen's account, the posttest had 'both Parsons problems and code writing questions'.
  - learning_measured: yes, pre/post including code writing (per accounts)
  - delay_and_transfer: Delay details not seen. Transfer to writing code was on the posttest, per accounts.
  - findings_with_quotes: Defence abstract: 'students can complete Parsons problems significantly faster than fixing or writing code while achieving the same learning gains from pretest to posttest.' Weinman: CS1 students worked through Parsons 'in approximately 70% of the time as Code Writing exercises'.
  - limits: Not read; single institution; 'same gains' means not significantly different.
  - bears_on: how well the form teaches writing; time cost
- **[ericson2018]** Ericson, B.J., Foley, J.D., Rick, J. (2018). Evaluating the Efficiency and Effectiveness of Adaptive Parsons Problems. ICER '18, 60-68. doi:10.1145/3230977.3231000 <https://dl.acm.org/doi/pdf/10.1145/3230977.3231000> — *read:* abstract only (Semantic Scholar); arms known from Poulsen et al. 2023's account; *kind:* controlled study (randomised, per the 2022 review); *population:* undergraduates (Python); n not seen
  - design: Adaptive (intra- and inter-problem) Parsons vs non-adaptive Parsons vs write-code; per Poulsen, also an off-topic Parsons control.
  - learning_measured: yes, pre/post (per accounts)
  - delay_and_transfer: not seen
  - findings_with_quotes: Abstract: adaptive Parsons are 'a more efficient, but just as effective, form of practice as writing the equivalent code.' Poulsen's account conflicts: 'students who completed the Parsons problems and adaptive Parson's problems learned the most.'
  - limits: Unread; the abstract and Poulsen's account conflict and cannot be reconciled without the paper.
  - bears_on: teaching writing; adaptive variant; H16
- **[iticse2023_mimn]** Ericson, B.J. et al. (2023). Multi-Institutional Multi-National Studies of Parsons Problems. ITiCSE-WGR 2023, 57-107. doi:10.1145/3623762.3633498 <https://repository.falmouth.ac.uk/5216/1/ITiCSE_2023_WorkingGroup_Parsons_Report.pdf> — *read:* read in part (abstract; 4.6 study designs; 6.2 quantitative results incl. Tables 16-22; conclusion); *kind:* controlled study (randomised, multi-site); *population:* undergraduates at several institutions (Ashesi, DePaul, Falmouth, VUW, IIT Madras, Duke, Michigan, Berea); intro Python
  - design: Two studies. p3pt: adaptive Parsons with distractors vs write-code, 'randomly placed in either condition A or B based on generating a random number', ~369 participants. class-exp: Parsons with vs without distractors, 361 participants, 5 institutions. Sessions of 50-70 minutes.
  - learning_measured: yes: immediate post-test of fix-code and write-code problems
  - delay_and_transfer: No delay. Transfer to writing code from scratch was measured.
  - findings_with_quotes: p3pt:
- Post-test: 'Students in the Parsons problems practice condition scored on average 107/400, and students in the write-code condition scored on average 111/400' (p=0.60).
- Practice time: 'Parsons problems (1783 seconds) ... write-code problems (1600 seconds) ... p=0.58'.
- Authors' conclusion: 'there was also no significant difference in practice time, which is different from previous research'.
- Post-test time was 1270 s (wc) vs 1882 s (pp), p=0.068.
- Mean attempts to pass the post-test (Table 22) were 6.32 vs 9.82, p=0.21; for low self-efficacy students, 3.55 vs 8.61, p=0.018.

class-exp:
- 'with distractors: 335/500, 67%; without distractors: 311/500, 62%' (p=0.56); Michigan 76% vs 69% (p=0.45).
- Syntax errors were fewer with distractors: 18 vs 23 (p=0.03) and 13 vs 19 (p=0.003).
  - limits: - The counts are inconsistent: site Ns vs a total of 369, subgroup splits summing to 401, 'four institutions' vs five listed, and the p3pt comparability sentence mentions 'with and without distractors'.
- The text claims 'significantly more attempts', but Table 22 shows p=0.21 overall.
- Post-test scores were low (~27%, near the floor), with drop-off on the post-test.
- Immediate test only.
  - bears_on: teaching writing; time cost (the efficiency claim did not replicate); distractors
- **[iticse2022_review]** Ericson, B.J., Denny, P., Prather, J., Duran, R., Hellas, A., Leinonen, J., Miller, C.S., Morrison, B.B., Pearce, J.L., Rodger, S.H. (2022). Parsons Problems and Beyond: Systematic Literature Review and Empirical Study Designs. ITiCSE-WGR 2022, 191-234. <https://acris.aalto.fi/ws/portalfiles/portal/131069230/Parsons_Problems_and_Beyond_-_Systematic_Literature_Review_and_Empirical_Study_Designs_.pdf> — *read:* read in part (Proof Blocks paragraph in sec. 2; 4.3.6; 4.4.1-4.4.14 evidence types; gap analysis; reference list); *kind:* inference (systematic review); *population:* mixed; mostly CS1/CS2 tertiary
  - design: Systematic review of the Parsons literature to 2022
  - learning_measured: n/a (review)
  - delay_and_transfer: n/a
  - findings_with_quotes: - 'Only two randomized controlled studies have been done comparing learning gains from solving Parsons problems versus writing the equivalent code [59, 62]. These were both conducted with undergraduate students in Python.'
- 'Many of the papers measured learning gains from systems that used Parsons problems along with other types of practice and did not isolate the contribution from solving Parsons problems'.
- Code-writing evidence: 11 papers, of which 'only three used more than one group'.
- On Harms 2016: 'it only studied one type of distractor (suboptimal path) and only assessed learning on Parsons problems without any distractors.'
- On Fabic 2017 [69]: 'Parsons problems were beneficial for novice students, but that fix and write code activities were more beneficial for more advanced students'.
- 'the use of Parsons problems in more advanced courses and more advanced topics is less common'.
  - limits: The authors include the main Parsons researchers; quality is judged on reporting, not effect sizes.
  - bears_on: state of evidence; H12 (expertise reversal); distractors
- **[harms2016]** Harms, K.J., Chen, J., Kelleher, C. (2016). Distractors in Parsons Problems Decrease Learning Efficiency for Young Novice Programmers. ICER '16, 241-250. doi:10.1145/2960310.2960314 <https://kharms.infosci.cornell.edu/downloads/harmsk-icer-2016-slides.pdf> — *read:* abstract only (WUSTL profile page) plus the authors' conference slides; the age range is known only from Tabarsi et al. 2024's account; *kind:* controlled study; *population:* school pupils (young novices, aged 10-15 per Tabarsi's account), Looking Glass blocks environment; n not seen
  - design: Parsons with vs without distractors (partial / suboptimal-path / initial-state / nesting); 6 training puzzles, then a transfer phase
  - learning_measured: transfer tasks (more puzzles); per the 2022 review, assessed on Parsons problems without distractors
  - delay_and_transfer: Transfer tasks in the same session (as I read the slides). Not writing from scratch.
  - findings_with_quotes: Abstract: 'distractor participants showed no difference in transfer task performance compared to those without distractors. However, the distractors increased learners cognitive load, decreased their success at completing Parsons problems by 26%, and increased learners' time on task by 14%.' Slides: transfer p = .16.
  - limits: Children; blocks; only one distractor style; n unknown.
  - bears_on: distractors; H1(iii)
- **[smith2024]** Smith IV, D.H., Poulsen, S., Emeka, C., Wu, Z., Haynes-Magyar, C., Zilles, C. (2024). Distractors Make You Pay Attention: Investigating the Learning Outcomes of Including Distractor Blocks in Parsons Problems. ICER '24. doi:10.1145/3632620.3671114 <https://doi.org/10.1145/3632620.3671114> — *read:* abstract only (Semantic Scholar); *kind:* controlled study (RCT) plus think-aloud; *population:* undergraduates (CS1); n not seen
  - design: RCT with vs without distractors; immediate post-test and one-week retention test; then 10 think-alouds
  - learning_measured: yes (post-test and retention); the test content is not stated in the abstract
  - delay_and_transfer: One-week delay. Whether code writing was tested is not stated.
  - findings_with_quotes: 'students who practiced using Parsons problems that contained distractors performed 11 percentage points better on the immediate post-test (statistically significant) and 10 percentage points better on the retention test (approaching significance).' Think-alouds: 'grouping distractors with blocks of correct code causes students to more closely attend to the details of the code'.
  - limits: Unread; retention effect not significant; post-test format unknown.
  - bears_on: distractors; H1(iii)
- **[zhi2019]** Zhi, R., Chi, M., Barnes, T., Price, T.W. (2019). Evaluating the Effectiveness of Parsons Problems for Block-based Programming. ICER '19, 51-59. doi:10.1145/3291279.3339419 <https://dl.acm.org/doi/pdf/10.1145/3291279.3339419> — *read:* abstract only (Semantic Scholar); *kind:* controlled study (classroom; randomisation not seen); *population:* undergraduates (CS0, per Tabarsi's account), Snap!
  - design: Parsons vs equivalent block-based programming lab assignments
  - learning_measured: later homework and project performance and time, not a pre/post test
  - delay_and_transfer: Later assignments (days to weeks); these are writing (block-based) tasks
  - findings_with_quotes: 'Parsons problems took students about half as much time to complete compared to equivalent programming problems. At the same time, we found no evidence to suggest that students performed worse on subsequent assignments'.
  - limits: Absence of a difference is not equivalence; block-based; unread.
  - bears_on: time cost; teaching writing
- **[haynes2021_haynesmagyar2022]** Haynes, C.C., Ericson, B.J. (2021). Problem-Solving Efficiency and Cognitive Load for Adaptive Parsons Problems vs. Writing the Equivalent Code. CHI '21. doi:10.1145/3411764.3445292; Haynes-Magyar, C., Ericson, B.J. (2022). The Impact of Solving Adaptive Parsons Problems with Common and Uncommon Solutions. Koli Calling '22. doi:10.1145/3564721.3564736 <https://doi.org/10.1145/3564721.3564736> — *read:* abstract only (both); *kind:* controlled study (within-subjects; mixed within-between); *population:* undergraduates; n=95 in the 2022 study
  - design: Efficiency and cognitive load of solving Parsons vs writing equivalent code
  - learning_measured: no (efficiency on the practice task)
  - delay_and_transfer: none
  - findings_with_quotes: 2021: 'usually more significantly efficient at solving a Parsons problem than writing the equivalent code, but not when the solution to the Parsons problem was unusual.' 2022: '77% of the students used the unusual Parsons problem solution to later solve an equivalent write-code problem'; the common-solution version was 'significantly more efficient'.
  - limits: Efficiency only, not learning.
  - bears_on: time cost; item design (solution should match the learner's likely approach)
- **[hou2022]** Hou, X., Ericson, B.J., Wang, X. (2022). Using Adaptive Parsons Problems to Scaffold Write-Code Problems. ICER '22, 15-26. <https://web.eecs.umich.edu/~xwanghci/papers/ICER22.pdf> — *read:* read in part (abstract, related work, Study 2 methods and results, discussion); *kind:* controlled study (RCT) plus observation (11 think-alouds); *population:* undergraduates in a second Python course (information science); 81 analysed of 96
  - design: Write-code practice with an optional equivalent adaptive Parsons problem (PH) vs write-code only (NH); timed pre-test and immediate post-test (MCQ, Parsons, write-code)
  - learning_measured: yes, pre/post including write-code
  - delay_and_transfer: Immediate. Writing from scratch was tested.
  - findings_with_quotes: PH 'Mdn = 19.42 mins' vs NH 'Mdn = 23.94 mins', 'U = 504.5, p = 0.003'. 'there was no significant learning gain from pretest to posttest' in either condition; 'the median learning gain from pretest to posttest was zero for both groups'.
  - limits: Ceiling; this tests a scaffold within writing, not Parsons instead of writing.
  - bears_on: time cost of the scaffold variant
- **[hou2023]** Hou, X., Ericson, B.J., Wang, X. (2023). Understanding the Effects of Using Parsons Problems to Scaffold Code Writing for Students with Varying CS Self-Efficacy Levels. Koli Calling '23 (arXiv 2311.18115); short version: Parsons Problems to Scaffold Code Writing: Impact on Performance and Problem-Solving Efficiency (par.nsf.gov 10510493) <https://arxiv.org/pdf/2311.18115> — *read:* Koli paper read in part (abstract, posttest design, discussion); short par.nsf.gov version read in full (the numbers quoted come from it); *kind:* controlled study (RCT); *population:* undergraduates (N=89; 41 PH, 48 NH), topic classes and objects in Python
  - design: Write-code practice with vs without an optional Parsons scaffold; immediate post-test
  - learning_measured: yes: posttest of write-code and fix-code problems
  - delay_and_transfer: Immediate. Writing from scratch was tested.
  - findings_with_quotes: Short paper: practice score 'M = 20.98' vs 'M = 10.83', p = 0.003; posttest 'PH students (M = 15.15 of 40) ... NH students on average (M = 11.51 of 40), p = 0.349'.
  - limits: Scaffold design; four practice problems; immediate test.
  - bears_on: scaffold variant; practice success vs learning
- **[weinman2021]** Weinman, N., Fox, A., Hearst, M.A. (2021). Improving Instruction of Programming Patterns with Faded Parsons Problems. CHI '21. doi:10.1145/3411764.3445228 <https://acelab.berkeley.edu/wp-content/papercite-data/pdf/parsons-chi2021.pdf> — *read:* read in part (abstract, sec. 5 design, 6.1, 6.3-6.4 results, limitations); *kind:* controlled study (Study 2 randomised and counterbalanced; Study 1 not randomised); *population:* undergraduates (CS1, Python; 237 consented; 50 analysed in Study 1, 43 in Study 2; extra credit)
  - design: Faded Parsons (rearrange plus fill blanks, autograded by tests) vs code writing (vs tracing in Study 1) in an exposure phase, then write-code exercises in an acquisition phase
  - learning_measured: yes: later write-code exercises (pattern acquisition; code-writing transfer)
  - delay_and_transfer: About a week. Transfer to writing code was measured.
  - findings_with_quotes: Study 2: 'the rate of Pattern Acquisition is higher in parsons than writing (43.3% vs. 33.7%, p<.01)'. Code-writing transfer in Study 2: 'no significant difference between parsons (27.7%) and writing (28.7%)'. One pattern (OOP1) favoured writing.
  - limits: Heavy attrition from 237 to about 50; self-selection; Study 1 confounds interface with pattern.
  - bears_on: H3 (techniques/patterns); faded variant
- **[weinman2022_ch3]** Weinman, N. (2022). Designing Exercises to Teach Programming Patterns. UC Berkeley EECS-2022-257, ch. 3 'Taking Parsons Problems beyond CS2' <https://www2.eecs.berkeley.edu/Pubs/TechRpts/2022/EECS-2022-257.pdf> — *read:* read in part (ch. 3 and related-work passages); *kind:* observation (quasi-experiment that could not be analysed) plus author testimony; *population:* undergraduates who had taken CS2 (84 volunteers in an interview-prep workshop; 19 left by week 4)
  - design: Treatment track (Parsons, no distractors, 11-28-line problems on DFS, topological sort, tries, Huffman) vs control track (writing); separate session days, not randomised
  - learning_measured: planned pre/post (write); not analysable because of attrition
  - delay_and_transfer: Four weeks planned
  - findings_with_quotes: Parsons let students solve more in the same time (Table 3.1). But 'Parsons Problems give strong contextual hints, like edge pieces in a jigsaw puzzle'; 'some of the more challenging exercises in the study could be nearly entirely solved simply by focusing on data flow and recognizing initialization statements'; 'I did not observe any changes in learning gains'.
  - limits: Attrition; weak tests; not randomised.
  - bears_on: H12 (more advanced learners); validity as measurement (gaming)
- **[denny2008]** Denny, P., Luxton-Reilly, A., Simon, B. (2008). Evaluating a new exam question: Parsons problems. ICER '08, 113-124. doi:10.1145/1404520.1404532 <https://doi.org/10.1145/1404520.1404532> — *read:* known only from other sources' accounts (Wu & Smith IV 2024; Weinman 2022); *kind:* observation (correlational); *population:* undergraduates (CS1 exam)
  - design: Parsons items on a paper exam compared with code-writing items
  - learning_measured: no (measurement study)
  - delay_and_transfer: n/a
  - findings_with_quotes: Per Wu & Smith IV: 'students' performance in Parsons problems was highly correlated with performance on code writing tasks, suggesting both items measure a similar skill.' Per Weinman: Denny et al. 'raise concerns that students can "game" Parsons Problems'.
  - limits: Unread; paper exam; coefficients not seen.
  - bears_on: measurement; H22
- **[wu_smith2024_micro]** Wu, Z., Smith IV, D.H., et al. (2024). Evaluating Micro Parsons Problems as Exam Questions. arXiv 2405.19460 (ITiCSE 2024) <https://arxiv.org/pdf/2405.19460> — *read:* read in part (abstract, related work, IRT results, discussion, limitations); *kind:* observation (IRT psychometrics) plus survey; *population:* undergraduates (CS1 Python)
  - design: Micro Parsons (one-line) items on 4 exams vs single-line code-writing items, by category
  - learning_measured: no
  - delay_and_transfer: n/a
  - findings_with_quotes: 'micro Parsons questions are comparable in difficulty but slightly lower in discrimination compared to writing code from scratch.'
  - limits: Few items; items not matched in pairs.
  - bears_on: measurement; H22
- **[poulsen2021_exam]** Poulsen, S., Viswanathan, M., Herman, G.L., West, M. (2021). Evaluating Proof Blocks Problems as Exam Questions. ICER '21. doi:10.1145/3446871.3469741 <https://par.nsf.gov/servlets/purl/10299932> — *read:* read in part (abstract, psychometrics 6.1, correlations 6.2, survey, limitations); *kind:* observation (IRT and correlation); *population:* undergraduates (discrete mathematics; 325 students, 11 exams)
  - design: Proof Blocks vs written proofs vs other items on the same exams; 2PL IRT
  - learning_measured: no
  - delay_and_transfer: n/a
  - findings_with_quotes: - 'Proof Blocks problems being slightly easier (p = 0.003)'.
- Discrimination 0.95 (95% CI [0.68, 1.21]) vs written proofs CI [0.84, 1.32]; 'indistinguishable (p = 0.40)'.
- Correlations: Proof-Proof Blocks 0.65; Proof Blocks-Other 0.75; Proof-Other 0.72.
- Authors: 'not yet able to comment on the usefulness of Proof Blocks problems for learning to write proofs.'
  - limits: Proof Blocks correlate more with other items than with written proofs, so specific validity for proof writing is not shown; survey response 15.7%.
  - bears_on: measurement of proofs; H22; H20
- **[poulsen2023_vs_writing]** Poulsen, S., Gertner, Y., Cosman, B., West, M., Herman, G.L. (2023). Efficiency of Learning from Proof Blocks Versus Writing Proofs. SIGCSE 2023 (arXiv 2211.09609) <https://arxiv.org/pdf/2211.09609> — *read:* read in part (abstract, related work, design, results 3.3-3.4, discussion and limitations); *kind:* controlled study (RCT, conditions pre-assigned); *population:* undergraduates (discrete mathematics; 332 analysed of 451)
  - design: Read lecture notes on induction, then Proof Blocks only vs hybrid vs written proofs only (under 1 hour); identical pre and post tests of written proofs
  - learning_measured: yes: written induction proofs, graded with a rubric
  - delay_and_transfer: One-week delay. Transfer to producing written proofs was measured.
  - findings_with_quotes: Gains 35.0 / 32.4 / 33.4 points; 'we do not reject the null hypothesis that students from each experimental group performed equally well on the posttest (χ2 = 0.54, p = 0.76)'. Time 11.1 vs 32.1 vs 43.4 min: 'about four times faster'. Limitation: 'there is possibility that the student learning happened entirely from reading the lecture notes'.
  - limits: No reading-only control; one topic (induction); early learners.
  - bears_on: teaching proof writing; time cost; P3
- **[poulsen_distractors_pb]** Poulsen, S., Chen, H., Gertner, Y., Cosman, B., West, M., Herman, G.L. Measuring the Impact of Distractors on Student Learning Gains while Using Proof Blocks. arXiv 2311.00792 (2023) <https://arxiv.org/pdf/2311.00792> — *read:* read in full; *kind:* controlled study (RCT, 3 arms); *population:* undergraduates (discrete mathematics; 201 at the posttest)
  - design: Reading, then off-topic Proof Blocks vs induction Proof Blocks without distractors vs with paired misconception distractors plus targeted feedback; identical pre, practice and post tests of written proofs
  - learning_measured: yes: written induction proofs (7-point rubric, Krippendorff alpha 0.88)
  - delay_and_transfer: One-week delayed posttest. Transfer to producing written proofs was measured.
  - findings_with_quotes: - Gains: off-topic 25.7, no-distractors 32.0, distractors 35.0 points.
- Regression vs off-topic: no-distractors +5.40 (p=0.348); distractors +9.00 (p=0.114). 'none of these differences were statistically significant'.
- Time: 7.7 vs 10.5 vs 19.3 min (p<.001).
- 'a significant amount of the pretest to posttest learning gains actually happens from the reading of the book chapter.'
  - limits: Underpowered; the Table 3 n labels are inconsistent with the text; single site.
  - bears_on: distractors; H1(iii); value of scrambled proofs over reading
- **[tabarsi2024]** Tabarsi, B., Reichert, H., Lytle, N., et al. (2024). Scaffolding Novices: Analyzing When and How Parsons Problems Impact Novice Programming in an Integrated Science Assignment. ICER '24 <https://par.nsf.gov/servlets/purl/10644057> — *read:* read in part (abstract, related work, limitations); *kind:* observation (quasi-experiment; classes assigned to groups); *population:* school pupils (199, 6th grade)
  - design: Parsons scaffold vs none for one block-based programming task in science
  - learning_measured: no: grade on the task itself and log metrics
  - delay_and_transfer: none
  - findings_with_quotes: 'significantly higher grades, spent significantly less time programming'. Limitation: 'classes were assigned to groups rather than individual students'.
  - limits: No learning test; not individually randomised.
  - bears_on: weak; practice-task performance only
- **[tithi2025]** Tithi, S.D., Tian, X., Chi, M., Barnes, T. (2025). Investigating the Impact and Student Perceptions of Guided Parsons Problems for Learning Logic with Subgoals. CSEDM workshop at EDM 2025; arXiv 2505.04712 <https://arxiv.org/pdf/2505.04712> — *read:* read in part (abstract, design, RQ1 results, limitation remarks); *kind:* controlled study (two conditions; completer analysis); *population:* undergraduates (discrete mathematics, propositional-logic proofs in a tutor); 76 completers (30 control, 46 GPP)
  - design: Guided Parsons (partially solved proofs: choose rule and parents, with hints) plus problem solving vs worked examples plus problem solving
  - learning_measured: yes: tutor pretest/posttest of proof construction (no help)
  - delay_and_transfer: Within the tutor sequence. The posttest required producing proofs in the tutor.
  - findings_with_quotes: Posttest score 70.4 vs 72.6, 'p = 0.46'; NLG 'no significant difference'. Rule-application accuracy on the posttest 72.7 vs 79.8, p = .003. Training time 'GPP: 1.52 hrs vs. Control: 0.81 hrs'.
  - limits: Not a line-ordering task; control is worked examples; unequal groups; completers only.
  - bears_on: proof-level variant (formal logic); H20
- **[shabrina2023]** Shabrina, P., Mostafavi, B., Tithi, S.D., Chi, M., Barnes, T. (2023). Learning Problem Decomposition-Recomposition with Data-driven Chunky Parsons Problems within an Intelligent Logic Tutor. EDM 2023, 40-54 <https://par.nsf.gov/servlets/purl/10525859> — *read:* abstract only (PDF downloaded, body not read); *kind:* controlled study (per abstract); *population:* undergraduates (logic tutor)
  - design: Chunky Parsons, with or without explanations, vs none
  - learning_measured: posttest (per abstract)
  - delay_and_transfer: not read
  - findings_with_quotes: 'CPPs could be as easy as Worked Examples'; those with explanations 'had marginally higher scores'.
  - limits: Abstract only.
  - bears_on: proof-level variant

### Unread important
- Ericson, Margulieux & Rick 2017, Solving Parsons problems versus fixing and writing code (Koli Calling): https://doi.org/10.1145/3141880.3141895 (closed; ACM 403)
- Ericson, Foley & Rick 2018, Evaluating the Efficiency and Effectiveness of Adaptive Parsons Problems (ICER): https://dl.acm.org/doi/pdf/10.1145/3230977.3231000 (bronze OA; ACM 403 from here). Needed to resolve whether Parsons arms 'learned the most' (Poulsen's account) or were 'just as effective' (abstract).
- Smith IV et al. 2024, Distractors Make You Pay Attention (ICER, CC-BY): https://doi.org/10.1145/3632620.3671114. Needed: n, post-test content (code writing or not).
- Harms, Chen & Kelleher 2016 (ICER): https://dl.acm.org/ft_gateway.cfm?id=2960314&type=pdf. Needed: n, transfer measure.
- Zhi, Chi, Barnes & Price 2019 (ICER): https://dl.acm.org/doi/pdf/10.1145/3291279.3339419
- Denny, Luxton-Reilly & Simon 2008 (ICER): https://doi.org/10.1145/1404520.1404532. Needed: correlation coefficients.
- Haynes & Ericson 2021 (CHI): https://doi.org/10.1145/3411764.3445292
- Fabic, Mitrovic & Neshatian 2017, A Comparison of Different Types of Learning Activities in a Mobile Python Tutor (ICCE 2017). URL not found; expertise-reversal evidence.
- Du, Luxton-Reilly & Denny 2020, A review of research on Parsons problems (ACE 2020). URL not found.
- Ericson 2018 PhD dissertation, Georgia Tech (only the defence abstract read): https://hg.gatech.edu/node/603172

### Refused or failed
- dl.acm.org PDF downloads returned 403/HTML (CloudFront) for 10.1145/3632620.3671114 and 10.1145/3141880.3141895; other ACM papers were therefore not attempted further.
- escholarship.org PDF qt8794g5s0 returned 403 (CloudFront 'Request blocked').
- ideals.illinois.edu item 136455 (Smith IV dissertation) returned 403 Forbidden.
- NCSU repository bitstream for the Zhi dissertation returned an HTML page, not a PDF.
- Unpaywall API returned 422 (requires a real email address); not used further.
- OpenAlex reports Ericson 2017, Denny 2008 and Haynes & Ericson 2021 as closed, with no repository full text.
- No WebSearch refused; 14 standard searches used.

Searches used: 14


## Strand: proofblocks: scrambled-line proof tasks (Proof Blocks, STACK Parsons), finding errors / judging validity, multiple-choice proof-comprehension tests, self-explanation training for reading proofs

**Summary.** Every study found concerns undergraduates: computer-science (CS) discrete-mathematics students at the University of Illinois (UIUC), and mathematics students in the UK, the US and Germany. None concerns self-directed adults.

Proof Blocks (drag prewritten proof lines into order; machine-marked against a dependency graph):
- As a measure: in one course of 325 students, these items were easier than written proofs and discriminated about as well, under item response theory (IRT, 2PL model). They correlated only moderately with written-proof scores (rho 0.65), and students report getting some right "through simple process of elimination". Moderate confidence that they measure proof skill, but only partly the ability to write proofs.
- As teaching: three randomised trials, all from one lab, one technique (induction), under an hour of practice, with a written-proof posttest one week later on the same two theorems.
  - Ordering lines produced the same gains as writing proofs from scratch (p=0.76; a failure to reject, not shown equivalence) in about a quarter of the time (11.1 vs 43.4 minutes).
  - Ordering on-topic was not reliably better than ordering off-topic (p=0.348 without distractors, p=0.114 with). The point estimates favour Proof Blocks but the designs are underpowered.
  - Ordering alone gave the smallest gains (abstract only).
  - So there is no statistically reliable evidence that ordering adds to reading worked material, and none that it does worse than writing per hour. Transfer to new theorems was never tested.

Multiple-choice proof-comprehension tests (Mejia-Ramos et al.):
- They come from a seven-dimension model that includes method transfer (H3).
- In one UK sample the test's reliability was low (alpha .53) and it correlated r=.55 with the final course score.
- A structural-equation (SEM) study (n=153) found comprehension/validation and construction to be related but separate skills.

Self-explanation training (Hodds et al. 2014):
- Controlled evidence of better comprehension of new proofs: d=0.95 in the lab; d=0.41 immediately and d=0.35 after 20 days in a classroom.
- Proof writing was never measured; the work is from a single lab and no independent replication was found.
- A heavier scaffold from the same group (e-Proofs) gave worse retention.

Judging validity and finding errors:
- Undergraduates detect empirical-instead-of-deductive arguments well, are at chance on logical-chain errors and below chance on structural errors. They often pick the right line for the wrong reason.
- Mathematicians split on the validity of some short proofs, so the stored key itself is contestable for subtle arguments.
- The only learning study found is a non-randomised comparison of two abstract-algebra sections (abstract only): weekly validation practice raised final-exam proof-writing scores.

STACK proof and Parsons tasks have documentation and a descriptive report of item response rates, but no evaluation of learning.

### Answers

- **Q:** What can a machine-marked proof-ordering or proof-comprehension item tell about a learner's ability to produce a proof?
  **A:** Something, but not much.

Proof ordering:
- In one course, Proof Blocks items discriminated about as well as written proofs under IRT (0.95 vs 1.08, p=0.40) but were much easier (-0.68 vs 0.64).
- Student averages on them correlated rho 0.65 with written-proof averages, slightly lower than either correlates with non-proof items.
- Students report solving by elimination proofs they could not write.
- So an ordering item shows whether the learner recognises a valid order and framework for a given proof. It does not show whether they can choose the method, invent the key step or write the lines.

Proof comprehension:
- The Mejia-Ramos MC test correlated r=.55 with final course score in a UK real-analysis course, with low reliability (alpha .53).
- An SEM study of 153 students finds comprehension/validation and construction to be 'highly related' but 'separate skills'.

Validity and find-the-error:
- These can be answered correctly for the wrong reason.
- For subtle arguments, mathematicians disagree about the key itself. *(confidence: moderate on measurement properties within a CS discrete-maths course; low on how far they generalise to advanced proof; basis: poulsen2021exam (read in part), davies2020 (read in part), neuhaus2025 (abstract), bickerton_sangwin2020, sommerhoff2016, inglis_alcock2012)*
- **Q:** Is there controlled evidence that such tasks teach proof writing?
  **A:** Only weak and mixed evidence.

Proof Blocks:
- Three randomised trials from one lab, all on induction, all under an hour, posttest 1 week later on the same two theorems.
- Equal gains to writing from scratch in about a quarter of the time: p=0.76, no equivalence test.
- No reliable gain over an off-topic Proof Blocks control: p=0.348 and p=0.114, point estimates favouring Proof Blocks.
- Proof Blocks without reading was worst (abstract only).
- No study tested transfer to new theorems or retention beyond a week.

Validation practice:
- One non-randomised two-section study in abstract algebra (abstract only) reports better final-exam proof writing.

Comprehension items and self-explanation:
- Comprehension items have no teaching trial as practice.
- Self-explanation training improves comprehension (d 0.35–0.95), but proof writing was not measured. *(confidence: moderate that there is no reliable evidence of added teaching value; low on any positive claim; basis: poulsen2023efficiency, poulsen2025distractors (both read in full), poulsen2024disentangling (abstract), powers2010 (abstract), hodds2014 (read in part))*
- **Q:** Who was studied?
  **A:** Undergraduates only:
- Proof Blocks: CS and computer-engineering students in a first-year discrete-mathematics course at UIUC, paid in extra credit.
- Comprehension, validation and self-explanation: mathematics undergraduates at Loughborough, a UK real-analysis course, LMU Munich and Augsburg students, US transition-to-proof students, and year-1 students in a STACK course (Edinburgh, inferred).
- Mathematicians appear only as comparison groups or interviewees (Weber 2008, Inglis & Alcock 2012, Mejia-Ramos 2012).

No study involves self-directed adults, long-term study, or proof beyond first and second-year topics (induction, elementary number theory, introductory analysis). *(confidence: high; basis: population sections of all studies read)*
- **Q:** Do the numbers quoted in the brief check out?
  **A:** Yes.
- Efficiency study: n=332; 11.1 vs 43.4 minutes; posttest between groups p=0.76 (chi-square 0.54).
- Distractors study: gains 25.7 (off-topic), 32.0 (no distractors), 35.0 (distractors), none significant (p=0.348, p=0.114).
- The 25.7 belongs to the off-topic control. The 'follow-up' is the distractors paper (SIGCSE TS 2025), not the SIGCSE 2024 Disentangling paper.
- The distractors preprint has an internal inconsistency in arm sizes (63/72 swapped between tables). *(confidence: high; basis: poulsen2023efficiency and poulsen2025distractors read in full)*
- **Q:** Have find-the-error or proof-validation tasks been used as practice with learning measured?
  **A:** Only one study found, and only its abstract was read: Powers, Craviotto & Grassl 2010, with two intact abstract-algebra sections, not randomised, reporting better final-exam proof writing.

Other sources:
- STACK fallacy items (Bickerton & Sangwin) report response rates only.
- Gamage 2026 is a practitioner report.
- Two searches found no randomised university-level study.

This means none was found; it does not show that none exists. *(confidence: low; basis: powers2010 (abstract), bickerton_sangwin2020, gamage2026, 2 web searches)*
- **Q:** Is the self-explanation result replicated?
  **A:** Within the original paper:
- Three experiments, consistent effects on comprehension.
- The classroom experiment allocated by student-ID parity, not true randomisation.
- d=0.41 immediately and d=0.35 after 20 days.

Outside it:
- No independent replication or failed replication identified (one search plus a title scan of 185 citing works).
- Two possibly relevant items were not opened: a 2025 chapter by Amman and the Rittle-Johnson et al. 2017 meta-analysis.
- The same group's e-Proofs scaffold gave worse retention. *(confidence: moderate; basis: hodds2014 (read in part), roy2017 (abstract), OpenAlex citing list)*
- **Q:** Has STACK's Parsons or proof assessment been evaluated?
  **A:** No learning evaluation was found. There is documentation of tree-based and dependency-graph marking with edit-distance feedback, and one descriptive paper (Bickerton & Sangwin 2020) reporting item response rates from 344 first-year responses. Its longer evaluation was 'disrupted by COVID-19'. *(confidence: moderate; basis: stack_docs_proof (read in part), bickerton_sangwin2020 (read in part), 1 web search)*

### Forms

- **Proof ordering (Proof Blocks; STACK Parsons): machine-marked by a computed check (any topological order of an instructor dependency graph; edit-distance partial credit)** — can: - Recognition of a valid logical order and proof framework for a given proof of a given statement.
- Knowledge of a technique's skeleton, e.g. induction: base case, bounded hypothesis, where the hypothesis is used (H3).
- With paired distractors: whether the learner can tell a correct line from a near-miss line (H1(iii)).
- Within one course, information about the student comparable to written proofs (IRT discrimination 0.95 vs 1.08).
- Runs with no live AI (P3). | cannot: - Choosing the method; inventing the key construction or step; writing lines; proofs whose lines betray the answer.
- Items are easier (-0.68 vs 0.64) and partly solvable by elimination.
- Correlation with written proofs only rho 0.65.
- Partial credit by edit distance has not been checked against human judgement. | teaching: - Three RCTs, one lab (UIUC), CS discrete-maths undergraduates, induction only, under 1 hour, 1-week posttest on the same theorems.
- Same gains as writing from scratch in about a quarter of the time (p=0.76).
- No reliable gain over an off-topic Proof Blocks control (p=0.35 and p=0.11); distractors double the time with a non-significant +9 points.
- Proof Blocks alone is worse than reading (abstract).
- Nothing on transfer, longer retention, advanced proofs, or adults.
- **Multiple-choice or short-key proof-comprehension items (Mejia-Ramos et al. seven dimensions): machine-marked by a stored key** — can: - Meaning of terms; logical status; which line justifies which; modular structure.
- Identifying the proof's method for a new theorem (H3).
- Examples that illustrate a statement: H1(i) and parts of (ii). | cannot: - Summarising via high-level ideas (the authors say MC fits it poorly; it needs a judge or comparative judgement).
- Transfer of the method by writing a proof.
- Reliability was low in one UK sample (alpha .53, mean 4.19/12); test-wise guessing occurs.
- Correlates r=.55 with course score.
- Comprehension is separable from construction (SEM, n=153). | teaching: No study uses them as practice with learning measured. As outcome measures they detected self-explanation effects and a null for generic proofs.
- **Judge validity / find the erroneous line: machine-marked by a stored key; the explanation needs a judge** — can: - Whether a learner detects clear errors and empirical-for-deductive substitution (86% in one sample).
- Detection of logical-chain errors (at chance) and structural errors (below chance) as distinct difficulties.
- H1(iii): knowing a proof apart from near-miss arguments. | cannot: - Whether the verdict rests on the right reason (right line, wrong reason is common).
- For subtle arguments the key is contestable: mathematicians split 7/5, 5/7 and 6/6 on three short proofs, so the key needs human review (P4). | teaching: - One quasi-experiment (two intact abstract-algebra sections; abstract only) reports better final-exam proof writing after weekly validation activity.
- No randomised study found.
- STACK fallacy items: response rates only.
- **Self-explanation while reading a proof: learner-run, unmarked or marked by the learner (Hodds et al. training booklet)** — can: Nothing by itself. Its effect was measured with comprehension tests marked by humans or by stored keys. | cannot: Whether the learner actually self-explains during ordinary study. Authors: 'it is unclear whether the training led the students ... to change their study strategies'. | teaching: - Controlled: d=0.95 (lab, n=76); classroom d=0.41 immediately and 0.35 at 20 days (n=107, quasi-random).
- Mathematics undergraduates; comprehension of new short proofs; proof writing not measured.
- Single lab; no independent replication found.
- A heavier scaffold from the same group (e-Proofs) worsened retention.

### Studies

- **[poulsen2023efficiency]** Poulsen, Gertner, Cosman, West, Herman. Efficiency of Learning from Proof Blocks Versus Writing Proofs. SIGCSE 2023 (doi 10.1145/3545945.3569797); arXiv 2211.09609 <https://arxiv.org/pdf/2211.09609> — *read:* read in full (arXiv v2); *kind:* controlled study; *population:* undergraduates: CS Discrete Mathematics course at UIUC ('typically taken by first year students in the computer science and computer engineering majors'), before induction was taught; extra credit given
  - design: Randomised, between-subjects, 3 arms. Lab study in a locked-down testing centre. Arms: Proof Blocks only (5 problems); hybrid; written proofs with a model solution and a 'compare' box. All read lecture notes on induction first. Pretest, practice test and 1-week posttest were identical (2 written induction proofs). 7-item rubric, Krippendorff alpha 0.82; graders blind to condition and to pre/post. Final n=332 (107/112/113) of 451 starters.
  - learning_measured: yes: pre/post written-proof test (production)
  - delay_and_transfer: 1-week delay. Production of proofs measured, but on the same two theorems as pretest and practice: no transfer to new theorems.
  - findings_with_quotes: Brief's numbers confirmed.
- Activity time: PB '11.1 (6.3)', hybrid '32.1 (16.0)', written '43.4 (20.6)' minutes.
- Gains: +35.0, +32.4, +33.4 (out of 100).
- Posttest between groups: '(χ2 = 0.54, p = 0.76)'.
- Time vs posttest within PB: r=0.10, p=0.32.
- Authors: 'there is possibility that the student learning happened entirely from reading the lecture notes'.
  - limits: - No no-activity control.
- No equivalence test or CI on differences.
- Completers only (77.5/70/73.8% retained).
- 37/113 in the written arm may not have finished the practice test (robustness check: same result).
- One technique; under 1 hour; single lab; identical test items.
  - bears_on: H16 (hybrid sequencing); H20 (computed checking of ordered proofs); P3 (no live AI); H12 (early proof course)
- **[poulsen2025distractors]** Poulsen, Chen, Gertner, Cosman, West, Herman. Measuring the Impact of Distractors on Student Learning Gains while Using Proof Blocks. SIGCSE TS 2025 (doi 10.1145/3641554.3701787); arXiv 2311.00792 v1 <https://arxiv.org/pdf/2311.00792> — *read:* read in full (arXiv v1 preprint; the published version may differ); *kind:* controlled study; *population:* undergraduates: CS Discrete Mathematics, UIUC
  - design: Randomised, 3 arms: off-topic Proof Blocks (control); Proof Blocks without distractors; Proof Blocks with misconception-based paired distractors and targeted feedback. All read the course textbook chapter on induction first. Same identical pre/practice/post tests, 1-week posttest. 201 analysed of 322. Arm sizes inconsistent in the text (Table 1: 63/72/66 vs Tables 2–3: 72/63/66), unresolved.
  - learning_measured: yes: written-proof posttest
  - delay_and_transfer: 1-week delay. Production measured, same two theorems, no transfer.
  - findings_with_quotes: Brief's numbers confirmed.
- Gains: Off-topic 25.7, No Distractors 32.0, Distractors 35.0.
- Regression controlling for pretest: No Distractors +5.40 (SE 5.75) p=0.348; Distractors +9.00 (SE 5.67) p=0.114. 'none of these differences were statistically significant'.
- Time: 7.7 / 10.5 / 19.3 minutes.
- Authors: 'a significant amount of the pretest to posttest learning gains actually happens from the reading of the book chapter'. The chapter worked an example 'identical to problem 1 on the test'.
  - limits: - Underpowered.
- Retesting the same items three times is confounded with reading.
- One technique; single lab; extra credit.
  - bears_on: H1(iii) (distractors as near-neighbour lines); H16; P3
- **[poulsen2024disentangling]** Poulsen, Gertner, Chen, Cosman, West, Herman. Disentangling the Learning Gains from Reading a Book Chapter and Completing Proof Blocks Problems. SIGCSE 2024 (doi 10.1145/3626252.3630831) <https://doi.org/10.1145/3626252.3630831> — *read:* abstract only (OpenAlex and Semantic Scholar); *kind:* controlled study; *population:* undergraduates (presumably the same UIUC discrete-maths course; not verified)
  - design: Randomised, 3 arms: read only / Proof Blocks only / read + Proof Blocks. n and statistics not seen.
  - learning_measured: yes per abstract (learning gains)
  - delay_and_transfer: not seen
  - findings_with_quotes: 'The group that completed only Proof Blocks had the smallest learning gains. The group that read the book chapter and completed the Proof Blocks activity performed marginally better than students who only read the book chapter, but it is not clear if the source of this improvement was the Proof Blocks or just exposure to more examples.'
  - limits: Full text unread: ACM returned an HTML page and IDEALS returned 403.
  - bears_on: H16; H19
- **[poulsen2021exam]** Poulsen, Viswanathan, Herman, West. Evaluating Proof Blocks Problems as Exam Questions. ICER 2021 (doi 10.1145/3446871.3469741); also ACM Inroads 13(1) 2022 <https://sethpoulsen.github.io/papers/poulsen2021evaluating.pdf> — *read:* read in part (abstract, results, discussion, limitations, conclusion; methods and introduction seen through keyword hits only); *kind:* observation; *population:* undergraduates: CS Discrete Mathematics, UIUC
  - design: Psychometrics in one live course. 325 of 404 students; 11 weekly exams; 62 items (10 written proofs, 8 Proof Blocks, 44 other). 19,581 first submissions scored 0/1; 2PL IRT; Spearman correlations of category means. Survey 51/325.
  - learning_measured: no (measurement only)
  - delay_and_transfer: n/a
  - findings_with_quotes: - Difficulty: written proofs 0.64, Proof Blocks -0.68 (p=0.003).
- Discrimination: 1.08 vs 0.95, 'indistinguishable (p = 0.40)'.
- Correlations: Proof–Proof Blocks 0.65 [0.58, 0.71]; Proof Blocks–Other 0.75; Proof–Other 0.72.
- Survey: 71% agree Proof Blocks 'accurately represent my understanding of how to write proofs' (75% for written proofs).
- Student: 'There were a lot of proof block questions that I would have no clue how to do as a written proof but I got full credit on them through simple process of elimination.'
- Authors: 'we are not yet able to comment on the usefulness of Proof Blocks problems for learning to write proofs.'
  - limits: - Different topics across item types.
- Category means over 8–10 vs 44 items; intervals touch, so 'closer to non-proof items' is inference.
- Ad-hoc distractors; 15.7% survey response.
  - bears_on: H22 and P2 (profile evidence from ordinary work); H20
- **[poulsen2022partialcredit]** Poulsen, Kulkarni, Herman, West. Efficient Feedback and Partial Credit Grading for Proof Blocks Problems. arXiv 2204.04196 v3 (2023) <https://arxiv.org/pdf/2204.04196> — *read:* read in part (abstract, sections 1, 4.2, 5, 6); *kind:* inference; *population:* undergraduates (discrete maths), data only
  - design: Algorithm plus runtime benchmark on 7,427 submissions to 42 problems (UIUC and UChicago).
  - learning_measured: no
  - delay_and_transfer: n/a
  - findings_with_quotes: - Credit is 100 × max(0, (|V| − d*)/|V|), where d* is the minimum LCS edit distance to any topological order of the instructor's dependency DAG.
- Computed via a reduction to minimum vertex cover; the baseline is intractable.
- Deployed in PrairieLearn; Runestone has a JavaScript version.
  - limits: No check that partial credit tracks human judgement or understanding.
  - bears_on: H20; P3
- **[bickerton_sangwin2020]** Bickerton, R. and Sangwin, C.J. Practical Online Assessment of Mathematical Proof. arXiv 2006.01581 (2020); IJMEST 2021 <https://arxiv.org/pdf/2006.01581> — *read:* read in part (abstract, sections 1, 6, 7.6, 8); *kind:* observation; *population:* undergraduates: year 1 (institution Edinburgh, inferred from the repository host); 344 responses
  - design: Descriptive. STACK faded worked examples, reading-comprehension items and a proof-fallacy item in a pre-lecture test (one attempt); item response rates reported.
  - learning_measured: no
  - delay_and_transfer: none
  - findings_with_quotes: - 'In which step of the proof is the Completeness Axiom for R used?': 70.64% correct.
- Fallacy item: correct line 47.68%; line 4 22.60%; line 2 16.41%.
- 'In many cases students had the correct answer but gave incorrect reasoning or vice versa.'
- Test-wise guessing: the correct answer 'is merely the first time the word "bounded" is used in the proof'.
- 'A more thorough long-term evaluation has been disrupted by COVID-19'.
  - limits: No comparison and no learning measure.
  - bears_on: P3 (feedback refined from past responses, no live AI); P5
- **[stack_docs_proof]** STACK documentation: Assessing Parsons problems and proofs (docs.stack-assessment.org) <https://docs.stack-assessment.org/en/Topics/Proof/Proof_assessment/> — *read:* read in part; *kind:* inference; *population:* n/a
  - findings_with_quotes: - A proof represented as a tree is compared by Damerau–Levenshtein distance with the closest teacher-accepted proof, with automatic feedback such as 'Swap these two lines'.
- Dependency-graph checks allow interleaved sub-proofs.
- No evaluation data.
  - bears_on: H20; P3
- **[inglis_alcock2012]** Inglis, M. and Alcock, L. (2012). Expert and novice approaches to reading mathematical proofs. JRME 43(4) <https://mjinglis.github.io/files/JRME_EyeMovements.pdf> — *read:* read in part (abstract, method, judgement results, limitations); *kind:* observation; *population:* undergraduates (18 first-year mathematics, Loughborough) and mathematicians (12 research-active, Loughborough)
  - design: Eye-tracking comparison; validity judgements on 6 purported proofs.
  - learning_measured: no
  - findings_with_quotes: - Proofs with clear errors (P1, P4, P6): all 12 mathematicians judged them invalid; undergraduates split 9/9, 11/7, 8/10 (valid/invalid).
- Mathematicians split on P2 (7 valid / 5 invalid), P3 (5/7), P5 (6/6).
- Authors: 'it may be premature to attempt to design instruction based on these findings if the primary aim is to improve students' proof comprehension skills'.
  - limits: Short proofs; one university.
  - bears_on: P4 (a stored validity key needs review); H1(iii)
- **[sommerhoff2016]** Sommerhoff, Ufer, Kollar (2016). Proof validation aspects and cognitive student prerequisites in undergraduate mathematics. PME40, vol. 4, 219–226 <https://opus.bibliothek.uni-augsburg.de/opus4/frontdoor/deliver/index/docId/45507/file/45507.pdf> — *read:* read in part (abstract, method, results); *kind:* observation; *population:* undergraduates: 66 mathematics university students (affiliations LMU Munich and Augsburg)
  - design: Validity judgements on 4 purported proofs per proposition (one correct; errors in proof scheme, structure or logical chain); delayed second set 2 days later.
  - learning_measured: no
  - findings_with_quotes: - Overall 'significantly greater than chance (t(259) = 3.29, p < 0.001)'.
- Correct proof judged correct 81.8%; inductive-scheme proof judged wrong 86.4%.
- Logical-chain error 45.5%; structure error 22.7% ('significantly below chance').
- Correct reasons: 75.5% best case down to 29.4% for structure errors (percentages of the explanations given).
  - limits: Conference paper; small sample.
  - bears_on: H1(iii); measurement limits of key-marked validity items
- **[selden2003]** Selden, A. and Selden, J. (2003). Validations of proofs considered as texts: can undergraduates tell whether an argument proves a theorem? JRME 34(1) 4–36 <https://philarchive.org/rec/SELVOP-2> — *read:* search snippet only; known also from Inglis & Alcock 2012's account; *kind:* observation; *population:* undergraduates (8)
  - findings_with_quotes: Per Inglis & Alcock: 'the 8 undergraduate students in their study performed no better than chance' on four purported number-theory proofs.
  - limits: Not read.
- **[weber2008]** Weber, K. (2008). How do mathematicians determine if an argument is a valid proof? JRME 39(4) <https://sites.math.rutgers.edu/~jpmejia/files/Weber_(2008JRME).pdf> — *read:* abstract only (author copy downloaded; only the abstract read); *kind:* observation; *population:* mathematicians (8)
  - findings_with_quotes: - Abstract: modes include 'formal reasoning and the construction of rigorous proofs, informal deductive reasoning, and example-based reasoning'.
- Per Inglis & Alcock: uniform agreement on only two of Selden & Selden's four proofs.
  - bears_on: P4
- **[weber2010]** Weber, K. (2010). Mathematics Majors' Perceptions of Conviction, Validity, and Proof. Mathematical Thinking and Learning 12 (doi 10.1080/10986065.2010.495468) <> — *read:* abstract only; *kind:* observation; *population:* undergraduates: 28 mathematics majors after a transition-to-proof course
  - findings_with_quotes: Participants 'often judged invalid deductive arguments to be convincing proofs because they did not recognize their logical flaws'.
- **[alcock_weber2005]** Alcock, L. and Weber, K. (2005). Proof validation in real analysis: Inferring and checking warrants. JMB 24 (doi 10.1016/j.jmathb.2005.03.003) <> — *read:* known only from another source's account (Gamage 2026, arXiv 2609.18957; Hodds et al. 2014 introduction); *kind:* observation; *population:* undergraduates (real analysis; size from memory, not checked)
  - findings_with_quotes: - Per Gamage: 'checking whether each line is true is not enough'.
- Per Hodds et al.: students 'accept logically invalid deductions'.
- **[powers2010]** Powers, Craviotto, Grassl (2010). Impact of proof validation on proof writing in abstract algebra. IJMEST 41(4) 501–514 (doi 10.1080/00207390903564603) <https://doi.org/10.1080/00207390903564603> — *read:* abstract only; *kind:* controlled study; *population:* undergraduates (abstract algebra)
  - design: Quasi-experiment: two intact sections of abstract algebra, one with a weekly proof-validation activity, one control. Not randomised; n not seen.
  - learning_measured: yes per abstract (final-exam proof-writing items)
  - delay_and_transfer: End of course; proof writing on exam items (production).
  - findings_with_quotes: 'the validation group significantly outscored the control group on items involving proof writing on the final exam.'
  - limits: Non-random; instructor and section confounds unknown; full text unread.
  - bears_on: form 3 teaching evidence; H1(iii)
- **[gamage2026]** Gamage, C. M. (2026). Scaffold–Write–Debug: A Three-Stage Approach to Proof Writing in Introductory Real Analysis. arXiv 2609.18957 <https://arxiv.org/pdf/2609.18957> — *read:* read in part (abstract, sections 2.4 and 5); *kind:* expert testimony; *population:* undergraduates (introductory real analysis)
  - learning_measured: no
  - findings_with_quotes: A practitioner report; its surveys 'should not be interpreted as showing' an effect.
- **[mejiaramos2012]** Mejia-Ramos, Fuller, Weber, Rhoads, Samkoff (2012). An assessment model for proof comprehension in undergraduate mathematics. ESM 79(1) 3–18 <https://sites.math.rutgers.edu/~jpmejia/files/Mejia%20et%20al%20(2012).pdf> — *read:* read in part (abstract, sections 1, 3, 4.2.3, 5); *kind:* expert testimony; *population:* mathematicians (9 interviewed); no student data
  - design: Conceptual model built from Yang & Lin, the literature, and interviews with 9 mathematicians.
  - learning_measured: no
  - findings_with_quotes: - Local item types: meaning of terms and statements; logical status and proof framework; justification of claims.
- Holistic item types: summarising via high-level ideas; modular structure; 'Transferring the general ideas or methods to another context'; illustrating with examples.
- Mathematicians interviewed: 'you steal good ideas out of good proofs'.
- The method item comes in two forms: 'Transfer the method' (write a proof) and 'Identify the method' (MC).
  - bears_on: H1(i)(ii); H3 (techniques); P5
- **[mejiaramos2017]** Mejia-Ramos, Lew, de la Torre, Weber (2017). Developing and validating proof comprehension tests in undergraduate mathematics. Research in Mathematics Education 19(2) 130–146 <https://doi.org/10.1080/14794802.2017.1325776> — *read:* abstract only; process known from Bickerton & Sangwin's account and reliability from Davies et al. 2020; *kind:* observation; *population:* undergraduates (US; about 200 per Bickerton & Sangwin)
  - findings_with_quotes: - 'short, multiple-choice, reliable tests' for three proofs.
- Per Davies et al.: 'all Cronbach's α's > .7'.
- Whether scores were related to proof production is unknown (unread).
- **[davies2020]** Davies, Alcock, Jones (2020). Comparative judgement, proof summaries and proof comprehension. ESM (doi 10.1007/s10649-020-09984-x) <https://discovery.ucl.ac.uk/id/eprint/10118849/1/Davies2020_Article_ComparativeJudgementProofSumma.pdf> — *read:* read in part (abstract, sections 2, 3.2–3.3, 4.1–4.2); *kind:* observation; *population:* undergraduates: 143 first- and second-year students, compulsory introductory real analysis course, UK
  - design: Correlational. In a week-8 lecture, students took the Mejia-Ramos 2017 12-item MC test on the uncountability of (0,1) and wrote a summary of the proof; summaries were scored by comparative judgement.
  - learning_measured: no
  - findings_with_quotes: - MC score 'significantly above chance but nevertheless low, M = 4.19' of 12.
- 'Cronbach's α = .53, in contrast to ... (all α's > .7)' in the USA.
- 7-item MC with final course score: 'r = .55, p < .001'.
- MC with comparative-judgement summary scores: r = .28.
- 'multiple-choice tests work better for some aspects of proof comprehension than for others'.
  - limits: Course score mixes coursework and exam, so it is not a pure proof-writing measure; one cohort.
  - bears_on: H22 (confidence of a key-marked measure); form 2
- **[neuhaus2025]** Neuhaus, Sommerhoff, Rach, Ufer (2025). Proof Comprehension, Proof Validation, & Proof Construction: All the same or Different Skills? IJSME (doi 10.1007/s10763-025-10621-3) <https://link.springer.com/content/pdf/10.1007/s10763-025-10621-3.pdf> — *read:* abstract only; *kind:* observation; *population:* undergraduates: 153 mathematics students
  - findings_with_quotes: Best-fitting SEM has two dimensions: 'a skill for proof construction and a combined second skill for proof comprehension and validation'; 'While both skills are highly related, data still suggests that they should be conceived as separate skills.'
  - bears_on: what MC comprehension and validation items can say about production
- **[lew2020generic]** Lew, Weber, Mejia-Ramos (2020). Do Generic Proofs Improve Proof Comprehension? (doi 10.29275/jerm.2020.08.sp.1.229) <> — *read:* abstract only; *kind:* controlled study; *population:* undergraduates
  - learning_measured: comprehension (per abstract)
  - findings_with_quotes: 'in a randomized controlled experiment, students did not learn more from reading a generic proof than a traditional proof.'
  - bears_on: null result for a presentation scaffold
- **[hodds2014]** Hodds, Alcock, Inglis (2014). Self-Explanation Training Improves Proof Comprehension. JRME 45(1) (pages given as 62–101 or 98–137 in different sources) <https://mjinglis.github.io/files/JRME_SelfExpl_Paper.pdf> — *read:* read in part (author manuscript: abstract, introduction, measures, method and results of Exps 1–3, discussion, appendix items; theoretical-background middle skimmed); *kind:* controlled study; *population:* undergraduates: mathematics students at Loughborough (Exp 1 years 1–3; Exp 3 first-year calculus course)
  - design: - Exp 1: RCT n=76, lab; ~20-minute self-explanation slides vs a history-of-triangles control. 14-item comprehension test, mostly open response, scored 1–3 per item by blind graders, proof visible.
- Exp 2: RCT n=32 (28 analysed), eye-tracking, 10-item MC tests.
- Exp 3: classroom, n=107 (54/53) allocated by odd/even student ID; 15-minute booklet vs time-management booklet. MC tests immediately (Proof B) and 20 days later (Proof A).
  - learning_measured: yes: comprehension of a newly read proof (not proof writing)
  - delay_and_transfer: Exp 3 delayed 20 days on a different proof. Proof production not measured, although Exp 1 item 1 asks for the analogous M for primes 6k+5.
  - findings_with_quotes: - Exp 1: 18.2 vs 14.2, F(1,76)=13.3, p<.001, 'd = 0.950'; explanations 11.5 vs 5.8 (d=1.017).
- Exp 2: F(1,27)=8.85, p=.006; more between-line saccades.
- Exp 3: F(1,105)=6.024, p=.016; 'd = 0.410 at post-test and d = 0.350 at delayed post-test'; split-half reliability .637 and .694.
- Authors: 'it is unclear whether the training led the students in Experiment 3 to change their study strategies'.
  - limits: - Single lab; no independent replication identified (1 search plus a scan of 185 citing works by title).
- Short proofs; comprehension tests only.
  - bears_on: learner-run form; H1(ii); H19; P3
- **[roy2017]** Roy, Inglis, Alcock (2017). Multimedia resources designed to support learning from written proofs: an eye-movement study. ESM (doi 10.1007/s10649-017-9754-7) <https://doi.org/10.1007/s10649-017-9754-7> — *read:* abstract only; *kind:* controlled study; *population:* undergraduates
  - learning_measured: comprehension, immediate and delayed (per abstract)
  - findings_with_quotes: 'the groups performed similarly at immediate test, but the e-Proof group exhibited poorer retention.'
  - bears_on: warning against heavy built-in scaffolding

### Unread important
- Poulsen et al. 2024, 'Disentangling the Learning Gains from Reading a Book Chapter and Completing Proof Blocks Problems' (SIGCSE 2024): https://doi.org/10.1145/3626252.3630831 . The only design isolating Proof Blocks from reading; ACM returned an HTML page.
- Poulsen 2023 PhD dissertation, 'Proof Blocks: autogradable scaffolding activities for learning to write proofs' (IDEALS hdl 2142/121414): https://www.ideals.illinois.edu/items/128611 (403)
- Powers, Craviotto, Grassl 2010, 'Impact of proof validation on proof writing in abstract algebra', IJMEST 41(4): https://doi.org/10.1080/00207390903564603 . The only learning study of validation practice found.
- Mejia-Ramos, Lew, de la Torre, Weber 2017, 'Developing and validating proof comprehension tests', Research in Mathematics Education 19(2): https://doi.org/10.1080/14794802.2017.1325776
- Neuhaus, Sommerhoff, Rach, Ufer 2025, IJSME: https://link.springer.com/content/pdf/10.1007/s10763-025-10621-3.pdf (Springer returned an HTML challenge page)
- Selden & Selden 2003, JRME 34(1): https://philarchive.org/archive/SELVOP-2
- Alcock & Weber 2005, JMB: https://doi.org/10.1016/j.jmathb.2005.03.003
- Roy, Inglis, Alcock 2017, ESM (e-Proofs worse retention): https://doi.org/10.1007/s10649-017-9754-7
- Durham paper on STACK Parsons proofs in first-year analysis: https://durham-repository.worktribe.com/OutputFile/2736956
- Mejia-Ramos, Weber, Lew, de la Torre, Ma 2025, 'Student Performance on Proof Comprehension Tests in Transition-to-Proof Courses': https://doi.org/10.1007/978-3-031-85004-2_7
- Amman 2025, 'Incorporating Self-Explanation in Undergraduate Proof-Based Courses' (possible follow-up to Hodds): https://doi.org/10.1007/978-3-031-85004-2_9
- Lew, Weber, Mejia-Ramos 2020, 'Do Generic Proofs Improve Proof Comprehension?': https://doi.org/10.29275/jerm.2020.08.sp.1.229

### Refused or failed
- ACM DL PDF https://dl.acm.org/doi/pdf/10.1145/3626252.3630831: returned an HTML challenge page, not a PDF.
- IDEALS https://www.ideals.illinois.edu/items/128611: HTTP 403 from the origin server (awselb), not from the proxy.
- Guessed author-site paths sethpoulsen.github.io/papers/poulsen2024disentangling.pdf and similar: HTML 404 pages.
- Springer PDF and article page for 10.1007/s10763-025-10621-3: HTML challenge page.
- PhilArchive https://philarchive.org/archive/SELVOP-2: returned HTML, not a PDF.
- Durham repository https://durham-repository.worktribe.com/OutputFile/2736956: returned HTML, not a PDF.
- aaas-iuse.org resource page on proof comprehension tests: 404 'Forbidden'.
- No WebSearch call was refused. 11 standard searches were used.

Searches used: 11


## Strand: format

**Summary.** For prose facts and concepts studied by undergraduates, practising by choosing (multiple choice, MC) and practising by producing (short answer, SA) both give large retention gains at about a week against no practice. In Smith & Karpicke 2014, MC against no practice gave d = 1.24, and differences between the formats were near zero in three of four experiments. SA comes out ahead in two situations: when the correct answer is shown and initial success in the two formats is roughly equal, and in a no-feedback university lecture study where MC gave no testing effect at all. MC comes out ahead when there is no feedback and SA success is low. So "producing teaches better" holds only under conditions (moderate confidence, verbal material only). Wrong options do harm when no correct answer is shown: learners reproduce lures they chose (65% immediately, 36% after a week), and the harm grows with more options and weaker prior knowledge. Showing the correct answer, after each item or at the end of the test, cuts lure intrusions to baseline, but rereading the text does not (high confidence for prose facts). Practice testing transfers moderately against re-exposure (d = 0.40). The initial format was not a significant moderator, transfer to worked-example problem solving was about zero, and the predicted transfer was null once publication bias was adjusted and no favourable moderator was present. As measures, choosing scores run higher than producing, and in algebra the gap is larger for inverse processes because options can be checked by the direct method (abstract only). Wrong options built from interviews describe how common misconceptions are across a population. That a single learner's chosen wrong option reliably shows that learner's false belief has not been shown, and one physics study argues against it (low confidence). Nothing read concerns proofs, proof-level mathematics, techniques, or self-directed adults. True/false and select-all formats are not covered by any source read.

### Answers

- **Q:** Does practising by choosing teach as well as practising by producing, and for what material?
  **A:** On average roughly yes, for prose facts and concepts with undergraduates, when the correct answer is shown after each attempt. Format differences were near zero in 3 of 4 Smith & Karpicke experiments; Karpicke reports an overall SA-vs-MC d = 0.07. Repeated quizzing in McDaniel 2012 also showed no difference. SA comes out ahead when initial success is roughly equated and the correct answer is shown (Smith & Karpicke Exp 4; Kang Exp 2). It also comes out ahead in some classroom studies (McDaniel 2007 and Butler & Roediger 2007, both second-hand) and in one no-feedback lecture study where MC gave no testing effect (Greving & Richter). MC comes out ahead without feedback when SA success is low (Kang Exp 1; Little 2012, second-hand). No study used proofs, techniques or worked mathematics. The evidence bears on H1(i) only for verbal facts. *(confidence: moderate for prose facts with undergraduates; none for proof-level mathematics or self-directed adults; basis: Smith & Karpicke 2014 (read in full); Kang 2007, McDaniel 2012, Greving & Richter 2018, van Wijk 2024 (read in part); Karpicke 2025 for second-hand accounts)*
- **Q:** Does it transfer?
  **A:** Practice testing transfers moderately against re-exposure (d = 0.40), most across test formats and to application and inference questions. Whether the initial test was MC was not a significant moderator. Transfer to worked-example problem solving was about zero (d = 0.045). After the publication-bias adjustment, predicted transfer was null when no favourable moderator was present. Within a passage, MC with plausible wrong options improved recall of related untested facts (Little & Bjork 2015). On inference questions Smith & Karpicke found no SA advantage, and MC was ahead in Exp 3. No study measured transfer to writing a proof or solving a new mathematics problem, so H3 and H18 are untested here. *(confidence: moderate that format does not change transfer for verbal material; low for mathematics; basis: Pan & Rickard 2018 (read in part); Smith & Karpicke 2014; Little & Bjork 2015)*
- **Q:** When do wrong options harm?
  **A:** Wrong options harm when no correct answer is shown. A learner who picks a lure tends to reproduce it: 65% of MC errors reappeared on an immediate recall test and 36% after one week (Fazio 2010), and the endorsement rate was .65 on a final MC test after 3 days (Kang Exp 1). The harm grows with more options and with weak prior knowledge, and it persists at least a week. Showing the correct answer, after each item or at the end of the test, brings intrusions to the no-test baseline (Butler & Roediger 2008; .65 to .30 in Kang). Restudying the text is not enough (Smith & Karpicke Exp 3: 22% vs 8% lure intrusions). Plausible lures were not intruded more than implausible ones (Little & Bjork 2015). All of this concerns prose facts; nothing tested false mathematical statements. For a stored-key form under P3, the platform should show the correct answer after every attempt. *(confidence: high for prose facts with undergraduates; untested for mathematics; basis: Fazio 2010, Butler & Roediger 2008, Kang 2007, Smith & Karpicke 2014, Little & Bjork 2015 (read))*
- **Q:** Can wrong options diagnose a false belief reliably?
  **A:** Not shown for a single learner. Distractors built from interviews describe how common conceptions are across a population (Sadler 1998, cross-sectional data on school pupils). On four FCI items given as open questions to undergraduates, correct rates matched MC within 5%. But the options changed which wrong answers appeared and missed common wrong ideas, and the authors conclude that wrong-answer analysis 'may not be an effective way' to find deficient understanding (Rebello & Zollman 2004). Ordered multiple-choice (Briggs 2006) was not read. For H22, one distractor choice should count only as weak evidence of a belief; asserting a false belief needs several consistent items or a produced answer. That plausible wrong options exercise H1(iii), telling a result apart from its near neighbours, is an inference, not a finding. *(confidence: low; basis: Sadler 1998 and Rebello & Zollman 2004 (read in part); Briggs 2006 (search snippet only))*
- **Q:** What can choosing measure, as against producing?
  **A:** Choosing scores run higher than producing for the same content: in Smith & Karpicke Exp 4, initial MC .83 vs SA .72; in van Wijk, final-test MCQ 61.0% vs VSAQ 47.2%. In algebra the gap is larger for inverse processes such as factorising, because a chooser can check each option by the direct method (Sangwin & Jones 2017, abstract only). The counter-case is the FCI, where correct rates matched within 5% (Rebello & Zollman). A stored-key MC item can confirm recognition or verification. It cannot show that the learner can perform a technique in its hard direction (H3) or produce a statement or proof (H1(i)). *(confidence: moderate; basis: Smith & Karpicke 2014, van Wijk 2024, Rebello & Zollman 2004 (read); Sangwin & Jones 2017 (abstract only))*

### Forms

- **Single-best-answer multiple choice with a stored key (machine-marked, no judge)** — can: Recognition of a correct fact or statement among alternatives. Discrimination from the near neighbours offered as options, if the lures are plausible (H1(iii)). Scores run higher than produced answers. | cannot: Producing a statement, a proof or the inverse direction of a technique, since learners can verify the options instead (Sangwin & Jones, abstract). A single learner's misconception cannot be read reliably from a wrong-answer pattern (Rebello & Zollman). | teaching: Large gain against no practice (Smith & Karpicke d = 1.24) and similar to short answer on average when the correct answer is shown. A null in one no-feedback lecture study (Greving & Richter). Lures are learned and persist about a week without feedback (Fazio; Kang); correct-answer feedback cancels this (Butler & Roediger). Plausible lures help related facts (Little & Bjork). All prose, mostly undergraduates; no mathematics.
- **Short answer or very short answer, marked by a stored key or string match (machine-marked when the answer is short)** — can: Recall and production of a short answer. Scores are lower than MC on the same content and probably closer to unaided ability. | cannot: Whole arguments or proofs. Partial credit needed hand marking in Smith & Karpicke. | teaching: Equal to MC on average. Better when initial success is adequate and the correct answer is shown (Smith & Karpicke Exp 4; Kang Exp 2; Greving & Richter for high-retrievability items only). Low initial success blunts it (van Wijk: no difference; Rowland, second-hand).
- **Hybrid: attempt the answer first, then choose (machine-marked on the choice)** — can: The choice gives a stored-key score. The produced attempt can be logged without judging. | cannot: Whether the produced attempt was correct, unless it is marked. | teaching: Smith & Karpicke Exp 4: hybrid .63 > MC .50 on the final SA test. In Exps 1-2 there was no gain over SA or MC. One lab paper, prose only.
- **Distractor-driven or ordered multiple choice (machine-marked; options mapped to misconceptions or levels)** — can: How common conceptions are, and their order, across a population (Sadler 1998). | cannot: A single learner's false belief, reliably (Rebello & Zollman 2004). The options must come from interviews or open answers, and they shift which wrong answers appear. | teaching: None read.
- **True/false and select-all (machine-marked)** — can: No source read. | cannot: No source read. | teaching: None read. This is a gap; the lure findings suggest, by inference only, that a false statement shown without the correct answer afterwards may be learned.

### Studies

- **[smith_karpicke_2014]** Smith, M. A. & Karpicke, J. D. (2014). Retrieval practice with short-answer, multiple-choice, and hybrid tests. Memory 22(7), 784-802. doi:10.1080/09658211.2013.831454 <https://learninglab.psych.purdue.edu/downloads/2014/2014_Smith_Karpicke_Memory.pdf> — *read:* read in full (all text; tables partly garbled in extraction because minus signs were lost, so Table 10 is not quoted); *kind:* controlled study (4 randomised between-subjects experiments); *population:* undergraduates (Purdue psychology subject pool), N = 372 (80/100/48/144); prose texts (Venice, Galileo, First Crusade, KGB; TOEFL passages in Exp 4), not mathematics
  - design: Conditions: MC (5 options), SA, hybrid-massed and hybrid-spaced (SA then MC on the same question), and a study-only control. Feedback was the correct answer in a sentence in Exps 1, 2 and 4; Exp 3 used restudy of the text instead.
  - learning_measured: Yes. Final SA test 1 week later (Exp 4 also MC), with verbatim and inference questions.
  - delay_and_transfer: 1-week delay. Inference questions within the same text are near transfer. No production of mathematics.
  - findings_with_quotes: Exp 1: 'There was no main effect of retrieval format'. Exps 1-2 pooled (36 per cell): 'Even with 36 subjects in each condition there were still no differences in final performance.' Against no practice, MC gave d = 1.24 and SA d = 1.31 overall (Table 9). Exp 3 (restudy as feedback): MC beat SA on inference questions (p = .05), and lure intrusions were 22% for MC vs 8% for SA. Exp 4 (initial success nearly equated, MC .83 vs SA .72): on the final SA test hybrid .63 > MC .50, and SA .59 vs MC was marginal (p = .07); no format difference on the final MC test. Authors: 'not all forms of feedback are sufficient to avoid the negative consequences of multiple-choice testing. Instead, direct feedback in the form of the correct answer is likely necessary.'
  - limits: Prose only. Lab setting, single session. The hybrid's gain over SA appeared in Exp 4 only. Material concerns statements and facts, not proofs or techniques.
  - bears_on: H1(i) fluency only at the level of verbal facts; P3 (stored-key MC needs no live AI)
- **[kang_2007]** Kang, S. H. K., McDermott, K. B. & Roediger, H. L. (2007). Test format and corrective feedback modify the effect of testing on long-term retention. European Journal of Cognitive Psychology 19(4-5), 528-558. doi:10.1080/09541440601056620 <https://www.gwern.net/docs/spaced-repetition/2007-kang.pdf> — *read:* read in part (abstract, Exp 1 method and lure analysis, Exp 2 results, combined feedback analysis, general discussion); *kind:* controlled study; *population:* undergraduates (Washington University), n = 48 (Exp 1) and n = 55 (Exp 2); four psychology journal papers
  - design: Within-subjects: initial MC, SA, read-statements or filler. Exp 1 had no feedback; Exp 2 had correct-answer feedback.
  - learning_measured: Yes. Final MC and SA test 3 days later.
  - delay_and_transfer: 3-day delay. No transfer measure.
  - findings_with_quotes: Without feedback, 'having had an intervening MC test led to better performance than an intervening SA test'. With feedback, 'having had an intervening SA test led to the best performance on the final test'. Feedback helped SA (d = 0.40) but not MC (p = .29). After an initial MC error, the same lure was endorsed or produced at .65 on the final MC test and .11 on the final SA test without feedback, and .30 and .03 with feedback.
  - limits: Prose facts, small n, short delay.
  - bears_on: P3; the case for always showing the correct answer
- **[butler_roediger_2008]** Butler, A. C. & Roediger, H. L. (2008). Feedback enhances the positive effects and reduces the negative effects of multiple-choice testing. Memory & Cognition 36(3), 604-616. doi:10.3758/MC.36.3.604 <https://mrbartonmaths.com/resourcesnew/8.%20Research/Formative%20Assessment/Feedback%20enhances%20the%20positive%20effects%20and%20reduces.pdf> — *read:* read in part (abstract, introduction, method, results; discussion not read); *kind:* controlled study (within-subjects); *population:* undergraduates (Washington University psychology), n = 72; prose passages
  - design: MC with 2, 4 or 6 options. Feedback none, immediate (after each item) or delayed (after the whole test, same session). Amount of prior study varied.
  - learning_measured: Yes. Cued recall 1 week later.
  - delay_and_transfer: 1 week. No transfer measure.
  - findings_with_quotes: 'delayed feedback led to a higher proportion of correct responses than did immediate feedback [... d = .56] and immediate feedback was higher than no feedback [... d = .69]'. Lure intrusions were higher with no feedback than with immediate (d = .65) or delayed feedback (d = .81). 'Feedback on the multiple-choice test reduced lure intrusions to this baseline level.' More options raised intrusions (linear trend).
  - limits: 'Delayed' means the end of the test, not days later. Facts only.
  - bears_on: P3; feedback timing for stored-key items
- **[fazio_2010]** Fazio, L. K., Agarwal, P. K., Marsh, E. J. & Roediger, H. L. (2010). Memorial consequences of multiple-choice testing on immediate and delayed tests. Memory & Cognition 38(4), 407-418. doi:10.3758/MC.38.4.407 <https://pmc.ncbi.nlm.nih.gov/articles/PMC4094137/> — *read:* read in part (abstract, introduction, participants, lure-intrusion results, general discussion); *kind:* controlled study (within-subjects); *population:* undergraduates (Washington University), n = 72; 36 nonfiction passages, some read and some not
  - design: MC with 0, 2, 4 or 6 options and no feedback; cued recall immediately and 1 week later.
  - learning_measured: Yes (retention of facts).
  - delay_and_transfer: Immediate and 1 week. No transfer measure.
  - findings_with_quotes: Lure production rose from .16 (not tested) to .30 (six options) on the immediate test, and from .18 to .22 on the delayed test, still significant. 'Sixty-five percent of the initial multiple-choice errors led to lure intrusions on the immediate cued recall test, whereas only 36% ... after one week'. 'At a delay of one week the positive testing effect still outweighs the negative'.
  - limits: No feedback condition. Facts only.
  - bears_on: P3; H23 (an MC error without feedback can plant a durable wrong belief)
- **[little_bjork_2015]** Little, J. L. & Bjork, E. L. (2015). Optimizing multiple-choice tests as tools for learning. Memory & Cognition 43 (pages from memory, not checked). doi:10.3758/s13421-014-0452-8 <https://bjorklab.psych.ucla.edu/wp-content/uploads/sites/13/2017/01/LittleBjorkMC2014.pdf> — *read:* read in part (abstract, introduction including its account of Little et al. 2012, Exp 1 design, limits paragraph); *kind:* controlled study (within-subjects); *population:* undergraduates (UCLA psychology), Exp 1 n = 28; prose passages
  - design: MC with competitive (plausible) vs non-competitive wrong options. One experiment with feedback, one without. Exp 1 had a 4-minute filled interval.
  - learning_measured: Retention at a very short delay, plus untested related questions.
  - delay_and_transfer: Minutes. Near transfer to related facts in the same passage.
  - findings_with_quotes: 'enhanced performance on a later cued-recall test for previously nontested questions when their answers had previously appeared as competitive incorrect alternatives ... but not when they had previously appeared as noncompetitive alternatives'. 'competitive alternatives were not more likely than noncompetitive alternatives to be intruded as incorrect responses'.
  - limits: Very short delay. No time-on-task control (authors' note). Facts only.
  - bears_on: H1(iii) (discriminating near neighbours) by inference; plausible wrong options exercise discrimination
- **[little_2012]** Little, J. L., Bjork, E. L., Bjork, R. A. & Angello, G. (2012). Multiple-choice tests exonerated, at least of some charges: fostering test-induced learning and avoiding test-induced forgetting. Psychological Science 23(11), 1337-1344. doi:10.1177/0956797612443370 <https://www.psychologicalscience.org/journals/psychological-science/0956797612443370/> — *read:* known only from another source's account (Little & Bjork 2015 introduction; Karpicke 2025 review); *kind:* controlled study (as reported); *population:* not verified; prose passages per the secondary accounts
  - findings_with_quotes: As reported by Little & Bjork 2015: without feedback, an initial MC test beat initial cued recall on later recall of both tested and related untested questions. As reported by Karpicke 2025: with feedback there was 'a slight advantage of initial short-answer testing over initial multiple-choice testing'.
  - limits: Not read; numbers unverified.
- **[greving_richter_2018]** Greving, S. & Richter, T. (2018). Examining the testing effect in university teaching: retrievability and question format matter. Frontiers in Psychology 9:2412. doi:10.3389/fpsyg.2018.02412 <https://pmc.ncbi.nlm.nih.gov/articles/PMC6288371/> — *read:* read in part (abstract, introduction on meta-analyses, method, results for both formats, discussion); *kind:* controlled study (field experiment, random assignment within lecture sessions); *population:* undergraduates in an introductory cognitive psychology lecture, N = 92
  - design: The last 10 minutes of each lecture went to SA questions, MC questions or reading summary statements. No feedback.
  - learning_measured: Yes. Unannounced criterial tests with alternate wordings.
  - delay_and_transfer: 1, 12 and 23 weeks. Rephrased questions. No transfer to problem solving.
  - findings_with_quotes: SA: testing effect beta = 0.44, p = .033 (one-tailed), only for items with high retrievability. MC: 'No effect of testing vs. restudying emerged.' Abstract: 'short-answer testing but not multiple-choice testing may benefit learning in higher education contexts'. The authors also warn: 'drawing conclusions that multiple-choice questions are generally unsuitable for eliciting a testing effect would be premature.'
  - limits: No feedback. Single brief exposure. Easy MC items. Voluntary attendance.
  - bears_on: Null result against MC-as-teaching when no feedback is given
- **[vanwijk_2024]** van Wijk, E. V., de Jonge, M., van Blankenstein, F. M., Janse, R. J. et al. (2024). The battle of question formats: a comparative study of retrieval practice using very short answer questions and multiple choice questions. BMC Medical Education 24:1547. doi:10.1186/s12909-024-06538-0 <https://pmc.ncbi.nlm.nih.gov/articles/PMC11684041/> — *read:* read in part (abstract, design, participants, main ANOVA); *kind:* controlled study (randomised, counterbalanced within-subjects); *population:* other: bachelor and master students (mostly medical) in an extracurricular lifestyle-medicine course, n = 45
  - design: Weekly practice tests in VSAQ vs MCQ format, no feedback. Final test in both formats.
  - learning_measured: Yes (retention).
  - delay_and_transfer: 3 to 6 weeks. No transfer measure.
  - findings_with_quotes: Practice format: 'no significant main effect' (F = 3.23, p = .08). MCQ-practised 57.1% vs VSAQ-practised 51.2%. Final-test format: MCQ 61.0% vs VSAQ 47.2%.
  - limits: No feedback. Small n. Medical facts.
  - bears_on: Measurement: the same content scores higher when chosen
- **[mcdaniel_2012]** McDaniel, M. A., Wildman, K. M. & Anderson, J. L. (2012). Using quizzes to enhance summative-assessment performance in a web-based class: an experimental study. Journal of Applied Research in Memory and Cognition 1, 18-26 (doi from memory, not checked: 10.1016/j.jarmac.2011.10.001) <https://www.gwern.net/docs/spaced-repetition/2012-mcdaniel.pdf> — *read:* read in part (abstract, Exp 1 method and results, Exp 2 unit-exam results, general discussion); *kind:* controlled study (within-subjects, items counterbalanced, real course); *population:* undergraduates in an online Brain and Behavior course, n = 16 (Exp 1) and n = 27 (Exp 2)
  - design: Repeated (about 4x), open-book online SA or MC quizzes with feedback, vs reading vs no exposure. MC unit exams.
  - learning_measured: Yes. Course unit exams, with questions identical or related to the quizzes.
  - delay_and_transfer: Days to weeks. Related questions are near transfer.
  - findings_with_quotes: Exp 2, identical questions vs no quiz: SA d = 1.80, MC d = 2.08. Against reading: SA d = 1.00, MC d = 1.23. Exp 1, related questions vs no quiz: SA d = .50, MC d = .52. Authors: 'with repeated quizzing, a multiple-choice format can be as effective as a short-answer format'.
  - limits: Tiny n. Uncontrolled open-book quizzing. Near-ceiling quiz performance.
  - bears_on: H19 (practice inside the platform); P5
- **[pan_rickard_2018]** Pan, S. C. & Rickard, T. C. (2018). Transfer of test-enhanced learning: meta-analytic review and synthesis. Psychological Bulletin 144(7), 710-756. doi:10.1037/bul0000151 <https://sc-pan.github.io/pdf/PR_2018.pdf> — *read:* read in part (abstract, category definitions, test-format moderator analysis, problem-solving category, publication bias); *kind:* meta-analysis of controlled studies; *population:* mixed, mostly undergraduates; 192 effect sizes, 122 experiments, N = 10,382
  - design: Random-effects meta-analysis with PET-PEESE bias checks. Testing vs non-testing re-exposure.
  - learning_measured: Yes, on transfer tests.
  - delay_and_transfer: Transfer across test formats, to application and inference questions, and to problem solving. No proof writing.
  - findings_with_quotes: Overall 'd = 0.40, 95% CI [0.31, 0.50]'. In the test-format category, the candidate moderators 'free recall versus not free recall' and 'multiple-choice versus not multiple-choice' on the initial test were not significant ('only the between- versus within-subjects moderator was significant'). Problem solving: d = 0.29 (p = .10); worked examples d = 0.045 vs medical diagnosis d = 0.59. After bias adjustment: 'when none of the moderators took values that enhanced transfer, the predicted transfer effect was null or negative.'
  - limits: Compares testing with re-exposure, not choosing with producing. The format moderator was tested within one category only. Little mathematics.
  - bears_on: H3 (techniques transfer): weak evidence on worked-example procedures
- **[karpicke_2025]** Karpicke, J. D. (2025). Retrieval-based learning. Chapter 4.21 in an Elsevier reference work (update of the 2017 'Retrieval-based learning: a decade of progress'). <https://learninglab.psych.purdue.edu/downloads/2025/2025_Karpicke_Retrieval_Based_Learning_Review.pdf> — *read:* read in part (sections on SA vs MC questions and on the positive and negative effects of MC); *kind:* expert testimony (narrative review); *population:* reviews undergraduates and school pupils
  - findings_with_quotes: 'Research comparing ... short-answer and multiple-choice questions has produced a decidedly murky picture'. Second-hand accounts in the chapter: Butler & Roediger 2007 (video lectures, 1 month): SA best, MC no better than rereading. McDermott et al. 2014 (7th-grade science): 'no differences between test formats or a slight advantage of multiple-choice'. Marsh et al. 2009 (SAT II): MC increased intrusions. Butler et al. 2007: feedback cut intrusions 'from 20% to roughly 10%'. Agarwal et al. 2021: both formats helped in classrooms. Smith & Karpicke: overall d = 0.07 for SA vs MC.
  - limits: Narrative review; the author is a party to some of the studies.
  - bears_on: Source of the second-hand accounts listed
- **[sadler_1998]** Sadler, P. M. (1998). Psychometric models of student conceptions in science: reconciling qualitative studies and distractor-driven assessment instruments. Journal of Research in Science Teaching 35(3), 265-296. <https://users.nber.org/~sewp/events/2004.05.28/Sadler_PsychometricModels.pdf> — *read:* read in part (abstract, introduction on written tests, discussion, limitations); *kind:* observation (item response modelling of cross-sectional data); *population:* school pupils, grades 8-12, 1,250, introductory astronomy, pre and post
  - design: Item response model fitted to distractor-driven MC items whose wrong options came from interviews.
  - learning_measured: No. Conceptions at population level.
  - delay_and_transfer: Pre and post a course. Not a learning experiment.
  - findings_with_quotes: 'instruction appears to strengthen support for alternative conceptions before this preference eventually declines'. Effective items 'can be created only after exhaustive interviews or through open-ended tests'. Limits in the author's words: 'cross-sectional data', and 'Multiple choice tests based on interview data may do less well at assessing student understanding'.
  - limits: Population-level and cross-sectional. Science, not mathematics.
  - bears_on: H22 (population priors vs individual diagnosis)
- **[rebello_zollman_2004]** Rebello, N. S. & Zollman, D. A. (2004). The effect of distracters on student performance on the Force Concept Inventory. American Journal of Physics 72(1), 116-125. doi:10.1119/1.1629091 <https://web.phys.ksu.edu/papers/2004/rebello-zollman-ajp-1-04.pdf> — *read:* read in part (abstract, introduction, Phase I design and results for Qs I-III, Phase II design, summary and conclusions); *kind:* observation (randomly assigned questionnaire forms, descriptive comparison); *population:* undergraduates in algebra-based introductory physics (mostly premedical), n = 238, first day of class
  - design: Four FCI items, each given as MC or open-ended. Open answers were categorised, then turned into new distractors (Phase II).
  - learning_measured: No. Measurement only.
  - delay_and_transfer: None.
  - findings_with_quotes: 'The percentages of correct responses in the open-ended and multiple-choice formats agree within 5%'. 'a significant percentage of open-ended responses do not correspond to any of the distracters'. 'an analysis of the incorrect responses to FCI questions may not be an effective way to determine which parts of the students' conceptual understanding are deficient'. They report the FCI authors' own caution 'not to read too much into the responses to a single or even a small subset of the FCI questions'.
  - limits: Four items, one population, physics.
  - bears_on: H22 (whether a chosen distractor can enter the profile as a belief)
- **[sangwin_jones_2017]** Sangwin, C. J. & Jones, I. (2017). Asymmetry in student achievement on multiple-choice and constructed-response items in reversible mathematics processes. Educational Studies in Mathematics 94(2), 205-222. doi:10.1007/s10649-016-9725-4 <https://www.research.ed.ac.uk/en/publications/asymmetry-in-student-achievement-on-multiple-choice-and-construct/> — *read:* abstract only (repository page; the PDF was blocked); *kind:* controlled study (as described in the abstract); *population:* not verified from the text
  - design: Online test with equivalent MC and constructed-response items on factor/expand and solve/verify.
  - learning_measured: No. Measurement only.
  - findings_with_quotes: 'Overall scores were higher in the multiple-choice condition ... but this advantage was significantly greater for items concerning the inverse direction of reversible processes'. The hypothesis was that students verify the options 'by the direct method, not by undertaking the actual inverse calculation'.
  - limits: Abstract only. School-level algebra techniques.
  - bears_on: H3 (MC cannot show that a technique can be performed in its hard direction)
- **[adesope_rowland]** Adesope, O. O., Trevisan, D. A. & Sundararajan, N. (2017). Rethinking the use of tests: a meta-analysis of practice testing. Review of Educational Research 87(3), 659-701. doi:10.3102/0034654316689306. Also Rowland, C. A. (2014). The effect of testing versus restudy on retention: a meta-analytic review of the testing effect. Psychological Bulletin 140(6) (pages from memory, not checked). doi:10.1037/a0037559 <> — *read:* known only from another source's account (Greving & Richter 2018), plus search snippets for Adesope; *kind:* meta-analyses (as reported); *population:* mixed
  - findings_with_quotes: As reported by Greving & Richter: 'In the meta-analysis by Adesope et al. (2017), multiple-choice questions elicited stronger testing effects than short-answer questions, whereas Rowland (2014) reported the opposite.' Also: Rowland found 'no testing effect for laboratory experiments with no corrective feedback and retrievability rates of less than or equal to 50%'.
  - limits: Not read. Moderator effect sizes unverified.
- **[briggs_2006]** Briggs, D. C., Alonzo, A. C., Schwab, C. & Wilson, M. (2006). Diagnostic assessment with ordered multiple-choice items. Educational Assessment 11(1). doi:10.1207/s15326977ea1101_2 <> — *read:* search snippet only; *kind:* unknown (not read); *population:* not verified
  - findings_with_quotes: From the snippets: each option is linked to a developmental level of a construct map; reliability compared 'favorably' with traditional MC, according to a later paper's account. Unverified.
  - limits: Not read.
- **[vanderkleij_2015]** Van der Kleij, F. M., Feskens, R. C. W. & Eggen, T. J. H. M. (2015). Effects of feedback in a computer-based learning environment on students' learning outcomes: a meta-analysis. Review of Educational Research 85(4), 475-511. doi:10.3102/0034654314564881 <> — *read:* search snippet only; *kind:* meta-analysis (not read); *population:* not verified
  - findings_with_quotes: From the snippets: 40 studies, 70 effect sizes (range -0.78 to 2.29). Elaborated feedback is reported second-hand to work better than simple right/wrong feedback, especially for higher-order outcomes. Unverified.
  - limits: Not read.

### Unread important
- Little, Bjork, Bjork & Angello 2012, Psychological Science 23:1337-1344, doi:10.1177/0956797612443370. The escholarship and gwern PDF attempts failed.
- Roediger & Marsh 2005, JEP:LMC 31:1155-1159, doi:10.1037/0278-7393.31.5.1155 (original lure study; known here only second-hand)
- Marsh, Roediger, Bjork & Bjork 2007, Psychonomic Bulletin & Review (from memory, not checked)
- McDaniel, Anderson, Derbish & Morrisette 2007, European Journal of Cognitive Psychology 19:494-513, doi:10.1080/09541440701326154 (SA vs MC quizzes in an online course)
- Butler & Roediger 2007, European Journal of Cognitive Psychology (SA vs MC with video lectures, 1-month delay; from memory, not checked)
- Butler 2010, JEP:LMC, doi:10.1037/a0019902 (repeated testing and transfer; closed access)
- McDermott, Agarwal, D'Antonio, Roediger & McDaniel 2014, JEP:Applied, doi:10.1037/xap0000004 (closed access)
- Rowland 2014, Psychological Bulletin, doi:10.1037/a0037559 (format and feedback moderators)
- Adesope, Trevisan & Sundararajan 2017, Review of Educational Research, doi:10.3102/0034654316689306 (format moderator: MC > SA reported second-hand). The WSU PDF link returned a stub.
- Agarwal, Nunes & Blunt 2021, Educational Psychology Review (classroom review of both formats; from memory, not checked)
- Shute 2008, Review of Educational Research, 'Focus on formative feedback' (from memory, not checked). The ETS RR-07-11 URL returned a script page.
- Van der Kleij, Feskens & Eggen 2015, Review of Educational Research, doi:10.3102/0034654314564881
- Butler, Karpicke & Roediger 2007, on delayed vs immediate feedback (from memory, not checked)
- Briggs, Alonzo, Schwab & Wilson 2006, Educational Assessment, doi:10.1207/s15326977ea1101_2 (ordered multiple choice)
- Sangwin & Jones 2017, Educational Studies in Mathematics, doi:10.1007/s10649-016-9725-4. Open-access PDF at https://www.research.ed.ac.uk/files/26806810/Asymmetry_in_student_achievement_on_multiple_choice_and_constructed_response_items_in_reversible_mathematics_processes.pdf was blocked by a Cloudflare challenge. This is the only mathematics-specific measurement source found.
- Hestenes, Wells & Swackhamer 1992 (FCI) and Hestenes & Halloun 1995 'Interpreting the FCI' (from memory, not checked; the caution was known only via Rebello & Zollman)

### Refused or failed
- The escholarship.org PDF of Little et al. 2012 downloaded as an empty file. The gwern.net URLs for Little 2012 and McDaniel 2007 returned HTML, not PDFs.
- education.wsu.edu PDF of Adesope 2017 returned an HTML stub.
- Sangwin & Jones 2017 PDF from Springer, Loughborough dspace and the Edinburgh repository all returned a Cloudflare 'Just a moment' challenge. Only the abstract (Edinburgh page) was read.
- Guessed psychnet.wustl.edu URLs for Butler 2010 and McDermott 2014 were not PDFs. Semantic Scholar lists both as CLOSED, and Rowland 2014, Van der Kleij 2015 and Briggs 2006 as CLOSED too.
- The ets.org URL for Shute RR-07-11 returned a JavaScript page, not the report.
- The NEPC page for Briggs 2006 had no PDF.
- The utwente.nl 'artikel over voordelen mc vragen' PDF is a HuffPost column about Little et al. 2012, not the paper. Not used as evidence.
- No search was refused. 15 standard-mode searches were used.

Searches used: 15


## Strand: perceptual: classification, matching and sorting trials; representation conversion; response time in a mastery rule

**Summary.** I found no controlled study showing that classification, matching or sorting trials transfer to producing proof-level mathematics in adults, or that they track an individual's understanding at that level. That result comes from 14 searches, so it means none was found, not that none exists. Controlled transfer evidence is all about school pupils doing school procedures. Kellman's small early perceptual-learning studies (2010) gave large gains: one had no control group and one had no stated randomisation. The only large randomised trial of these modules (2016 poster, not peer-reviewed) found modest effects (effect sizes .14 to .48, one-year delayed .31 and .21), weakest for fractions, and a possible cost to other curriculum content. In undergraduate chemistry, a randomised study with time equated found that matching trials alone did worse than conventional problems, and helped only when combined with tasks where students build one representation from another and explain it (Rau & Wu 2018). Interleaving reliably helps grade-7 pupils on word problems after a month (d = 0.42 to 1.05). The meta-analytic effect for mathematics is small and varies widely (g = 0.34). A year-long randomised trial in Nigerian primary schools found no effect at the end of the year and harm for higher achievers. Sorting tasks separate experts from novices on average (Schoenfeld & Herrmann 1982 in mathematics; Chi et al. 1981 in physics), but they overlap widely between individuals (Mason & Singh), and free sorts need a human to mark them. The closest leads at proof level are observational studies of translation between representations in transition-to-proof courses, interview studies on judging whether a proof proves a statement, and one non-randomised two-section study (snippet only) in which weekly proof-validation practice raised scores on proof-writing exam items. For response time, no study found randomises an RT part of a mastery rule against an accuracy-only rule. The cleanest test of adding a speed aim with practice held equal (Péladeau et al. 2003; randomised; undergraduates; 5 to 6 months' delay) found no benefit (d = -0.03 on exams, -0.02 on retention). Log-data analyses find that response time on correct answers says little about future performance, except that very fast answers flag guessing. Confidence is moderate overall. It is high that proof-level adult evidence is absent, and low on how any of this applies to self-directed adults: no source studied them.

### Answers

- **Q:** Does controlled evidence show that classification, matching or sorting trials TRANSFER to producing mathematics in adults at proof level?
  **A:** None found in 14 searches. Controlled transfer evidence covers school pupils on school procedures only. Kellman's MultiRep study: matching led to generating graphs and equations, with no delay and no stated randomisation. The large perceptual-learning RCT: effect sizes .14 to .48, one-year delayed .31 and .21, fractions mostly null. For undergraduates the one randomised STEM study (chemistry) found matching trials alone did WORSE than the same time on conventional problems (p=.003). They helped only combined with construct-and-explain tasks. At proof level the only lead is a non-randomised two-section abstract-algebra study, known from a snippet only: weekly proof-validation (classification) practice raised scores on proof-writing exam items. *(confidence: high that no such adult proof-level evidence was found; moderate on direction for school material; basis: KMS2010, MPDK2016, BMGK2014, RW2018, RM2017, PCG2010 (snippet))*
- **Q:** Do sorting or classification tasks TRACK understanding (as a measure)?
  **A:** At group level, yes. Experts sort by deep structure and novices by surface features (Schoenfeld & Herrmann in mathematics, with mathematicians and undergraduates; Chi et al. in physics, known second-hand). Group sorts moved toward the experts' after a problem-solving course, together with written-solution scores (n=11 vs 8, not randomised). At individual level the resolution is poor. Mason & Singh found 'a large overlap' between introductory students and graduate students, and free sorts needed faculty raters. No individual-level validity coefficient against proof writing was found. A closed version (category names given, stored key) is proposed but untested. *(confidence: moderate; basis: SH1982, MS2016, CFG1981 (second-hand), MS2016b)*
- **Q:** Does interleaved practice train choosing a method, and does it hold for undergraduates or proof-level material?
  **A:** For grade-7 pupils on word problems it reliably helps after a 2-week to 1-month delay (d=0.42 to 1.05; cluster RCT d=0.83). The authors note that it confounds method choice with spacing and retrieval and probably takes more time. The meta-analytic effect for mathematics is small and varies widely (g=0.34, I2=77%), and works better in younger samples. A year-long school RCT found no end-of-year effect (0.03 SD) and harm for higher achievers. Undergraduate evidence: Rohrer & Taylor 2007 (volume formulas, 1-week delay) and an introductory physics homework study (abstract only), both positive. No proof-level study found. Practice scores were worse under interleaving while learning was better, so performance on the practice task misleads about learning. *(confidence: moderate-high for school; low for proof level; basis: RDHC2020, RDS2015, RDB2014, RT2007, BR2019, KGLH2023, SP2021)*
- **Q:** Which representation conversions can be machine-marked, and what is known about their value?
  **A:** My inference, not a source's claim: conversions with a formal target can be machine-marked. Function representations: choose, or compute and compare. Set notation to set relation: check equivalence. English to first-order logic: check logical equivalence against a key; the Grade Grinder does this at scale (snippet). Diagram production and explanations of a connection need judging or constrained input, since diagram answers are many-to-one (Dawkins et al.). Teaching value: construct-and-explain conversion plus matching beat either alone (chemistry undergraduates; school fractions via Rau & Matthews). Matching alone can hurt. At proof level, conversion difficulty is documented only by observation: under 60% of transition-to-proof answers fully consistent; 5 to 8.5% success unpacking statements into predicate calculus (Selden & Selden, snippet). No learning-gain study at proof level was found. *(confidence: moderate; basis: RW2018, RM2017, DRBG, GG (snippet), SS1995 (snippet), A2006/D2006 (frameworks))*
- **Q:** Should response time be part of a mastery rule?
  **A:** No study found randomises an RT part of a mastery criterion against an accuracy-only criterion and measures delayed learning. In the Kellman-lab mastery studies the RT criterion is the same in every arm. The one RT-vs-no-RT adaptive comparison (ARTS vs Atkinson, 2011) is confounded by different stopping rules, and the 2016 paper says ARTS 'was not directly compared with adaptive systems'. The adaptive gains are in trials saved, while raw accuracy gains are equal or favour the non-adaptive arm. The cleanest randomised test of adding a speed aim with practice held equal (undergraduates, 5-6 months' delay, application exam problems) found no benefit (d=-0.03 and -0.02). Log data show RT on correct answers carries little information about the next answer. Very fast answers flag guessing, which is a useful use of RT. Adding RT changes who is declared master a great deal, and nobody has shown which declaration is more valid. A review of rate-building found 'sparse empirical evidence' for its claims about retention and generalisation. A mastery rule that penalises confusing near neighbours (d') saved trials without loss in one randomised study; it kept the RT criterion in both arms. *(confidence: moderate that speed is not supported as a mastery gate for durable adult learning; low overall because the direct test has not been run; basis: MMK2011, MMK2016, MK2014, MBMK2020, MSK2023, PFG2003, PR2018, P2018, PE, PD2004 (abstract), McG2006 (abstract))*

### Forms

- **Classification / matching trials with a stored key (machine-marked): e.g. pick the equivalent representation, the legal transformation, the applicable technique, or whether a proof proves this statement** — can: Recognising structure; telling near neighbours apart (H1(iii)), e.g. a theorem vs its converse (RRDT2023); choosing a technique (H3); fluency (H1(i)), including with d'-style scoring of confusions (MSK2023). Group differences between experts and novices. | cannot: Producing a proof or explanation; the depth of an individual's understanding (wide overlap, MS2016); whether a correct choice rests on understanding or on surface cues. Fast correct answers add little information; very fast ones flag guessing (P2018, PE). | teaching: School pupils: positive in small studies (KMS2010) and modest in the only large RCT (ES .14 to .48, fractions weakest; MPDK2016). Undergraduate chemistry: alone, worse than the same time on conventional problems; helpful combined with construct-and-explain (RW2018). Proof level: one non-randomised lead that validation practice raises proof writing (PCG2010, snippet). Self-directed adults: no evidence.
- **Sorting / categorisation of problems (free sort needs a judge; closed sort with given categories is machine-marked)** — can: Whether a learner groups problems by method or principle rather than surface (H1(ii), H3), at group level (SH1982, MS2016). | cannot: Individual expertise reliably (MS2016 overlap). Free sorts need expert raters. Experts also mis-sort when not solving. | teaching: No controlled study of sorting as practice found. Mason & Singh's proposal is untested. In SH1982 sorting changed as a by-product of a problem-solving course.
- **Interleaved mixed practice (machine-marked if final answers are keyed or computed)** — can: Whether the learner picks the right method without cues from the lesson. | cannot: Choice separately from execution, unless the item asks only for the method. | teaching: School: d=0.42 to 1.05 at 2 weeks to 1 month (RDS2015, RDB2014, RDHC2020); maths meta-analysis g=0.34 (BR2019); null at one year with harm for high achievers (KGLH2023). College: volume formulas and physics positive (RT2007, SP2021 abstract only). No proof-level evidence.
- **Representation conversion (machine-marked by computed check when the target is formal: equation, set expression, first-order logic formula; learner-marked or judged when the target is a diagram or prose)** — can: Fluency in the language (H1(i)); whether formal and informal statements match, e.g. quantifier structure; conversion errors are diagnostic (DRBG, SS1995 snippet, GG snippet). | cannot: By matching alone, whether the learner can construct a representation or explain why it fits. Diagram answers are many-to-one. | teaching: Construct-and-explain plus matching beat either alone (RW2018 undergraduates; RM2017 school fractions). Proof-level conversion: observational only, no learning-gain evidence.
- **Response time as an input to a mastery rule** — can: Guessing or disengagement (very fast answers); speed on fact-like items. | cannot: On present evidence, adds no demonstrated validity to a mastery decision about understanding. It changes who is declared master (PR2018) without a validity check. | teaching: A speed goal at equal practice gave no added exam or 5-6-month retention benefit (PFG2003, randomised undergraduates); no consistent retention gain from rate-building (McG2006; PD2004 review, abstract). The efficiency gains of ARTS cannot be attributed to its RT criterion (MMK2011, MMK2016, MBMK2020).

### Studies

- **[KMS2010]** Kellman, P.J., Massey, C.M. & Son, J.Y. (2010). Perceptual learning modules in mathematics: enhancing students' pattern recognition, structure extraction and fluency. Topics in Cognitive Science 2(2):285-305. <https://pmc.ncbi.nlm.nih.gov/articles/PMC6124488/> — *read:* read in part (abstract; method and results of all three studies; intro and discussion skimmed); *kind:* controlled study (weak, quasi-experimental); *population:* school pupils (grades 6, 8-10, US)
  - design: Three small studies. MultiRep: 68 grade 9-10 pupils, 3-choice matching trials across word, equation and graph vs packets of generation problems with an answer key, equal time; random assignment not stated. Algebraic Transformations: 30 pupils, no control group, pre/post/2-week delay for a subset. Linear Measurement: 63 grade-6 pupils vs 78 grade 7-8 pupils tested once (non-equivalent control).
  - learning_measured: yes (pre/post tests of generating graphs/equations, solving equations, measurement/fraction items)
  - delay_and_transfer: MultiRep: no delay; transfer = generating representations (production). Algebra: 2-week delay; transfer to solving equations, gain in SPEED. Measurement: 4-month delay.
  - findings_with_quotes: MultiRep: 'a robust interaction of test by condition, F(1,66) = 21.17, indicating that the PLM group improved from pretest to posttest more than the control group'. Algebra: 'Students take about 28 sec per problem ... speed of solving had dropped to about 12 sec per problem. These gains were fully preserved after a two-week delay'; accuracy was already ~80% at pretest. Measurement: near-identical scores 'on a delayed posttest administered four months later'.
  - limits: Small samples; no control group for algebra; non-equivalent control for measurement; randomisation not stated; school procedures, not proof.
  - bears_on: (A) matching and classification as practice; (B) conversion; H1(i) fluency; H16
- **[MPDK2016]** Massey, C.M., Porter, A.C., Desimone, L.M. & Kellman, P.J. (2016). Efficacy study of perceptual learning technology in mathematics education. IES PI meeting poster. <https://kellmanlab.psych.ucla.edu/files/massey_ies_pl_mtg_poster_2016.pdf> — *read:* read in part (one-page poster; right-hand columns partly truncated; figures not read); *kind:* controlled study (RCT, not peer-reviewed); *population:* school pupils (grade 6, urban US; about 1,000 per cohort, 2 cohorts)
  - design: Within-teacher random assignment of two classes to four adaptive PLMs (two fractions, linear and area measurement) or business as usual, over a school year.
  - learning_measured: yes (content-aligned constructed-response end-of-unit tests; one-year delayed composite)
  - delay_and_transfer: one-year delayed posttest; outcomes are school problems
  - findings_with_quotes: Effect sizes, cohort 1 / cohort 2: Linear Measurement .24 / .18; Area Measurement .48 / .38; Fractions 1 .14 / n.s.; Fractions 2 n.s. in both. 'One-year Delayed Posttest 4.29* ... .31' (cohort 2: .21). Possible displacement: cohort 2 'Unit 1 Control Content -2.91** (1.024) -.19'.
  - limits: Poster only; attrition ('7 out of 41 schools and 11 out of 52 teachers withdrew'); effects much smaller than in the early small studies.
  - bears_on: (A) PLMs at scale; H16
- **[BMGK2014]** Bufford, C.A., Mettler, E., Geller, E.H. & Kellman, P.J. (2014). The psychophysics of algebra expertise: mathematics perceptual learning interventions produce durable encoding changes. Proc. CogSci 36. <https://pmc.ncbi.nlm.nih.gov/articles/PMC6092017/> — *read:* read in part (abstract, method, results summary, discussion); *kind:* controlled study; *population:* undergraduates (UCLA psychology pool, n=51)
  - design: Randomised; Algebraic Transformations PLM to mastery (mean 30 min) vs a no-treatment control.
  - learning_measured: no target-skill test; the outcome is a speeded same/different judgement of two equations
  - delay_and_transfer: 24 h delay; no transfer to producing mathematics measured
  - findings_with_quotes: 'almost all the improvements in encoding occurred in the Low-Ability Group'; 'High-Ability participants in the Learning Group showed no benefit of the PLM intervention relative to the Control Group'; 'results were modest for the Learning Group as a whole'.
  - limits: Post-hoc median split; passive control; perceptual outcome only.
  - bears_on: (A); H1(i)
- **[RW2018]** Rau, M.A. & Wu, S.P.W. (2018). Combining instructional activities for sense-making processes and perceptual-induction processes involved in connection-making among multiple visual representations. Cognition and Instruction 36(4):361-395. <https://files.eric.ed.gov/fulltext/ED663760.pdf> — *read:* read in part (abstract, participants, conditions, procedure, tests, main results, discussion of the interaction); *kind:* controlled study; *population:* undergraduates (n=117, mostly introductory general chemistry for non-science majors)
  - design: Randomised 2x2 (understanding-activities: construct one representation from another plus self-explanation; perception-activities: rapid matching trials, e.g. Bohr model to Lewis structure). Control did conventional single-representation problems. Time on task equated.
  - learning_measured: yes (chemistry knowledge test with novel items, isomorphic pre/intermediate/post forms)
  - delay_and_transfer: two sessions within 3 days; no long delay; test includes novel representations
  - findings_with_quotes: Interaction 'F(1,109) = 4.048, p = .047'; 'students in the perception-condition showed significantly lower learning outcomes than students in the control condition, F(1,109) = 9.344, p = .003 ... indicating that perception-activities reduced students learning if students did not also receive understanding-activities'; 'perception-activities were only effective if students also received understanding-activities, and understanding-activities were only effective if students also received perception-activities'.
  - limits: Chemistry, not mathematics; one lab study; authors note 'math experts tend to rely on symbolic notations more so than on visuals'.
  - bears_on: (A) machine-marked matching trials alone can do worse than ordinary problems; (B) construct-and-explain conversion; H1(i)
- **[RM2017]** Rau, M.A. & Matthews, P.G. (2017). How to make 'more' better? Principles for effective use of multiple representations to enhance students' learning about fractions. ZDM 49:531-544. <https://web.education.wisc.edu/pmatthews/wp-content/uploads/sites/35/2012/11/Rau_Matthews_ZDM_2017.pdf> — *read:* read in part (sections on visual and connectional fluency and their evidence); *kind:* expert testimony (review of the authors' controlled studies); *population:* school pupils (fractions, grades 4-6) in the studies reviewed
  - findings_with_quotes: Separates visual and connectional understanding from visual and connectional fluency. Reports Rau et al. 2016 (known only from this account): 'support for connectional fluency was effective, but only when combined with support for connectional understanding.'
  - limits: Review by the same lab; school fractions.
  - bears_on: (B); H1(i)
- **[RDHC2020]** Rohrer, D., Dedrick, R.F., Hartwig, M.K. & Cheung, C.-N. (2020). A randomized controlled trial of interleaved mathematics practice. Journal of Educational Psychology (online 2019). Volume and pages from memory, not checked. <https://files.eric.ed.gov/fulltext/ED595322.pdf> — *read:* read in part (abstract, introduction incl. review of 10 prior studies, discussion, caveats; method and tables skimmed); *kind:* controlled study (pre-registered cluster RCT); *population:* school pupils (54 grade-7 classes, US)
  - design: 4 months of mostly-interleaved vs mostly-blocked worksheets; both groups then did an interleaved review; unannounced test.
  - learning_measured: yes
  - delay_and_transfer: 1-month delay; solving school word problems (production)
  - findings_with_quotes: 'the interleaved group outscored the blocked group, 61% vs. 38%, d = 0.83.' Caveats: 'Interleaved practice probably takes more time ... the observed interleaving effect would have been smaller if it had been measured per unit of time'; 'the only previous study that did not find a positive interleaving effect used a relatively brief test delay of 2 - 5 days (Ostrow et al., 2015)'; 'might be less effective or too difficult if students do not first receive at least a small amount of blocked practice'; 'might be effective only if students receive corrective feedback'.
  - limits: Confounds strategy choice with spacing and retrieval (authors say so); time on task not measured; school content.
  - bears_on: (A) interleaving as practice in choosing a method; H3; H16
- **[RDS2015]** Rohrer, D., Dedrick, R.F. & Stershic, S. (2015). Interleaved practice improves mathematics learning. Journal of Educational Psychology (manuscript header: 2014, Vol. 106, No. 4). <https://files.eric.ed.gov/fulltext/ED557355.pdf> — *read:* read in part (abstract and introduction); *kind:* controlled study; *population:* school pupils (126 grade-7 pupils)
  - design: Same problems arranged interleaved vs blocked over 3 months; review; unannounced test 1 or 30 days later. Assignment unit not read.
  - learning_measured: yes
  - delay_and_transfer: 1 and 30 days; solving problems
  - findings_with_quotes: 'interleaved practice produced higher scores on both the immediate and delayed tests (Cohen's ds = 0.42 and 0.79, respectively)'. Choosing a strategy 'requires students to both discriminate between different kinds of problems ... and associate each kind of problem with an appropriate strategy'.
  - limits: School content; single study.
  - bears_on: (A); H3
- **[RDB2014]** Rohrer, D., Dedrick, R.F. & Burgess, K. (2014). The benefit of interleaved mathematics practice is not limited to superficially similar kinds of problems. <https://files.eric.ed.gov/fulltext/ED548041.pdf> — *read:* abstract only; *kind:* controlled study; *population:* school pupils (140 grade-7 pupils)
  - learning_measured: yes
  - delay_and_transfer: 2-week delay
  - findings_with_quotes: '72% vs. 38%, d = 1.05'; interleaving helps 'not only by improving discrimination between different kinds of problems but also by strengthening the association between each kind of problem and its corresponding strategy'.
  - limits: Abstract only.
  - bears_on: (A); H3
- **[RT2007]** Rohrer, D. & Taylor, K. (2007). The shuffling of mathematics problems improves learning. Instructional Science 35 (pages from memory, not checked). <https://eric.ed.gov/?id=EJ786797> — *read:* abstract only (ERIC record); *kind:* controlled study; *population:* undergraduates (college students; course not stated in the abstract)
  - learning_measured: yes
  - delay_and_transfer: 1-week delay; solving volume problems (per RDHC2020)
  - findings_with_quotes: 'When tested 1 week later, performance was vastly superior after mixed practice.' Per RDHC2020: interleaving 'worsened practice scores'.
  - limits: Abstract only; formula-application problems, not proof.
  - bears_on: (A); practice-task scores mislead about learning (relevant to H22)
- **[BR2019]** Brunmair, M. & Richter, T. (2019). Similarity matters: a meta-analysis of interleaved learning and its moderators. Psychological Bulletin (doi 10.1037/bul0000209 per search snippet). <https://www.psychologie.uni-wuerzburg.de/fileadmin/06020400/2019/Brunmair_Richter_in_press__2019_META-ANALYSIS_OF_INTERLEAVED_LEARNING.pdf> — *read:* read in part (abstract, review of mathematics studies, results by material, moderators, publication bias, discussion); *kind:* controlled study (meta-analysis of 59 studies, 238 effect sizes); *population:* mixed: mostly university students, some school pupils
  - learning_measured: yes in the primary studies (outcomes are mostly classification of items, by my inference)
  - findings_with_quotes: 'Hedges' g = 0.42' overall; 'mathematical tasks, g = 0.34 (p = .005, 95% CI [0.11, 0.57])' with 'I2 = 76.9 %'; words g = -0.39. 'Studies have also reported no effect of interleaving on mathematical tasks or blocking effects'. 'Retention vs. Transfer. We found no moderating effect'. Interleaving 'works better in younger samples'. Effect only 'for immediate succession of items (g = 0.73 ...) but not for temporally spaced items (g = 0.22, 95% CI [-0.13, 0.45])'. Trim-and-fill 'gTrim & Fill = 0.29'.
  - limits: Few mathematics studies; high heterogeneity; mostly category learning rather than producing mathematics.
  - bears_on: (A); H1(iii): telling confusable neighbours apart is what interleaving trains best
- **[KGLH2023]** Kremer, M., Gray-Lobe, G., de Laat, J. & van der Haar, L. (2023, rev. 2026). A year of desirable difficulties: the impact of interleaving math practice in Nigeria. NBER Working Paper 31853. <https://nber.org/system/files/working_papers/w31853/w31853.pdf> — *read:* read in part (abstract, introduction, setting and randomisation); *kind:* controlled study (school-level RCT; not peer-reviewed); *population:* school pupils (grade 5, 62 low-fee private schools in Nigeria)
  - design: Schools randomised to interleaved (28) or blocked (34) problem sets for a whole year. The intervention was explicitly aimed at 'classifying math problems (matching appropriate solution concepts to problems)'.
  - learning_measured: yes
  - delay_and_transfer: end-of-term tests and a cumulative end-of-year test (average retention interval ~145 days)
  - findings_with_quotes: 'raised short-term test performance by 0.28 standard deviations but had no effect on cumulative end-of-year assessments'; end-of-year effect 'just 0.03 standard deviations and indistinguishable from zero'; 'gains are offset by negative effects for higher achievers'.
  - limits: Scripted pedagogy; primary school; working paper.
  - bears_on: (A) the strongest null found; H16 (interleaving for already-strong learners)
- **[SP2021]** Samani & Pan (2021), 'Interleaved practice enhances memory and problem-solving ability in undergraduate physics' (authors and journal from memory, not checked; Europe PMC gave title, 2021 and abstract). <https://pmc.ncbi.nlm.nih.gov/articles/PMC8589969/> — *read:* abstract only (Europe PMC API; PMC page blocked); *kind:* controlled study; *population:* undergraduates (two lecture sections of introductory university physics)
  - design: 8 weeks of homework interleaved vs blocked; n and assignment unit not seen
  - learning_measured: yes (surprise tests)
  - delay_and_transfer: 'novel and more challenging problems' (production)
  - findings_with_quotes: 'observed median improvements of 50% on test 1 and 125% on test 2'; students 'incorrectly believed that they learned less from it'.
  - limits: Abstract only.
  - bears_on: (A) nearest university-level interleaving evidence; not proof
- **[SH1982]** Schoenfeld, A.H. & Herrmann, D.J. (1982). Problem perception and knowledge structure in expert and novice mathematical problem solvers. JEP:LMC 8(5):484-494 (volume and pages from memory, not checked). Read from the 1980 report ERIC ED200609. <https://files.eric.ed.gov/fulltext/ED200609.pdf> — *read:* read in part (abstract, intro, Exp 1 summary, Exp 2 in full, discussion; poor OCR, tables illegible); *kind:* observation (Exp 1) and quasi-experiment (Exp 2, not randomised); *population:* mathematicians (9 professors) and undergraduates (19 with 1-3 college mathematics courses incl. calculus)
  - design: Card sort of 32 non-routine problems 'similar mathematically in that they would be solved the same way'; hierarchical clustering. Exp 2: 11 students took an 18-day heuristics course and 8 took structured programming; sort and written problem-solving test before and after.
  - learning_measured: yes (written problem-solving test); the sort is used as a measure
  - delay_and_transfer: no delay; written solutions (production) measured alongside
  - findings_with_quotes: Problem-solving gain only for the mathematics group ('strict scoring, F(1,17) = 67.2'). Sort correlation between groups fell from r = .650 to .492 as the experimental group moved toward the experts. 'Six of eight (75 %) of the experimental group's clusters were homogeneous' by deep structure, vs 50% before and 73% for experts. The post-course sort 'cannot be truly called expert-like'.
  - limits: Tiny, self-selected groups; group-level pooled matrices, no individual validity; sorting was a measure, not the training.
  - bears_on: (A) sorting as a measure; H1(ii)-(iii); H3; H22
- **[MS2016]** Mason, A. & Singh, C. Assessing expertise in introductory physics using categorization task (arXiv 1602.08781; published version Phys. Rev. ST PER 2011 from memory, not checked). <https://arxiv.org/pdf/1602.08781> — *read:* read in part (abstract, rating method, discussion, conclusion); *kind:* observation; *population:* undergraduates (introductory physics classes of 109, 114 and 180), physics graduate students, 7 faculty
  - design: Free sort of 25 mechanics problems by similarity of solution; categories rated good/moderate/poor by faculty (agreement 'better than 95%').
  - learning_measured: no
  - findings_with_quotes: 'We find a large overlap between the categorizations performed by the calc-based group and the physics graduate students that were considered good'; 'it is not appropriate to call all introductory students novices and all graduate students experts as in Chi study'; faculty significantly better than graduate students. Some faculty mis-sorted problems, oversights 'unlikely if they were asked to solve the problems explicitly'.
  - limits: Physics; no link to individual problem-solving scores in what was read.
  - bears_on: (A) sorting tracks expertise only coarsely; free sorts need judging
- **[MS2016b]** Mason, A. & Singh, C. Using categorization of problems as an instructional tool to help introductory students learn physics (arXiv 1602.07680). <https://arxiv.org/pdf/1602.07680> — *read:* read in part (abstract, intro, proposal); *kind:* expert testimony; *population:* undergraduates (introductory physics), as proposed
  - findings_with_quotes: Proposes that categorisation 'can be an effective pedagogical tool'; no outcome data.
  - limits: Proposal only.
  - bears_on: (A) sorting as practice: untested
- **[CFG1981]** Chi, M.T.H., Feltovich, P.J. & Glaser, R. (1981). Categorization and representation of physics problems by experts and novices. Cognitive Science 5:121-152. <https://apps.dtic.mil/sti/pdfs/ADA100301.pdf> — *read:* known only from another source's account (Mason & Singh 2016) and a search snippet; *kind:* observation; *population:* undergraduates (8 introductory physics students) and 8 physics graduate students
  - findings_with_quotes: Per Mason & Singh: novices sorted by surface features ('springs', 'inclined plane'); experts sorted by physics principles.
  - limits: Not opened; tiny n.
  - bears_on: (A) sorting as a measure
- **[DRBG]** Dawkins, P.C., Roh, K.H., Bruner, O. & Gonzalez, M. Student use of three representations of set relationships to reason about logic in undergraduate transition to proof courses (conference proceedings, c. 2024; year not confirmed from the text). <https://par.nsf.gov/servlets/purl/10558728> — *read:* read in part (abstract, method, results of tasks 1-3, discussion); *kind:* observation (teaching experiment); *population:* undergraduates (26 students in two transition-to-proof courses)
  - design: Coding of homework and exam answers that convert between set-builder notation, English statements and Euler diagrams; no comparison group
  - learning_measured: no (performance at points in the course)
  - findings_with_quotes: '88.5% of students generated a set relation that was consistent with at least one of their diagrams'; 'Less than 60% of student responses presented a set relation that matched all of their diagrams'; 'About one quarter of students could only produce one normative diagram'; 'if and only if' items 'often neither normative nor consistent'; 'reasoning between representations is non-trivial'.
  - limits: No control and no learning measure; small n.
  - bears_on: (B) conversion at proof level; H1(i); diagram answers are many-to-one ('the many-to-one pairing between diagrams and set relationships')
- **[RRDT2023]** Ruiz, S., Roh, K.H., Eckman, D., Dawkins, P.C. & Tucci, A. (2023). Differences in students' beliefs and knowledge regarding mathematical proof: comparing novice and experienced provers. Proc. RUME 25. <https://par.nsf.gov/servlets/purl/10463944> — *read:* read in part (abstract, method, summary of findings); *kind:* observation (clinical interviews); *population:* undergraduates (8 novice and 8 experienced provers)
  - learning_measured: no
  - findings_with_quotes: 'inexperienced provers often accept the proof of a statement's converse and reject proofs by contraposition'; only experienced provers held that proofs 'must also follow the correct structure'.
  - limits: Qualitative; small n.
  - bears_on: (A) 'does this proof prove this statement?' items (stored key) at proof level; H1(iii) telling a theorem from its converse
- **[PCG2010]** Powers, R.A., Craviotto, C. & Grassl, R.M. (2010). Impact of proof validation on proof writing in abstract algebra. Int. J. Math. Educ. Sci. Technol. 41(4) (details from memory, not checked). <https://scite.ai/authors/robert-a-powers-pxkz4w> — *read:* search snippet only; *kind:* controlled study (two intact sections; not randomised, as far as the snippet shows); *population:* undergraduates (abstract algebra)
  - learning_measured: yes (final exam proof-writing items)
  - delay_and_transfer: end of course; transfer to WRITING proofs
  - findings_with_quotes: Snippet: 'one section was taught using a weekly proof validation activity and the other was taught as a control group. Data analysis revealed that the validation group significantly outscored the control group on items involving proof writing on the final exam.'
  - limits: Not read; one section per arm, so teacher and section are confounded.
  - bears_on: (A) the only lead found that a classification task at proof level transfers to producing proofs
- **[GG]** Barker-Plummer, D., Cox, R., Dale, R. and colleagues: Grade Grinder corpus studies (Language, Proof and Logic). <https://repositories.cdlib.org/content/qt66k15611/qt66k15611.pdf> — *read:* search snippet only; *kind:* observation (log data); *population:* other: logic course students worldwide (mostly undergraduates)
  - learning_measured: no
  - findings_with_quotes: Snippets: the Grade Grinder 'has assessed approximately 1.8 million submissions of work by more than 38,000 individuals'; '286,000 (approximately 12%)' of 2.3 million translation instances in error (propositional logic); error patterns differ between translating into diagrams and into first-order logic.
  - limits: Not opened.
  - bears_on: (B) translation from English to formal logic is machine-marked at scale
- **[SS1995]** Selden, J. & Selden, A. (1995). Unpacking the logic of mathematical statements. Educational Studies in Mathematics 29:123-151. <> — *read:* search snippet only; *kind:* observation; *population:* undergraduates
  - findings_with_quotes: Snippet: 8.5% of attempts to unpack simplified informal calculus statements into predicate calculus succeeded, and 5% for statements from calculus texts. Unverified.
  - limits: Not read.
  - bears_on: (B) quantifier translation at proof level
- **[MMK2011]** Mettler, E., Massey, C.M. & Kellman, P.J. (2011). Improving adaptive learning technology through the use of response times. Proc. CogSci 33. <https://kellmanlab.psych.ucla.edu/files/mettler_massey_kellman_2011.pdf> — *read:* read in part (abstract, retirement criteria, Exp 1 and Exp 2 method and results, start of general discussion); *kind:* controlled study (Exp 1); quasi-experiment (Exp 2); *population:* undergraduates (Exp 1, n=50, geography facts); school pupils (Exp 2, 72 grade-3 pupils, multiplication facts)
  - design: Exp 1: ARTS (RT+accuracy priority; retirement 'responding correctly for each item three times in a row under 10 sec') vs the Atkinson (1972) scheduler, which used no RT and was stopped at 45 min or 234 trials. Exp 2: ARTS (retire after '4 out of the previous 5 ... correctly in less than 6.5 sec') vs matched (not randomised) ordinary lessons.
  - learning_measured: yes (posttest recall)
  - delay_and_transfer: 1-week delay for 41 of 50; no transfer
  - findings_with_quotes: Efficiency 'reliably higher for the ARTS condition (M=0.132) than for the Atkinson algorithm condition (M=0.086), (t(48)= 4.33, p<0.001)'; posttest accuracy 0.827 vs 0.732; delayed efficiency 0.092 vs 0.062, p=.043. 'Response times improved from pretest to posttest but the improvement did not vary by condition.' Exp 2 effect sizes vs control .49 (accuracy) and 1.29 (fluency).
  - limits: The RT-vs-non-RT comparison is confounded by different stopping rules and algorithms; fact recall only.
  - bears_on: (C)
- **[MK2014]** Mettler, E. & Kellman, P.J. (2014). Adaptive response-time-based category sequencing in perceptual learning. Vision Research 99:111-123. <https://kellmanlab.psych.ucla.edu/files/mettler_kellman_2014.pdf> — *read:* read in part (abstract, intro, ARTS, Exp 1 method/results, Exp 2 efficiency and accuracy results); *kind:* controlled study; *population:* undergraduates (n=54, psychology pool); classifying butterfly genera
  - design: Random presentation vs adaptive vs adaptive with mini-blocks; the same retirement rule in all arms: '5 out of 6 correct with RT less than 3 s'.
  - learning_measured: yes (classification posttests)
  - delay_and_transfer: 1-week delay; transfer to novel exemplars
  - findings_with_quotes: Exp 1 omnibus 'p = .096', but planned Adaptive vs Random 't(34) = 2.08, p < .05, Cohen's d = 0.72'; 'efficiency advantage ... 25% in the immediate posttest and 29% in the delayed posttest'. Raw accuracy favoured Random: Exp 1 '.86 vs. .79'; Exp 2 '.90 vs. .81', 't(34) = 2.19, p = .04, d = 0.73'.
  - limits: The RT criterion is not manipulated; not mathematics.
  - bears_on: (A); (C)
- **[MMK2016]** Mettler, E., Massey, C.M. & Kellman, P.J. (2016). A comparison of adaptive and fixed schedules of practice. JEP:General 145(7):897-917. <https://kellmanlab.psych.ucla.edu/wp-content/uploads/sites/357/2025/09/mettler_massey_kellman_2016.pdf> — *read:* read in part (abstract, introduction, Exp 1 design, selected results, general discussion passage on RT); *kind:* controlled study; *population:* undergraduates (72 in Exp 1); geography facts
  - design: Randomised; ARTS spacing vs fixed expanding and fixed equal spacing; exactly four presentations per item; no mastery criterion
  - learning_measured: yes (recall)
  - delay_and_transfer: 1 week; no transfer
  - findings_with_quotes: Adaptive beat fixed at both tests (e.g. adaptive vs fixed-expanding 'Cohen's d = 0.56'). On RT: 'Although ARTS was not directly compared with adaptive systems in the current research, some evidence indicates that use of ongoing RT data provides a better measure ... (Mettler, Massey & Kellman, 2011)'.
  - limits: Tests RT-driven spacing against fixed schedules, not RT in mastery against accuracy-only mastery.
  - bears_on: (C)
- **[MBMK2020]** Mettler, E., Burke, T., Massey, C.M. & Kellman, P.J. (2020). Comparing adaptive and random spacing schedules during learning to mastery criteria. Proc. CogSci 42. <https://par.nsf.gov/servlets/purl/10222132> — *read:* read in part (whole text through Exp 2 discussion and start of conclusion; references not read); *kind:* controlled study; *population:* undergraduates (48 + 48 UCLA students); African countries on a map
  - design: ARTS with dropout vs random presentation (Exp 1 without dropout, Exp 2 with). The same mastery criterion in both arms: 'five out of the last five presentations of an item correct with all five response-times less than seven seconds'.
  - learning_measured: yes (recall)
  - delay_and_transfer: 1 week; no transfer
  - findings_with_quotes: Efficiency favoured adaptive (Exp 1 delayed d=0.892; Exp 2 delayed d=0.67). Raw accuracy change favoured random in Exp 1 (immediate 0.93 vs 0.85, d=0.746; delayed 0.76 vs 0.52) and was equal in Exp 2 ('F(1,46)=0.106, p=.746'). 'We know of no previous studies or learning systems other than ARTS that have used response-time criteria in dropout'.
  - limits: The RT criterion is not manipulated; fact recall.
  - bears_on: (C); H22
- **[MSK2023]** Mettler, E., Massey, C.M., Kellman, P.J. et al. (2023). Connecting adaptive perceptual learning and signal detection theory in skin cancer screening. Proc. CogSci 45 (author list and details from memory, not checked). <https://pmc.ncbi.nlm.nih.gov/articles/PMC10764053/> — *read:* read in part (abstract, method incl. retirement rules, results, discussion); *kind:* controlled study; *population:* undergraduates (122 enrolled, 20 per condition after exclusions; no medical background)
  - design: Randomised 2x2 (ARTS vs SDT sequencing x ARTS vs SDT retirement) plus a video-lecture control. SDT retirement: running d' over the last 8 presentations above 2.4; 'Besides the sensitivity criterion, the SDT retirement condition included the same RT criterion as in the standard ARTS retirement condition' (<15 s).
  - learning_measured: yes (classification of skin lesions)
  - delay_and_transfer: 1-week delay
  - findings_with_quotes: 'SDT retirement was significantly superior to ARTS retirement ... (F(1,72)=4.861, p=.031, ηp2 =0.063)' on efficiency; accuracy gain did not differ ('Retirement (F(1,72)<0.001, p=.984').
  - limits: Varies false-alarm sensitivity, not RT; medical images.
  - bears_on: (C); H1(iii) and H22: a mastery rule that penalises confusing near neighbours (false alarms) saves trials without loss
- **[PFG2003]** Péladeau, N., Forget, J. & Gagné, F. (2003). Effect of paced and unpaced practice on skill application and retention: how much is enough? American Educational Research Journal 40(3):769-801. <https://provalisresearch.com/Download/AERJ.pdf> — *read:* read in part (abstract, introduction on fluency, method/conditions, exam and retention results, discussion of fluency and attitudes); *kind:* controlled study; *population:* undergraduates (168 college students in introductory quantitative methods/statistics; 90 reached mastery)
  - design: Randomised within matched-ability trios: mastery only (stable 85%) vs accuracy overlearning vs fluency overlearning (same amount of practice, instructed to raise correct responses per minute); computerised flashcards.
  - learning_measured: yes (instructors' exams 'mostly of application problems', with practised items excluded; retention test on new examples)
  - delay_and_transfer: 5-6-month retention test (n=83); exam application problems
  - findings_with_quotes: Overlearning beat mastery only by '0.42 to 0.57 standard deviation'; 'fluency instructions did not increase academic achievement beyond standard overlearning practices: Both groups obtained almost identical scores, d = -0.03'; retention 'similar high retention scores (d = -0.02)'; 'the specific pacing instruction that we used produced no academic benefit other than more positive attitudes'.
  - limits: Flashcard items from a statistics course; about half the students never reached mastery; speed was a practice aim, not a mastery gate.
  - bears_on: (C) the cleanest randomised adult test of adding speed: null
- **[PR2018]** Pelánek, R. & Řihák, J. (2018). Analysis and design of mastery learning criteria. New Review of Hypermedia and Multimedia. <http://www.fi.muni.cz/~xpelanek/publications/nrhm-mastery.pdf> — *read:* read in part (abstract, intro, section 5.2.2 'Role of Response Times', data description); *kind:* observation (simulation plus log data; no external learning test); *population:* school pupils (Czech MatMat arithmetic; Umíme grammar, 40,000+ answer sequences)
  - findings_with_quotes: With RT credit 'linearly decreasing for response times between 0 and 14 seconds': 'changing input data (from not using to using response times) leads to nontrivial change of skill estimates. From this analysis we cannot say which approach is the right one for mastery decisions, but we see that the decision whether to use response times is more consequential than the decision whether to use a learner model.' Even on ideal simulated data, BKT 'does not bring significant improvement over the basic mastery decision criterion'.
  - limits: No validity criterion; children's arithmetic.
  - bears_on: (C); H22
- **[P2018]** Pelánek, R. (2018). Exploring the utility of response times and wrong answers for adaptive learning. Proc. L@S 2018. <https://www.fi.muni.cz/~xpelanek/publications/las18-observational-data.pdf> — *read:* read in full (4-page paper); *kind:* observation (log data); *population:* school pupils (mostly elementary-school users of Umíme: mathematics, Czech, English)
  - learning_measured: no (proxy: correctness of the next answer)
  - findings_with_quotes: 'wrong answers are more informative than response times'; for correct answers the RT effect 'is however minimal and probably not very useful for student modeling'; very fast answers indicate guessing; 'response times may be more useful to modeling affect or behavior rather than the knowledge of students'.
  - limits: One system; the interface did not show that time was measured.
  - bears_on: (C); H22
- **[PE]** Pelánek, R. & Effenberger, T. Beyond binary correctness: classification of students' answers in learning systems. UMUAI (manuscript). <https://www.fi.muni.cz/~xpelanek/publications/answer-classification.pdf> — *read:* read in part (abstract, intro, section 3.4.2, section 4.2.2, Table 2); *kind:* observation (log data); *population:* school pupils (adaptive practice systems)
  - learning_measured: no
  - findings_with_quotes: 'The information present in response times is noisy and quite limited, with the exception of (very) fast responses'; guessing threshold 'between the 5th and 10th percentile'. Proposes six answer classes (C+ fast correct ... I- very fast or many mistakes). Cites Klinkenberg et al. 2011's 'high speed high stakes rule'.
  - limits: No learning outcome.
  - bears_on: (C); P2 (profile from ordinary work)
- **[PD2004]** Doughty, S.S., Chase, P.N. & O'Shields, E.M. (2004). Effects of rate building on fluent performance: a review and commentary. The Behavior Analyst 27(1):7-23. <https://pmc.ncbi.nlm.nih.gov/articles/PMC2755355/> — *read:* abstract only (Europe PMC API); *kind:* expert testimony (review); *population:* mixed (precision-teaching studies)
  - findings_with_quotes: 'The review revealed sparse empirical evidence that retention, persistence, and generalization of skills result from the use of rate-building procedures when the effects of practice and reinforcement rate are controlled.'
  - limits: Abstract only.
  - bears_on: (C) critique of fluency claims
- **[McG2006]** McGregor, S.J. (2006). Practice makes the difference: the effect of rate-building and rate-controlled practice on retention. MSocSci thesis, University of Waikato. <https://researchcommons.waikato.ac.nz/bitstreams/756640bd-16f8-4d36-956d-62b0e91ef4dc/download> — *read:* abstract only; *kind:* controlled study (within-subject, yoked); *population:* school pupils (6 home-schooled children) plus 1 adult
  - learning_measured: yes (multiplication facts)
  - delay_and_transfer: 4 and 8 weeks; no transfer
  - findings_with_quotes: 'the 4- and 8-week retention assessments showed no consistent differences in accuracy or response rate'; 'practice to fluency does not lead to superior retention when compared to the same amount of rate-controlled practice'.
  - limits: n=7; unpublished thesis.
  - bears_on: (C)
- **[A2006]** Ainsworth, S. (2006). DeFT: a conceptual framework for considering learning with multiple representations. Learning and Instruction 16(3):183-198. <https://nottingham-repository.worktribe.com/output/23577631/deft-a-conceptual-framework-for-considering-learning-with-multiple-representations> — *read:* search snippet only; *kind:* expert testimony (framework); *population:* n/a
  - findings_with_quotes: Snippet: Design, Functions, Tasks; useful for 'identifying a broad range of factors that influence learning, reconciling inconsistent experimental findings'. Design parameters include translation support between representations.
  - limits: Not read.
  - bears_on: (B)
- **[D2006]** Duval, R. (2006). A cognitive analysis of problems of comprehension in a learning of mathematics. Educational Studies in Mathematics 61:103-131. <> — *read:* not read; content from memory, not checked; *kind:* expert testimony (theory); *population:* n/a
  - findings_with_quotes: From memory, not checked: distinguishes treatments (within one register) from conversions (between registers); conversion is the critical, neglected activity; non-congruent conversions and the direction of conversion change difficulty.
  - limits: Not read; no search spent.
  - bears_on: (B)

### Unread important
- Rau, M.A. (2017) Conditions for the effectiveness of multiple visual representations in enhancing STEM learning. Educational Psychology Review 29(4):717-761. https://link.springer.com/doi/10.1007/s10648-016-9365-3 (paywall; no open copy found)
- Doughty, Chase & O'Shields (2004) Effects of rate building on fluent performance (full text). https://pmc.ncbi.nlm.nih.gov/articles/PMC2755355/ (reCAPTCHA blocked)
- Powers, Craviotto & Grassl (2010) Impact of proof validation on proof writing in abstract algebra, IJMEST (snippet only; the only proof-level transfer lead). https://scite.ai/authors/robert-a-powers-pxkz4w
- Selden & Selden (1995) Unpacking the logic of mathematical statements, ESM 29:123-151 (snippet figures unverified)
- Selden & Selden (2003) Validations of proofs considered as texts, JRME 34(1). https://philarchive.org/archive/SELVOP-2 (returned HTML)
- Chi, Feltovich & Glaser (1981) tech report. https://apps.dtic.mil/sti/pdfs/ADA100301.pdf (returned HTML)
- Ainsworth (2006) DeFT. https://nottingham-repository.worktribe.com/output/23577631/deft-a-conceptual-framework-for-considering-learning-with-multiple-representations (JS wall)
- Duval (2006) ESM 61:103-131 (not searched; summary from memory)
- Ostrow, Heffernan et al. (2015) ASSISTments interleaving study with null main effect (known only from RDHC2020)
- Klinkenberg, Straatemeier & van der Maas (2011) Math Garden 'high speed high stakes' scoring, Computers & Education 57 (known only from PE)
- Kellman et al. (2008) Perceptual learning and the technology of expertise: fraction and algebra studies. https://kellmanlab.psych.ucla.edu/wp-content/uploads/sites/357/2025/09/kellman_et_al_2008.pdf
- Barker-Plummer & Cox Grade Grinder translation-error papers. https://repositories.cdlib.org/content/qt66k15611/qt66k15611.pdf (returned HTML); https://sro.sussex.ac.uk/id/eprint/40485/
- Samani & Pan (2021) interleaving in undergraduate physics (full text). https://pmc.ncbi.nlm.nih.gov/articles/PMC8589969/ (reCAPTCHA)
- Kremer et al. NBER w31853 results tables and quantile analysis (only abstract, introduction and design read)

### Refused or failed
- eScholarship PDFs qt83z22046 and qt2xs4n8wz: HTTP 403 (CloudFront), with and without ?t= token
- pmc.ncbi.nlm.nih.gov returned a reCAPTCHA page for PMC6028005 (3 tries), PMC6584026, PMC8589969, PMC2755355
- Europe PMC fullTextXML: HTTP 500 for PMC6028005, PMC6092017, PMC10764053, PMC2755355; europepmc.org ?pdf=render returned HTML
- Semantic Scholar API: HTTP 429 rate limit on two queries
- Springer PDF for Rau 2017 returned HTML (paywall); is.muni.cz and link.springer.com copies of Pelánek & Effenberger returned HTML
- DTIC ADA100301 (Chi et al. 1981) returned HTML, not PDF
- repositories.cdlib.org qt66k15611 (Barker-Plummer & Cox) returned HTML
- philarchive SELVOP-2 returned HTML
- iwm-tuebingen ainsworth.pdf returned HTML; Nottingham repository behind JavaScript/cookie wall
- sro.sussex.ac.uk eprint 40485 returned an empty response
- scite.ai author page yielded 82 words; Powers abstract seen only in the search snippet
- WebSearch for Doughty, Chase & O'Shields 2004 returned only irrelevant finance results (not refused); no WebSearch was refused; 14 WebSearch calls used

Searches used: 14



## Interim appendix: raw sweep notes, batch 2

Unedited and not yet checked. To be replaced by the draft.

## Strand: machinemath: machine-marked mathematics at university (typed answers checked by computer algebra, example generation, counterexamples, items that ask which statements an object refutes). Notes file: /tmp/claude-0/-home-user-arche/77ec6397-1a9c-5f64-9364-cdc3fc547288/scratchpad/notes/machinemath.md ; sources in /tmp/claude-0/-home-user-arche/77ec6397-1a9c-5f64-9364-cdc3fc547288/scratchpad/sources/machinemath/

**Summary.** Machine checking of short typed answers is mature. STACK runs "potential response trees" of computer-algebra answer tests, and Numbas compares answers numerically at random points. The designers call equivalence checking very reliable on ordinary answers, and say that general zero-equivalence is undecidable. I found no study that measures how often machine marks disagree with human marks. The failures that are documented are: syntax and notation errors marked as wrong; ambiguity about whether an answer must be "simplified"; sampled points that land near singularities; bugs in how questions were written; methods the system cannot see; and right answers reached by wrong reasoning or by test-wise guessing. Evidence that typed-answer practice teaches is roughly "no better or worse than paper homework" in procedural courses: first-year calculus, engineering statics, and one randomised crossover in statistics. The positive links between online practice and exam marks are self-selection. Observational work warns that answer-checking encourages repeated guessing ("hunting for the answer"). It also warns that the tasks drifted toward imitative reasoning while students' perceived learning went up. For example generation, the controlled evidence is null. Iannone et al. 2011 randomised 53 mathematics undergraduates (generating examples vs reading the same examples worked) and found d = -0.13, 95% CI [-0.66, 0.42], on an immediate proof test. In Kinnear 2022/23 (randomised, abstract only), generation did little better than classification. Moving example tasks into e-assessment lowered success and changed students' strategies (Kinnear, Iannone & Davies 2024, quasi-experimental). A property-checked example shows only that the learner produced one object with the stated properties in the input form allowed. That bears on H1(iii), and through tables of hypothesis combinations on H1(ii). It does not show how the object was found, how broad the learner's example space is, or anything about techniques (H3). No study concerns self-directed adults, almost none concerns content beyond first-year introduction to proof, and none used a delayed test of producing proofs. Confidence: moderate that example generation as such has no demonstrated benefit for proving; moderate that typed-answer computer marking is neutral against paper homework for procedures; low for any claim about upper-level material.

### Answers

- **Q:** What does a property-checked example or counterexample show about understanding a statement or a technique?
  **A:** It shows that the learner produced one object with the stated properties, at that moment, in the input form allowed. Tasks of the form 'P but not Q' with constraints added one at a time can show that the learner tells a concept apart from its neighbours (H1 iii). Tables that ask for 'an example for each combination of hypotheses, or the reason none exists' can show that they see a theorem's scope (H1 ii); the reason part needs a multiple-choice item or a human judge. A property-checked example does not show how the object was found: undergraduates mostly use trial and error, often without checking the properties. It does not show how broad the learner's example space is, since a missing example 'does not imply that it is not within their accessible space'. Nor does it show why the object works. Making a property machine-decidable forced a narrowed input (four draggable points, piecewise-linear functions). That narrowing lowered success and changed strategy compared with paper, so the check's validity depends on the interface. Checking properties such as 'tends to 0 at infinity' for arbitrary typed functions is itself hard. I found no study of property-checked examples for techniques (H3). *(confidence: moderate on the limits; what it positively shows is inference; basis: Iannone et al. 2011 (read in full); Kinnear, Iannone & Davies 2024 (read in full); Bickerton & Sangwin 2020 (read in full); Kinnear et al. 2022 agenda (read in part); Sangwin 2012 (read in full).)*
- **Q:** Is there controlled evidence that generating examples teaches proving?
  **A:** No positive controlled evidence was found. The one randomised test with a proof outcome, Iannone et al. 2011 (53 mathematics undergraduates), found no advantage over reading the same examples worked: d = -0.13, 95% CI [-0.66, 0.42], on an immediate test with four proof tasks. A second randomised study (Kinnear 2022/23, abstract only) found 'little difference' between generation and classification on later questions about the concept. Earlier positive claims rest on seven students who generated examples spontaneously (Dahlberg & Housman 1997; Housman & Porter 2003, from Iannone's account). No study had a delayed test, upper-level content, or adults studying on their own. The samples are small, so a modest effect is not excluded, but there is no evidence for one. *(confidence: moderate; basis: Iannone et al. 2011 (read in full); Kinnear 2022/23 (abstract only); Kinnear et al. 2024 (read in full).)*
- **Q:** How reliable is machine checking of typed answers, and which errors pass or fail it?
  **A:** For short algebraic answers, equivalence is checked by computer-algebra simplification or by evaluation at random points. The system's designer reports that it works 'very well indeed' on typical answers, although zero-equivalence is undecidable in general. I found no study that measures how often machine marks disagree with human marks item by item. Correct answers marked wrong (false negatives): syntax and linear-notation errors ('wrong, wrong ... when it was the syntax'); notation conventions; answers in an unexpected form when a form test is used; errors in how the question was written ('a few of the problems ... really did have bugs'); badly chosen sample ranges near singularities; equations that need tailored sampling. Wrong understanding marked right (false positives): right answer by wrong reasoning ('correct answer but incorrect reasoning or vice versa'); test-wise guessing on MCQ (the right line was 'merely the first time the word bounded is used'); unlimited attempts that turn practice into hunting for the answer; and the method is never seen. Feedback is only as good as the authored anticipation of errors. *(confidence: moderate on the failure modes (documented, mostly expert testimony and observation); low on error rates (none found); basis: Sangwin 2012; STACK and Numbas documentation; Bickerton & Sangwin 2020; Swanbom et al. 2016; Rønning 2018; Kinnear et al. 2022 (accounts of Sangwin & Ramsden 2007 and Rønning 2017).)*
- **Q:** Does machine-marked typed-answer practice teach?
  **A:** In procedural courses it is roughly as good as paper homework, not better. WeBWorK statics: no significant difference (quasi-experimental; engineering). The tutor-web statistics study, a randomised crossover, found no difference. Rutgers WeBWorK calculus: +8 out of 200 overall, not significant within subgroups, with section confounds. Smolinsky et al. 2019 (calculus; search snippet only): no difference. Correlations between engagement and exam marks reflect self-selection. Hannah et al. 2014 (secondhand) reported more e-assessment practice as a negative predictor of exam marks. Observation (Rønning) suggests answer-checking discourages careful writing, and that tasks simplified to cut complaints drifted toward imitative reasoning while perceived learning rose. None of this concerns proof-level mathematics or adults studying on their own. *(confidence: moderate for procedures; none for proof-level content; basis: Swanbom et al. 2016, tutor-web 2014 (read in full); Weibel & Hirsch 2002 (read in part); Rønning 2018 (read in part); Smolinsky 2019 and Hannah 2014 (snippet or secondhand).)*

### Forms

- **Machine-marked by a computed check: typed expression, set, equation or number checked by computer algebra or numerical sampling (STACK potential response trees, Numbas, WeBWorK, Maple T.A.), with randomised parameters and follow-through marking** — can: Whether the final answer is correct and has the stated properties (equivalence, form, units, set equality); fluency in procedures (H1 i); with multi-part trees, some intermediate results. In STACK the notes on each branch record which error path was taken, which could feed a learner profile (H22). | cannot: The method used, the reasoning behind it, whether a technique was understood or only imitated, and proofs or extended arguments ('marking student's extended work automatically will be impossible'). A right answer may come from wrong reasoning, guessing, or repeated attempts. | teaching: Mostly null against paper homework in procedural courses: one randomised crossover in statistics (no difference); quasi-experiments in engineering statics (no difference) and calculus (+8/200 overall, not within subgroups). Positive correlations with exams are self-selection. Observational warnings: answer-hunting, less careful write-up, drift toward imitative tasks. No evidence at proof level or for adults studying alone.
- **Machine-marked by a computed check: property-checked example generation ('give f with P but not Q', constraints added in sequence; graph-drag or typed input)** — can: Whether the learner can produce at least one object in a class; separating neighbouring concepts (H1 iii). Answers that are tedious for a human to mark become markable. | cannot: How the example was found (mostly trial and error, often unchecked), how broad the learner's example space is, why the example works, techniques (H3). Validity depends on the input format: narrowing the input to make properties decidable lowered success and changed strategies (Kinnear et al. 2024). | teaching: Two randomised studies, both null: vs reading the same examples worked (Iannone et al. 2011, d = -0.13, proof outcome, immediate test); vs classification (Kinnear 2022/23, abstract only, 'little difference'). The advocacy literature (Watson & Mason 2005) rests on theory and a handful of students.
- **Machine-marked by a stored or computed key: classification and refutation items ('which properties does this object have', 'which of these statements does this object refute', matching examples to definitions)** — can: Recognising properties and the scope of statements (H1 ii/iii); misconceptions, e.g. 24.71% chose the right definition of 'bounded' and a majority picked a convergence-like option. | cannot: Production. Open to test-wise guessing. The reasoning behind the choice is not seen. | teaching: Only that classification and generation did about equally well (Kinnear 2022/23, abstract). Nothing else found.
- **Machine-marked by a computed check, plus a stored key or a judge: hypothesis-combination tables ('for each combination of hypotheses and conclusion, give an example or explain why none exists')** — can: Whether the learner knows which hypotheses a theorem needs and what its counterexamples would look like (H1 ii and iii); the example cells are machine-checkable. | cannot: The 'why none exists' cells, without a multiple-choice item or a human judge. | teaching: None (design proposal only, Bickerton & Sangwin 2020).
- **Machine-marked by a stored key or computed check: proof-comprehension and faded-proof items (which line uses which hypothesis or axiom; find the fallacy; fill in a CAS-checked step; Parsons-style proof ordering)** — can: Aspects of reading a given proof: where hypotheses are used, the warrants for steps, notation. Item data show real difficulty without floor or ceiling effects (70.64%, 75.87%, 89.38%, 47.68% correct on sample items). | cannot: Writing a proof. 'correct answer but incorrect reasoning or vice versa' was common, and test-wise cues can give the answer away. | teaching: None measured (Bickerton & Sangwin 2020, evaluation disrupted; Zegowitz case study, self-report only).

### Studies

- **[iannone2011]** Iannone, P., Inglis, M., Mejia-Ramos, J.P., Simpson, A., Weber, K. (2011). Does generating examples aid proof production? Educational Studies in Mathematics 77(1), 1-14. <https://ndownloader.figshare.com/files/16981508 (Loughborough repository author copy)> — *read:* read in full; *kind:* controlled study (Study 1, randomised) + observation (Study 2, 9 clinical interviews); *population:* undergraduates: 53 mathematics or joint-degree students in years 2-4 at four UK/US universities, paid volunteers (Study 1); 9 year-2/3 mathematics students (Study 2)
  - design: Random allocation to a generating group (n=25) or a reading group (n=28), who read worked solutions to the same 12 tasks. Novel concept 'fine function'. 20 min study, then 20 min with 4 proof tasks marked 0-5 by a scheme.
  - learning_measured: Yes: proof production about the new concept (a transfer to PRODUCING proofs), not performance on the practice task.
  - delay_and_transfer: No delay (test straight after the 20 min study). Transfer to writing proofs measured.
  - findings_with_quotes: 'the between-conditions difference did not approach significance, t(51) = 0.455, p = .651, and represented a small negative effect size, d = -0.13 (95% CI [-0.66, 0.42])'. Study 2: Trial and Error made up 82% of attempts, 30/62 attempts succeeded, and no Analysis strategy was seen; students 'did not necessarily check that the function they had selected did indeed satisfy the given properties'. Earlier support came from 'just seven students'. Conclusion: example generation 'is not yet understood well enough to be a viable pedagogical recommendation'.
  - limits: Small n with a wide CI, so a moderate effect either way cannot be excluded. One very simple concept. Short exposure. The comparator (worked examples) is strong. Hand-marked, not machine-marked. Proof-level, but the proofs are trivial.
  - bears_on: H18, H1(iii), P5; whether a learner who generates examples gets better at proving. Concerns definitions/statements and short proofs.
- **[kinnear2022class]** Kinnear, G. (2022/23). Comparing example generation with classification in the learning of new mathematics concepts. Research in Mathematics Education. doi 10.1080/14794802.2022.2152086 <https://doi.org/10.1080/14794802.2022.2152086> — *read:* abstract only (Semantic Scholar API abstract; plus a one-page Maynooth seminar abstract by the author, read in full); *kind:* controlled study (randomised, per abstracts); *population:* undergraduates in an online introductory university mathematics course (Edinburgh); n not seen
  - design: Seminar abstract: 'Students were randomly assigned either a generation or a classification task when first learning about increasing and decreasing sequences, with their scores on subsequent assessment questions used to compare'. Study 2 replicated the interaction between generation and classification tasks.
  - learning_measured: Yes, per abstract (later assessment questions about the concept); details not seen.
  - delay_and_transfer: Not seen; proof production apparently not measured.
  - findings_with_quotes: 'The findings suggest that there is little difference between the two types of task, in terms of students' ability to answer later questions about the concept.'
  - limits: Full text unread: n, effect sizes and outcome measures unknown. Tasks were machine-marked inside an e-assessment course.
  - bears_on: H18, P5; generation vs classification as an exercise form (statements/definitions).
- **[kinnear2024]** Kinnear, G., Iannone, P., Davies, B. (online 2024; issue 2025). Student approaches to generating mathematical examples: comparing e-assessment and paper-based tasks. Educational Studies in Mathematics. doi 10.1007/s10649-024-10361-1 <https://link.springer.com/article/10.1007/s10649-024-10361-1> — *read:* read in full (open-access HTML, text extracted; numbers that appear only in figures, e.g. per-task success rates in Fig. 3, not seen); *kind:* observation (quasi-experimental cohort comparison) + qualitative interviews; *population:* undergraduates in a first-year introduction-to-proof module at Edinburgh (about a third not mathematics majors)
  - design: Study 1: successive cohorts. STACK+JSXGraph version, in which 4 draggable points define a piecewise-linear function whose properties Maxima checks (n=322, 2019/20), vs a written version (n=333, 2020/21). Four tasks on image, injectivity and surjectivity, with constraints added in sequence. Study 2: 19 task-based interviews (11 written, 8 e-assessment).
  - learning_measured: No: performance on the tasks themselves and the strategies used.
  - delay_and_transfer: None.
  - findings_with_quotes: 'students from the written group performed substantially better than the e-assessment group on all four tasks'. Interviews: 'for the e-assessment tasks, only one student achieved a score of 3 and none a score of 4'. The e-assessment group rarely worked from the definitions ('Synthesis') and produced more trial chains (18 of 32), which were rarely successful. 'the transfer of paper-based example-generation tasks to e-assessment is not neutral'; 'the promise of example-generation tasks as a way to help students learn has yet to be fully realised'. Machine marking: 'correctness was evaluated using the existing STACK code that checks properties of the student answer'. The interface was chosen so that properties 'can be readily inferred from the coordinates'.
  - limits: Not randomised. Confounds named by the authors: assessment weight 5% vs 25%, timing (start vs end of the week), Covid year, and an interface restricted to piecewise-linear functions. The interviews were run by different interviewers.
  - bears_on: Machine-checkability of examples vs validity; H1(iii); H22 (what a machine-checked example says about a learner); P5.
- **[kinnear2022agenda]** Kinnear, G., Jones, I., Sangwin, C., et al. (2022 online; IJRUME 10, 2024). A collaboratively-derived research agenda for e-assessment in undergraduate mathematics. International Journal of Research in Undergraduate Mathematics Education. doi 10.1007/s40753-022-00189-6 <https://link.springer.com/article/10.1007/s40753-022-00189-6> — *read:* read in part (introduction, method, and all five themes of questions; discussion not read closely); *kind:* expert testimony (Delphi-style agenda; 22 contributors; 55 questions); *population:* other: mathematics education researchers, university teachers and e-assessment developers (mostly UK/Europe)
  - design: Questions gathered by survey, refined in online meetings and conferences, then grouped thematically.
  - learning_measured: Not applicable.
  - delay_and_transfer: Not applicable.
  - findings_with_quotes: 'current tools are perhaps best suited to assessment of procedural skills'; 'E-assessment has, mostly, been used to provide formative feedback for procedural practice, often in calculus and algebra.' Q14 asks whether randomised repeated practice leads to deep links or 'merely to pattern spotting' (open). Q54: 'To what extent can e-assessments meaningfully judge student responses to example generation tasks?'; checking 'functions which tend to 0 at infinity' would need 'the ability to evaluate limits of arbitrary functions'. Replicating exam tasks: the proportion replicable is 'perhaps surprisingly high', but these were 'limited to assessing the students' final answers'. Theorem provers 'constrain users to the syntax and norms of the prover ... a significant barrier'.
  - limits: A list of open questions, not findings; its accounts of other studies are secondhand.
  - bears_on: A map of what is not known about every computed-check form; H20 (automating proof checking is still open).
- **[sangwin2012]** Sangwin, C. (2012). Computer aided assessment of mathematics using STACK. Paper, 12th International Congress on Mathematical Education (ICME-12), Seoul. <https://www.mathunion.org/fileadmin/ICMI/Conferences/ICME/ICME12/www.icme12.org/upload/submission/1886_F.pdf> — *read:* read in full; *kind:* expert testimony (system designer) + informal focus groups; *population:* undergraduates (STACK users at Birmingham and other institutions, unspecified)
  - design: System description; impressions from focus groups.
  - learning_measured: No. Only a reported correlation between engagement and exam marks.
  - delay_and_transfer: None.
  - findings_with_quotes: Equivalence is checked by evaluating at random points ('probability of a false result is very low indeed') or by simplify(SA-TA)=0. By Richardson 1966 the test is 'not possible in all cases', but 'in practice ... such tests work very well indeed on the limited range of expressions which arise as answers to typical assessments'. A potential response tree is 'an acyclic directed graph'; each node applies an answer test and updates the score, feedback and a note. The teacher 'must specify properties explicitly, and not use proxies'; 'writing reliable, valid questions remains a difficult task, requiring expertise'. Syntax: a student said 'it said wrong, wrong all the time when it was the syntax'. Method: 'Unless steps are laid out, to what extent can CAA assess which method is used?' Proofs: 'marking student's extended work automatically will be impossible'. The ability 'to assess example generation tasks where the answers are difficult for a teacher to mark' is an affordance 'unique to CAA'. Evidence offered for effect: 'strong correlation between engagement with, and success on, STACK-based formative exercise questions and final marks'.
  - limits: The designer's own account; no controlled data; the correlation is self-selection.
  - bears_on: How computed checks work and fail; P3 (answer tests are written once, so no live AI is needed); H1(i).
- **[bickerton_sangwin2020]** Bickerton, R., Sangwin, C.J. (2020 arXiv; 2021 IJMEST). Practical online assessment of mathematical proof. arXiv:2006.01581 <https://arxiv.org/pdf/2006.01581> — *read:* read in full; *kind:* observation (descriptive item statistics) + design proposals; *population:* undergraduates in year-1 'Proofs and problem solving' (about 400; mostly mathematics majors; Edinburgh); 344 responses to a pre-lecture STACK quiz
  - design: Item design (faded worked proofs with CAS-checked steps; proof-comprehension MCQ such as 'in which line is hypothesis X used'; finding the fallacy; a table of all 2^n combinations of hypotheses and conclusion, each answered with an example or the reason none exists). One attempt per student, with feedback after the deadline.
  - learning_measured: No ('A more thorough long-term evaluation has been disrupted by COVID-19').
  - delay_and_transfer: None.
  - findings_with_quotes: Line where the completeness axiom is used: 70.64% correct. Where boundedness is first used: 75.87%. Where 'increasing' is used: 89.38%. Choosing the definition of a bounded sequence: 'Only 85 (24.71%) of students chose the correct two responses', and a majority picked a convergence-like option. Induction: 'Of the 350 attempts online, 26% of students wrote only' the value, 'confusing the equation P(3) with the value of the sum of the series'. Fallacy item: 47.68% correct. Caveats: 'a test-wise student could use their knowledge of the game to guess answers ... the correct answer to part (b) (line 1) is merely the first time the word bounded is used'; 'In many cases students had the correct answer but gave incorrect reasoning or vice versa.' Table row 'T T F: Counter example to theorem!'
  - limits: Single course, no comparison, no learning measure; the authors call the questions 'relatively early attempts'.
  - bears_on: H1(ii) (which hypotheses a theorem uses; its scope via combinations of properties), H1(iii), H3 (the authors propose but do not test 'application of proof techniques to a different context'), P5. Concerns statements and proofs at introduction-to-proof level.
- **[swanbom2016]** Swanbom, M.K., Moller, D.W., Evans, K., Reeves, T. (2016). Open-source, online homework for Statics and Mechanics of Materials using WeBWorK: assessing effects on student learning. ASEE Annual Conference, paper 16092. <https://peer.asee.org/25835.pdf> — *read:* read in full (text; the result tables were images and their numbers could not be extracted); *kind:* controlled study (quasi-experimental: cohorts alternated by homework set, not randomised); *population:* other: engineering undergraduates (sophomore statics/mechanics of materials), Louisiana Tech, 7 sections over 2 terms
  - design: For each of 4 topics, one cohort used WeBWorK (randomised parameters, immediate feedback) and one did the same problems on paper. Outcome: targeted quizzes, marked blind or by MCQ, given when the homework was due; z-scores and t-tests.
  - learning_measured: Yes (topic quizzes), immediately after the homework.
  - delay_and_transfer: No delay beyond the homework period; problem solving in the same domain.
  - findings_with_quotes: 'no statistically significant difference can be detected between the populations that used WeBWorK ... and those that completed their assignments on paper only.' The lowest p was 0.051 (Quiz 3), in the direction against WeBWorK across all sections. On reliability: 'a few of the problems used in the fall really did have bugs ... Once students see this even a few times, they quickly lose confidence in the system'.
  - limits: Not mathematics; procedural; small cohorts; numbers not visible.
  - bears_on: Teaching value of typed-answer computed checks (procedures only).
- **[weibel_hirsch2002]** Weibel, C., Hirsch, L. (2002). WeBWorK effectiveness in Rutgers calculus. Web report, Rutgers University. <https://sites.math.rutgers.edu/~weibel/webwork.html> — *read:* read in part (findings, tables 1-3, grouping by class format; regression appendix not read); *kind:* observation (quasi-experimental by section; assignment 'somewhat random' and 'invisible to the students'); *population:* undergraduates, non-science calculus (Math 135), Fall 2001; 1334 took the common final
  - design: WeBWorK sections (W, n=807) vs control sections (C, n=368); outcome is a common final exam out of 200.
  - learning_measured: Yes: the end-of-term common final exam.
  - delay_and_transfer: Semester-end exam; procedural calculus problem solving.
  - findings_with_quotes: 'the average final was 8 points higher in WeBWorK sections than in the control sections, which is significant ... However, the control/WeBWorK differences within the sub-populations were not statistically significant' (first-year 147.4 vs 150.1; repeaters 102.1 vs 107.4). 'The availability of WeBWorK does not help students unless they use it.'
  - limits: Section and instructor confounds; the large dose-response differences are self-selection; not peer-reviewed.
  - bears_on: Teaching value of typed-answer computed checks (procedures).
- **[tutorweb2014]** Jonsdottir, A.H., Stefansson, G. (2014). Using an online learning environment to teach an undergraduate statistics course: the tutor-web. arXiv:1407.0308 <https://arxiv.org/pdf/1407.0308> — *read:* read in full; *kind:* controlled study (randomised crossover); *population:* undergraduates in basic statistics, University of Iceland, 2013 (184 took at least one exam)
  - design: Students were split at random; each of 4 topics was done either as online auto-marked quizzes or as written homework, with the arms swapped between topics; exam after each topic; ANOVA with a student effect.
  - learning_measured: Yes (topic exams).
  - delay_and_transfer: Short delay (exam per topic); no proof or transfer measure.
  - findings_with_quotes: Treatment p=0.32, then 'found to be insignificant (p = 0.63)'; CI for the difference '-0.23 < a1 < 0.38'; 'no difference in mean test scores between students working within the tutor-web and students doing regular homework'.
  - limits: Statistics, not proof-based mathematics; a short conference paper; outcome scale not stated.
  - bears_on: Teaching value of auto-marked practice vs written homework.
- **[ronning2018]** Rønning, F. (2018). Methoden zur Studentenaktivierung in der Ingenieursausbildung. Beiträge zum Mathematikunterricht 2018, pp. 1515ff. Also Rønning, F. (2016) 'Computer aided assessment in mathematics courses for engineers', SEFI MWG 2016 abstract. <https://eldorado.tu-dortmund.de/bitstream/2003/37618/1/BzMU18_R%c3%98NNING_Ingenieursausbildung.pdf> — *read:* read in part (sections 1-4; the computer-assessment section in full; German; my translation). The SEFI abstract was read in full. The main Rønning 2017 TMA paper was not read.; *kind:* observation (surveys of about 1500 students, focus groups); *population:* other: engineering undergraduates, Calculus 1-2, NTNU, Maple T.A. weekly sets (6 of 12 required to sit the exam)
  - design: Repeated surveys and interviews; tasks revised between 2014 and 2016.
  - learning_measured: No (self-report).
  - delay_and_transfer: None.
  - findings_with_quotes: The system says right or wrong 'but no hint why a wrong answer is wrong'. Students 'make several attempts until they get correct, and then are sometimes not so aware of what they actually did'. One student: on a written submission 'I give several explanations. That makes it clearer for me too.' The computer tasks 'seem rather to hinder careful writing-up'. After the tasks were simplified, 'too difficult' fell from almost 90% to about 55% and 'I learn a lot from the tasks' rose from about 40% to almost 80%, but the tasks had moved from creative to imitative reasoning (Lithner); CAA 'might be better suited to pure practice tasks than to theoretically deeper tasks'. Kinnear et al. 2024 quote Rønning 2017, p.101: 'When you do it on paper you do it more properly'.
  - limits: Self-report; engineering calculus; not proof-level.
  - bears_on: How computed checks shape study behaviour; H22 (perceived learning is a poor proxy for learning); P1-like gaming of attempts.
- **[zegowitz2022]** Zegowitz, S. (2019/2022). Evaluating the use of e-assessment in a first-year pure mathematics module. arXiv:1908.01028 <https://arxiv.org/pdf/1908.01028> — *read:* read in part (abstract, design, results section by keyword scan); *kind:* observation (single-lecturer case study, surveys); *population:* undergraduates, first-year pure mathematics module (UK)
  - design: Weekly MCQ, fill-in, matching and proof-ordering quizzes on proofs (10% of the grade); surveys over 2 years (response rates 59% and 37%).
  - learning_measured: No.
  - delay_and_transfer: None.
  - findings_with_quotes: 69% (Year 1) and 59% (Year 2) said the quizzes helped them 'pay attention to the small details when writing proofs'; only 44% and 64% engaged with the feedback. The author concludes only that 'there may be a correlation'.
  - limits: Self-report; no outcome analysis.
  - bears_on: Machine-markable proof items (orderings, fill-ins) in pure mathematics; no teaching evidence.
- **[stack_numbas_docs]** STACK documentation, 'Answer tests' (docs.stack-assessment.org); Numbas documentation, 'Mathematical expression' part (docs.numbas.org.uk). Fetched 2026-11-30. <https://docs.stack-assessment.org/en/Authoring/Answer_Tests/ ; https://docs.numbas.org.uk/en/latest/question/parts/mathematical-expression.html> — *read:* read in full (STACK page text); read in part (Numbas marking-settings section); *kind:* expert testimony (system documentation); *population:* not applicable
  - design: Documentation.
  - learning_measured: Not applicable.
  - findings_with_quotes: STACK: a test's Result 'is either true, false, or fail'. Tests cover equivalence (AlgEquiv, SubstEquiv, SysEquiv), form (FacForm, PartFrac, LowestTerms), numeric (NumSigFigs ...), calculus (Int, AddConst), Sets, PropLogic, and Equiv (reasoning by equivalence). Form tests see the answer 'in the form they typed it'. The menus also list Parsons proof problems and semi-automatic marking. Numbas: 'marked by picking a sample of random values for the free variables ... and evaluating both'; 'Care must be taken if the correct answer has a singularity or is undefined for some values'; for equations, 'It's extremely unlikely that randomly-chosen values for the variables will satisfy any given equation, so you need to change the way values are chosen'.
  - limits: Describes intended behaviour, not measured error rates.
  - bears_on: Reliability of computed checks; P3 (marking needs no live AI).

### Unread important
- Sangwin, C.J. & Köcher, N. (2016). Automation of mathematics examinations. Computers & Education 94, 215-227. Open copy: https://www.research.ed.ac.uk/files/22213256/2015_11_9_AutomationExaminations.pdf (blocked by a Cloudflare challenge). It may contain the only data on how many exam tasks can be marked automatically and how faithfully.
- Rønning, F. (2017). Influence of computer-aided assessment on ways of working with mathematics. Teaching Mathematics and its Applications 36(2), 94-107. Open copy: https://hdl.handle.net/11250/2474352 (NTNU/NVA download returned Forbidden).
- Kinnear, G. (2022/23). Comparing example generation with classification in the learning of new mathematics concepts. Research in Mathematics Education. https://doi.org/10.1080/14794802.2022.2152086 (open access, but tandfonline blocked by Cloudflare). Needed for n, effect sizes and outcome measures.
- Hannah, J., James, A., Williams, P. (2014). Does computer-aided formative assessment improve learning outcomes? IJMEST 45(2), 269-281. Reported negative predictor; not read.
- Sangwin, C.J. & Ramsden, P. (2007). Linear syntax for communicating elementary mathematics. Journal of Symbolic Computation 42(9), 902-934. Rates of syntax-caused errors.
- Smolinsky, L. et al. (2019). Online and handwritten homework in calculus for STEM majors. https://repository.lsu.edu/mathematics_pubs/1095
- Bonham, Deardorff & Beichner, web vs paper homework (physics): https://projects.cos.ncsu.edu/physics_ed/Articles/HomeworkComparisonResearch.pdf (host unreachable)
- Kinnear, G. & Kontorovich, I. (2024). Interactive example-generation tasks, FAME 2024 paper: https://mathsa.uantwerpen.be/fame/FAME_2024_paper_21.pdf (connection dropped twice)
- Sangwin, C. (2013). Computer Aided Assessment of Mathematics. Oxford University Press (book; not open).
- Sangwin (2003), 'New opportunities for encouraging higher level mathematical learning by creative use of emerging computer aided assessment': exact title and venue not verified (cited by Kinnear et al. 2022 as Sangwin 2003, p.38). Related 2004 chapter: https://research.birmingham.ac.uk/en/publications/encouraging-higher-level-mathematical-learning-using-computer-aid-2/
- Ko, Y. & Knuth, E. (2009). Undergraduate mathematics majors' writing performance producing proofs and counterexamples about continuous functions. Journal of Mathematical Behavior 28, 68-77 (known only from a blog summary).
- Zazkis, R. & Leikin, R. (2007). Generating examples: from pedagogical tool to a research tool. For the Learning of Mathematics 27(2).
- Lew, K. & Zazkis, D. (2019), cited in Kinnear et al. 2024; not checked.
- Watson, A. & Mason, J. (2005). Mathematics as a Constructive Activity (book).
- Dahlberg, R.P. & Housman, D. (1997). Facilitating learning events through example generation. ESM 33, 283-299; Antonini, S. (2006, 2011) on example-generation strategies.

### Refused or failed
- No WebSearch was refused; 13 standard-mode searches were used.
- durham-repository.worktribe.com (Iannone 2011 PDF): Cloudflare challenge page; I got the Loughborough figshare copy instead.
- www.research.ed.ac.uk (Sangwin & Köcher 2016 PDF): Cloudflare challenge page; not read.
- www.tandfonline.com (Kinnear 2022/23 PDF): Cloudflare challenge page; abstract only, via the Semantic Scholar API.
- ntnuopen.ntnu.no / api.nva.unit.no (Rønning 2017): download endpoints returned {"message":"Forbidden"}.
- projects.cos.ncsu.edu (Bonham et al.): proxy connect_unreachable, HTTP 502.
- caaconference.lboro.ac.uk (Naismith & Sangwin 2004): tunnel closed mid-exchange.
- mathsa.uantwerpen.be (FAME 2024 paper): tunnel closed mid-exchange, twice.
- core.ac.uk/download/288392155.pdf, 288385608.pdf and 483870511.pdf: returned HTML challenge pages, not PDFs.
- OSF API for project gry6v (Kinnear 2022/23 data): no usable file listing returned.
- The advisor tool was rate-limited and not consulted.

Searches used: 13


## Strand: worked

**Summary.** Teaching evidence. Controlled studies show these forms teach.
- Prompted self-explanation: Bisra 2018 meta-analysis, g=.55 across 64 reports. The one proof-level line is Hodds, Alcock & Inglis 2014, with undergraduates reading proofs. Comprehension rose by d=0.95 in the lab, d=0.41 in a lecture and d=0.35 after 20 days. All of it comes from one group; one search found no independent replication.
- Worked examples, for novices. Kalyuga's reviews show the benefit disappears and reverses with experience (apprentices, engineering students, school pupils).
- Erroneous examples. In sixth-grade decimals there was no immediate effect, only a delayed one (d=.33 to .62, with a null in one school). A 2025 review counts about half of comparisons null. All its mathematics errors sit in calculations, never in proofs.
- Hints. In a logic-proof tutor for undergraduates, Next-Step hints beat subgoal hints, but there was no no-hint control. Aleven et al. 2016 know of no true experiment isolating on-demand hints.
- Feedback. Immediate yes/no feedback beats none (college Lisp tutor). It can hurt children who already know a strategy (Fyfe & Rittle-Johnson 2015).

Proof production. No source I read measured free proof writing after any of these forms. Hodds measured comprehension of a given proof. Cody 2021 measured propositional derivations inside the tutor, with no delay. The heuristic-example studies for proof (Hilbert 2008; Reiss 2008) are grade-8 and known only second-hand.

Measurement. Hint and assistance data add predictive validity over right/wrong answers: R2adj .566 to .659 in Feng 2006, grade-8 pupils, in-sample stepwise regression. But hint use is confounded with struggle and with gaming (68% of hint levels viewed for under 1 s). Teaching better help-seeking changed behaviour but not learning.

Completion and faded items. No source read tests what they measure beyond their gaps. The only proof-level datum is about teaching: fill-in gaps in proof examples hurt learning (Hilbert 2008, via Renkl 2023).

Adults. The only adult sample (Prolific crowdworkers, calculus, time-equated) found no post-test difference for menu or LLM-fed self-explanation.

Confidence: moderate for school and undergraduate procedural mathematics, low for proof-level, very low for self-directed adults.

### Answers

- **Q:** Which of these forms has controlled evidence of teaching, for what material and population?
  **A:** Self-explanation (SE) prompts and training: yes, broadly (Bisra g=.55, including undergraduates g=.61). For proofs, one research group's randomised studies (Hodds 2014) show undergraduate mathematics students' comprehension of a new proof improving: d=0.95 in the lab, d=0.41 and 0.35 in a lecture after a 15-minute booklet, held at 20 days. The machine-markable multiple-choice SE prompt is the weak variant (g=.24, n.s., k=2). For adult crowdworkers in calculus, with time equated, menu and LLM-fed SE gave no post-test gain (Chen 2026). Time-equated nulls are also reported for Matthews & Rittle-Johnson and McEldoon et al. (second-hand).
Worked examples: yes for novices in well-structured procedures. The benefit disappears or reverses with experience (apprentices, engineering students, school pupils; Kalyuga 2003, 2007). It added nothing next to tutored problem solving in chemistry (McLaren 2006, second-hand).
Fading: novices benefit from slow fading and more experienced learners from fast fading (engineering freshmen, Reisslein, via Kalyuga 2007). Faded examples in the geometry tutor saved time with equal or better post-tests (Schwonke, via Koedinger & Aleven).
Heuristic worked examples for proving: grade-8 classroom and lab studies (Reiss 2008; Hilbert 2008), known only second-hand.
Erroneous examples: in sixth-grade decimals there was no immediate effect and a delayed one (d=.27 to .62), absent in one school. A systematic review finds about half of comparisons null. Contrasting correct with incorrect examples fares best (9 of 12). No study puts the error in a proof.
Hints: Next-Step hints beat subgoal hints in a propositional-logic proof tutor for CS undergraduates, with no no-hint arm. No true experiment isolates on-demand hints (Aleven 2016). Hints help local learning only at medium skill.
Feedback: immediate yes/no beats none and is fastest (college Lisp). Goal-explaining feedback beat yes/no in the Geometry Proof Tutor (McKendree, second-hand). Feedback hurt children who already had a correct strategy (Fyfe & Rittle-Johnson 2015). *(confidence: moderate for school and undergraduate procedural mathematics; low for proof-level material; very low for self-directed adults; basis: hodds2014, bisra2018, chen2026, kalyuga2003, kalyuga2007, mclaren2015, richey2019, adams2014, dieterich2025, cody2021, aleven2016, koedinger_aleven2007, fyfe_rj2015; second-hand for hilbert2008, reiss2008, mclaren2006chem, Schwonke)*
- **Q:** Does any of these forms reach proof production (writing a proof) as a measured outcome?
  **A:** No source I read measured free-form proof writing after any of these forms.
- Hodds 2014 measured comprehension of a given proof, with a 20-day delay and new proofs.
- Cody 2021 measured constructing propositional-logic derivations inside the tutor right after practice. That is formal step-by-step production checked by machine, close to the 'checked by a proof assistant' form, but narrow, with no delay and no no-hint control.
- The heuristic-example studies (Hilbert 2008; Reiss 2008) target 'mathematical argumentation' as a prerequisite for proof finding, in grade 8. Their outcome measures were not read.
- Erroneous-example studies in mathematics all put the errors in calculations.
So nothing found links any of these forms causally to producing proofs (H1 at proof level, H20). *(confidence: moderate that nothing in the sources read measures it; low that no such study exists (Hilbert 2008 and Reiss 2008 were not read); basis: hodds2014, cody2021, dieterich2025, renkl2023; one replication search for Hodds found nothing)*
- **Q:** What does taking a hint or reading a solution say about a learner (Q118, Q147)?
  **A:** Assistance data carry predictive information beyond right/wrong. In ASSISTments (grade 8), adding hint counts, attempts and time raised R2adj for the end-of-year test from .566 to .659. Average hints per question correlated -0.63 with the test.
The signal is confounded, though:
- Hint-taking marks struggle, so raw hint frequency correlates negatively with learning gains (a selection effect).
- Much hint use is 'help abuse': 68% of hint levels before the answer were viewed for under 1 s. Help avoidance is also common (a hint followed 3 errors only 34% of the time).
- What predicts learning is how help is used, not how often: time per hint level and time on bottom-out hints correlate positively with learning, while a high bottom-out rate goes with less (Shih 2008 vs Mathews 2008, second-hand).
- Hints help local learning only at medium skill (Roll 2014a, second-hand).
- Training better help-seeking changed behaviour but not learning.
- Reading an explanation instead of generating one teaches less (SE beat instructional explanation, g=.35). Offering explanations on demand can undercut SE prompts (Schworm & Renkl 2006).
For H22, treat a hint or solution view as weak, graded evidence. Record which hint level was reached and the time spent, and lower confidence rather than score it as simply wrong. Feng scored hint requests as wrong, and the gain was estimated in-sample on school pupils. P1 note: gaming the hints is the main threat to this signal. *(confidence: moderate (school pupils in step-based tutors); untested for proofs or adults; basis: feng2006, aleven2016, bisra2018, koedinger_aleven2007)*
- **Q:** Does a completion or faded item measure anything beyond the shown steps?
  **A:** I read no direct evidence on what a completion or faded item measures; van Gog and Paas's completion work and the fading papers were not read. What follows is inference.
(a) Kalyuga's step-level forms, 'first step' and verifying proposed steps, are machine-markable. In school algebra, geometry and kinematics they correlated .71 to .92 with full tests and observed problem solving, at 3-5 times less testing time. So step-level items can track expertise in well-defined tasks.
(b) The one proof-level result concerns teaching, not measurement. Fill-in gaps inside heuristic proof examples hurt learning to prove, because learners attended to geometry facts rather than the proving process (Hilbert 2008, via Renkl 2023). A gap tests whatever content fills it, so a gap asking for a routine fact measures that fact, not the proof's structure or technique (H3).
Design implication: put the gap on the logically load-bearing step or the method choice. Pair it with comprehension items of the Mejía-Ramos type (justification of claims, logical structure, general method, application to examples) if the aim is to measure more than the shown steps. Whether that works for proofs is untested. *(confidence: low (inference); basis: kalyuga2007, renkl2023, hodds2014)*
- **Q:** Implication for P3 (no live AI per learner act): which of these forms survive in stored-key or computed-check form?
  **A:** Most survive with all authoring done in advance:
- Worked and faded examples, and erroneous examples with a multiple-choice 'which step is wrong'.
- Comprehension items on a given proof.
- Step-verification items.
- Hints and feedback written per step in advance, or computed from earlier learners' solution paths (the Hint Factory).
- Generic SE training (Hodds needed no per-proof prompts).
The evidence is weakest exactly where the form is cheapest: multiple-choice SE prompts were n.s. in the meta-analysis, and the menu-SE arm was null for adults. Open SE judged by an LLM is live AI and also showed only partial gains (Chen 2026). Menu self-explanation with feedback in the geometry tutor is reported to work, by Koedinger & Aleven's account only. *(confidence: low to moderate; basis: bisra2018, chen2026, hodds2014, kalyuga2007, cody2021, koedinger_aleven2007)*

### Forms

- **Worked example to study (no response)** — can: Nothing by itself. Study time alone is a poor signal. | cannot: Any understanding, unless a prompt or test is attached | teaching: Worked-example effect for novices in well-structured procedures. It reverses for more experienced learners: problem solving becomes better (apprentices, engineering, school; Kalyuga 2003, 2007). No gain over tutored problem solving in chemistry (McLaren 2006, second-hand). Heuristic proof examples helped grade-8 argumentation (Reiss 2008; Hilbert 2008, second-hand). No adult or proof-production evidence.
- **Faded or completion example (machine-marked by stored key or computed check on the gap steps)** — can: Whether the learner can produce the removed steps. Step-level items tracked expertise in school tasks (Kalyuga's first-step and verification tests, r=.71-.92). | cannot: No evidence read that it measures understanding of the whole proof, its technique, or its neighbours (H1 ii-iii, H3) beyond the gaps. | teaching: Fading helps novices; slow fading for low prior knowledge, fast for high (engineering freshmen, second-hand). Faded examples in the geometry tutor saved time (Schwonke, second-hand). Proof-level: fill-in gaps in heuristic proof examples were harmful (Hilbert 2008 via Renkl).
- **Erroneous example, 'find the error' (locating the error: stored key; fixing it: computed check; explaining it: judged or menu)** — can: Error detection and 'negative knowledge', i.e. knowing a thing apart from its near misses (H1 iii). Adams 2014: better calibration of one's own answers (d=.49). | cannot: Untested on proofs: every mathematics study put the error in a calculation (Dieterich 2025). | teaching: Decimals, sixth grade: no immediate effect, delayed d=.27 to .62; null in one school. Review: 9 of 21 erroneous-vs-correct comparisons positive, 11 null, 1 negative; contrasting correct with erroneous examples best (9 of 12 positive). More confusion, and it may overload novices.
- **Self-explanation prompt, menu or multiple-choice (stored key)** — can: Recognition of the principle, theorem or reason that justifies a step (H1 ii, H3) | cannot: Whether the learner can generate the explanation; the cue strength of the options inflates scores | teaching: Multiple-choice prompts g=.24, n.s. (k=2; Bisra). Menu condition null for adults with time equated (Chen 2026). Menu with feedback reported effective in the geometry Cognitive Tutor (Koedinger & Aleven account). Hilbert's multiple-choice phase choice plus a written justification was effective (Renkl's account).
- **Self-explanation, open (marked by the learner, or judged by a human or LLM); includes generic SE training before reading proofs** — can: Quality of explanations: principle-based vs superficial; judged reliably by trained raters in Hodds Exp1 | cannot: Without a judge, nothing reliable. Unprompted typed explanations without feedback were reasonable under 10% of the time (high school). | teaching: Meta-analysis g=.55. Proof comprehension in undergraduates: d=0.95 (lab), 0.41 and 0.35 (lecture and 20-day delay), one research group (Hodds 2014). Time-equated studies can be null (Chen 2026; Matthews & Rittle-Johnson, second-hand).
- **Comprehension questions on a given proof (stored key; Mejía-Ramos et al. 2012 dimensions)** — can: Meaning of terms, justification of claims, logical structure, higher-level ideas, general method (H3), application to examples, modular structure. Hodds found the tests one-dimensional, with split-half reliability .64 to .69 for 10 items. | cannot: Proof construction | teaching: Used as an outcome measure, not tested as a teaching form. Instructor-augmented e-Proofs gave worse retention than plain proofs (Roy 2010, via Hodds).
- **Tutored steps with on-demand hints (computed check or proof checker)** — can: Assistance needed: hints, attempts, time. These add predictive validity over right/wrong (R2adj .566 to .659, grade 8). | cannot: Hint counts confound struggle, gaming (68% of hint levels under 1 s) and help avoidance. Raw frequency correlates negatively with gains. | teaching: Hints help only at medium skill (log data). Next-Step hints beat subgoal hints for logic proofs (CS undergraduates), with no no-hint control. Explanatory hints made learning faster, not better (Lisp). On-demand hints beat proactive ones (Razzaq & Heffernan, second-hand).
- **Feedback on answers or steps (any marking form)** — can: n/a (a teaching feature) | cannot: n/a | teaching: Immediate, flag and on-demand feedback each beat none, with immediate fastest (Lisp, college). Explanatory goal feedback beat yes/no in the Geometry Proof Tutor. Intelligent-novice delayed feedback beat immediate (Excel). Feedback hurt children who already knew a strategy (Fyfe & Rittle-Johnson 2015).

### Studies

- **[hodds2014]** Hodds, M., Alcock, L., & Inglis, M. (2014). Self-explanation training improves proof comprehension. Journal for Research in Mathematics Education, 45(1), 62-101 (volume/pages from memory, not checked). <https://mjinglis.github.io/files/JRME_SelfExpl_Paper.pdf> — *read:* read in part (intro, background, Exp1 materials/scoring/results, Exp3 in full, discussion; Exp2 method/results via grep hits only); *kind:* controlled study; *population:* undergraduates (mathematics, Loughborough; Exp1 years 1-3, Exp3 first-year calculus course)
  - design: Exp1: randomised, n=76; ~20-min self-explanation (SE) training slides vs history-reading control. Exp2: randomised, 32 (28 analysed), eye tracking. Exp3: in-lecture, n=107, allocated by odd/even student ID; 15-min booklet vs time-management booklet.
  - learning_measured: Yes: proof comprehension tests on a new proof after training (Mejia-Ramos et al. 2012 dimensions). Exp1 was 14 items scored 1-3 by blind postgraduates (judged); Exp2 and Exp3 were 10-item multiple choice.
  - delay_and_transfer: Exp3 delayed test after 20 days on a different proof. Transfer to new proofs for comprehension only; proof production not measured.
  - findings_with_quotes: Exp1: 'scored an average of 18.2 (SD = 4.2) ... those who did not scored an average of 14.2 (SD = 4.0) ... d = 0.950'. SE group gave 11.5 vs 5.8 principle-based/goal-driven explanations (d=1.017). Exp2: comprehension 7.56 vs 5.56, 'F(1,27) = 8.850, p = .006'. Exp3: 'd = 0.410 at post-test and d = 0.350 at delayed post-test'. Also reports that instructor-augmented e-Proofs gave worse retention (Roy et al. 2010).
  - limits: Single research group; one independent-replication search found none. Short proofs (number theory, calculus). Comprehension, not construction. Authors: 'unclear whether the training led the students ... to change their study strategies'. Exp3 allocation by ID parity.
  - bears_on: H1(ii) (seeing what a step uses: principle-based explanations), H3 (the 'general method' dimension), H19/P3 (generic training needs no per-proof AI). Form: proof-comprehension items on a given proof can be machine-marked (Exp2/3 multiple choice).
- **[bisra2018]** Bisra, K., Liu, Q., Nesbit, J. C., Salimi, F., & Winne, P. H. (2018). Inducing self-explanation: a meta-analysis. Educational Psychology Review, 30, 703-725. <https://www.Gwern.net/doc/psychology/spaced-repetition/2018-bisra.pdf> — *read:* read in part (abstract, moderator tables 6-7, discussion, publication-bias section); *kind:* controlled study (meta-analysis of experimental and quasi-experimental studies); *population:* mixed: elementary, high school, undergraduate (k=42), professional programmes; many subjects, not proof-specific
  - design: Random-effects meta-analysis of 69 effect sizes from 64 reports.
  - learning_measured: Yes (posttests of various kinds).
  - delay_and_transfer: Transfer outcomes g=.534; problem-solving outcomes g=.445. Delay not separately reported in the parts read.
  - findings_with_quotes: 'overall weighted mean effect size ... g = .55'. Self-explanation vs instructional explanation: 'advantage (g = .35)'. Self-explanation vs no extra explanation: g=.67. Undergraduate g=.611. Multiple-choice prompts: 'g = .24) not statistically different from zero' (k=2). Comprehension outcomes g=.282 (n.s., k=3). Time: g=.72 when SE took longer vs .41 when time was similar; 'Most research on self-explanation has, regrettably, not fully reported time-on-task.'
  - limits: No proof-level studies identified. All prompts were researcher-scripted. Time-on-task is often uncontrolled. Few studies in several cells.
  - bears_on: P3: the machine-markable multiple-choice prompt is the weakest variant. H1(ii). Form: self-explanation prompts.
- **[chen2026]** Chen, E., Tang, X., Zhao, Y., ... Koedinger, K. (2026). Practice Less, Explain More: LLM-Supported Self-Explanation Improves Explanation Quality on Transfer Problems in Calculus. arXiv:2604.00142. <https://arxiv.org/pdf/2604.00142> — *read:* read in part (abstract, introduction, method); *kind:* controlled study; *population:* other: US adult crowdworkers (Prolific), N=92 analysed of 301 screened
  - design: Randomised, three arms in a fixed 60-minute calculus practice: control (n=29), menu-based self-explanation with feedback (n=35), open-ended self-explanation with LLM feedback (n=28). Time-equated.
  - learning_measured: Yes: pre/post quizzes with problem-solving and transfer items.
  - delay_and_transfer: No delay. Transfer items included 'Not Enough Information' (NEI) problems.
  - findings_with_quotes: 'no significant between-condition differences in post-test performance'. Open-ended condition: '+11.9 percentage points, p = .030' on NEI explanation quality, but 'NEI multiple-choice accuracy advantage was not significant (p = .183)'. Introduction: Matthews & Rittle-Johnson and McEldoon et al. 'found that self-explanation advantages disappeared when control groups practiced more problems within the same total time'.
  - limits: Single short session; high attrition (104 dropouts); LLM-scored explanations; calculus procedures, not proof.
  - bears_on: The only adult sample in this strand. P3: LLM feedback at each act is live AI. Menu self-explanation (machine-marked) was null. H19.
- **[feng2006]** Feng, M., Heffernan, N. T., & Koedinger, K. R. (2006). Addressing the testing challenge with a web-based e-assessment system that tutors as it assesses. WWW 2006, Edinburgh. Conference precursor of the 2009 UMUAI 19(3):243-266 paper. <https://archives.iw3c2.org/www2006/programme/files/pdf/1099.pdf> — *read:* read in part (sections 1 to 5.1.3; 5.2 and conclusions unread). The 2009 journal version was not read.; *kind:* observation (predictive modelling); *population:* school pupils (grade 8, Massachusetts; 417 with complete data, ~256 min over ~9 sessions)
  - design: Correlations and stepwise linear regression predicting the state test (MCAS) from in-tutor metrics vs paper practice tests.
  - learning_measured: Not as an intervention effect. The outcome is an external end-of-year test.
  - delay_and_transfer: Months between practice and MCAS. School procedures, no proofs.
  - findings_with_quotes: 'the increase of R2-adjusted from 0.566 in model II to 0.659 in model III, we claim that the tutoring does provide valuable assessment information'. AVG_HINT_REQUEST r=-0.632 with MCAS; original % correct r=0.753. Paper tests alone R2adj .586; combined model .709. 'if a student asked for one more hint ... he/she will lose 2.44 ... points'.
  - limits: In-sample stepwise regression with no cross-validation in the parts read. Time confound (236 vs 120 min). Hint requests were scored as wrong. Gaming noted by the authors. Grade-8 school maths.
  - bears_on: H22/P2: assistance used during ordinary work carries information beyond right/wrong. Q118/Q147: what hint-taking says.
- **[aleven2016]** Aleven, V., Roll, I., McLaren, B. M., & Koedinger, K. R. (2016). Help helps, but only so much: research on help seeking with intelligent tutoring systems. International Journal of Artificial Intelligence in Education, 26, 205-223. <https://typeset.io/pdf/help-helps-but-only-so-much-research-on-help-seeking-with-3nwq0kjvus.pdf> — *read:* read in part (abstract, recap of results, theoretical analysis, empirical review of hints and help seeking; later sections unread); *kind:* expert testimony (review), summarising controlled and observational studies; *population:* mostly school pupils (Geometry Cognitive Tutor); some college (Lisp tutor; logic tutor)
  - design: Review of the Help Tutor classroom studies plus literature on hints.
  - learning_measured: In the reviewed studies, yes (pre/post).
  - delay_and_transfer: Help Tutor effect on help behaviour persisted after the feedback stopped; no domain learning gain.
  - findings_with_quotes: Feedback on help seeking changed behaviour 'even after the feedback was no longer given, but not to achieve better learning outcomes'. Students 'viewed 68 % of the hint levels prior to the last for less than 1 second'; after 3 errors a hint request came 'only 34 % of the time'. Raw hint frequency correlated negatively with gains (a selection effect). 'We are not aware of any true experimental studies' isolating on-demand hints. Anderson 1989: explanatory content gave 'no effect on post-test scores'. Stamper 2011 logic-proof hints: 'not a true experimental study'. Schworm & Renkl 2006: on-demand explanations 'can undermine the effectiveness of self-explanation prompts'. Roll 2014a: hints help 'when students have a medium level of skill'. Shih 2008: time on bottom-out hints correlates positively with learning; Mathews 2008: a high bottom-out rate goes with less learning.
  - limits: Review by the original authors. Most data are school geometry, step-based.
  - bears_on: Q118, Q147, H22, H23, P1 (gaming)
- **[koedinger_aleven2007]** Koedinger, K. R., & Aleven, V. (2007). Exploring the assistance dilemma in experiments with Cognitive Tutors. Manuscript dated Feb 2007; journal version Educational Psychology Review 19:239-264 from memory, not checked. <https://pslcdatashop.web.cmu.edu/KDDCup/FAQ/Koedinger-Aleven-EPR-07.pdf> — *read:* read in part (feedback timing and content, hints, mastery, worked examples, self-explanation, Mathan sections); *kind:* expert testimony (review of controlled studies); *population:* mixed: college (Lisp, Excel, chemistry), high school (geometry, chemistry)
  - design: Review
  - learning_measured: In the reviewed studies, yes.
  - delay_and_transfer: Mathan & Koedinger 2005 included retention and transfer measures.
  - findings_with_quotes: Corbett & Anderson 1995: immediate, flag and on-demand feedback all beat none; 'no difference in the learning results between the three feedback conditions'; immediate was ~3x faster. McKendree 1990, Geometry Proof Tutor: explanatory (goal) feedback beat yes/no on post-test error rate. Anderson 1989: explanatory hints 'help students learn faster, but not better'. McLaren et al. 2006, chemistry: worked examples added to tutored problems gave 'no benefit', replicated with college and high-school students. Schwonke et al. ('in press'; match to the 2009 CHB paper unverified): faded examples took 'significantly less instructional time to achieve better post-test outcomes on declarative knowledge and equal outcomes on procedural knowledge'. Typed self-explanations without feedback in a high school were reasonable 'less than 10% of the time'. Mathan & Koedinger 2005, 'intelligent novice' feedback: 'better on all measures, both immediate and robust learning measures'.
  - limits: Second-hand accounts of the primary studies. Manuscript version.
  - bears_on: Assistance dilemma (H23, H16); feedback timing; worked examples vs tutored practice; P3 (menu self-explanation with feedback)
- **[kalyuga2003]** Kalyuga, S., Ayres, P., Chandler, P., & Sweller, J. (2003). The expertise reversal effect. Educational Psychologist, 38(1), 23-31. <https://typeset.io/pdf/the-expertise-reversal-effect-5y3mqyx7oo.pdf> — *read:* read in part (abstract, worked-examples section); *kind:* expert testimony (review of controlled studies); *population:* other: adult trade apprentices and trainees (mechanical, electrical), database users, school pupils
  - design: Review
  - learning_measured: In the reviewed studies, yes (subsequent tests).
  - delay_and_transfer: Not detailed in the sections read.
  - findings_with_quotes: 'Instructional techniques that are highly effective with inexperienced learners can lose their effectiveness and even have negative consequences when used with more experienced learners.' Kalyuga et al. 2001, apprentices: 'With more experience in the domain, the superiority of worked examples disappeared' and problem solving became superior. Worked examples 'should be gradually faded out'.
  - limits: Technical procedural domains. No proof material.
  - bears_on: H18 (finding for oneself suits more experienced learners), H23/H16 (adapt guidance to the profile), H12
- **[kalyuga2007]** Kalyuga, S. (2007). Expertise reversal effect and its implications for learner-tailored instruction. Educational Psychology Review, 19, 509-539. <https://www.uky.edu/~gmswan3/EDC608/Kalyuga2007_Article_ExpertiseReversalEffectAndItsI.pdf> — *read:* read in part (fading/sequencing studies; rapid diagnostic assessment; adaptive instruction); *kind:* expert testimony (review of controlled studies); *population:* school pupils (algebra, coordinate geometry, kinematics); undergraduates (engineering, circuit analysis)
  - design: Review
  - learning_measured: Yes in the reviewed studies (pre/post knowledge gains).
  - delay_and_transfer: Not detailed.
  - findings_with_quotes: Reisslein et al. 2006, engineering students: 'novices benefited more from example-problem pairs, whereas experts benefited more from problem-example pairs and faded examples sequences'. First-step diagnostic: 'correlations (up to .92) ... test times reductions by factors of up to 4.9'. Rapid verification of proposed steps vs observed problem solving: r = .71 and .75. Adaptive fading driven by rapid tests: knowledge-gain ES 0.46 (Kalyuga & Sweller 2004) and 0.55 (2005). Future work: extending to 'poorly defined tasks'.
  - limits: Well-defined school and technical tasks. Largely Kalyuga's own studies. No proof material.
  - bears_on: H22/H23 (cheap stored-key step tests that track expertise), P3, the faded-item question
- **[mclaren2015]** McLaren, B. M., Adams, D. M., & Mayer, R. E. (2015). Delayed learning effects with erroneous examples: a study of learning decimals with a web-based tutor. International Journal of Artificial Intelligence in Education, 25, 520-542. <http://www.cs.cmu.edu/~bmclaren/pubs/McLarenAdamsMayer-DelayedLearningWithErrEx-IJAIED2015.pdf> — *read:* read in part (abstract, participants, gain and per-school results); *kind:* controlled study; *population:* school pupils (sixth grade, 390 analysed from 463)
  - design: Randomised. Erroneous examples (find, explain, fix a fictional student's error) vs supported problem solving with explanation; both conditions got correctness feedback. A replication of Adams et al. 2014.
  - learning_measured: Yes: pre, immediate post and delayed post tests.
  - delay_and_transfer: Delayed test one week after the post-test. Decimal procedures and concepts; no proof.
  - findings_with_quotes: The groups 'did not differ on an immediate post-test ... significantly better on a delayed test, given a week after the initial post-test (d=.33, for gain scores)'. The problem-solving group liked its intervention more (d=.21). School B: no significant difference at immediate (d=.10) or delayed (d=.2) test.
  - limits: School decimals misconceptions. The effect was absent in one of two schools. Errors were in calculations.
  - bears_on: 'Find the error' items (H1(iii)); teaching value of a stored-key form
- **[adams2014]** Adams, D. M., McLaren, B. M., Durkin, K., Mayer, R. E., Rittle-Johnson, B., Isotani, S., & van Velsen, M. (2014). Using erroneous examples to improve mathematics learning with a web-based tutoring system. Computers in Human Behavior (volume/pages not checked). <http://www.cs.cmu.edu/~bmclaren/pubs/AdamsEtAl-UsingErrExToImproveMathLearningWithWebTutoringSys-CHB2014.pdf> — *read:* abstract only (downloaded); *kind:* controlled study; *population:* school pupils (middle school, n=208)
  - design: Erroneous examples vs problem solving with feedback, web tutor
  - learning_measured: Yes
  - delay_and_transfer: Delayed posttest one week later
  - findings_with_quotes: 'students in the erroneous examples group performed significantly better on a delayed posttest administered one week later (d = .62)'. They were also 'more accurate at judging whether their posttest answers were correct (d = .49)'.
  - limits: Abstract only. Decimals.
  - bears_on: 'Find the error' items; calibration of self-marking (marked-by-learner form)
- **[richey2019]** Richey, J. E., Andres-Bray, J. M. L., Mogessie, M., Scruggs, R., Andres, J. M. A. L., Star, J. R., Baker, R. S., & McLaren, B. M. (2019). More confusion and frustration, better learning: the impact of erroneous examples. Computers & Education, 139, 173-190. <https://par.nsf.gov/servlets/purl/10155531> — *read:* read in part (abstract, background, participants, condition effects); *kind:* controlled study (re-analysis of the decimals experiments) plus observational affect analysis; *population:* school pupils (sixth grade, n=598, mean age 11.75)
  - design: Individually randomised: erroneous examples vs problem solving in a tutor. Log-based affect detectors.
  - learning_measured: Yes
  - delay_and_transfer: Delayed post-test 'One week after the initial five days'
  - findings_with_quotes: Immediate: 'F (2, 595) = 2.24, p = .14, d = 0.14'. Delayed: 'F (2, 595) = 15.83, p < .001, d = 0.27'. 'confrustion was negatively correlated with posttest and delayed posttest performance across conditions'. Students learned 'despite also experiencing greater confrustion rather than because of it'. Background: in Große & Renkl 2007, higher-prior-knowledge learners benefited more when scaffolding was low (known only from this account).
  - limits: Overlaps the samples of Adams 2014 and McLaren 2015. School decimals.
  - bears_on: 'Find the error' items; P1/affect
- **[dieterich2025]** Dieterich, S., Rumann, S., & Rodemer, M. (2025). Conditions for effective learning from erroneous examples: a systematic review. Educational Psychology Review, 37:94. <https://link.springer.com/content/pdf/10.1007/s10648-025-10071-x.pdf> — *read:* read in part (abstract, sample description, results for comparison groups 1-5); *kind:* expert testimony (systematic review of controlled studies); *population:* mixed: 26 school studies (grades 2-11), 12 university (semesters 1-6), 2 vocational; mathematics 26, medicine 7
  - design: Systematic review of 40 studies, vote-count by comparison type
  - learning_measured: Yes in the included studies
  - delay_and_transfer: 'Evidence on prior knowledge, cognitive load, and long-term effects appears to be contradictory'
  - findings_with_quotes: Erroneous vs correct examples: 'Nine of 21 comparisons showed benefits of ErrEx ... Eleven comparisons showed no significant differences ... one favored CorrEx'. Contrasting erroneous vs correct: 9 of 12 favour contrasting (incl. Große & Renkl 2007 Exp 1&2), 3 null (incl. Booth 2013 Exp 1). Erroneous vs problem solving: 7 of 14 favour erroneous examples (3 only at follow-up), 6 null (incl. McLaren et al. 2016 Exp 1&2), 1 favours problem solving. 'In all mathematical studies, the errors are integrated into the calculation path, a mathematical figure, or math problems'. Prompts to identify, explain and correct 'may also shift the balance ... toward cognitive overload'.
  - limits: Vote counting, no pooled effect sizes. No proof-level errors in any study.
  - bears_on: 'Find the error' items; H1(iii) (contrasting cases)
- **[renkl2023]** Renkl, A. (2023). Using worked examples for ill-structured learning content. In C. E. Overson et al. (Eds.), In Their Own Words (APA Division 2 e-book). <https://www.unh.edu/teaching-learning-resource-hub/sites/default/files/media/2023-06/itow-using-worked-examples-for-ill-structured-learning-content-renkl.pdf> — *read:* read in part (intro, theory, ill-structured specifics, mathematical argumentation and proof case; the other cases unread); *kind:* expert testimony; *population:* high-school (or first-year university) students in the proof studies described
  - design: Narrative chapter
  - learning_measured: Describes studies that did measure it
  - delay_and_transfer: n/a
  - findings_with_quotes: Heuristic worked examples (10+ pages, fictitious students going through Boero's phases) were developed 'for high-school (or first-year university) students as a prerequisite for finding proofs'. Hilbert et al. 2008 prompts (multiple-choice phase plus a written justification) 'proved to be effective in an experimental test'. 'Hilbert et al. (2008) found that such gaps, especially when combined with self-explanation prompts, have detrimental effects ... direct the learners' attention away from the learning domain of proving to the exemplifying domain'. Low prior knowledge in the exemplifying domain led to poor outcomes. Such studies are 'kick-off interventions'.
  - limits: Author's own summary of his group's work.
  - bears_on: Completion items in proofs; H3 (technique vs content level); H18
- **[fyfe_rj2015]** Fyfe, E. R., & Rittle-Johnson, B. (2015). Feedback both helps and hinders learning: the causal role of prior knowledge. Journal of Educational Psychology (online first 2015; 108(1) volume from memory, not checked). <https://news.vanderbilt.edu/files/FyfeRittleJohnson2015_JEP.pdf> — *read:* read in part (abstract, introduction, participants); *kind:* controlled study; *population:* school pupils (2nd-3rd grade; Exp1 N=108, Exp2 N=101)
  - design: Exp1: randomised 2x2, induced strategy knowledge x verification feedback. Exp2: no feedback vs immediate vs summative correct-answer feedback.
  - learning_measured: Yes (posttest on math equivalence)
  - delay_and_transfer: Not read
  - findings_with_quotes: 'Feedback had positive effects for children who were not taught a correct strategy, but negative effects for children with induced knowledge of a correct strategy.' Exp2: 'Again, feedback had negative effects relative to no feedback.'
  - limits: Young children, school procedure
  - bears_on: Feedback content and timing; H23 (adapt feedback to the profile)
- **[cody2021]** Cody, C., Maniktala, M., Lytle, N., Chi, M., & Barnes, T. (2021). The impact of looking further ahead: a comparison of two data-driven unsolicited hint types on performance in an intelligent data-driven logic tutor. arXiv:2102.05741 (also par.nsf.gov/servlets/purl/10431741). <https://arxiv.org/pdf/2102.05741> — *read:* read in part (abstract, related work, method, posttest results); *kind:* controlled study; *population:* undergraduates (discrete mathematics for computer scientists, NC State, Fall 2018)
  - design: Stratified-random assignment: Next-Step hints (n=71) vs Waypoint/subgoal hints (n=72), 56/58 analysed; Deep Thought propositional-logic proof tutor used as homework
  - learning_measured: Yes: in-tutor posttest of 4 non-isomorphic proof problems with no help
  - delay_and_transfer: No delay. The posttest is proof construction in a formal propositional system.
  - findings_with_quotes: 'Next-Step hints were more beneficial for the majority of students in terms of time, efficiency, and accuracy on the posttest'. Total Steps 'F (2, 111) = 3.73, p = 0.02'. Prior work: hints made students '3 times more likely to complete the tutor'.
  - limits: No no-hint control. Propositional logic only. Immediate test.
  - bears_on: H20 (tutor checks each proof step), hint form within a checked-proof environment, P3 (data-driven hints computed in advance)
- **[hilbert2008]** Hilbert, T. S., Renkl, A., Kessler, S., & Reiss, K. (2008). Learning to prove in geometry: learning from heuristic examples and how it can be supported. Learning and Instruction, 18, 54-65. <> — *read:* known only from another source's account (Renkl 2023 chapter; a search snippet quoting Kollar et al. 2014); *kind:* controlled study (per the accounts); *population:* school pupils (grade 8, per the Kollar et al. account)
  - findings_with_quotes: Per Renkl 2023: prompts tied to the heuristic phases 'proved to be effective', and fill-in gaps 'have detrimental effects'. Per the Kollar account: heuristic examples beat an instructional text for 'conceptual knowledge on mathematical argumentation'.
  - limits: Not read. n and test details unknown.
- **[reiss2008]** Reiss, K. M., Heinze, A., Renkl, A., & Groß, C. (2008). Reasoning and proof in geometry: effects of a learning environment based on heuristic worked-out examples. ZDM, 40, 455-467 (pages from memory, not checked). <https://link.springer.com/article/10.1007/s11858-008-0105-0> — *read:* search snippet only; *kind:* controlled study (classroom, per snippet); *population:* school pupils (grade 8, n=243)
  - findings_with_quotes: Per snippet: heuristic worked examples were more effective than usual instruction, and students with an insufficient understanding of proof benefited.
  - limits: Not read
- **[mathan_koedinger2005]** Mathan, S. A., & Koedinger, K. R. (2005). Fostering the intelligent novice: learning from errors with metacognitive tutoring. Educational Psychologist, 40(4) (from memory, not checked). <> — *read:* known only from another source's account (Koedinger & Aleven 2007); *kind:* controlled study; *population:* undergraduates (Excel tutor; per account)
  - findings_with_quotes: Intelligent-novice delayed feedback beat expert-model immediate feedback 'on all measures, both immediate and robust learning measures'.
  - limits: Not read
- **[mclaren2006chem]** McLaren, B. M., Lim, S., Gagnon, F., Yaron, D., & Koedinger, K. R. (2006). Studying the effects of personalized language and worked examples in the context of a web-based intelligent tutor. ITS 2006. <> — *read:* known only from another source's account (Koedinger & Aleven 2007); *kind:* controlled study; *population:* undergraduates and high-school pupils (chemistry)
  - findings_with_quotes: Worked examples interleaved with tutored problems gave 'no benefit'; 'replicated with both college and high school students'.
  - limits: Not read. Chemistry.
- **[schworm_renkl2006]** Schworm, S., & Renkl, A. (2006). Computer-supported example-based learning: when instructional explanations reduce self-explanations. Computers & Education, 46(4), 426-445. <> — *read:* known only from other sources' accounts (Aleven 2016; Bisra 2018); *kind:* controlled study; *population:* not stated in the accounts read
  - findings_with_quotes: On-demand instructional explanations were effective but less so than self-explanation prompts, and 'can undermine the effectiveness of self-explanation prompts' when both are available.
  - limits: Not read

### Unread important
- Hilbert, Renkl, Kessler & Reiss 2008, Learning and Instruction 18:54-65, doi:10.1016/j.learninstruc.2006.10.008 (heuristic proof examples; the gaps result)
- Reiss, Heinze, Renkl & Groß 2008, ZDM, https://link.springer.com/article/10.1007/s11858-008-0105-0
- Reiss & Renkl 2002, ZDM 34:29-35, doi:10.1007/BF02655690
- Feng, Heffernan & Koedinger 2009, UMUAI 19(3):243-266, doi:10.1007/s11257-009-9063-7 (journal version; also Feng dissertation https://web.cs.wpi.edu/~mfeng/feng_dissertation_final.pdf)
- Booth, Lange, Koedinger & Newton 2013, Learning and Instruction 25:24-34, doi:10.1016/j.learninstruc.2012.11.002
- Große & Renkl 2007, Learning and Instruction 17(6):612-634, doi:10.1016/j.learninstruc.2007.09.008
- Atkinson, Renkl & Merrill 2003, J Educ Psych 95(4):774-783 (backward fading + prompts); Renkl & Atkinson CogSci fading paper https://escholarship.org/content/qt81b9j9hs/qt81b9j9hs.pdf (fetch failed)
- Schwonke et al. 2009, Computers in Human Behavior 25:258-266 (worked examples vs Cognitive Tutor)
- Shute 2008, Review of Educational Research 78(1) 'Focus on formative feedback' (ETS RR-07-11 fetch failed)
- Rittle-Johnson, Loehr/Durkin 2017 ZDM 49:599-611, https://link.springer.com/article/10.1007/s11858-017-0834-z (author order unresolved)
- Rittle-Johnson & Loehr 2017 Psychonomic Bulletin & Review 24(5):1501-1510 'Eliciting explanations: constraints on when self-explanation aids learning' (counter-evidence)
- Fyfe & Rittle-Johnson 2016, J Exp Child Psych 147:140-151 (feedback timing), ERIC ED566264
- Stamper, Eagle, Barnes & Croy 2011 AIED (logic tutor hints), doi:10.1007/978-3-642-21869-9_45; IJAIED journal version https://content.iospress.com/articles/international-journal-of-artificial-intelligence-in-education/jai029
- Mathan & Koedinger 2005, Educational Psychologist (intelligent novice feedback)
- Razzaq & Heffernan 2009/2010 (hints on demand vs proactive; hints vs worked solutions)
- McLaren, van Gog et al. 2016 (chemistry erroneous examples)
- Barbieri et al. 2023 meta-analysis of erroneous/correct examples in mathematics (cited by Dieterich 2025)
- van Gog, Paas & van Merriënboer completion-problem studies; Kalyuga & Renkl 2010 (not searched)
- Chi et al. 1989 / Chi, de Leeuw et al. 1994 (self-explanation originals; not searched)
- Educational Studies in Mathematics doi:10.1007/s10649-017-9754-7 (surfaced in the Hodds replication search; title not checked)
- Alcock, Hodds, Roy & Inglis 2015 Notices AMS 'Investigating and improving undergraduate proof comprehension' https://typeset.io/pdf/investigating-and-improving-undergraduate-proof-3h75lpbbh1.pdf
- Roll et al. 2011 Learning and Instruction (Help Tutor), downloaded but not read: /tmp/claude-0/-home-user-arche/77ec6397-1a9c-5f64-9364-cdc3fc547288/scratchpad/sources/worked/roll2011.pdf

### Refused or failed
- eScholarship PDFs returned empty or HTML, twice for qt81b9j9hs (with and without ?t=reckzt), plus qt66v8b7nc, qt8rh5w6cp, qt9dk851ck, qt31r4s7c7, qt26h2g5xf
- https://faculty.engineering.asu.edu/mre/wp-content/uploads/sites/31/2020/02/Exp_Rev_LI06.pdf returned HTML, not a PDF
- Kollar, Ufer et al. 2014 Augsburg PDF (opus.bibliothek.uni-augsburg.de/opus4/files/45482/...) download failed
- https://www.ets.org/Media/Research/pdf/RR-07-11.pdf (Shute) returned a non-PDF page (URL guessed from memory)
- LearnLab wiki page on Schwonke worked examples: 'Page not found'
- core.ac.uk/download/159082292.pdf and 77937878.pdf returned HTML
- No search was refused. 16 searches were used, one over the ~15 budget, for the Hodds replication check.

Searches used: 16


## Strand: formal: proof assistants, structured proof editors and controlled-natural-language checkers as exercises

**Summary.** I found no study that assigned learners to a proof assistant or to no proof assistant and then measured paper proof writing; the 2025 survey of the field agrees that comparative evaluation is "still at its debut". The best evidence is one self-selected quasi-experiment (Otte et al. 2026, Waterproof, Utrecht: 16 active users vs 46 controls, adjusted for pretest). Users wrote more explicit paper proofs, but the effect on grades was positive and not significant (p ≈ 0.1). Two small comparisons with volunteers (Thoma & Iannone 2021, 7 Lean users; Bottoni et al. 2025, 5 Lean users) found better exam scores and tidier, goal/sub-goal proofs. Self-selection and extra mathematics time confound both, and both sets of authors say so. Course reports show transfer can fail. In Bohne & Kreitz, Coq exam items scored 90-100% and a textbook proof from scratch 38%. In Keenan et al. 2026, a click-based tool design was followed by the weakest paper-exam induction scores in the five semesters charted, though exam questions differed between semesters. Scores recovered once students had to write the steps. The four controlled studies all test design variants inside sentential-logic tutors: interface, hint type, or hints vs none. Their outcomes are measured inside the tool or are unknown. Overall, 21 of the 25 records are observation, testimony or inference (confidence moderately high; the denominator is what I recorded). The one consistent effect, seen only in observation, is fluency in the language and form of proof (H1 i). Nothing measured H1 ii-iii, and technique transfer only in sentential logic (H3). A formal check certifies only that a goal was closed under given definitions and automation, not by which idea. Learners report closing goals by guessing ("I write the code that will work even if I don't know why it will work") and by random clicking (48% in one deployment). Every population is a first-year transition-to-proof, introductory logic or CS course with teachers present. There is no evidence on self-directed adults or on material beyond the first year (H12).

### Answers

- **Q:** Is there controlled evidence that working in a proof assistant improves paper proof writing or understanding?
  **A:** No, if 'controlled' means the researchers assigned the condition. No study randomises or matches learners to proof assistant vs none with paper proofs as the outcome. The closest is a self-selected quasi-experiment with a pretest covariate (Otte et al. 2026, Waterproof; 16 active vs 46 control). It found more explicit paper proofs (witnesses, case signposts), and an effect on paper-quiz grades that was positive but not significant (p ≈ 0.1). Volunteer comparisons (Thoma & Iannone 2021, n=7 Lean; Bottoni et al. 2025, n=5) found better exams and tidier proofs, confounded by self-selection and extra mathematics time. Course reports show transfer can fail: Coq items scored 90-100% and a textbook proof from scratch 38% (Bohne & Kreitz). A click-based design was followed by the weakest paper-exam induction scores in the semesters charted, with exam questions that differed (Keenan et al. 2026). Randomised studies exist only for hint design inside sentential-logic tutors, with in-tutor outcomes (Cody 2018, 2021). *(confidence: moderately high; basis: otte2026, thoma2021, zurich2025, bohne2018, keenan2026, cody2018, cody2021 (read); survey2025 states that no comparative study exists; Otte et al. claim to be the first with a control group; a targeted WebSearch found no RCT.)*
- **Q:** What fraction of the literature is observation or testimony?
  **A:** 21 of the 25 records here (84%) are observation, expert testimony or inference. The denominator is what I recorded, not the whole literature, and 7 of the 25 are known only from an abstract, a snippet or another source's account. The 4 controlled studies (Scheines & Sieg; Cody 2018; Cody 2021; Stamper 2011, snippet only) all compare design variants inside sentential-logic tutors: interface, hint type, hints vs none. None compares proof-assistant use against no proof assistant on paper proofs. *(confidence: high for this set; moderate as an estimate for the field; basis: Tally in the notes; grading rule: 'controlled' only where researchers assigned the condition.)*
- **Q:** What can and cannot a formal checker measure?
  **A:** It can certify, step by step, that a stated goal is closed under given definitions, library and automation. It can log time, backtracking and hint use. Constrained languages can force explicit moves: witnesses, case splits, goal announcements. It cannot tell which idea closed the goal, or whether the learner understood or reached it by guessing and automation. Learners report both: "I write the code that will work even if I don't know why it will work"; 48% in one deployment said they could finish by "clicking randomly". It cannot tell whether the learner can write the proof on paper. It says nothing about H1 ii-iii (uses and connections; near neighbours). Its acceptance boundary is set by automation that its designers call "often inconsistent": it accepts proofs missing important steps and rejects correct ones. Feedback is mostly binary, and error messages are often unusable (Diproche: 19% could locate errors from them). A pass also presupposes skill with the tool's language. For H22, pass/fail is a contaminated signal unless the exercise blocks guessing and automation paths. *(confidence: moderate (mostly expert testimony, learner reports and inference); basis: wemmenhove2024, massot2024, kerjean2022, tranminh2023, iannone2025dime, keenan2026, carl2022, survey2025, leachkrouse2026)*
- **Q:** What do learners report about working with a checker (dependence, frustration, time cost)?
  **A:** Dependence: some skip the paper draft and work directly in Isabelle (ProofBuddy). Some rely on automation and are slowed on paper ("stuff I use simp for"). Some leave the inductive step blank on paper after tool practice (Hazel v1). Frustration: "a single, hard-to-notice typo can cause an entire proof step to be rejected" (Waterproof); only 19% could identify errors from Diproche messages; Lean handling was "difficult to very difficult (100%)" in one class of 64. Time cost: 28% called Diproche "too time-consuming"; many Imperial students judged Lean "not worth the time investment" (abstract); Waterproof use faded after week 3. Liked: immediate feedback (58% of Diproche likes). Self-reported gains are in structure and vernacular (about 60-70%), much less in finding ideas or avoiding false inferences (24-51%). *(confidence: moderate (self-report); basis: karsten2025, zurich2025, keenan2026, wemmenhove2024, carl2022, tranminh2023, iannone2023 (abstract), otte2026, kerjean2022)*

### Forms

- **Tactic-language proof assistant exercise (Lean, Coq/Rocq, Isabelle; e.g. Natural Number Game)** — can: That a formally stated goal is closed under given definitions, library and automation; fluency in the formal language; process data (time, attempts, tactics used) if logged. | cannot: Which idea was used; understanding vs guessing or automation ("I write the code that will work even if I don't know why it will work"); ability to write the proof on paper; H1 ii-iii. Results are confounded by Lean/Coq skill; the setter's formalisation must be right. | teaching: Observation only. Volunteers show tidier proofs and better exams (thoma2021, zurich2025; confounded). Transfer to textbook proofs is weak in course reports (bohne2018, knobelsdorf2017 abstract, karsten2025). No controlled study.
- **Controlled-natural-language layer over a proof assistant (Waterproof on Rocq, Verbose Lean)** — can: As above, plus enforced explicit proof moves (signposted cases and goals, chosen witnesses) in text close to paper. | cannot: As above. The automation boundary is arbitrary: it accepts proofs missing intermediate steps and rejects correct ones. Rigid syntax ("aussi rigide que dans un langage de programmation"). | teaching: One self-selected quasi-experiment (otte2026): more explicit paper proofs; grade effect p ≈ 0.1, not significant. wemmenhove2026 (others' account): more variables introduced and goals announced, but more missed domain checks. Testimony of better transfer (massot2024, wemmenhove2024).
- **CNL proof text checked by an automated prover (Diproche, Naproche, Lurch)** — can: Whether each asserted step can be justified by an ATP in a restricted domain. Diagnosis of typical errors via false-rule 'anti-ATP' (Diproche; known only from survey2025's account). | cannot: Step size and choice of idea. Learners mostly could not use its messages (19% could locate errors). | teaching: Learner survey only (carl2022: 228 students, no control). No Lurch outcome data found.
- **Point-and-click proof construction (Edukera, D∃∀duction, Hazel Prover v1, proof by pointing)** — can: Completion of a derivation; possibly the click sequence. | cannot: Understanding. Random clicking reported by 48% in Hazel v1, and by 21% in Kerjean et al. as cited by Keenan et al. There is no written trace, so no evidence of paper proof. | teaching: keenan2026: paper-exam induction scores fell with a click design and recovered once students had to write steps (historical comparison, caveated). kerjean2022 and tranminh2023: testimony and surveys that the transfer to written proof is "pas du tout automatique".
- **Natural-deduction logic tutor with step checking and hints (Deep Thought, Carnegie Proof Tutor/AProS, Carnap)** — can: Validity of each step in sentential or first-order logic; hint use, time, errors; logical equivalence of a formalisation (Carnap). | cannot: Proof-level mathematics beyond logic; transfer to mathematical proof writing. | teaching: The only controlled studies in this strand. scheines1994: an interface allowing forward and backward work raised hard-problem midterm scores, 45 vs 72%, p = .026, about 11 per group, test in the tool. cody2018/2021: randomised hint type; next-step hints beat waypoints on an in-tutor posttest. stamper2011 (snippet only): hints vs none. mostafavi2017: completion and dropout, historical controls. Outcomes are in the tool; sentential logic only.

### Studies

- **[survey2025]** Tran Minh, F., Gonnord, L., Narboux, J. (2025). Proof Assistants for Teaching: a Survey. ThEdu'24, EPTCS 419:1-27. <https://arxiv.org/abs/2505.13472> — *read:* read in full (main text; bibliography consulted for references); *kind:* inference (literature survey); *population:* mostly undergraduates (survey of courses and tools)
  - design: narrative survey of teaching experiments and tools
  - learning_measured: n/a
  - delay_and_transfer: n/a
  - findings_with_quotes: "the evaluation of the impact of these tools from a didactic point of view and their use for teaching mathematics is still at its debut." "there are relatively few analyses of the impact of such new student skills on the concrete ability to understand and write classical 'pen and paper' proofs". It names only Thoma & Iannone and Bohne & Kreitz. "there has been no systematic comparative study that would favor one proof assistant over another." "Error messages returned by the assistant are generally not usable by students: the feedback is therefore binary." On Verbose Lean, "According to the author ... using it improves students' performance while transitioning to handwritten proofs" (testimony). CoqWeb's designers removed auto-inferred tactics because "it was too much an invitation to click without relating it to any concept".
  - limits: Narrative, not systematic; no quality appraisal of the studies.
  - bears_on: what a checker measures (binary feedback); H20; state of the evidence
- **[thoma2021]** Thoma, A., Iannone, P. (2022). Learning about Proof with the Theorem Prover LEAN: the Abundant Numbers Task. IJRUME 8:64-93. doi 10.1007/s40753-021-00140-1 <https://ueaeprints.uea.ac.uk/id/eprint/81058/1/Published_Version.pdf> — *read:* read in full; *kind:* observation (non-equivalent comparison, self-selected); *population:* undergraduates: first-year mathematics, transition-to-proof module, 'a research-intensive university in the UK' (Imperial is an inference from author affiliation and the Xena footnote)
  - design: Exploratory study. Voluntary Lean workshops. 157 students reported their Lean use (18 users vs 139 non-users). Interviews: the abundant-numbers task was analysed for 36 students (7 Lean vs 29 non-Lean). Not randomised; no proof-writing pretest; test-1 marks used as a baseline.
  - learning_measured: Paper proof of an unfamiliar statement, scored 0-4, late in term; also final exam marks. No pre/post on proof writing.
  - delay_and_transfer: Transfer to producing a paper proof of an unseen statement, yes. No delayed retest.
  - findings_with_quotes: Baseline "(just) not significant (t (155) = 1.68, p = 0.10)". Exam adjusted for test 1: "(F (1, 154) = 9.60, p = 0.002, partial eta2 = 0.06)". Score 4: Lean 3/7 (43%) vs non-Lean 4/29 (13.8%). Score 1: 1/7 vs 16/29. Lean users showed "accurate and correct use of mathematics language and symbols" and "overt break down of proofs in goals and sub-goals". The authors attribute the exam effect to extra workshops: it "was to be expected as those students engaged in more mathematics workshops ... and did so voluntarily". They also write "we cannot claim any finding regarding achievement of correct proofs". Counter-case: one weak Lean user's "attempt to formalisation is extreme for this simple proof" and "the emphasis on the language and symbolism distracted him".
  - limits: n=7 self-selected Lean users; extra mathematics time and motivation; one elite site; one task; coding mostly by the first author.
  - bears_on: H1 (i) fluency in language; proofs (structure); transfer to paper
- **[zurich2025]** Bottoni, M.L., Cattaneo, A.S., Sacikara, E. (2025). Teaching 'Foundations of Mathematics' with the Lean Theorem Prover. arXiv 2501.03352v3. <https://arxiv.org/abs/2501.03352> — *read:* read in part (methods, results 4.1-4.5, questionnaire; Lean tactic tutorial skipped); *kind:* observation (non-equivalent comparison, volunteers); *population:* undergraduates: first-year mathematics, University of Zurich
  - design: Pilot replicating Thoma & Iannone. 11 voluntary Lean sessions. Interviews: 5 Lean vs 4 non-Lean. Exam: 5 vs 52. Not randomised. One Lean student already held a Bachelor's in Informatics and had Lean experience.
  - learning_measured: Interview proof tasks (graded, not blind) and final exam; exercise sheet 1 used as baseline.
  - delay_and_transfer: End-of-course paper exam (transfer to producing proofs); no delayed test.
  - findings_with_quotes: Sheet 1 means: 18.7 vs 18.2 (out of 20). Exam: 46 vs 34.9 (out of 60). t-test: interviews p = 0.49, exam p = 0.006. Mann-Whitney: interviews p = 0.54, exam p = 0.04. Authors: "Our sample is too small to draw any significant conclusions about the effect of teaching with Lean". A student: "I've learned to start out in a very mechanical way, almost like mathematical muscle memory. I attribute this to Lean". Another lost exam time on "annoying algebraic manipulations ... (stuff I use simp for)". Copilot was disabled "as it simplified some exercises too much".
  - limits: n=5; self-selection; tutor contact; non-blind grading ("some criteria ... may have been stretched slightly").
  - bears_on: H1 (i); dependence on automation; Lean skill as prerequisite
- **[bohne2018]** Bohne, S., Kreitz, C. (2018). Learning how to Prove: From the Coq Proof Assistant to Textbook Style. ThEdu'17, EPTCS 267:1-18. <https://arxiv.org/abs/1803.01466> — *read:* read in part (intro, sec. 4 Hamburg results, sec. 8 observations/feedback/exam, sec. 9-10; sections defining the intermediate proof styles only skimmed); *kind:* observation (course report, no comparison group); *population:* undergraduates: computer science (Hamburg 2016, n not stated; Potsdam 2017, 12 students, 9 sat the exam)
  - design: Coq first, then three intermediate proof styles bridging to textbook proofs. Exam results by task type. Two different cohorts.
  - learning_measured: Final exam only (no pretest).
  - delay_and_transfer: Transfer to textbook (paper) proofs measured within the exam; no delay.
  - findings_with_quotes: Hamburg 2016 exam (% of points): "Proving a propositional-logic-theorem in Coq 100.00"; FOL theorem in Coq 90.34; "Developing a corresponding textbook proof 53.23"; "Developing a textbook proof from scratch 37.82". "the further the task is away from Coq the worse the results." Potsdam 2017: textbook proof from scratch 52.96 ("increased to 53%"; different cohort and task). Students rated course usefulness "only between low and medium". "a few students were not even able to start a solution". "the difficulty and the value of transferring the skill of proving in a proof assistant to the skill of textbook proving is extremely underestimated." They propose fading feedback so students "become independent of feedback eventually".
  - limits: Tiny n; no control; exam tasks differ between cohorts.
  - bears_on: transfer to producing paper proofs; dependence on checker
- **[knobelsdorf2017]** Knobelsdorf, M., Frede, C., Bohne, S., Kreitz, C. (2017). Theorem Provers as a Learning Tool in Theory of Computation. ICER 2017, 83-92. doi 10.1145/3105726.3106184 <https://doi.org/10.1145/3105726.3106184> — *read:* abstract only (OpenAlex). Also known from the accounts of Bohne & Kreitz 2018 and Wemmenhove et al. 2024.; *kind:* observation ("mainly qualitative observational data"); *population:* undergraduates: computer science (theory of computation)
  - design: Educational design research; Coq course.
  - learning_measured: Unknown from the abstract.
  - delay_and_transfer: Per Wemmenhove et al.'s account, paper proofs were compared with Coq proofs.
  - findings_with_quotes: Abstract: "students were profiting strongly from the system's immediate feedback and scaffolding." Per Wemmenhove et al. 2024's account: "students in a small course involving COQ performed worse at writing proofs with pen and paper than with COQ itself", possibly because scaffolding "was not carefully dismantled".
  - limits: Not read; small course.
  - bears_on: transfer failure; scaffolding dependence
- **[otte2026]** Otte, P., Bos, R., Commelin, J., Portegies, J. (2026). The Educational Proof Assistant Waterproof in an Introductory Proof Course: Proof Construction and Learning Processes. arXiv 2606.26809. <https://arxiv.org/abs/2606.26809> — *read:* main text read in full; appendices not read; *kind:* observation (non-equivalent comparison: quasi-experiment with self-selected use, concurrent controls, pretest covariate); *population:* undergraduates: first-year mathematics (incl. double majors), Utrecht University
  - design: 199 enrolled, 80 consented. 16 active Waterproof users (5 or more exercises), 18 inactive, 46 controls in other teachers' groups. Linear mixed model with pretest and secondary-school grade as fixed effects and teacher and programme as random effects. Coded proof structure. Surveys. 136 observed sessions.
  - learning_measured: Paper quiz in week 2 (pretest-adjusted); proof-structure coding.
  - delay_and_transfer: Transfer to paper proofs, with no delay (the quiz came while Waterproof was in use). Anecdotal Waterproof-style proofs in Dutch on the final exam.
  - findings_with_quotes: "The number of exercises done in Waterproof has a positive but not statistically significant effect (p ≈ 0.1)" (0.189 SD, SE 0.113). Codes per participant, active vs control: exists-intro 2.31 vs 1.48; or-elim 1.44 vs 0.70; signpost-case 4.31 vs 2.78; signpost-concl 1.62 vs 2.20. "students who actively use Waterproof produce more explicit proofs". "If we combine this with the grades not being significantly higher, this points to the difference being something that is not in the rubric". "Waterproof users might not perceive Waterproof hints or error messages as feedback. Generally, Waterproof produces a lot of errors". "Very few students continued using Waterproof after" week 3.
  - limits: Self-selection; teacher effect (the two Waterproof teachers were shaped by proof assistants); groups partly by study programme; dual teacher-researcher role. Authors: "evidence pointing towards an effect rather than as proof of a causal one."
  - bears_on: H1 (i) explicit proof language; transfer to paper; what the checker feedback is perceived as
- **[wemmenhove2024]** Wemmenhove, J. et al. (2024). Waterproof: Educational Software for Learning How to Write Mathematical Proofs. ThEdu'23, EPTCS 400:96-119. <https://arxiv.org/abs/2211.13513> — *read:* read in part (sec. 1, sec. 5 Use in Education, sec. 6 Discussion, sec. 7 Conclusion); *kind:* observation and expert testimony (informal surveys and conversations); *population:* undergraduates: first-year mathematics, TU Eindhoven Analysis 1 (about 175 per year; optional use; about 100 started and about 76 finished, approximate)
  - design: Optional Waterproof homework, auto-graded; informal evaluation.
  - learning_measured: No
  - delay_and_transfer: Informal observation of Waterproof phrasing in handwritten homework and exams.
  - findings_with_quotes: Homework is "graded automatically ... on a binary scale". "Sometimes also correct proof steps are rejected by Waterproof". Students keep "rewriting their proof multiple times in different ways until it is accepted". "some exercises can be solved almost directly by the automation system. This teaches wrong behavior to students since a proof might be accepted as complete without including some important intermediate steps." "a single, hard-to-notice typo can cause an entire proof step to be rejected." On transfer: "this claim needs to be backed up by a proper study." Cites panel testimony: "students were able to master creating proofs with the proof assistant, but their handwritten proofs left much to be desired."
  - limits: No study design; authors call it preliminary.
  - bears_on: what a checker certifies; frustration; transfer
- **[wemmenhove2026]** Wemmenhove, J., Hoofd, N., Schuler-Meyer, A., Portegies, J. (2026). Comparative analysis of student proof structure following the use of Waterproof. To appear, ThEdu'25 post-proceedings. <https://arxiv.org/abs/2606.01875 (source of the account)> — *read:* known only from other sources' accounts (Otte et al. 2026; Waterproof Editor paper arXiv 2606.01875, read in part); *kind:* observation (comparison; design unknown); *population:* probably undergraduates, TU Eindhoven (inference)
  - design: Unknown
  - learning_measured: Proof structure of paper proofs (per accounts)
  - delay_and_transfer: Paper proofs (per accounts)
  - findings_with_quotes: Per arXiv 2606.01875: "Waterproof users did introduce variables more often and they announced the goal to be proven more frequently, but at the same time they were more likely to forget to check domain conditions in quantifiers." Per Otte et al.: increased signposting, "mainly ... of the goal".
  - limits: Not read; not yet published.
  - bears_on: H1 (i); transfer of tool artefacts (negative as well as positive)
- **[massot2024]** Massot, P. (2024). Teaching Mathematics Using Lean and Controlled Natural Language. ITP 2024, LIPIcs 309, 27:1-27:19. <https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ITP.2024.27> — *read:* read in part (intro, goals and challenges, related work, conclusion); *kind:* expert testimony; *population:* undergraduates: first-year, Universite Paris-Saclay (Orsay), about 5 years of use
  - design: Design paper (Verbose Lean); no data
  - learning_measured: No
  - delay_and_transfer: Testimony about transfer to paper
  - findings_with_quotes: "a proof assistant syntax that is very different from paper proofs makes it a lot harder to transfer proving skills to paper". The controlled natural language "was tried only because of our frustration with the difficulty to transfer skills from the computer to paper. But it has been a lot more effective than what we anticipated". Limits: "their anecdotal nature, ... we did not try to use this tool with really weak students." "the goal of this language is not to be easier to write, it is to be easier to transfer to paper." Deciding what automation should treat as obvious "is an extremely vague specification. In practice it is even often inconsistent". Tautology exercises made students lose "faith in the usefulness of rigorous logical reasoning".
  - limits: Testimony by the tool's author.
  - bears_on: what a checker certifies (automation boundary); transfer; design
- **[carl2022]** Carl, M., Lorenzen, H., Schmitz, M. (2022). Natural Language Proof Checking in Introduction to Proof Classes - First Experiences with Diproche. ThEdu'21, EPTCS 354:59-70. <https://arxiv.org/abs/2202.08131> — *read:* read in part (intro, course setup, sec. 5 results and student evaluation); *kind:* observation (submissions and learner survey; no control); *population:* undergraduates: first-semester prospective school teachers (primary, secondary, vocational), Flensburg; 228 participants, 127 survey responses
  - design: Diproche used course-wide; a control group was "discarded for ethic reasons"
  - learning_measured: No (success rates on Diproche exercises; self-report)
  - delay_and_transfer: No
  - findings_with_quotes: Of 184 attempted set-theory solutions, "104, or about 57%, were reported by the system as correct". "Only 19% reported being able to identify errors in their proof text when given Diproche error messages, and only about a third (33%) ... were able to use Diproche feedback to improve a proof text." Dislikes: hard to find mistakes from messages (67%), "too time-consuming" (28%), too "meticulous" (28%). Self-reported positive effect on proof understanding 27%, vernacular 61%, structuring 62%, avoiding false inferences 24%. Flagged errors such as "(2z)^3 = 2z^3" were left uncorrected.
  - limits: Self-report; no learning test.
  - bears_on: CNL+ATP checker; H1 (i) self-report; frustration and time cost; H20
- **[kerjean2022]** Kerjean, M., Le Roux, F., Massot, P., Mayero, M., Mesnil, Z., Modeste, S., Narboux, J., Rousselin, P. (2022). Utilisation des assistants de preuves pour l'enseignement en L1 - Retours d'expériences. Gazette SMF 174. <https://hal.science/hal-03979238> — *read:* read in part (Orsay Lean 'Bilan', D∃∀duction section, Edukera surveys, closing discussion); *kind:* expert testimony (teaching reports) with learner surveys; *population:* undergraduates, first year (L1): Orsay (Lean); Jussieu (D∃∀duction: about ten volunteers in 2021, then 2 groups of 16 in 2022, "environ 5% des effectifs du portail 'Sciences formelles'"); Montpellier and Strasbourg (Edukera)
  - design: Course reports; Montpellier survey n=57
  - learning_measured: Orsay exam percentages only; no comparison
  - delay_and_transfer: Orsay exam had both a Lean part and a paper write-up of the same proof
  - findings_with_quotes: Orsay: "Il n'y a pas eu d'étude didactique sérieuse permettant d'étayer cette impression". "68% des copies ont su convaincre l'ordinateur" and "58% des copies ont obtenu au moins 75% des points attribués à la rédaction sur papier de cette démonstration". D∃∀duction: "Contrairement à ce qu'on aurait pu penser, ce passage n'est pas du tout automatique !". Writing up is needed "pour les empêcher de se contenter de cliquer sans comprendre". Edukera survey: help with proof structure 70%, "trouver les idées pour les preuves (51%)". "des étudiant·e·s semblent parvenir à réaliser des preuves sans vraiment comprendre ce qu'ils ou elles ont fait". "Les assistants de preuves ne prennent pas en charge l'aspect sémantique, ni la dimension explicative". Risk of "un effet pilote-automatique". "L'usage d'assistants de preuve ne peut se substituer à un enseignement plus classique de la démonstration".
  - limits: Testimony; no controls. Keenan et al. cite a '21% random clicking' figure from this paper that I could not find in the extracted text.
  - bears_on: what a checker cannot measure (understanding vs syntax); H1; point-and-click forms
- **[tranminh2023]** Tran Minh, F. (2023). Use of two proof assistants in an introduction to proof course: an experiment. Research report, Grenoble INP. hal-04705617 <https://hal.science/hal-04705617> — *read:* read in part (abstract, context, results, interpretation); *kind:* observation (learner survey); *population:* undergraduates: first-year engineering school (computing/electronics), class of 64
  - design: Edukera and Lean used in parallel; end-of-course questionnaire
  - learning_measured: No
  - delay_and_transfer: No
  - findings_with_quotes: Edukera ease of use 87%; "25% think that it was of no help in understanding the role of proof or in learning how to construct proofs". Lean handling "difficult to very difficult (100%)". "18% assert that the feedback is binary ... but does little to help them find the source or cause of the error". "5% express a misunderstanding in the case of a correct proof". The author asks "whether it is possible to answer correctly through trial and error without developing a deep understanding or an ability to construct a written proof."
  - limits: Self-report only.
  - bears_on: what a checker measures; Lean skill as prerequisite
- **[karsten2025]** Karsten, N., Eiken, K.J., Nestmann, U. (2025). ProofBuddy: How it Started, How it's Going. arXiv 2505.13474. <https://arxiv.org/abs/2505.13474> — *read:* read in part (related work, sec. 4 and 6 experiments and evaluations, conclusion); *kind:* observation (educational design research; teacher = researcher); *population:* undergraduates: computer science, TU Berlin (iteration 1: 14 students; iteration 2: n not found in what I read)
  - design: Isabelle/ProofBuddy course; pre/post natural-language proof tests; question logs; learning portfolios
  - learning_measured: Pre/post paper proof tests, reported only qualitatively
  - delay_and_transfer: Paper proofs at end of course; no delay
  - findings_with_quotes: "The post-test showed that students were a bit better at writing structured proofs after the course than they were before ... students mentioned that they are still unsure about writing paper proofs." "many students skipped the attempt to write a proof in natural language first and directly developed within Isabelle." Error messages "do not help students to understand their mistakes".
  - limits: No numbers, no control; teacher = researcher.
  - bears_on: dependence on checker; transfer
- **[leachkrouse2026]** Leach-Krouse, G. (2026). Carnap Ten Years Later: Lessons Learned and Next Steps. arXiv 2607.07722. <https://arxiv.org/abs/2607.07722> — *read:* read in part (intro, experience report, lessons learned); *kind:* expert testimony; *population:* undergraduates: introductory formal logic (over 45,000 students cumulatively)
  - design: Developer and instructor experience report
  - learning_measured: No
  - delay_and_transfer: No
  - findings_with_quotes: Over "four million problems" graded. "engagement requires trust ... when trust is broken, a student's natural response is to try to replace the mental model of logic that the instructor has been trying to impart with a new model of how the software actually works, typically discovered through increasingly desperate rounds of trial and error." The original server "does not reverify the proof". Carnap checks a formalisation of an English sentence for logical equivalence with a reference.
  - limits: Testimony.
  - bears_on: logic-proof checkers; trial and error; formalisation exercises
- **[keenan2026]** Keenan, M., Kheterpal, N., Jeannin, J.-B., Omar, C. (2026). Hazel Prover: A Classroom Proof Assistant for Learning Structural Induction. arXiv 2608.23309. <https://arxiv.org/abs/2608.23309> — *read:* read in part (abstract, intro, design criteria, deployments, survey, exam results); *kind:* observation (historical-cohort comparison); *population:* undergraduates: upper-level programming-languages course (Fall 2025, n=25); then graduate students (Winter 2026, n=16), University of Michigan
  - design: Two deployments with a redesign between. Compared with four earlier undergraduate cohorts (n = 96, 61, 33, 23) whose exam questions differed.
  - learning_measured: Paper midterm induction question; usage logs; survey
  - delay_and_transfer: Transfer to paper proofs on the midterm (weeks after practice)
  - findings_with_quotes: With the click-based design, "students performed worse in Fall 2025 on each part than in any previous semester" (one part excepted), and "a significant proportion of students left the inductive step part of the question blank". Caveat: "it is impossible to truly know whether students were performing worse ... or whether the question in Fall 2025 was just harder". Those saying they could finish by "clicking randomly" "decreased from 48% in the first deployment to 15%" after students had to write steps. "even small amounts of seemingly tedium-saving automation can lead to dramatic transfer failures."
  - limits: Historical comparison; differing questions; the second cohort was a graduate class.
  - bears_on: H3 (technique: induction); what a checker certifies; H22 (pass/fail contaminated); exercise design
- **[iannone2025dime]** Iannone, P., Thoma, A. (2026). 'It Feels Like Sort of Cheating in Some Ways that You Don't Fully Show that You've Understood the Proofs': Mathematics Students Coding Proofs with An Interactive Theorem Prover. Digital Experiences in Mathematics Education 12:366-392. doi 10.1007/s40751-025-00193-w <https://link.springer.com/article/10.1007/s40751-025-00193-w> — *read:* read in part (abstract, participants, the two case analyses); *kind:* observation (qualitative case study, 2 of 4 interviewed students); *population:* undergraduates who had just finished first-year mathematics at a UK research-intensive university (Lean optional)
  - design: Video-recorded task-based interviews on the Natural Number Game; instrumental approach
  - learning_measured: No
  - delay_and_transfer: No
  - findings_with_quotes: Josh compares each Lean proof with a pen-and-paper one. He says automation (the cc tactic) "feels like sort of cheating in some ways that you don't fully show that you've understood the proofs". Matt follows an "I play the Lean game" approach: he often guesses ("RoA1_g: I write a line of code which will change the goal pane (I guess)") and writes code he does not understand ("RoA8: I write the code that will work even if I don't know why it will work"). Matt: "I didn't exactly know the syntax ... Hence why I cheated."
  - limits: n=2.
  - bears_on: what a checker cannot measure (understanding vs goal-closing); H20; H22
- **[iannone2023]** Iannone, P., Thoma, A. (2023). Interactive theorem provers for university mathematics: an exploratory study of students' perceptions. IJMEST. doi 10.1080/0020739X.2023.2178981 <https://doi.org/10.1080/0020739X.2023.2178981> — *read:* abstract only (OpenAlex); *kind:* observation (questionnaire and interviews); *population:* undergraduates: first-year transition-to-proof module (probably the same site as thoma2021, an inference); questionnaire n=99, 37 interviews
  - design: Survey and interviews
  - learning_measured: No
  - delay_and_transfer: No
  - findings_with_quotes: "many students failed to engage with Lean due to its difficult syntax and because they perceived programming to be disconnected from the activity of proving and not worth the time investment needed to become proficient with this tool." Some students reported an epistemological shift.
  - limits: Not read beyond abstract.
  - bears_on: time cost; Lean skill as prerequisite
- **[mahinpei2025]** Mahinpei, R., Horta Ribeiro, M., Milano, M. (2025). Interactive Theorem Provers for Proof Education. ACM. doi 10.1145/3758317.3759679 <https://doi.org/10.1145/3758317.3759679> — *read:* abstract only (OpenAlex); *kind:* observation (user study, case study, heuristic evaluation); *population:* undergraduates: computer science
  - design: User study with Coq; Coq/Lean/paper case study
  - learning_measured: Unknown
  - delay_and_transfer: Unknown
  - findings_with_quotes: "usability challenges --- such as complex syntax and unclear error messaging --- that can hinder learning". "formalized ITP proofs tend to be more explicit and verbose than pen-and-paper proofs, which can affect students' perception of proof difficulty."
  - limits: Not read.
  - bears_on: frustration; Lean/Coq skill prerequisite
- **[iannone2025notices]** Iannone, P., Marasingha, G., Thoma, A. (2025). Teaching Mathematics with Lean: Interactive Theorem Provers in the Classroom. Notices of the AMS. doi 10.1090/noti3184 <https://doi.org/10.1090/noti3184> — *read:* abstract only (OpenAlex; AMS page behind a challenge); *kind:* expert testimony / overview; *population:* undergraduates (UK)
  - design: Overview of a research programme and one lecturer's experience
  - learning_measured: Unknown
  - delay_and_transfer: Unknown
  - findings_with_quotes: The abstract describes collaborations to "study the impact that interacting with Lean ... has on students' understanding of mathematics". Content not checked.
  - limits: Not read.
  - bears_on: context
- **[hanna2024]** Hanna, G., Larvor, B., Yan, X.K. (2024). Using the proof assistant Lean in undergraduate mathematics classrooms. ZDM 56:1517-1529. doi 10.1007/s11858-024-01577-9 <https://doi.org/10.1007/s11858-024-01577-9> — *read:* abstract only (partial abstract on the paywalled Springer page); *kind:* inference (argument paper); *population:* n/a
  - design: Theoretical case for Lean; formalism debate
  - learning_measured: No
  - delay_and_transfer: No
  - findings_with_quotes: "Lean is an interactive theorem prover that instantly checks the correctness of every step and provides immediate feedback. Teaching with Lean might present a challenge, in that students must write their proofs in a formal way using a specific syntax."
  - limits: No data.
  - bears_on: context
- **[mostafavi2017]** Mostafavi, B., Barnes, T. (2017). Evolution of an Intelligent Deductive Logic Tutor Using Data-Driven Elements. IJAIED 27:5-36. doi 10.1007/s40593-016-0112-1 <https://link.springer.com/content/pdf/10.1007/s40593-016-0112-1.pdf> — *read:* read in part (abstract, intro, DT2/DT3 design, Studies and Results); *kind:* observation (historical cohorts and cross-course comparison); *population:* undergraduates: philosophy deductive-logic course and CS discrete-mathematics courses (NC State)
  - design: DT2 (data-driven problem selection, n=47) vs DT1 with hints (n=48) vs DT0 (n=43) from earlier semesters with the same instructor. DT3 with worked examples (n=261, CS) vs no-hint (n=47, philosophy).
  - learning_measured: No (tutor completion and dropout)
  - delay_and_transfer: No
  - findings_with_quotes: Completion: 79.79% / 61.38% / 46.69%; "F (2, 120) = 7.559, p = 0.001". DT2 vs control: "p < 0.001, Cohen's d = 0.84". DT2 vs DT1: "not significant (p = 0.138, Cohen's d = 0.35)". DT3: completion 94.02% vs 79.79%, dropout 9.6% vs 44.7%. Hints barely used: "only 98 instances of students requesting hints out of 500,000 total actions".
  - limits: Not learning; confounded cohorts and courses.
  - bears_on: logic-proof tutors (sentential natural deduction); persistence
- **[cody2018]** Cody, C., Mostafavi, B., Barnes, T. (2018). Investigation of the Influence of Hint Type on Problem Solving Behavior in a Logic Proof Tutor. AIED 2018, LNAI 10948:58-62. <https://par.nsf.gov/servlets/purl/10065909> — *read:* read in full (short paper); *kind:* controlled study (randomised hint type); *population:* undergraduates: discrete mathematics (Deep Thought, sentential logic)
  - design: Next-step hints (n=48) vs high-level hints (n=47), randomised; 36 vs 36 analysed after removing collaborators and dropouts
  - learning_measured: In-tutor level-1 pretest and levels 3-6 posttest. Two midterm proof questions collected; the paper reports no significant performance differences and no separate midterm numbers.
  - delay_and_transfer: In-tutor; no paper transfer reported
  - findings_with_quotes: "the performance metrics ... did not show any significant differences between the groups". In-tutor behaviour differed (Level 5 time 36.1 vs 13.2 min, p = .021). Many incorrect steps were read as possible "gaming the tutor to finish a proof".
  - limits: Small; in-tutor outcomes.
  - bears_on: hint design within a checked-proof exercise
- **[cody2021]** Cody, C., Maniktala, M., Lytle, N., Chi, M., Barnes, T. (2021). The Impact of Looking Further Ahead: A Comparison of Two Data-driven Unsolicited Hint Types on Performance in an Intelligent Data-driven Logic Tutor. arXiv 2102.05741 (journal venue from memory, not checked). <https://arxiv.org/abs/2102.05741> — *read:* read in part (abstract, method, Table 2 results, part of discussion); *kind:* controlled study (randomised, stratified on pretest); *population:* undergraduates: 'discrete mathematics for computer scientists', Fall 2018
  - design: Next-Step hints (n=71) vs Waypoints (n=72); 56 vs 58 analysed
  - learning_measured: Yes: in-tutor unassisted non-isomorphic posttest, analysed with ANCOVA on the pretest
  - delay_and_transfer: No delay beyond the tutor; not paper
  - findings_with_quotes: Posttest: total steps 99 vs 127 (p = .02), accuracy 71% vs 66% (p = .05), time 33 vs 42 min (p = .06). "Next-Step hints were more beneficial for the majority of students in terms of time, efficiency, and accuracy on the posttest." This runs against the in-tutor behaviour pattern in cody2018.
  - limits: In-tool outcome; sentential logic only.
  - bears_on: hint design; what a tutor-measured posttest shows
- **[scheines1994]** Scheines, R., Sieg, W. Computer Environments for Proof Construction. In Interactive Learning Environments (ed. Soloway); year c.1994 from memory, not checked. Companion: An Experimental Comparison of Alternative Proof Construction Environments, CMU report 1993. <https://www.cmu.edu/dietrich/philosophy/docs/scheines/ILE.pdf> — *read:* read in part (abstract, sections 3-5); companion 1993 report abstract only (scanned PDF without text); *kind:* controlled study (groups matched by researchers on a logic-aptitude pretest; randomisation not stated); *population:* undergraduates: Carnegie Mellon Introduction to Logic (computerised course), sentential natural deduction
  - design: Fall 1989: three matched groups of about 11 (forwards only / backwards goal tree only / full CPT both ways); unsplit cohorts of 35 and 42 later; 107 in total
  - learning_measured: Midterm of proof-construction problems, taken in each group's own computer environment
  - delay_and_transfer: About 5 weeks of practice; midterm in the tool, not on paper; no delayed test
  - findings_with_quotes: Hard problems: forwards 45.8, backwards 44.4, full CPT 69.8 (%). One-way vs two-way on hard problems: 45.1 vs 71.7, "statistically significant at .026 on a T-test" (the only significant comparison; "strongly suggestive, not as conclusive"). Logical-dependency errors: 3 among 43 full-CPT students vs 11 among 11 forwards-only. Strategic help: first version "quite buggy ... hardly used"; after fixing, its effect seemed "confined to the extremely hard problems".
  - limits: Groups of about 11; in-tool outcome; old.
  - bears_on: H3 (strategy as technique) in sentential logic; design of checked environments (show goal structure; allow both directions)
- **[stamper2011]** Stamper, J., Eagle, M., Barnes, T., Croy, M. (2011). Experimental Evaluation of Automatic Hint Generation for a Logic Tutor. AIED 2011, LNCS 6738; IJAIED 22 (2013), doi 10.3233/JAI-130029 <https://doi.org/10.1007/978-3-642-21869-9_45> — *read:* search snippet only; *kind:* controlled study (per snippet: semester alternation by three instructors, with and without hints); *population:* undergraduates (logic courses), per snippet
  - design: Per snippet: each of three instructors taught one semester with Hint Factory hints and one without
  - learning_measured: Per snippet: a post-test
  - delay_and_transfer: Unknown
  - findings_with_quotes: Per snippet: students with hints "attempted and completed significantly more logic proof problems, were less likely to abandon the tutor, and performed significantly better on a post-test." Not checked.
  - limits: Not read.
  - bears_on: hints in logic-proof exercises

### Unread important
- Knobelsdorf, Frede, Bohne, Kreitz (2017) Theorem Provers as a Learning Tool in Theory of Computation, ICER 2017: https://doi.org/10.1145/3105726.3106184 (closed; source of the 'worse on paper than in Coq' claim)
- Iannone & Thoma (2023) Interactive theorem provers for university mathematics: students' perceptions, IJMEST: https://doi.org/10.1080/0020739X.2023.2178981 (Southampton eprint behind bot challenge: https://eprints.soton.ac.uk/477365/)
- Stamper, Eagle, Barnes, Croy (2011/2013) Experimental Evaluation of Automatic Hint Generation for a Logic Tutor: https://doi.org/10.1007/978-3-642-21869-9_45 and https://doi.org/10.3233/JAI-130029 (only controlled hints-vs-none study; snippet only)
- Wemmenhove, Hoofd, Schuler-Meyer, Portegies (2026) Comparative analysis of student proof structure following the use of Waterproof, ThEdu'25 post-proceedings (not yet online; ask the authors)
- Iannone, Marasingha, Thoma (2025) Teaching Mathematics with Lean, Notices AMS: https://doi.org/10.1090/noti3184
- Hanna, Larvor, Yan (2024) Using the proof assistant Lean in undergraduate mathematics classrooms, ZDM: https://doi.org/10.1007/s11858-024-01577-9
- Hanna & Yan (2021) Opening a Discussion on Teaching Proof with Automated Theorem Provers, FLM 41(3): https://www.jstor.org/stable/27091220
- Avigad (2019) Learning Logic and Proof with an Interactive Theorem Prover: https://doi.org/10.1007/978-3-030-28483-1_13
- Keenan & Omar (2024) Learner-Centered Design Criteria for Classroom Proof Assistants, HATRA: https://api.semanticscholar.org/CorpusID:273399313
- Mahinpei, Horta Ribeiro, Milano (2025) Interactive Theorem Provers for Proof Education: https://doi.org/10.1145/3758317.3759679
- Scheines & Sieg (1993) An Experimental Comparison of Alternative Proof Construction Environments (scanned; needs OCR): https://kilthub.cmu.edu/articles/journal_contribution/An_experimental_comparison_of_alternative_proof_construction_environments/6490895
- Carter & Monks (2015/16) From Formal to Expository: Using the Proof-Checking Word Processor Lurch to Teach Proof Writing (MAA): https://experts.bentley.edu/en/publications/from-formal-to-expository-using-the-proof-checking-word-processor-5/
- Yan & Hanna (2023) Using the Lean interactive theorem prover in undergraduate mathematics, IJMEST: https://doi.org/10.1080/0020739X.2023.2227191 (found via Crossref, not read)
- Cody et al. 'Does autonomy help Help?' and Maniktala et al. 'Enhancing a Student Productivity Model' (Deep Thought, downloaded but only searched for exam outcomes): https://par.nsf.gov/servlets/purl/10175299 , https://par.nsf.gov/servlets/purl/10525766

### Refused or failed
- Fetches of the T&F PDF (Iannone & Thoma 2023) and the ACM PDF (Mahinpei 2025) sent with a browser User-Agent were denied by the session's permission classifier ('Unauthorized Access'); not retried. An earlier fetch of the ACM Knobelsdorf 2017 PDF with the same header returned an HTML page, not the paper.
- The Southampton eprint of Iannone & Thoma 2023 returned a bot-challenge (Anubis) page instead of the PDF.
- The AMS Notices article (doi 10.1090/noti3184) returned a Cloudflare 'Verifying your connection' page.
- The Springer ZDM article by Hanna, Larvor, Yan 2024 is paywalled; only part of the abstract was visible.
- The CMU 1993 Scheines & Sieg report from figshare is a scanned PDF with no text layer (pdftotext gave 0 lines).
- The first arXiv API queries over http returned nothing; they were repeated over https and worked.
- The CORE PDF link for Lurch (core.ac.uk/download/16509424.pdf) returned HTML, not a PDF.
- WebSearch found no outcome data for Lurch, no learning study of the Natural Number Game, and no online copy of Wemmenhove et al. 2026.
- WebSearch for a randomised study of Lean/Coq/Isabelle with a paper-proof posttest found none.
- The figure '21% of students completed exercises by random clicking', attributed by Keenan et al. 2026 to Kerjean et al. 2022, was not found in the extracted text of Kerjean et al. (probably inside a survey figure).

Searches used: 9


## Strand: generation: automatic problem generation and difficulty prediction; practice against measurement

**Summary.** Generated items can be made correct when a machine check exists. Singh et al. 2012 keep only algebra identities that pass random numerical evaluation ("correct with high probability"). Ahmed et al. 2013 build natural-deduction problems that are valid by construction, indexed by the inference rules they use. In Sarsa et al. 2022, running the tests showed that only 51 of 165 Codex exercises had a solution and tests that agreed. Without a check, LLM keys carry a small error rate: in 2026 calculus items 2.6-3.8% had fatal flaws, mostly wrong or missing keys, close to professional writers (one work-in-progress study, 26 item families). In a 2024 pilot, 70% of GPT-4 stems and keys were rated valid but only 37% of distractors. No generation paper read measured on learners whether variants are equally hard. Simulation says template siblings are "similar but not identical". Text-based difficulty prediction explains only about a fifth of the variance for maths items (R2 0.19). Data-based calibration (Elo) needs about 100 learners per item. On practice against measurement, the transfer meta-analysis (Pan & Rickard 2018, d = 0.40 overall) shows the testing benefit is strongest when the same response is asked again and weaker for new application questions. After publication-bias correction, transfer is near zero when no moderator is present. Rephrasing practice questions did not beat identical repetition (Butler 2010 as reported there). That a repeated item partly measures memory of its answer is my inference, not a tested finding. Tutoring-system work shows hinted attempts are informative about items but unreliable about the learner. Knowledge-tracing models cannot tell which skill failed on a wrong multi-skill answer (AUC about 0.5, CS1). Self-assessment teaches modestly (g = 0.34, school, via a review). It measures poorly when marks count, and worst for weak learners; it improves with idea-unit standards. No study of self-marking proofs, of learning from generated proof exercises, or of self-directed adults was found. Confidence is moderate on the general patterns and low on any number transferred to proof-level mathematics.

### Answers

- **Q:** Can generated items and their keys be trusted?
  **A:** Only with a check. A computed check makes generation safe: random numerical identity testing (Singh 2012) or validity by construction (Ahmed 2013, natural deduction). Running the tests exposed that only 51 of 165 Codex exercises had a solution and tests that agreed (Sarsa 2022). Without a check: 2026 calculus items had 2.6-3.8% fatal flaws, mostly wrong or missing keys, close to professional writers (Tang 2026, work in progress). GPT-4 school MCQs had 70% of stems/keys rated valid but only 37% of distractors (Lee 2024). For the platform: generate when a unit is made (P3), check every key by computation or a proof assistant, and have a human review distractors (P4). *(confidence: moderate for the pattern; low for the exact rates; basis: singh2012, ahmed2013, sarsa2022, tang2026, lee2024, walkington2025)*
- **Q:** Do variants from one template behave alike in difficulty?
  **A:** Not reliably, and no generation paper read measured it on learners. Similarity was the authors' judgment (Singh), a structural definition (Ahmed) or expert rating (Tang: 42-64% AI 'clones'). Simulation (Tian & Choi 2023) gives 'similar but not identical' siblings: pooling over many items is fine, but extreme estimates are biased. Learn each variant's difficulty from data. Empirical item-family studies (Sinharay & Johnson) were not read. *(confidence: moderate; basis: singh2012, ahmed2013, tang2026, tian2023)*
- **Q:** Can difficulty of a new item be predicted before use?
  **A:** Weakly from text: best models give R2 about 0.19 and Spearman 0.40-0.44 on maths items (Benedetto 2023), and the field is siloed (Benedetto survey). From data, Elo is adequate after about 100 learners per item and handles adaptive selection where proportion correct fails (Pelanek 2016). A proof platform will have few items with that many answers, so difficulty stays uncertain; H22's stated confidence should show this. *(confidence: moderate (school items); none for proof items; basis: benedetto2023quant, benedetto2023survey, pelanek2016elo)*
- **Q:** Does reusing the same item at review measure memory of the answer?
  **A:** Not tested directly. The testing benefit is largest when the same response is asked again (d up to 0.58) and smaller for new application/inference questions (d = 0.32). After bias correction it is near zero when no moderator is present. Rephrasing practice questions did not beat identical repetition (Butler 2010 via Pan & Rickard). My inference: an identical review item partly measures memory of that item. To measure understanding (H1) and keep the profile faithful (H22), review should use unseen, separately calibrated variants. *(confidence: moderate (inference from non-mathematical lab and classroom studies); basis: pan2018, butler2010)*
- **Q:** How do hints, retries and options change what an attempt measures?
  **A:** Tutors usually score only the unaided first attempt and count a hint as an error. Partial credit predicts the next answer better (Ostrow 2015). Assistance scores improve item/skill estimates but not learner estimates, because hint use reflects motivation and help-seeking (Rachatasumrit & Koedinger 2021). Record hinted attempts separately: use them to calibrate items, and give them less weight in the learner profile. No learning outcomes were measured. *(confidence: moderate; basis: ostrow2015, rachatasumrit2021)*
- **Q:** How should credit be assigned when an item targets several skills?
  **A:** Additive models sum skill effects; Cen 2006, read here, actually used one skill per step. Conjunctive models make multi-skill steps harder (Cen 2008, snippet only). On wrong answers to multi-skill items, knowledge-tracing models are at chance in naming the failed skill (AUC about 0.5; Shi 2024, CS1). Cognitive diagnostic models (DINA etc.; from memory, not checked) formalise conjunctive credit but need large samples and a correct Q-matrix. For H3/H20/H22: an item meant to update one technique should isolate it, or the content of the wrong answer must be read to assign blame. *(confidence: moderate; basis: cen2006, shi2024, cen2008 snippet, memory for CDMs)*
- **Q:** Is self-assessment usable as an exercise form, and how calibrated are learners?
  **A:** As a learning activity, modestly yes: formative self-grading g = 0.34 on later tests (school, via Andrade), though 12 of 44 effects were negative. As measurement, weak: consistency r .2-.8, collapse when marks count, weak learners inflate. It improves with idea-unit standards (Nederhand), experience and rubrics. In university mathematics the only source (Beumann & Wegner) has self-marks of 75% vs 53% teacher marks on different tasks, and no data on its proof task. No study of self-marking proofs against criteria was found. For the platform: P1 removes the incentive to inflate. Give a key broken into required steps, and enter self-marks in the profile with low confidence. *(confidence: low-moderate for mathematics; basis: andrade2019, nederhand2018, beumann2018, dunlosky2012 (secondary))*
- **Q:** Is there any evidence at proof level for generated exercises?
  **A:** Only system papers. Ahmed 2013 covers propositional natural deduction, indexed by inference-rule set (a technique tag, cf. H3), with no learners. Singh 2012 covers algebraic identity 'proof problems' checked numerically; no proof is checked. No study of learning from generated proof exercises was found, nor any study of self-directed adults. *(confidence: high that the gap exists (within this search budget); basis: ahmed2013, singh2012)*

### Forms

- **machine-marked by a stored key (authored or generated MCQ / short answer)** — can: Recall or recognition of statements, definitions and computed results. With distractors that encode real misconceptions, it can tell a result from its near neighbours (H1 iii), but LLM distractors are the weakest part (37% valid, Lee 2024). A repeated identical item partly measures memory of that item (inference from Pan & Rickard). Difficulty of new or generated items is unknown until about 100 answers (Pelanek), and text prediction is weak (R2 about 0.19). | cannot: Producing a proof; why a step works; which of several skills failed on a wrong multi-skill answer (Shi 2024). | teaching: Testing vs restudy transfer d = 0.40 overall, 0.21 without moderators and about zero after bias correction when no moderator is present; application/inference d = 0.32; worked-example problem solving (non-maths) d about 0.05 (Pan & Rickard 2018, controlled studies, not mathematics). Rephrased practice questions did not beat identical ones (Butler 2010 as reported).
- **machine-marked by a computed check (random evaluation, executed tests, CAS)** — can: Whether an answer is correct in any equivalent form. The item itself can also be checked at generation time (Singh: identities kept only if they pass 4-6 random evaluations; Sarsa: running the tests exposed that only 51 of 165 had solution and tests agreeing). | cannot: Understanding behind the answer; the difficulty of generated variants (judged by authors only). | teaching: None in the papers read (system and observation papers, no learners).
- **checked by a proof assistant / formal checker** — can: Validity of a formal derivation. Ahmed 2013 generates natural-deduction problems with guaranteed solutions, indexed by rule set and step count, i.e. by technique (H3). | cannot: Whether the learner sees the idea; the difficulty of generated problems (structural definition only). | teaching: None found in this strand.
- **marked by the learner (self-assessment against key or criteria)** — can: The learner's own judgement. Consistency with external marks r about .2-.8; it collapses when marks count; weak learners inflate (Andrade review; Beumann & Wegner: limits task, not proofs). Better with idea-unit standards (Nederhand), experience and rubrics. | cannot: Reliably, whether a proof is correct; no data on self-marking proofs were found. | teaching: Formative self-grading g = 0.34 on later tests (Sanchez et al. 2017 via Andrade; school, all subjects; 12 of 44 effects negative). No controlled study in university mathematics.
- **open work needing a judge** — can: Outside this strand. One datum: two expert reviewers agreed 97% on mathematical correctness of calculus items but 49% on 'ready for a summative test' (Tang 2026). | cannot: n/a in this strand | teaching: None in this strand.

### Studies

- **[singh2012]** Singh, R., Gulwani, S., Rajamani, S. (2012). Automatically Generating Algebra Problems. AAAI-12, pp.1620-1628. doi:10.1609/aaai.v26i1.8341 <https://www.cse.iitk.ac.in/users/cs365/2013/hw2/singh-gulwani-12_automatically-generating-algebra-problems.pdf> — *read:* read in full; *kind:* inference (system paper; no learners); *population:* none (50 textbook benchmark problems: trig, limits/series, integrals, binomial, determinants)
  - design: System generalises an identity problem to a query, enumerates instances, filters by random numerical evaluation, prunes trivial/equivalent; at most one manual tuning round per benchmark.
  - learning_measured: No
  - delay_and_transfer: n/a
  - findings_with_quotes: Correctness by computed check: "we use 4-6 'random evaluations' ... before announcing a problem as being correct"; correct "with high probability". "We have manually validated every generated problem to ensure that they are indeed correct and interesting problems." Difficulty not measured: "We have manually verified that for all our benchmark examples, the problems generated by our system are indeed similar to the original problem in the difficulty level"; future work: "statistical validation of the similarity level" and "user studies".
  - limits: Floating-point thresholds; probabilistic check; difficulty similarity is the authors' judgment.
  - bears_on: Statements/identities (proof problems whose proofs are not checked). Supports the computed-check form for correctness of items; nothing on teaching or difficulty. P3/P4.
- **[ahmed2013]** Ahmed, U.Z., Gulwani, S., Karkare, A. (2013). Automatically Generating Problems and Solutions for Natural Deduction. IJCAI-13, pp.1968-1974. <https://www.ijcai.org/Proceedings/13/Papers/291.pdf> — *read:* read in full; *kind:* inference (system paper; no learners); *population:* none (339 textbook problems from 5 logic textbooks; 279 used)
  - design: Universal Proof Graph over truth-table bitvectors; forward search solves, backward search generates 'similar' (same inference-rule sequence) or parameterised (n, m, s, j, rule set I) problems.
  - learning_measured: No
  - delay_and_transfer: n/a
  - findings_with_quotes: "Our solution generation algorithm can solve 84% of these problems, while the baseline traditional algorithm could only solve 57%." Problems valid by construction: "well-defined if the conclusion is implied by the premises, but not by any strict subset of those premises". Generates many variants (e.g. "5 (out of 516) new similar problems"). Difficulty unvalidated: "once we have statistical data about perceived problem difficulty, we can use machine learning ..."; "We next plan to deploy our tool in a real course and perform user studies".
  - limits: Propositional logic with at most 5 variables; no learner data; similarity = same abstract proof shape.
  - bears_on: Proof-level (tiny propositional formal proofs). Technique-indexed generation (rule set I), cf. H3; checked-by-checker form; P3.
- **[sarsa2022]** Sarsa, S., Denny, P., Hellas, A., Leinonen, J. (2022). Automatic Generation of Programming Exercises and Code Explanations with Large Language Models. ICER'22. arXiv:2206.11861 <https://arxiv.org/pdf/2206.11861> — *read:* read in part (abstract, method 3.3, results 4.1-4.2, discussion 5.1, conclusion); *kind:* observation; *population:* none (240 Codex-generated CS1 exercises; researchers as raters)
  - design: Expert rubric on 120 random exercises; programmatic checks on all 240.
  - learning_measured: No
  - delay_and_transfer: n/a
  - findings_with_quotes: "75.0% were sensible, 81.8% were novel, and 76.7% had a matching sample solution." Of 165 with solution and tests, "51 had a sample solution that passed the automated tests"; "only around 30% percent of the generated solutions pass the tests". Explanations: "174 line-by-line explanations, out of which 117 were correct (67.2%)". "the programming exercises were rarely in a state where one could directly - without any adjustments - add them to a course".
  - limits: 2021-era model; single-shot prompting; no learners.
  - bears_on: Programming, not mathematics. Shows the value of an executable check on generated keys.
- **[tang2026]** Tang, S., Li, Z., Patz, R. (2026). Self-Revising Agents as Item Writers: Benchmarking Against Professional Item Writing. AIME-Con 2026, Vol.2 Works in Progress, pp.369-376. <https://aclanthology.org/2026.aimecon-wip.47.pdf> — *read:* read in part (abstract, background, samples, methods, results 5.1-5.2); *kind:* observation; *population:* none (items for a university calculus course; two expert reviewers)
  - design: 26 item families; 156 AI items (Claude Sonnet 4.6, GPT-5.4 x 3 prompt conditions) vs 26 human variants; double expert rating with adjudication; pipeline included LLM correctness review.
  - learning_measured: No
  - delay_and_transfer: n/a
  - findings_with_quotes: "Fatal flaws were rare for every source: 1 of 26 human items (3.8%), 3 of 78 Claude items (3.8%), and 2 of 78 GPT items (2.6%)"; "four of the five AI items with a fatal flaw had a mathematical flaw (a missing or duplicated key, or an ill-posed function)". "AI items were formative-ready nearly as often as human items (78-80% versus 88%) but summative-ready less often (26% and 10% versus 58%)". Reviewer agreement on summative verdict "only 49%".
  - limits: Work in progress; "can detect only large effects"; difficulty/clone status judged, not measured on students.
  - bears_on: Computational calculus items (keys); stored-key form; P3/P4.
- **[lee2024]** Lee, J., Smith, D., Woodhead, S., Lan, A. (2024). Math Multiple Choice Question Generation via Human-Large Language Model Collaboration. arXiv:2405.00864 <https://arxiv.org/pdf/2405.00864> — *read:* read in part (abstract, participants, results headline); *kind:* observation; *population:* other: four former/current school mathematics teachers/tutors rating GPT-4 MCQs
  - design: Pilot; each participant made five MCQs with the tool for five knowledge components.
  - learning_measured: No
  - delay_and_transfer: n/a
  - findings_with_quotes: "educators considered 70% of the generated stem, key, and explanation generated by GPT-4 as valid. However, they only considered 37% of the generated misconception, distractor, and feedback valid".
  - limits: n=4 raters; school level.
  - bears_on: School maths MCQ; distractors are the weak part, which matters for H1(iii) items.
- **[benedetto2023survey]** Benedetto, L., Cremonesi, P., Caines, A., Buttery, P., Cappelli, A., Giussani, A., Turrin, R. (2023). A Survey on Recent Approaches to Question Difficulty Estimation from Text. ACM Computing Surveys 55(9):178. doi:10.1145/3556538 <https://re.public.polimi.it/retrieve/bf390b6c-3211-44d2-8992-1fc022ceb938/11311-1220276_Benedetto.pdf> — *read:* read in part (abstract, introduction, taxonomy overview, sec 6.3, sec 7, sec 8); *kind:* inference (narrative survey); *population:* n/a (about 38 papers since 2015)
  - design: Survey and taxonomy.
  - learning_measured: No
  - delay_and_transfer: n/a
  - findings_with_quotes: Manual calibration "is not scalable, intrinsically subjective, and inconsistent"; pretesting accurate but delays use and exposes items. In content knowledge assessment "the difficulty mostly comes from the topics". "Performing a quantitative comparison of the models proposed for QDET is extremely challenging, as almost every paper works on its silo." Recommends hybrid "continuous QDET updating as student data comes in for new items".
  - limits: Survey only; field reproducibility poor.
  - bears_on: Difficulty of new items; nothing proof-level.
- **[benedetto2023quant]** Benedetto, L. (2023). A quantitative study of NLP approaches to question difficulty estimation. arXiv:2305.10236 <https://arxiv.org/pdf/2305.10236v1.pdf> — *read:* read in part (abstract, ASSISTments results, conclusions); *kind:* observation (model comparison on existing data); *population:* none directly; items from RACE++, ARC and ASSISTments (paper says "math questions"; school level from memory, not checked)
  - design: Compare text-based difficulty models on three public datasets.
  - learning_measured: No
  - delay_and_transfer: n/a
  - findings_with_quotes: Table 3 (reformatted, not verbatim): DistilBERT RMSE 1.267, R2 0.189, Spearman 0.402; BERT Spearman 0.441; average baseline RMSE 1.408. Verbatim: word2vec "often estimates the average difficulty"; "Transformers are better even on smaller datasets (although we never use datasets with less than 4,000 questions)".
  - limits: Large training sets; short school-type items.
  - bears_on: Predicting difficulty of new items from text: weak for maths.
- **[pelanek2016elo]** Pelanek, R. (2016). Applications of the Elo rating system in adaptive educational systems. Computers & Education 98:169-179. doi:10.1016/j.compedu.2016.03.017 <https://www.fi.muni.cz/~xpelanek/publications/CAE-elo.pdf> — *read:* read in part (abstract, intro, sec 2.4-2.5, sec 3 simulation results, sec 5 guidelines); *kind:* inference (review) plus simulation and observation (case study); *population:* simulated students; case study: users of a geography-facts system (>100,000 students)
  - design: Overview of Elo variants; simulation comparing proportion correct, joint ML and Elo under random vs adaptive item selection.
  - learning_measured: No
  - delay_and_transfer: n/a
  - findings_with_quotes: With adaptive selection "the proportion correct method gives poor estimates"; Elo "gives nearly the same estimates as joint maximum likelihood". "the system needs at least 100 students to get good estimates of item difficulty". "just 10 answers per student are sufficient to produce reasonable skill estimates (correlation 0.8 with the ground truth)". Suited to "domains with simple structure ... More complex domains, involving for example prerequisite relations among skills, require more involved student modeling approaches".
  - limits: Facts/arithmetic domains; simulation results.
  - bears_on: Calibrating difficulty from ordinary work (P2, P3, H22); one number per item cannot carry H1's three aspects.
- **[tian2023]** Tian, C., Choi, J. (2023). The Impact of Item Model Parameter Variations on Person Parameter Estimation in Computerized Adaptive Testing With Automatically Generated Items. Applied Psychological Measurement. doi:10.1177/01466216231165313 <https://pmc.ncbi.nlm.nih.gov/articles/PMC10240571/> — *read:* read in part (abstract, introduction on item models, discussion); *kind:* inference (simulation); *population:* simulated examinees
  - design: Simulation: related-siblings generating model vs identical-siblings scoring; test length, within-family variance, pool properties varied.
  - learning_measured: No (scoring accuracy)
  - delay_and_transfer: n/a
  - findings_with_quotes: "Sibling items developed through automatic item generation share similar but not identical psychometric properties." Precision loss "can be easily compensated by extending the test length"; "scores are biased towards the center, and bias was not compensated by test length"; bias "shrunk from 0.147 to 0.006" with balanced pools.
  - limits: Simulation; random within-family variation assumed.
  - bears_on: Template variants (isomorphic items): pooled estimates fine over many items, per-variant difficulty must not be assumed equal.
- **[pan2018]** Pan, S.C., Rickard, T.C. (2018). Transfer of Test-Enhanced Learning: Meta-Analytic Review and Synthesis. Psychological Bulletin 144(7):710-756. doi:10.1037/bul0000151 <https://sc-pan.github.io/pdf/PR_2018.pdf> — *read:* read in part (abstract, intro on transfer, overall and category results, inclusion criteria, three-factor framework, discussion passages on Butler 2010); *kind:* controlled study (meta-analysis of experiments); *population:* not checked in the parts read (from memory, not checked: mostly undergraduates); includes medical students; no proof mathematics
  - design: Random-effects meta-analysis, 192 effect sizes, 122 experiments, N = 10,382; testing vs non-testing re-exposure; moderators; PET-PEESE bias correction.
  - learning_measured: Yes (final transfer tests)
  - delay_and_transfer: Retention interval varied (a candidate moderator); transfer to application/inference and problem-solving measured; no proof writing.
  - findings_with_quotes: "d = 0.40, 95% CI [0.31, 0.50]". Same correct response and elaborated retrieval both present: "d = 0.78"; neither: "d = 0.21". After bias correction the intercept "is effectively zero" ("often indicating no positive transfer when none of the aforementioned moderators are present") while moderator effects were "minimally affected". Application/inference "d = 0.32". Untested material "d = 0.16, p = .20". Worked-examples problem solving (e.g. "circuit troubleshooting problems") "d = 0.045". "the use of multiple rephrased initial test questions does not necessarily yield better transfer to application and inference questions than does repeat presentations of identical questions (Butler, 2010)".
  - limits: Not mathematics; the claim that identical review items measure memory is my inference.
  - bears_on: Same vs varied items at review; how well stored-key practice teaches beyond the item. H22 (faithful profile), H1.
- **[butler2010]** Butler, A.C. (2010). Repeated testing produces superior transfer of learning relative to repeated studying. JEP:LMC 36(5):1118-1133. doi:10.1037/a0019902 <https://profiles.wustl.edu/en/publications/repeated-testing-produces-superior-transfer-of-learning-relative-/> — *read:* known only from another source's account (Pan & Rickard 2018) plus search snippet only; *kind:* controlled study (as reported); *population:* from memory, not checked: undergraduates
  - design: As reported: prose passages; repeated testing vs restudy; final test a week later with same, new inferential same-domain, and other-domain questions.
  - learning_measured: Yes (as reported)
  - delay_and_transfer: One-week delay; far transfer to other-domain inference questions (as reported); Experiment 3 gave hints alerting learners to transfer (Pan & Rickard).
  - findings_with_quotes: Via Pan & Rickard: rephrased initial questions did not beat "repeat presentations of identical questions" for transfer. Snippet: a 2016 replication (van Eersel et al.) reported successful.
  - limits: Not read directly; text passages, not mathematics.
  - bears_on: Same vs varied practice items.
- **[cen2006]** Cen, H., Koedinger, K., Junker, B. (2006). Learning Factors Analysis - A General Method for Cognitive Model Evaluation and Improvement. ITS 2006, LNCS 4053:164-175. doi:10.1007/11774303_17 <https://typeset.io/pdf/learning-factors-analysis-a-general-method-for-cognitive-4cfh5kbsgd.pdf> — *read:* read in part (sections 1-5.3; closing discussion not read); *kind:* observation (model fitting on tutor logs); *population:* school pupils (Geometry Cognitive Tutor area unit; 24 students; school level from memory, not checked)
  - design: Logistic model with student intercept, skill intercept and skill-by-opportunity slope; A* search over skill splits by expert difficulty factors, AIC/BIC.
  - learning_measured: Practice-curve slopes within the tutor, not an external test
  - delay_and_transfer: No
  - findings_with_quotes: "4102 data points involving 24 students, and 115 problem steps". "Parallelogram-area was already mastered with an initial success probability .95. It appears that more practice on those skills does not lead to much learning gain." Hidden component found by splitting Compose-by-multiplication (initial probability .32 vs .96). Best BIC model "its BIC is reduced by 37".
  - limits: Tiny sample; school procedures; additive multi-skill case not tested in this paper.
  - bears_on: Skill tags on items (H3) as a testable hypothesis; credit assignment. Each step had ONE skill here.
- **[rachatasumrit2021]** Rachatasumrit, N., Koedinger, K.R. (2021). Toward Improving Student Model Estimates through Assistance Scores in Principle and in Practice. EDM 2021. <https://educationaldatamining.org/EDM2021/virtual/static/pdf/EDM21_paper_105.pdf> — *read:* read in part (abstract, discussion of real-data results, conclusion); *kind:* observation (model comparison on synthetic and six real tutor datasets); *population:* not specified in parts read (tutor datasets)
  - design: PC-AFM using assistance score (errors + hints per step) vs binary AFM; split-half reliability and cross-measure cross-validation.
  - learning_measured: No
  - delay_and_transfer: n/a
  - findings_with_quotes: PC-AFM "outperforms AFM in reliable estimation of KC parameters and produces better generalization to new students" but "was not better in reliable estimation of student parameters"; "students may produce Assistance Scores for motivational and metacognitive reasons"; "it has been standard practice in many tutoring systems to count hints as errors".
  - limits: Prediction, not learning.
  - bears_on: How hints change what an attempt measures; H22.
- **[ostrow2015]** Ostrow, K., Donnelly, C., Heffernan, N. (2015). Optimizing Partial Credit Algorithms to Predict Student Performance. EDM 2015 short paper. <https://www.educationaldatamining.org/EDM2015/proceedings/short404-407.pdf> — *read:* read in part (abstract, results opening, discussion); *kind:* observation; *population:* ASSISTments users (school maths; level from memory, not checked)
  - design: Grid search over 441 hint/attempt penalty settings; predict next-problem correctness.
  - learning_measured: No
  - delay_and_transfer: n/a
  - findings_with_quotes: "The majority of systems, including ASSISTments, return the binary correctness of a student's first attempt". Partial credit outperforms binary for next-problem prediction; good models had "per hint and per attempt penalties of 0.3 or less"; "differences in hint penalty models were not reliable"; limitation: "only been predicting next problem correctness, rather than latent variables such as skill mastery".
  - limits: Short paper; prediction only.
  - bears_on: Scoring hinted/retried attempts.
- **[shi2024]** Shi, Y., Barnes, T., Chi, M., Price, T. (2024). Evaluating Multi-Knowledge Component Interpretability of Deep Knowledge Tracing Models in Programming. EDM 2024, pp.288-295. <https://par.nsf.gov/servlets/purl/10609433> — *read:* read in part (abstract, introduction, discussion RQ1-RQ3); *kind:* observation (model evaluation with hand-labelled KC correctness); *population:* undergraduates (CS1 introductory programming)
  - design: Four DKT variants; AUC on problem correctness and on hand-labelled per-KC correctness.
  - learning_measured: No
  - delay_and_transfer: n/a
  - findings_with_quotes: Correctness AUC 0.714; on "incorrect submissions practicing multiple KCs ... much worse and close to 0.50"; with a Q-matrix layer still "0.535 AUC ... clearly would not be helpful for predicting which KC is incorrect". Existing models "simply labeling them both as 'incorrect.'"
  - limits: Programming, not mathematics.
  - bears_on: Credit assignment on multi-skill items; H3, H20, H22.
- **[beumann2018]** Beumann, S., Wegner, S.-A. (2018). An outlook on self-assessment of homework assignments in higher mathematics education. arXiv:1707.05688v4 <https://arxiv.org/pdf/1707.05688> — *read:* read in full; *kind:* observation (pilot); *population:* undergraduates (functional analysis, 3rd/4th year, about 20; real analysis 1st year, n=45; real analysis 1st year, n=7)
  - design: Students mark some homework tasks themselves without teacher intervention; self-marks on one task compared with teacher marks on other tasks.
  - learning_measured: No
  - delay_and_transfer: No
  - findings_with_quotes: A proof task was set ("Make sure that you are able to prove the rules for computations with convergent series") but no data are reported for it. Limits task (n=45): teacher-marked other tasks about 53%, self-marked about 75%; "53% of the students awarded themselves the full 10 marks"; "weak students in particular did not assess themselves very honestly". Correlation "was 0.77 in the current experiment [truth tables, n=7]. In the previous experiment the correlation was only 0.05." "we cannot expect a priori that students will grade themselves honestly".
  - limits: Tiny n; different tasks compared; marks counted toward credit.
  - bears_on: Learner-marked form in university mathematics; not proof data.
- **[nederhand2018]** Nederhand, M.L., Tabbers, H.K., Abrahimi, H., Rikers, R.M.J.P. (2018). Improving calibration over texts by providing standards both with and without idea-units. Journal of Cognitive Psychology. doi:10.1080/20445911.2018.1513005 <https://repub.eur.nl/pub/109964/REPUB_109964-OA.pdf> — *read:* read in part (abstract, introduction opening, discussion); *kind:* controlled study (two standard conditions; random assignment not verified in the parts read); *population:* other: 127 university students learning definitions from texts
  - design: Full-definition standards vs idea-unit standards after recall; calibration measured over successive texts.
  - learning_measured: Calibration accuracy only, not learning of content
  - delay_and_transfer: Calibration on new subsequent texts measured
  - findings_with_quotes: "Providing standards improved calibration accuracy not only on current texts, but also on new, subsequent texts." "providing idea-units further improved calibration. More specifically, overconfidence decreased." Prior research: "students not receiving any standards do not show any improvement".
  - limits: Definitions, not mathematics.
  - bears_on: Self-marking against a key: break the key into required units (for proofs: required steps).
- **[andrade2019]** Andrade, H.L. (2019). A Critical Review of Research on Student Self-Assessment. Frontiers in Education 4:87. doi:10.3389/feduc.2019.00087 <https://www.frontiersin.org/articles/10.3389/feduc.2019.00087/full> — *read:* read in part (definitions, 'Consistency' and 'Achievement' sections); *kind:* inference (narrative systematic review of 76 studies); *population:* school pupils to undergraduates, all subjects
  - design: Review 2013-2018.
  - learning_measured: Reports studies that did
  - delay_and_transfer: n/a
  - findings_with_quotes: Brown & Harris correlations "r = 0.20 to 0.80, with few studies reporting correlations >0.60"; "summative self-assessment tends to be inconsistent with external judgements"; "older, more academically competent learners tend to be more consistent"; Tejeiro et al.: "no relationship was found ... in the group in which self-assessment counted toward the final mark". Sanchez et al. 2017: "students who engaged in self-grading performed better (g = 0.34) on subsequent tests" though "12 of the 44 effect sizes were negative". Caution against generalising lab calibration to "solutions to multi-step mathematical problems".
  - limits: Not mathematics-specific; review.
  - bears_on: Learner-marked form: measurement weak, teaching modestly positive; P1 removes the incentive to inflate.
- **[dunlosky2012]** Dunlosky, J., Rawson, K.A. (2012). Overconfidence produces underachievement: Inaccurate self evaluations undermine students' learning and retention. Learning and Instruction 22(4):271-280. <> — *read:* known only from another source's account (Nederhand 2018; Andrade 2019) plus search snippet only; *kind:* controlled study (as reported); *population:* undergraduates (college students, per snippet)
  - design: Per snippet: students studied key-term definitions with practice cued-recall tests and self-scoring.
  - learning_measured: Yes (as reported; not verified)
  - delay_and_transfer: Not verified
  - findings_with_quotes: Snippet: "Overconfident learners prematurely stop studying materials that they believe they know already." Nederhand: miscalibration "especially prominent among low performers (Dunlosky & Rawson, 2012 ...)".
  - limits: Not read; numbers unknown.
  - bears_on: Self-scoring against a key.
- **[walkington2025]** Walkington, C. The implications of generative artificial intelligence for mathematics education (review; year/venue not checked). par.nsf.gov/servlets/purl/10613898 <https://par.nsf.gov/servlets/purl/10613898> — *read:* read in part (passages on generated problems and error rates, found by search within text); *kind:* inference (narrative review); *population:* various (school maths mostly)
  - design: Review
  - learning_measured: No
  - delay_and_transfer: n/a
  - findings_with_quotes: "GPT-4 solved and generated explanations for middle school mathematics word problems from ASSISTments with only a 4% error rate in its mathematical explanations (Wang et al., 2024a)"; teachers' "concerns ... about GPT's mathematical errors" when generating statistics items.
  - limits: Secondary account.
  - bears_on: Error rates of LLM-written keys/explanations at school level.
- **[an2026]** An, Y. (2026). Orchestrating LLM Agents for Scientific Research: A Pilot Study of Multiple Choice Question (MCQ) Generation and Evaluation. arXiv:2602.18891v2 <https://arxiv.org/pdf/2602.18891> — *read:* abstract only; *kind:* observation; *population:* none (1,071 SAT Math MCQs; LLM judges)
  - design: Generated vs expert-vetted MCQs on 24 criteria with LLM judges.
  - learning_measured: No
  - delay_and_transfer: n/a
  - findings_with_quotes: "generated MCQs are not fully comparable to expert-vetted baseline questions"; "only 9-12/24 criteria met an equivalence threshold"; gaps in "skill depth, cognitive engagement, difficulty calibration".
  - limits: LLM judges only.
  - bears_on: Difficulty calibration of generated items.

### Unread important
- Sinharay & Johnson 2008, Use of item models in a large-scale admissions test: A case study, International Journal of Testing 8(3):209-236, doi:10.1080/15305050802262019 (empirical within-family difficulty variation)
- Sinharay & Johnson 2005, ETS RR-05-06: https://www.ets.org/research/policy_research_reports/publications/report/2005/hyxs.html (PDF fetch returned non-PDF)
- Lathrop & Cheng 2017, Item cloning variation and the impact on the parameters of response models, Psychometrika: https://ideas.repec.org/a/spr/psycho/v82y2017i1d10.1007_s11336-016-9513-1.html
- Butler 2010, JEP:LMC 36(5):1118-1133, doi:10.1037/a0019902 (Duke copy 404; Wayback blocked by proxy)
- Dunlosky & Rawson 2012, Learning and Instruction 22(4):271-280 (no open copy found)
- Sanchez et al. 2017 self-grading meta-analysis: https://scholars.duke.edu/publication/1241756
- Cen, Koedinger & Junker 2008, additive vs conjunctive factor models, ITS 2008: https://link.springer.com/doi/10.1007/978-3-540-69132-7_111
- Wang & Heffernan assistance model: https://web.cs.wpi.edu/~nth/pubs_and_grants/papers/2011/FLAIRS/Wang-24_ITS_draftv8.pdf
- Pelanek et al. 2017 Elo-based learner modeling for adaptive practice of facts (UMUAI), downloaded but only title/abstract read: https://www.fi.muni.cz/~xpelanek/publications/umuai-adaptive-practice.pdf
- Pavlik, Yudelson & Koedinger 2015, measurement model of microgenetic transfer (IJAIED), abstract only: https://link.springer.com/content/pdf/10.1007/s40593-015-0039-y.pdf
- CompMath-MCQ graduate-level maths MCQ benchmark with key validation: https://arxiv.org/pdf/2603.03334
- Not searched, existence unverified: Andersen, Gulwani & Popovic 2013 (CHI, trace-based progressions); Polozov et al. 2015 (word problems); Alur, D'Antoni, Gulwani et al. 2013 (DFA grading); Pelanek 2014 (Sudoku difficulty); Bejar item models; item-exposure studies in adaptive testing; Kotovsky, Hayes & Simon 1985 problem isomorphs. Possible index pages: https://www.microsoft.com/en-us/research/project/automated-problem-generation-for-education/ and https://www.fi.muni.cz/~xpelanek/publications/

### Refused or failed
- Semantic Scholar API: HTTP 429 Too Many Requests (3 queries)
- people.duke.edu Butler(2010).pdf: 404
- www.ml.cmu.edu cen_kddpaper2.pdf: 404 (typeset.io copy used instead)
- web.archive.org fetches for Butler 2010 and Cen 2006: connection closed by agent proxy (ws_closed_mid_exchange)
- ets.org RR-05-06 PDF and onlinelibrary.wiley.com pdfdirect: returned HTML, not PDF
- core.ac.uk/download/287760248.pdf and 163106623.pdf: returned HTML, not PDF
- link.springer.com s10648-015-9350-2 PDF: returned HTML
- escholarship.org qt9zd141fk PDF: empty file
- No web search was refused; 15 standard searches used

Searches used: 15

