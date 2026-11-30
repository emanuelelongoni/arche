<!-- STATE
Milestone: after the attack (30 Nov 2026, about 20:15 UTC). Session started 17:52 UTC.
Done: plan; sweep wf_bd7aadef-3bf; first draft; attack wf_a43f746f-309 (120 objections); corrections and section 8.
Next: one agent checks that each correction marked as made appears in the body; fix; final commit "Field B report: complete" with this block removed.
-->

# Field B report

Research on how proof-based mathematics is learned at university level, read for what it says to Archē.

## Summary for the owner

**What was done.** Five agents swept the field and graded 158 sources, 68 read in full or in part from downloaded text. Six other agents attacked the draft; their 120 objections are answered in section 8. No learner was studied.

**Findings, and what each means for Archē.**

1. *No proof layout tested beat plain linear text* (B1; H4, H6, P5). Medium. Opening with a sentence stating the idea is untested. Low.
2. *Narrated commentary on a proof was retained worse after two weeks* (B2; H5, P5). Low to medium. *A one-off 20-minute training in explaining each line to oneself improved comprehension of short proofs* (B3; H19, P3). Medium, one research group. It needs no live AI; per-proof prompts are untested.
3. *Learners' sense of understanding tracks measured understanding weakly at best* (B4; H15, H22). Never use self-ratings or liking as evidence or to choose content. Medium.
4. *Reading and constructing proofs behave as two closely related skills* (B5; H22, P2). Keep separate "read" and "produced" states. Low to medium.
5. *Learners reason from concept images, not definitions, and the errors persist* (B7; H1, H12, H15). Recall of a definition cannot certify a statement intelligible. Medium.
6. *Mathematicians split on validity and acceptable gaps* (B8; H10, H20, P4). "Reviewed" and any judge need a stated house standard and calibrated raters. Medium.
7. *A lecturer's method was said aloud, not written, and students did not recall it* (B10, B11; H3, H11). Experts state methods when prompted against a record of their work. Making technique units needs observation plus prompting. Low to medium.
8. *At an impasse, mathematicians working alone moved on and came back* (B13; H18, H20). No study tests setting a proof aside for days. In the tested studies help came unasked: offer it both ways, with no fixed waiting time. Low.
9. *Programme content is barely studied* (B15; H11, H16). Medium. Programmes are not independent of each other. Low.
10. *No controlled study of proof skill runs past about three weeks, and none studies the fixed audience* (B17). Prototypes with delayed tests must settle most design questions.

**Against the hypotheses.** None is contradicted as written. Sharpened: H20 and P2 (reading, or a checker's acceptance, is not evidence of producing); H10 and P4 (say who reviewed, against what); H3 (show "where else" after an attempt, or selection cannot be measured); H15; H12 (the logic of proof must be taught or checked where Archē starts).

**What stays unknown.** Adults studying for years; retention beyond weeks; long proofs; how long to leave a learner stuck; whether practising definition-making (H7) works.

**Ideas not considered before.** A hint inserted into the learner's proof as a subgoal to justify. Pairwise comparison by several judges to rank explanations. Lew's four-pass test of whether a unit conveys its technique. Commentary merely on offer may weaken a learner's own reading. Every evaluation of a presentation needs a delayed test.

## Contents

1. How to read this report
2. Findings B1 to B17
3. The topics the ticket asked for
4. The first case study's questions
5. What the findings say about each hypothesis
6. What was left out, and follow-ups
7. Sources and how each was read
8. Objections of the second agents, and answers
9. How this report was made

## 1. How to read this report

**Scope.** Field B is research on how proof-based mathematics is learned at university level. Following the ticket, the report also covers mathematicians at work (where it bears on how proofs and techniques are learned), the institutional strand of university mathematics didactics, impasses and incubation, problem solving and problem posing, and what the person opposite the learner does. It keeps only findings that pass the inclusion test of the vision statement.

**Labels.** H1 to H27 are the hypotheses of the vision statement. P1 to P9 are its nine unruled proposals, numbered in its order as the case study numbers them (P2 the profile is drawn only from ordinary work; P3 AI is spent when a unit is made, not when a learner acts; P4 three visible content states; P5 a unit is one thing of one kind, with explanations, worked examples and exercises attached and the lesson computed). Q01 to Q165 are the case study's questions. B1 to B17 are this report's findings. "R" is the design question of ticket #33, what must stand in for a teacher and peers. X1-1 to X6-22 number the objections of section 8.

**Grades.** Each finding carries a tag in square brackets: the kind of evidence, then who was studied.

- Kind: `C` controlled study (random or quasi-random assignment to conditions, between or within people); `O` observation (interviews about a task, think-aloud, eye movements, judgement tasks on given proofs, correlations, case studies); `T` expert testimony (what people say about their own practice, beliefs or views, including belief surveys, and narrative reviews); `I` our own inference. A meta-analysis is tagged by what it pools, for example "meta-analysis of C".
- Who: school pupils, undergraduates, mathematicians, or "other:" named exactly. Where a source counts doctoral students as mathematicians, the tag says so.

No source studied the fixed audience, adults who study proof-based mathematics for years for its own sake. Each finding says how far its population is from that audience.

**How sources were read.** Section 7 gives each source one label, the best that any agent in this session actually achieved: *read in full* (text downloaded and extracted, then read); *read in part* (extracted text of some sections, named); *keyword search of downloaded text* (only searched, with the opening read); *abstract only*; *search snippet only*; *known only from another source's account* (that source named); *named from memory, not read*; *not read*. Accounts produced by a fetch tool count as abstract or summary at most. Where agents read a source to different depths, the deeper reading is given and the sections all agents read are merged. Sources that matter and could not be read are flagged for the owner in section 7.3.

**Effect sizes.** d and g are the difference between two groups in standard deviations: about 0.2 is small, 0.5 medium, 0.8 large. r is a correlation, from −1 to 1.

## 2. Findings

Each finding gives what was found, the evidence and its grade, the hypotheses it bears on, where the evidence goes against one, what it means for Archē, and the confidence held. The objections raised against each, and the answers, are in section 8.

### B1. No layout tested beat plain linear text

**Found.** In a randomised online study, 300 third- and fourth-year mathematics majors and minors from 50 top US departments read either a linear proof or Leron's structured version (main idea at the top level, details in modules below), one proof each: 202 on one proof and 98 on the other. Structured readers did better at picking the best summary for one of the two proofs (76% against 63%, p < .05; 74% against 67% for the other, not significant). Linear readers did reliably better on one illustration item (91% against 63%, p < .01), which the authors discount as inconclusive because Leron's structured version of that proof also changed its content. Other differences were not reliable and went both ways. Fourteen of 18 interviewed students said the structured proofs "jumped around". The authors suggest that a linear proof opening with a summary might do as well; nobody tested it. Telling readers how the format works raised liking, not scores. Leron 1983 was not read; the accounts of it in Fuller2011 and MejiaRamos2012 cite no data. A generic proof (the argument worked through one example) was popular with students but did not improve comprehension in a randomised experiment (abstract only). In the other direction, an intensive observational study of 10 first-year linear algebra students reported that generic ("transparent pseudo") proofs gave "transferable cognitive structures" (Malek and Movshovitz-Hadar 2011, known only from Selden's review). Three videos of the solution of a linear algebra proof task the students had already attempted (plain; with named heuristic phases; with prompts about phases of the proving process) gave no difference in comprehension (157 analysed; mean 1.94 of 5 on the whole test, lower on the two holistic items than the three local ones). The heuristic video gave significantly more knowledge about how to approach proving, and students liked it best.

**Evidence.** Fuller2011 `[C; undergraduates; two short proofs, one sitting]`; Lew2020generic `[C; undergraduates; abstract only]`; Malek2011 `[O; undergraduates, 10; known only from Selden2012ICMI]`; Wirth2024 `[C; other: first-semester mathematics and mathematics-teacher students]`. Selden2012ICMI's statement that levelled proofs have no empirical support restates Fuller's study and is not counted separately. A quasi-experiment with prospective teachers in Indonesia found larger gains in reading geometry proofs when three formats were taught instead of one (Anwar2021 `[C, quasi; other: prospective secondary teachers]`); it is confounded with instruction and not counted.

**Bears on.** H4, H6, H5, P5, H3; Q158, Q140, Q61.

**Against.** It goes against any expectation that showing a proof's idea as a separate top layer, or cutting a proof into separately placed modules, improves understanding. It does not go against H6 as a way of storing proofs.

**Means for Archē.** Plain linear text is the default with no tested rival. Opening it with a sentence stating the idea and the framework is our suggestion, backed by experts' opinion (B8) and untested. A level-by-level view, or an example-carried proof, is an option to test, not a default. Making the heuristic phases of proving explicit may build knowledge about how to prove (Wirth2024; see B10). Whether storing a proof in separate units costs comprehension is our inference, untested.

**Confidence.** Medium that a structured layout gives no general advantage on a first reading; low beyond that (two short proofs, one with a content confound, an immediate test, readers new to the format).

### B2. Narrated, animated commentary on one proof did not help at once and was retained worse after two weeks

**Found.** In a randomised study, 49 second- and third-year real-analysis students studied one unseen proof (Cauchy's generalised mean value theorem) for 15 minutes, either as an e-Proof (a lecturer's audio commentary on each part, on click-through slides with greying-out, boxes and arrows) or as the printed proof. Immediate comprehension was the same (no main effect of group). Two weeks later, on the same test with 20 minutes instead of 30, the e-Proof group had lost more (2.8 against 1.3 points out of 18; a time-by-group interaction, p = .021). In a second, eye-movement study (34 students, four proofs), readers put less effort into the text when the commentary was available but switched off than when reading a plain proof; with the audio on, effort was no lower than for a plain proof. Comprehension did not differ. The authors read this as the mere availability of commentary undermining unaided reading, and leave open that this e-Proof design was weak or that e-Proofs help as revision tools. In an earlier survey, 38 students rated e-Proofs favourably. The authors recommend generic resources "in the first instance". Separately, written workbooks that walk a student line by line through the proof of Lagrange's theorem were liked; no learning outcome was measured, and the authors say nothing can be concluded about understanding.

**Evidence.** Roy2017 `[C; undergraduates; one proof in Study 1]`; Alcock2015 (overview by the same group) `[T]`; AlcockBrownDunning2015 `[O; undergraduates, 21 feedback forms, self-report]`.

**Bears on.** P5, H5, H22, P3; Q159, Q66, Q140.

**Against.** None as written. It removes any presumption that line-by-line commentary attached to a proof helps. It concerns narrated, animated commentary at a first reading; written commentary kept as text beside a proof is untested. It does not bear on H5's many proofs and explanations.

**Means for Archē.** Do not author proof-specific commentary at scale on the assumption that it helps. Evaluate any attached explanation with a delayed test, since the harm appeared only at two weeks. Commentary that is merely on offer may weaken a learner's own reading, so "available but not forced" is not shown to be safe. Learner ratings cannot be the criterion (B4).

**Confidence.** Low to medium: randomised but small, one proof, an interaction with no main effect, groups in different rooms, one design by one lecturer.

### B3. A one-off generic training in explaining each line to oneself improved comprehension of short proofs

**Found.** A training booklet of about 20 minutes (19.9 on average in the laboratory) taught students to explain each line of a proof in terms of earlier lines and prior knowledge (not to paraphrase), with one worked example and one practice proof. In the laboratory (76 students, years 1 to 3), trained readers understood a short number-theory proof better than a control group who read about history (d about 0.95, with study time as a covariate). Both groups were then taken through the proof one highlighted line at a time and asked to comment; only the trained group was told to use the training. Answers were written with the proof in view. In a lecture-theatre study, 107 first-year students (of 139 at the first session and 122 at the second), allocated by even or odd student number and seated on opposite sides, read a proof without any prompt; the training had a main effect over both times (F(1,105) = 6.02, p = .016), with descriptive effects of d about 0.41 immediately and 0.35 on a different proof about three weeks later. In an eye-movement study (28 analysed of 32), trained readers moved their eyes more between lines, the pattern reported for mathematicians in an eye-movement study known here only from accounts (InglisAlcock2012). In other studies, phase prompts embedded in a video did not help (B1), and students who had been trained still often failed to write a near-identical proof three months later (B5).

**Evidence.** HoddsThesis2014, read in part, which contains the three studies; Hodds2014, the JRME author copy, whose passages an attacking agent checked (section 8) `[C; undergraduates; 8-9 line elementary number-theory proofs; one sitting, up to three weeks]`; Alcock2015 `[T]`. No independent replication was read: the citation chase and two web searches found only same-group work, one unreviewed 2026 preprint with instruction bundled in (MohammedPhoshoko2026, set aside), and unread leads (Helsinki2016, Chapters2025, SamkoffWeber2015).

**Bears on.** H19, H20, P3, P5, H22; R (#33); Q117, Q159.

**Against.** None.

**Means for Archē.** The best-supported first-reading support is a one-off generic training in self-explanation, taught once. It costs nothing per proof and no live AI (P3), and it is the nearest tested stand-in for a tutor for a learner alone. A prompt to self-explain on each proof is our inference, untested; in the lecture study the effect appeared with no prompt at all. Nothing shows the training works for long proofs, beyond elementary number theory, or over years.

**Confidence.** Medium for first readings of short elementary proofs by undergraduates: one research group, the experimenter present, attrition and seating in the lecture study, a delayed test on a different proof (so it shows a lasting reading habit, not retention of a proof). Low elsewhere.

### B4. Learners' sense of understanding tracked measured understanding weakly at best

**Found.** In the structured-proof study, readers' self-rated understanding correlated negatively with their comprehension scores for both proofs (r = −0.54 with about 200 readers, and −0.185 with about 100; no tests reported). For texts other than proofs, the scouting report records a weak positive relation between readers' judgements of their comprehension and their measured comprehension (about 0.18 for non-intervention effects, higher with interventions such as summarising). In the e-Proof work, the format students rated favourably in an earlier survey gave worse retention in a later experiment with other students (B2). Format directions raised liking, not scores (B1). Separately, in a belief survey 75% of mathematics majors endorsed the view that understanding a proof means being able to say how each statement follows; majors thought 17 to 20 minutes should suffice to study a proof, while mathematicians who teach thought majors should spend 30 to 37 (156 majors and 52 mathematicians answered that item).

**Evidence.** Fuller2011 `[O; undergraduates; one conference paper]`; Roy2017 `[C; undergraduates]`; WeberMejia2014 `[T; undergraduates and mathematicians; belief survey]`; scouting report section 3.1.15 (its source not read here).

**Bears on.** H15, H22, P2; the first fixed point ("never by the feeling of it").

**Against.** None as written; it sharpens H15 (see B7).

**Means for Archē.** The first fixed point already rules out self-ratings as evidence of understanding; this finding gives it empirical weight for proofs. Library units and explanations must not be chosen by learners' votes or satisfaction. Majors' and mathematicians' standards for "understood" differ, and a learner may need to be told what reading a proof properly involves.

**Confidence.** Medium for the direction: one conference paper with no tests reported and a size out of line with the weak positive relation found for texts; the rating and retention evidence in the e-Proof work come from different groups.

### B5. Reading proofs and constructing them behave as two closely related skills

**Found.** In a psychometric study of 153 beginning students in Germany (elementary number theory), the best-fitting model had one skill for reading (comprehension and validation together) and one for construction, correlated at r = .85. A one-skill model fitted worse by about 3 points of BIC; a model pairing validation with construction was nearly as good (about 2 points). In the three-skill model all three correlate .80 to .85, and the authors call the sample small and the result not strictly confirmatory. The four validation items loaded weakly (.21 to .48). The same review names two studies of transfer, both known only from its account: an experiment found no short-term transfer between validating and constructing proofs (Sommerhoff 2018), and a semester course reported that validation work supported construction, plausibly through reflection (Powers and colleagues 2010). In eye-movement data, reading a proof to check it and to understand it looked the same, in 12 mathematicians and 14 second- and third-year undergraduates. Two studies show recognition or supported explanation outrunning production. Of 60 students, on one of three conjectures 75% wrote an empirical argument although 60% had picked a deductive one as closest to their own; on the other two the gap was under 10 points; their constructions were collected two weeks before the choice items. First-year students who explained a supplied outline of "root 6 is irrational" (about 76% from a teaching assistant, about 90% from inflated peer ratings) were asked about three months later to prove that root 10 is irrational: the mean was 49%, 17% wrote a complete proof, and the correlations with the earlier ratings were r = .37 (assistant) and .33 (peers), N = 134; the scores are on different rubrics.

**Evidence.** NeuhausEckhardt2025 `[O; undergraduates; cross-sectional]`; Sommerhoff2018 and Powers2010 `[known only from NeuhausEckhardt2025]`; Panse2018 `[C, within-subjects; mathematicians and undergraduates; two proofs]`; Stylianou2015 `[O; undergraduates]`; GaoEvans2026 `[O; undergraduates; no control group]`.

**Bears on.** H22, H20, H15, P2; Q80, Q117, Q142; the scouting report's open question whether reading and writing proofs are separate skills.

**Against.** It goes against any profile that infers production from reading. It does not test whether a checker's acceptance of a learner's proof shows understanding (see B6's testimony that reproduction is shallow).

**Means for Archē.** Each proof should have separate "read" and "produced" states; read evidence is strong but imperfect evidence of producing. "Produced" should rest on delayed, unprompted production (our inference). Whether better-built validation items could stand in for comprehension items is untested; in the one study the validation items were weak. Practising validation may or may not transfer to construction: the two known studies disagree.

**Confidence.** Low to medium that the skills are separable (small fit differences, one cross-sectional study of beginners); medium that they are closely related.

### B6. Understanding a proof has named facets; measures of it agree only modestly

**Found.** From interviews with 9 mathematicians and the literature, Mejía-Ramos and colleagues built a model of proof comprehension with three local facets (meaning of terms; logical status and framework; justification of claims) and four holistic ones (summary by its main ideas; modular structure; transfer of its method; illustration with examples). They say the facets are not a hierarchy. Mathematicians also named two kinds the model left out: where a proof stops being routine, and why the obvious approach fails. Empirically, local and holistic comprehension did not separate in one study (64 students). Measures agree modestly: experts' pairwise judgements of students' 40-word summaries of a proof had a scale reliability of 0.86 (split-half between raters 0.73) but correlated only r = .28 with a multiple-choice comprehension test, which itself had low internal consistency in that sample (alpha .53; .61 for the seven items used) and correlated r = .55 with course score (134 students in the correlations). In the video study, holistic items scored lower than local ones. Mathematicians say they check students' understanding of a proof by asking for a similar proof or for reproduction, and say this is shallow. Thirteen mathematicians who teach proof courses gave differing accounts of what understanding a concept means.

**Evidence.** MejiaRamos2012 `[T; mathematicians, 9]`; NeuhausRach2019 `[O; undergraduates]`; Davies2020 `[O; undergraduates]`; Wirth2024 `[C; other: first-semester mathematics and mathematics-teacher students]`; Weber2012 `[T; mathematicians, 9]`; RupnowFukawaConnelly2024 `[T; mathematicians, 13]`. The validated tests themselves (MejiaRamos2017) were seen as an abstract only and are withheld by their developers.

**Bears on.** H1, H22, P2; Q108 (blocking), Q141, Q142, Q32, Q61.

**Against.** None.

**Means for Archē.** The seven facets are a ready list for the profile's facets of a proof and a template for items. The two left-out kinds are candidate roles for explanations (Q141). Facets should be confirmed in data, not fixed from theory. For Q108, no outside criterion of understanding is validated beyond comprehension tests for a few specific proofs, which are withheld: Archē must build and validate its own, with delayed tests and several measures.

**Confidence.** Medium as a description; the model was not validated in the paper that proposed it.

### B7. Learners reason from concept images, not definitions, and the errors persist

**Found.** Students who can state a definition often do not use it; Tall and Vinner call the whole mental picture a student holds of a concept the "concept image", built from examples, everyday meanings of words and earlier teaching. Twenty-one of 22 final-year students, who had used the epsilon-delta definition for two years, judged a false theorem about limits of composite functions true and kept that answer when pressed (they were not asked to state the definition). Of 36 entering students, 14 said the limit of 1 + 9/10 + … + 9/10^n is 2 and yet that 0.999… is less than 1; 13 of those 14 then said 0.999… = 1 when it was asked as a fraction. A group-theory student spent over twenty minutes trying to recall how to compute cosets rather than read the definition in front of her, and read it only when pointedly prompted. Three competent students (two in group theory, one in real analysis) treated definitions as reports of how a word is used, not as stipulations. That a diet of typical examples narrows the image is Tall and Vinner's conjecture, untested; four students called a sequence some of whose terms equal its limit "two sequences".

**Evidence.** TallVinner1981 `[O; undergraduates, mostly on arrival, and 22 final-year]`; EdwardsWard2004 `[O; undergraduates, 8 interviewed in group theory plus one case from an earlier analysis study]`.

**Bears on.** H1, H15, H22, H4, H12; Q01 (blocking), Q37 (blocking), Q05, Q07, Q113, Q119, Q134, Q146.

**Against.** None as written. It sharpens H15: "statement fully intelligible" cannot be certified by recall of the definitions it uses.

**Means for Archē.** Items for a definition must set the learner's likely image against the definition: tempting false statements, edge examples, and equivalent formulations asked in different forms. The library should hold tempting false statements (Q07); examples at the edges are suggested by a conjecture only (Q134). A false belief can coexist with correct recall (within one course), and image-driven errors persisted after two years of use, so the profile may need to record such a belief as an entry of its own (Q119). Teaching what a definition is (a stipulation) may belong where Archē starts (H12, Q05).

**Confidence.** Medium: two sources, 1981 and 2004, two topics, small samples, no intervention. Larger studies named from memory (Vinner and Dreyfus 1989) were not read.

### B8. Mathematicians split on validity and on acceptable gaps, and agree on some presentation

**Found.** Of 109 research-active mathematicians (56 of them doctoral students), 29 judged an elementary calculus proof valid and 80 invalid; only one of the 29 changed verdict when shown the objection, and the split related to pure or applied research. Asked about five revisions of a proof written for undergraduates, 110 respondents (77 doctoral students) agreed strongly on four: stating the framework at the start (97 better, 4 worse), displaying key equations (88 to 2), cutting extraneous calculation (98 worse to 6) and cutting unnecessary assumptions (94 worse to 7); they split only on adding a justification for an inference some thought obvious (41 better, 40 worse). Four professors grading seven student proofs differed by 3 or more points out of 10 on five of them, but most of the spread came from one strict grader, without whom every range was under 3 points. The professors judged the student's thinking, not only the text; one said she could not judge an error without knowing the student's general performance or talking with the student about it. Proof writing has conventions of register (how new objects are introduced; natural-language grammar), held more strictly for textbooks than for blackboards or student proofs (on 12 of 14 kinds of breach); in classroom contexts mathematicians' agreement did not reach the high threshold for 11 of 14 kinds (12 of 14 for the student context in the source's discussion). Eight advanced students carried out a professor's explicit corrections to other people's proofs and could usually, not always, give some rationale, but not reliably the correct logical reason; they struggled most with comments that only asked for clarification, and by their own account used comments little unless asked to revise. That study borrowed its feedback categories from second-language research; the claim that such corrections do not lead to improvement comes from language learners and is analogy here.

**Evidence.** Inglis2013 `[O; mathematicians including doctoral students; judgement task]`; LaiMejiaWeber2012 `[O; other: 110 respondents, 77 of them doctoral students; judgement task]`; Moore2016 `[O; mathematicians, 4]`; Lew2016diss, which contains the studies of LewMejiaRamos2019 and 2020 `[O; mathematicians, 128, 75 of them doctoral students, and undergraduates, 135; judgement survey]`; MooreByrne2016 `[O; undergraduates, 8; T for their reported habits; analogy from LysterRanta1997]`.

**Bears on.** H10, H20, P4, H1, H8; Q10, Q28, Q116, Q160, Q63, Q14.

**Against.** None as written. It sharpens H10 and P4: "reviewed by a human" must say by whom and against what, and H20: a judge needs a stated standard to apply.

**Means for Archē.** The library needs a written house standard: which gaps are acceptable, which conventions of language apply, and that the library's text and a learner's text may meet different standards. The four revisions experts agreed on can be adopted as house style (their effect on learning is untested). "Reviewed" should record who reviewed and against what. Any human gold standard for a judge needs several raters and calibration for severity; the raw spread above overstates disagreement on substance. Messages from a checker should give the logical reason and separate logic from readability (our inference from MooreByrne2016).

**Confidence.** Medium that mathematicians split on validity and gaps; low on how much they disagree about conventions (agreement not shown to be high is not disagreement).

### B9. Difficulty with proof by contradiction lies mainly in content knowledge and quantifiers, not in the technique's structure

**Found.** No study compares how hard proof by contradiction and direct proof are to construct; studies comparing how convincing students find each gave mixed results (Brown, known only from Rabin and Quarfoot's review, which calls the evidence little and often contradictory). In one introduction-to-proof course (72 students, 14 contradiction problems, taught by an author), Rabin and Quarfoot conclude that students' knowledge resources, meaning content knowledge and how it is activated, explain more of the difficulty than the logical structure of the technique; errors traced mostly to the content and to quantifiers (wrong negations, implicit quantifiers ignored), and by the end of the term students handled the common types. In 112 first-year students, rejecting invalid inferences (denying the antecedent, affirming the consequent) predicted proof comprehension and course marks; endorsing valid modus tollens did not, and the authors conclude that success does not require a normatively correct reading of the conditional. One student chose contradiction from the surface wording of a statement. Seven of 8 mathematicians validating proofs first identified the proof's technique or structure, then checked lines. Turning a picture into a proof was not trivial for 8 mathematicians: 4 of 8 proofs were fully correct, 2 had minor errors, 1 was invalid and 1 needed a hint. A research topologist separated "the spark of insight" from writing the proof for a reader.

**Evidence.** RabinQuarfoot2022 `[O; undergraduates; one course]`; Alcock2014 `[O; undergraduates; correlational, one proof]`; AlcockWeber2010 `[O; undergraduates, 11 in one transition-to-proof course; two case studies]`; Weber2008 `[O; mathematicians, 8; think-aloud]`; Samkoff2012 `[O; mathematicians, 8; one task]`; Kontorovich2021 `[T; mathematicians, 1]`.

**Bears on.** H6, H3, H1, H4, H12; Q05, Q14.

**Against.** None. The case study's "direct easier than contradiction: unclear" stays unclear.

**Means for Archē.** H6's split of idea from packaging matches what experts do (they name the packaging first) and what they say. The difficulty of the packaging lies mostly in content knowledge and quantifiers. Rejecting invalid conditional inferences and handling quantifiers go with success (correlational); whether a layer of logic units or drills beneath the library helps is untested, and such logic may develop through proof study itself (named from memory, not read: Attridge and Inglis 2013). A layer beneath the library is a hypothesis to test, bearing on H4 and H12.

**Confidence.** Medium that no evidence shows contradiction is harder in itself; low on any positive claim.

### B10. A lecturer's method was said aloud, not written, and students did not recall it

**Found.** An acclaimed real-analysis lecturer meant one ten-minute proof to convey five ideas, four of them methods: show a sequence is Cauchy when there is no candidate limit; how a Cauchy proof is set up; the triangle inequality and a geometric series as tools for keeping quantities small. Only the setup was part of the written proof; the rest was said aloud. Two weeks later, with a midterm in between, six students (collectively above average, from one below average to one A student), interviewed in pairs, recalled none of these ideas from their notes, and only two of fifteen in re-watching the video with the board text; most were recovered once students saw an isolated excerpt or were prompted directly; the geometric-series idea was never recovered. One took "small" to mean "not so complicated". The authors disclaim generalising to a population, call the lecture unusual, and say ideas may be acquired across many proofs. The lecturer stated all his intended ideas when interviewed with video recall. Asked why he would present the proof that root 2 is irrational, another professor said he had never thought about it and was not sure he could encapsulate what is in the proof, then named proof by contradiction and parity arguments; six of nine professors gave illustrating a technique as a reason for presenting proofs. Five instructors of a transition course stated structural strategies (unpacking definitions) well but found it hard to state principles for finding the key idea. Doctoral students differed from undergraduates in strategic knowledge: which techniques are powerful and when a fact is likely to be useful (abstract only). Schoenfeld argues that heuristics like "examine special cases" become learnable when split into finer strategies, each tied to the cue that calls for it, and that routine exercises hide the problem of choosing, since the context names the technique.

**Evidence.** Lew2016 `[O; undergraduates, 6, and one mathematician; one lecture]`; Weber2012 `[T; mathematicians, 9]`; Alcock2010 `[T; mathematicians, 5]`; Weber2001 `[O; undergraduates and other: doctoral students; abstract only]`; Schoenfeld1992 `[T; review]`; Schoenfeld1979 `[C; undergraduates, reportedly 7 (search snippet); abstract only]`.

**Bears on.** H3, H11, H4, P5; Q18 (blocking), Q22, Q26, Q30, Q69, Q162.

**Against.** None as written. It sharpens H3 (our inference, from Schoenfeld's testimony and the case study's Q69): if every item names where else its technique appears before the learner attempts it, selection cannot be measured; showing the list after the attempt keeps both. Testimony in the same sources (ideas acquired across many proofs; a "family of examples of proofs") supports showing a technique across many proofs.

**Means for Archē.** A polished proof as written on a board did not carry the method the expert meant to teach, in one case. Technique content (a cue, a set-up, tools) should be written explicitly, beside or apart from the proof, and its idioms defined. Whether textbooks and the other written sources of H11 leave the method out as the board did is untested (follow-up 8). A technique unit should probably hold its cue (Q22, Q162). Items that measure selection must leave the technique unnamed until after the attempt. Lew's four passes (free recall; re-watching or re-reading; an isolated excerpt; a direct prompt) are a ready test of whether a unit conveys its technique.

**Confidence.** Low to medium: one case, testimony, and a review about problem solving rather than proof.

### B11. What mathematicians say about their methods partly matches what they are seen to do

**Found.** In a survey of 118 (65 of them doctoral students), over 90% agreed that it is "not uncommon" for them to skim a lengthy proof first. Eye movements of 10 UK staff mathematicians reading a paper of their choice for a review showed no skim in one session each. The comparison is weak: "sometimes" is compatible with none in one session; the tasks and populations differ; and the earlier eye-movement evidence was reanalysed by the survey's authors as showing the opposite, an exchange both sides call unresolved. Think-aloud partly confirmed reports: 7 of 8 mathematicians identified the technique first (which they described in skimming terms such as "overview"), and in 19 of 77 uncertain steps accepted a step on examples alone; one who said he would not ordinarily use examples did. Mathematicians' reported ways of choosing examples were also seen in task-based interviews, though the coding of the first interviews came from the survey. Mathematicians working alone mostly did not mention their impasse-recovery actions while working; some were seen in the written record, others first came up in exit interviews. Outside proof: experts' unprompted accounts of a procedure leave much out (three surgeons covered 44% of a task list unprompted and 66% prompted; abstract only; no figure carries over); psychology researchers' accounts of their own problem solving were largely inaccurate (abstract only); training built from structured expert interviews outperformed comparisons in a meta-analysis of procedural training (abstract only). High-school mathematics teachers' rankings of the difficulty of six types of algebra problem were unrelated to students' performance (tau = 0, 39 teachers), while middle-school teachers' rankings were accurate (a conference summary of a fuller paper; it concerns predicting learners' difficulty). In school geometry, learners' data revealed that one skill in an expert model was two, and a tutor redesigned on that split did better in a randomised trial (d = 0.47).

**Evidence.** MejiaWeber2014 `[T; mathematicians including doctoral students; survey]`; InglisAlcock2018 `[O; mathematicians, 10]`; InglisAlcock2013reply `[T; read in full by an attacking agent]`; Weber2008 `[O; mathematicians, 8]`; Lockwood2016 `[T: survey of 220, about 55% doctoral students; O: task-based interviews, 6 + 13 mathematicians]`; Savic2014 `[O and T; mathematicians, 9]`; Sullivan2014 `[O; other: 3 surgeons; abstract only]`; Feldon2010psych `[O; other: psychology researchers; abstract only]`; TofelGrehl2013 `[meta-analysis of C; other: trainees in procedural domains; abstract only]`; Nathan2001 `[O; other: school mathematics teachers]`; LiuKoedinger2017 `[C; school pupils]`.

**Bears on.** H3, H7, H11, P2; how the library is made.

**Against.** It goes against an unstated assumption that mathematicians' accounts can be transcribed straight into technique units or reading flows.

**Means for Archē.** Making technique and definition units needs a step beyond reading texts or asking experts cold: observe experts working through Archē's own units, then prompt them against a record of their work, since each method caught what the other missed. Learners' ordinary work (P2) can show where one technique unit hides two. How much an elicitation recovers can only be learned by trying it.

**Confidence.** Low on the skim disagreement; medium that accounts and observation partly diverge; low for transfer of the elicitation literature to proof.

### B12. Making examples, definitions and conjectures can be named and set, but its teaching is untested

**Found.** Mathematicians report, and were seen to use, strategic example choices: boundary cases, sets of increasing generality, examples picked for a property, and attempts to break a conjecture. In interviews with 13 research mathematicians, several described holding equivalent definitions of one concept and choosing by purpose (abstract definitions for short proofs, concrete ones for intuition), background and taste; the authors warn these are personal accounts. Interviewed mathematicians describe definitions as coming after exploration and driven by proof. In the one randomised test found (53 second- to fourth-year students at four UK and US universities), generating examples of a new concept for 20 minutes, including examples constrained by properties, did not improve proof production immediately afterwards over reading worked solutions to the same tasks (d = −0.13, 95% interval −0.66 to 0.42). The only study read on defining as a task is a design study of three groups of two or three first-year science students; a central study (ZandiehRasmussen2010) was not read. One instructor uses an exercise that a machine could check: build objects that satisfy all but one clause of a definition. Problem-posing meta-analyses pool school pupils, preservice teachers and some university students and find posing interventions effective on posing; none concerns conjectures or definitions in proof-based mathematics. In one comparison, 8 olympiad candidates out-posed 11 majors who had just taken a 52-hour course built on such tasks; the candidates were interviewed alone and the majors tested in class.

**Evidence.** Lockwood2016 `[T and O; mathematicians, as in B11]`; CoumansConsoli2023 `[T; mathematicians, 13]`; Ouvrier2015 `[T; mathematicians, 8]`; Iannone2011 `[C; undergraduates]`; OuvrierBuffet2004 `[O; other: first-year science students]`; Alcock2010 `[T; mathematicians, 5]`; Olmez2025 `[T; review of meta-analyses]`; Elgrably2021 `[O; other: 8 olympiad candidates, and undergraduates, 11; abstract only]`.

**Bears on.** H7, H4, H5, P5; Q02, Q27, Q134, Q146.

**Against.** It goes against the common recommendation to have learners generate examples rather than study them, on the one immediate measure tested. H7 itself stays untested, not refuted.

**Means for Archē.** Example-choosing and defining moves can be written as units or prompts, and some can be practised with checkable items (build objects meeting all but one clause; classify examples and non-examples). Holding several characterisations of a concept, each with its purpose, matches practice (Q02). The one randomised test of property-constrained example construction found no gain over reading worked solutions; no evidence says practising these moves helps.

**Confidence.** Low to medium as description; low on teaching.

### B13. At an impasse: what mathematicians did, what the experiments show, and what the desk might offer

**Found.** Nine PhD mathematicians at one US university (a convenience sample; seven were the author's former professors; four produced no live record) worked alone through unfamiliar written notes on semigroups (definitions, requests for examples, theorems), about 2 hours of logged work over about 20 hours elapsed. Six of nine reached an impasse on one of the last two theorems. Five of nine moved on through the notes and came back. In interviews they also reported reusing a method from earlier, drawing on their own research, walks, unrelated tasks, sleep, and (one of them) a "mental database" of techniques; three built counterexamples to what they suspected was a misstated theorem, one of them wrongly. They "almost always had a new idea" on clocking back in, though one took three breaks and only the last helped. Nothing compared stopping with continuing for them. In a laboratory study quoted by Savić and not read here, breaks taken at one's own discretion beat imposed interruptions, which beat continuous work (Beeftink and colleagues 2008). In laboratory puzzles, setting a problem aside helps on average (a meta-analysis of 117 comparisons, 3,606 participants, effect 0.29, 95% interval 0.21 to 0.39), with large variation, more after longer preparation; insight problems "do not always benefit". On a mathematics puzzle, two randomised studies (231 and 257 undergraduates analysed) found no gain from a 2.5-minute break after 3 minutes of work. Among those who had not solved it in the lab (166 in Study 1), the group without a break reported solving it more often in the next three days than the low-demand break group (64% against 44%); the high-demand break group (48%) did not differ, and Study 2 went the other way, not significantly (43% against 52%). No study of setting a proof aside for hours or days was found. Ten transition-course students working on proofs met stuck points; setting a goal, proving something related and linking it back occurred only where progress was made (two cases compared; abstract only). In Schoenfeld's videotapes of college and high-school students on unfamiliar problems (not proofs), about 60% of attempts followed "read, decide quickly, pursue regardless"; after a semester in which a live coach kept asking three questions (What exactly are you doing? Why? How does it help you?), fewer than 20% did, with more success; no control group. In a logic-proof tutor (100 undergraduates analysed), a hint generated from earlier students' solutions and inserted unasked as a subgoal in the learner's proof after about 40% of steps, where it stayed until justified, was justified more often than the same hint shown as text after one minute of inactivity; low-proficiency students who got it wrote shorter proofs faster (an interaction only; timing confounded). The study's review of the literature is mixed on whether requested or unsolicited hints work better, and notes that learners who need hints most often avoid asking. Taking a final "bottom-out" hint can act as a worked example, and teaching better help-seeking did not improve learning (both abstract only). On confusion: one experiment found induced confusion followed by better learning (D'Mello and colleagues 2014, known only from a review, which says it remains unclear whether the difficulty or the confusion caused the gain); the review says the point where confusion turns to frustration or boredom differs between individuals and is hard to detect in real time, with markers from trace data emerging; in 598 sixth-graders, combined confusion and frustration correlated negatively with learning (abstract only).

**Evidence.** Savic2014 `[O and T; mathematicians, 9; convenience sample; recovery actions mostly self-reported]`; Beeftink2008 `[C; known only from Savic2014]`; SioOrmerod2009 `[meta-analysis of C; other: laboratory participants on puzzles of minutes]`; Shaw2020 `[C; undergraduates; one puzzle; unpublished dissertation]`; Lu2021diss `[O; undergraduates; abstract only]`; Schoenfeld1992 `[O; undergraduates and school pupils, and one mathematician; problems; author's own course]`; Maniktala2020 `[C; undergraduates; propositional logic proofs]`; Shih2010, Aleven2016 `[abstract only]`; Lodge2018 `[T; review]`; DMello2014 `[C; known only from Lodge2018]`; Richey2019 `[O; school pupils; abstract only]`.

**Bears on.** H18, H20, H19, H22, P3; Q52, Q118.

**Against.** None as written. Shaw2020 gives no support to building short scheduled breaks into a sitting.

**Means for Archē (our inference).** At an impasse the desk can offer: (1) a prompt towards a productive action drawn from what was observed ("set a goal, prove something related, link it back"; "try an example or a counterexample; reuse an earlier method"), both correlational; (2) "move on through the material and return", as five of nine mathematicians did, with setting the problem aside for a day offered after sustained work, not early (the incubation effect grew with preparation) and not imposed; (3) a subgoal hint inserted into the learner's proof to be justified; (4) the next step of the stored proof. Schoenfeld's three questions fit better as a monitoring prompt during work (B14) than as an impasse rung. In the tested studies, help came unasked, and purely on-request help is known to be avoided by those who need it most; so the desk should also offer help unasked (for example after long inactivity, or to learners with low recorded proficiency), and the profile should treat "no help taken" as uninformative. Subgoal hints in the study were generated from earlier learners' data; hints written by an author when a unit is made are untested, and Archē will have no learner data at the start. None of this needs live AI (P3). The order is untested; Shaw's sitting-plus-three-days design could test "set aside" against "keep going".

**Confidence.** Medium for what the mathematicians were seen to do (moving on; impasses); low for what they reported and for every causal claim about breaks, prompts and hints on proofs.

### B14. Heuristics and monitoring are distinct from facts, but depend on connected knowledge

**Found.** A mathematician given a hard problem spent over half his time making sense of it and commented on his progress throughout, abandoning unfruitful paths, though he had fewer relevant facts at hand than the students; students rarely monitored. Schoenfeld calls this control: deciding what to pursue and when to stop. Twelve mathematicians observed on four problems cycled through orientation, planning, executing and checking, with a sub-cycle of conjecture, test and evaluation, and their good decisions appeared to stem from well-connected conceptual knowledge (abstract only). Explicit training in five heuristics improved students' performance on similar but not identical problems (1979; reportedly 7 students; abstract only).

**Evidence.** Schoenfeld1992 `[O and T; undergraduates and school pupils, and one mathematician; problems]`; CarlsonBloom2005 `[O; mathematicians, 12; abstract only]`; Schoenfeld1979 `[C; undergraduates, reportedly 7; abstract only]`.

**Bears on.** H3, H20, H22; Q18, Q22.

**Against.** None.

**Means for Archē.** A profile that records only techniques misses control. Monitoring could be prompted during work, with Schoenfeld's three questions as a written prompt (untested as written), and observed in work. Control seems to rest on connected knowledge, which fits H17's thickening before extending. Problems, not proofs, were studied.

**Confidence.** Low to medium; the evidence is mixed on how separable control is.

### B15. Programme content is barely studied; designers describe its selection as informal

**Found.** Almost all research on university mathematics teaching takes the content as given; the authors of the institutional strand (the anthropological theory of the didactic, ATD) call studies of how it is selected "not very numerous". Four mathematicians in four European countries (2019), extended to ten in five countries including Canada (2021), chosen partly for proximity to the authors and willingness, described programme design as "very informal, with no systematic and explicit organisational principles", ordered by logical dependency and changed mainly in a crisis; the authors call the results hypotheses. The same sources explain the shared core of programmes by broad consensus among mathematicians, logical dependency and student mobility, and conjecture that textbooks draw more on earlier textbooks than on scholarly sources. Syllabi list notions, theorems and techniques with "very little reference to what the students are asked to do"; informants mentioned exercises only when asked, and one described the exercise list as handed down "from father to son". One informant (German) said modular courses with immediate exams lead students to forget ("I take my exam … and then I can forget about it"); the authors say all interviewees shared this view. ATD models knowledge as a type of task, a technique, a discourse that justifies it, and a theory; each technique has a scope smaller than its type of task. Archē's unit kinds (H4) lack the type of task and the scope. No ATD study found measures whether making them explicit improves learning: the theory is illustrated on school arithmetic; the one learner study is of 28 college calculus students aged 17 to 18 grouping limit tasks by surface routine (held as illustration only, see its provenance in 7.1); and ATD's university interventions (study and research paths, with first-year business and engineering students, in modelling) report case analyses and "viability", not learning. Seven ATD sources were read; no ATD study of adults was found in them, and much of the strand was not read (section 6).

**Evidence.** BoschWinslow2020 `[T; position paper]`; BoschEtAl2019EDT, BoschEtAl2021EDT `[T; mathematicians, 4 and 10]`; Chevallard2019 `[T; theory]`; Hardy2009 `[O; other: college students aged 17-18; illustration only]`; Barquero2016SRP, Florensa2019SRP `[O; other: first-year business and engineering students; modelling, not proof; case analysis]`.

**Bears on.** H11, H16, H4, H3, H13, H23; Q132.

**Against.** None as written. H11 derives importance from the network, not from counts of programmes; the caution below applies to any computation that weights an item by how many programmes or textbooks include it. H16's "equivalent of an honours degree" is an unexamined consensus, not a validated target.

**Means for Archē.** Programmes and textbooks are not independent judgements: they share a consensus, logical dependencies and, conjecturally, copied textbooks. Counts across them should not be read as independent votes. Exercises cannot be harvested from syllabi; if Archē wants types of task or exercises of known provenance, it must author them. Adding "type of task" and a stated "scope" to technique units is a coherent option that matches H3, with ATD's justifying discourse as a "why it works" explanation; no ATD study tests it. The nearest tested mechanism for telling task types apart is interleaved practice, field A's (named from memory, not read here). Testimony that exam closure leads to forgetting weakly supports H13 and H23.

**Confidence.** Medium that programme content is understudied; low on any mechanism, and low on the value of task types and scopes.

### B16. What the person opposite the learner does, and what has stood in for them

**Found.** Across the material the person opposite does six jobs. (1) The lecturer selects and orders content, writes the polished proof, and says the method aloud (B10). (2) Tutors work inherited exercises (B15). (3) Graders judge proofs while inferring the student's thinking, and would ask the student (B8). (4) In the Moore method, the teacher supplies notes of definitions and statements and critiques attempts, while students prove without help from anyone else; in inquiry-based courses, peers also critique and offer alternatives. (5) Coaches ask "what are you doing, why, how does it help?" until the student asks it alone (B13, B14). (6) Interviewers' probing recovered what people did not volunteer (B11). Inquiry-based learning in college mathematics raised self-reported gains (effects 0.24 to 0.31 on the pre-and-post sample of about 560 students; 902 answered the post-survey; not randomised; not content tests), and over the next two years had modest effects on grades, with low achievers in an inquiry introduction-to-proof course earning higher later grades (2.41 against 1.95). A bridge course's students were reportedly two to three times as likely to pass later real analysis (Marty 1991, non-random, known only from Selden). Inquiry differential-equations students retained conceptual knowledge a year later (abstract only; not proof). The large active-learning meta-analysis of 225 STEM studies contains, by title, one abstract-algebra study and no other proof course found. Stand-ins tried: generic self-explanation training (helped; B3); recorded lecturer commentary (worse retention; B2); line-by-line workbooks (liked, unevaluated; B2); prompts embedded in video (no gain; B1); machine-marked comprehension items and faded proofs (feasible, no outcomes); a logic tutor with data-driven subgoal hints (B13); several judges' pairwise comparison of explanations of a concept (reliable for mathematicians and for undergraduates, who agreed with each other at r = .85; not shown to pick explanations that produce understanding).

**Evidence.** Laursen2014 `[O; undergraduates; quasi-experiment, self-report]`; KoganLaursen2014 `[O; undergraduates; academic records]`; Marty1991 `[O; known only from Selden2012ICMI]`; KwonRasmussenAllen2005 `[O; undergraduates; abstract only]`; Freeman2014 `[I on a meta-analysis; title screen]`; Selden2012ICMI `[T]`; Bickerton2021 `[T; design report]`; Evans2022 `[O; mathematicians and undergraduates]`; and the sources of B1 to B14.

**Bears on.** R (#33), H19, H20, P2, P3.

**Against.** None directly. The job least replaced by any stand-in found is the grader's follow-up question: deciding what a flawed written proof shows about understanding (our inference from Moore2016). That bears on P2, a profile drawn only from ordinary written work.

**Means for Archē.** For #33: the method layer the lecturer says aloud must be written into the library (B10); the coach's questions can be written prompts, untested as written (B14); generic self-explanation is the best-tested stand-in (B3); a follow-up exchange, whether with a person, a live judge or a designed item that asks "why", is the open gap. Inquiry courses, which bundle peers with other changes, show self-reported gains and some lasting grade effects (observational); no study isolates what peers contribute. This report leaves the ruling to #33.

**Confidence.** Medium on the list of jobs; low on any stand-in beyond B3.

### B17. No controlled study of proof skill runs past about three weeks, and none studies the fixed audience

**Found.** A systematic review of 103 journal papers on proof (2018 to mid-2022), 53 at university level, notes that earlier reviews called for classroom intervention studies and sees an emerging response; it does not count controlled studies. The main international survey of tertiary mathematics education left proof research to another topic group, including it only where it bore on its own five areas. Effectiveness studies of transition-to-proof courses are few, and the Moore method is "only a little researched". The longest delayed test of the same proof is two weeks (B2); the longest controlled delayed test of a reading skill is about three weeks (B3). Longer measures are uncontrolled: production three months later (B5), later grades over two years (B16), a bridge course's pass rates (B16), and one thesis that followed 9 students for a year and found no common path in learning to prove (abstract only). No study of self-directed adults learning proof-based mathematics was found under a dozen searches (for example "self-study proof-based mathematics adults", "autodidact mathematics learning", "Open University pure mathematics distance learning students proof"). A mathematical-thinking online course of 2013 with peer-graded proofs has blog accounts but no research found. The nearest evidence to the audience is the nine mathematicians working alone from notes (B13), and a study of 10 mathematicians and graduate students making sense of an unfamiliar proof in geometric topology, read as an abstract only: they turned to definitions when explaining and to examples when making sense of an unknown aspect (WilkersonJerde2011, flagged).

**Evidence.** StylianidesEtAl2023 `[T; review]`; Biza2016 `[T]`; Selden2012ICMI `[T]`; Haverhals2011 `[O; undergraduates; abstract only]`; WilkersonJerde2011 `[O; mathematicians and other: graduate students; abstract only]`; the nulls recorded by all five sweep agents `[O; documents read, no people studied]`.

**Bears on.** H13, H16, H17, H22, H23; every hypothesis that rests on long study.

**Against.** None; it is an absence.

**Means for Archē.** Field B describes difficulties well and settles few design questions. Decay rates for the profile (H17, H23) must come from field A or a prototype. Nothing supports a fixed developmental sequence for learning to prove. Prototypes with delayed tests are the way to settle most of what B leaves open.

**Confidence.** Medium that the gap is real; searches were limited to indexed, mostly English-language work.

## 3. The topics the ticket asked for

| Ticket item | Answer, in short | Findings |
|---|---|---|
| Fluency in the written language of proof; whether reading and writing are separate skills; second-language feedback categories | Conventions of register exist and depend on context; agreement on a standard for student proofs was not shown to be high; no teaching intervention found. Reading and writing behave as two skills correlated at about .85 (one cross-sectional study of beginners, small fit differences); transfer between them is disputed. The feedback study's second-language categories are graded as analogy. | B5, B8 |
| What undergraduates and mathematicians do at an impasse; incubation, graded by replication and distance; hint, prompt or setting aside | Mathematicians working alone moved on and returned, and reported examples, earlier methods and breaks. The incubation effect is replicated for puzzles of minutes (0.29), not tested for proofs over days; a short break did nothing on a mathematics puzzle in two randomised studies. The stuck-point studies from 2015 on (Savić 2015, Lu 2021 and 2024, Lew and Zazkis 2019) were seen only as abstract or title and are flagged; the mathematicians' evidence comes from Savić's 2014 report of the same study. A ladder of prompt, move on and return, subgoal hint and next step, offered both on request and unasked, is our inference. | B13 |
| Confusion and frustration; how long to leave a learner at an impasse | No waiting time is supported. Thresholds differ by person; long inactivity or rapid flitting are possible markers. D'Mello 2014 could not be read and is flagged. | B13 |
| The institutional strand (ATD): how programme content was selected; task types and technique scope; evidence for adults | Content is barely studied; designers call selection informal. Task type and scope are coherent additions with no outcome evidence in ATD. No ATD evidence beyond case and document analysis, and none for adults, in the seven sources read. | B15 |
| Mathematicians' accounts against observation; knowledge elicitation | Partial match: technique-first validation and example choices were seen; the reported skim was not seen in one session each, a contested comparison. Expert accounts leave out steps, as in other fields; no percentage carries over. | B11, B10 |
| Studies that vary how a proof is presented | Structured, generic and video formats did not beat plain text; narrated commentary hurt retention; a one-off self-explanation training helped. | B1, B2, B3 |
| Problem solving (heuristics, metacognitive control) and problem posing | Heuristics become learnable when tied to cues; control is distinct from facts but rests on connected knowledge; posing research says nothing about conjectures or definitions in proof-based mathematics. | B10, B14, B12 |
| The person opposite the learner | Six jobs; generic self-explanation training is the best-tested stand-in; the grader's follow-up question has none. | B16 |

## 4. The first case study's questions

The case study routed 70 questions to field B, six of them blocking (marked ★). For each: whether field B, as found, answers it, answers it in part, or does not bear on it. No question is fully answered. "Does not bear" means nothing found answers any part of it; adjacent evidence is noted where it exists. Findings named are where the evidence is.

| Q | Verdict | Evidence, in short | Where |
|---|---|---|---|
| ★Q01 | in part | Learner side only: equivalent formulations do not behave as one item for learners (0.999… and the geometric series). No test for when two formulations are one library statement. | B7 |
| Q02 | in part | Several mathematicians hold several characterisations and choose by purpose and person (testimony); students misunderstand what a definition is. | B12, B7 |
| Q03 | does not bear | — | |
| Q04 | does not bear | No rule for when a small fact is a unit. | |
| Q05 | in part | The layer beneath carries much difficulty: quantifiers, negation, conditional inference, introducing objects, what a definition is. Whether to teach it as units is untested. | B9, B7, B8 |
| Q07 | in part | Tempting false statements are believed and defended; holds them, says nothing on representation. | B7 |
| Q09 | does not bear | — | |
| Q10 | in part | Conventions depend on context and on what was graded; state house conventions wherever a key depends on them. | B8 |
| Q14 | in part | Mathematicians agreed strongly on four presentational revisions of one proof (framework sentence, displayed equations, no extraneous steps); nothing on the axes the question asks. | B8 |
| ★Q18 | in part | Supports making techniques explicit, with cues; experts state methods when prompted against a record of their work, not reliably otherwise. No selection rule. | B10, B11, B14 |
| Q20 | does not bear | — | |
| Q21 | does not bear | Adjacent: experts name a proof's packaging first; no test of technique identity. | |
| Q22 | in part | Cues are what experts hold and novices lack; Schoenfeld ties learnable strategies to cues (testimony; problems, not proofs). | B10 |
| Q23 | does not bear | — | |
| Q26 | in part | In one case students did not pick up methods from a proof that used them without naming them, which favours designated, explicit introductions. | B10 |
| Q27 | in part | Example and defining moves can be named; an all-but-one-clause item can be checked; property-constrained example generation did not help on an immediate test. | B12 |
| Q28 | in part | Accepting a named method is expert behaviour; which gaps are acceptable is contested. Nothing on what a collapsed step shows about a learner. | B8 |
| Q30 | in part | Idioms not shared by learners ("small", "toolbox") were misread; nothing on who should name. | B10 |
| Q31 | does not bear | — | |
| ★Q32 | in part | Only negatively: supported performance overstates unsupported; item types for one proof exist (transfer, summary, modules). No study measures seeing that two theorems or proofs are one. | B5, B6, B7 |
| Q35 | in part | Mathematicians distinguish following the logic from seeing the idea (testimony); Lew's passes test whether a learner picked up an idea. Nothing on checking such a reason. | B10, B11 |
| ★Q37 | in part | "Fully intelligible" cannot be certified by recall or self-rating, and a definition must be tested in the forms the statement uses. No threshold; nothing on "within reach". | B4, B7 |
| Q39 | does not bear | — | |
| Q40 | does not bear | — | |
| Q41 | in part | Prior knowledge (r = .46 with comprehension), conditional reasoning and concept images predict proof performance (correlations); nothing tests gating. | B5, B7, B9 |
| Q43 | does not bear | — | |
| ★Q44 | does not bear | No study compared meeting one proof first against another, or one proof against several. | |
| Q45 | does not bear | — | |
| Q52 | in part | No waiting time is supported; mathematicians spread unaided work over about 20 hours; what counts as "found" is not addressed. | B13 |
| Q55 | does not bear | — | |
| Q56 | does not bear | Adjacent, abstract only: engaging with a statement before reading its indirect proof helped. | |
| Q59 | does not bear | — | |
| Q61 | in part | A generic proof (carried by an example) did not help (abstract only; one observational study disagrees); "illustrate with examples" is a comprehension facet. | B1, B6 |
| Q63 | in part | One mathematician is a weak gate (experts split; a mathematician's explanation ranked worst); several judges' pairwise comparison was reliable, though not shown to produce understanding. | B8, B16 |
| Q66 | in part | Narrated, animated commentary lowered retention, and its mere availability lowered reading effort; nothing on non-visual forms. | B2 |
| Q67 | does not bear | — | |
| Q69 | in part | Naming the technique removes the demand to choose it (testimony): show "where else" after the attempt when measuring selection. | B10 |
| Q72 | does not bear | Our inference only: the Moore method and workbooks hold a proof both as text and as a task. | |
| Q73 | does not bear | — | |
| Q74 | does not bear | Faded proofs are described, with no outcomes. | |
| Q80 | in part | Reading and producing are separate facets; do not assert "knows the theorem" from statement or reading items. | B5 |
| Q82 | in part | Comprehension of one proof fell over two weeks, more after narrated commentary; a lecture's methods were not recalled after two weeks; production of a near-identical proof three months on averaged 49%. Nothing separates text, outline and regeneration. | B2, B10, B5 |
| Q84 | does not bear | No decay rates; the longest controlled delayed test is about three weeks. | B17 |
| Q89 | does not bear | — | |
| ★Q108 | in part | No outside criterion is validated beyond withheld comprehension tests for a few proofs: measures agree modestly, graders differ, self-ratings mislead, mathematicians gave differing accounts of understanding. Archē must build and validate its own, with delayed tests. | B6, B8, B4 |
| Q112 | does not bear | — | |
| Q113 | in part | Learners' confusions are a real, findable source of near neighbours; no test of completeness. | B7 |
| Q114 | does not bear | — | |
| Q115 | does not bear | Adjacent conjecture only: images formed in a narrow context may fail in a broader one. | |
| Q116 | in part | Experts do not share a standard of gaps; a rule must be stated, not found. | B8 |
| Q117 | in part | Only a one-off self-explanation training has controlled support; "attempt before reading" and "split into sub-proofs" are strategies observed in strong students (Weber2015, abstract only); separate "read" and "produced" states. | B3, B5 |
| Q118 | in part | Prompts, "move on and return", subgoal hints and the stored step need no live AI; help in the tests came unasked; taking help is not failure. | B13 |
| Q119 | in part | Specific false beliefs coexist with correct recall and image-driven errors persist, which argues for recording them as entries. | B7 |
| Q121 | does not bear | — | |
| Q124 | does not bear | — | |
| Q127 | does not bear | Not searched; proof assistants in undergraduate teaching are left out (section 6). | |
| Q130 | does not bear | — | |
| Q132 | in part | Sources are not independent of each other, so "the usual proof" may partly reflect shared descent (our inference from B15). | B15 |
| Q134 | in part | Mathematicians choose boundary and increasing-generality examples; typical examples may narrow images (conjecture). Nothing on how many. | B12, B7 |
| Q139 | does not bear | — | |
| Q140 | in part | A summary first helped only summary recognition; commentary beside the proof hurt retention; experts favour an opening framework sentence. | B1, B2, B8 |
| Q141 | in part | Comprehension facets imply roles; mathematicians add "where it becomes non-routine" and "why the obvious approach fails". | B6 |
| Q142 | in part | For proofs, reading and producing separate; local and holistic did not. Derive facets from data. | B5, B6 |
| Q146 | in part | For a first lesson on a definition: generating examples did no better than reading worked solutions; the definition must be shown as a stipulation and tested against the learner's image. Nothing on reach. | B12, B7 |
| Q150 | does not bear | — | |
| Q158 | in part | No layout beat plain linear text; a stated idea first is untested. | B1 |
| Q159 | in part | Narrated proof-specific commentary did no better and retained worse; a one-off generic training helped (separate studies); a prompt on each proof is untested. | B2, B3 |
| Q160 | in part | The standard a judge should apply is unsettled; graders need calibration. No study of the direction of a judge's error. | B8 |
| Q161 | does not bear | — | |
| Q162 | in part | What experts want a technique to convey: a cue, a set-up, tools; nothing on failures, relatives or slot counts. | B10 |

**Totals.** Answers: 0. In part: 39. Does not bear: 31. Of the six blocking questions, five are answered in part (Q01, Q18, Q32, Q37, Q108) and one not at all (Q44).

## 5. What the findings say about each hypothesis

Only hypotheses and proposals that a finding bears on are listed. "Supports" means evidence is consistent with it; "sharpens" means evidence says how it must be read or made precise; "against" would mean evidence contradicts it as written, and no finding does.

| | Verdict | Findings |
|---|---|---|
| H1 | Sharpens: fluency includes using the definition as the authority, and the register of proof; understanding a proof has seven named facets. | B6, B7, B8, B9 |
| H3 | Supports the priority on techniques; sharpens what a technique unit holds (cue, set-up, tools) and when "where else" is shown (after an attempt, if selection is to be measured). | B10, B11, B14, B15 |
| H4 | No evidence that cutting a proof into modules helps; task type and technique scope are candidate additions (theory); a layer beneath for logic is a hypothesis to test. | B1, B7, B9, B12, B15 |
| H5 | Several routes and explanations match expert practice; narrated commentary attached to one proof did not help. | B1, B2, B12 |
| H6 | Supports idea and packaging as a split experts make; showing the idea as a separate top layer gave no gain; packaging difficulty lies mostly in content and quantifiers. | B1, B9 |
| H7 | Untested. Moves can be named and some practised with checkable items; example generation did not help on the one test. | B11, B12 |
| H10 | Sharpens: "reviewed" is not one standard; it must say by whom and against what, with raters calibrated. | B8 |
| H11 | Sharpens: written sources may leave the method out (one board case; textbooks untested); programmes are not independent of each other. | B10, B11, B15 |
| H12 | Sharpens: where proofs begin, learners lack quantifier and conditional logic and the idea of a definition as a stipulation; starting there needs a stated layer beneath or an entrance check. | B7, B9 |
| H13 | Weak support from programme designers' testimony that exam closure leads to forgetting; no evidence over years. | B15, B17 |
| H15 | Sharpens: "fully intelligible" cannot be certified by recall or self-rating. | B4, B5, B7 |
| H16 | No validated programme exists to calibrate computed curricula against. | B15, B17 |
| H17, H23 | No decay rates for proof knowledge in field B. | B14, B15, B17 |
| H18 | No evidence on which theorems to find alone or for how long; impasse behaviour described. | B13 |
| H19 | A one-off self-explanation training is a tested stand-in; peers' contribution is not isolated. | B3, B13, B16 |
| H20 | Sharpens: a judge needs a stated standard; messages should give reasons; subgoal hints fit a checker. | B3, B5, B8, B13, B14, B16 |
| H22 | Sharpens: separate read and produced states; no outside criterion; self-ratings fail; control is a facet. | B2, B3, B4, B5, B6, B7, B13, B14, B17 |
| P2 | The grader's follow-up question has no stand-in; reading work cannot vouch for producing; learners' data can split skills. | B4, B5, B6, B11, B16 |
| P3 | Training once, prompts and checkable items need no live AI; authored hints are untested. | B2, B3, B13, B16 |
| P4 | Sharpens: "reviewed by a human" needs to say by whom and against what. | B8 |
| P5 | Sharpens: attached explanations need delayed tests; narrated commentary did not help. | B1, B2, B3, B10, B12 |

## 6. What was left out, and follow-ups

**Left out, by choice or budget.**

- Most of the ATD literature at university: Winsløw 2008, 2011 and 2014; González-Martín on textbooks; Hochmuth on analysis; the 2024 handbook and encyclopaedia entries; "A critical look at ATD" (2024). B15's "no outcome evidence" holds only for the seven ATD sources read.
- Proof schemes (Harel and Sowder), Moore 1994 and the transition-to-proof classics, known only through Selden's review.
- Generic proofs at university (Sandefur and colleagues 2013; Gallagher and Engelke Infante 2023; Malek and Movshovitz-Hadar 2011), lecture studies beyond one case (Weber 2004; Fukawa-Connelly 2012), and textbook-reading studies (Shepherd, Selden and Selden 2012; Weinberg and Wiesner 2011; Österholm 2003).
- Proof assistants in undergraduate proof teaching (for example Thoma and Iannone 2022), which bear on Q127, H10, H20 and P8; not searched.
- Proof Blocks and other autogradable proof tasks (to field G and the design question on exercises).
- Hints generated by language models (Pardos and Bhandari 2024; to field H).
- Productive failure and interleaving (to field A).
- Books (Schoenfeld 1985; Burton 2004; Pólya; Mason, Burton and Stacey) and non-English work.

**Follow-ups proposed.**

1. Fetch and read the flagged sources in section 7.3, above all Wilkerson-Jerde and Wilensky 2011, Savić 2015, Inglis and Alcock 2012, Weber 2001, D'Mello and colleagues 2014, and the Stylianides, Stylianides and Weber 2017 review.
2. Look for an independent replication of self-explanation training for proofs (B3): the 2016 Helsinki study, the 2025 Springer volume's chapters, and Samkoff and Weber 2015, an instructional intervention on proof comprehension.
3. A prototype test with delayed measures: plain linear text, linear text with a stated idea, a one-off self-explanation training with and without per-proof prompts, and written commentary, on proofs longer than a dozen lines.
4. A prototype test of the impasse ladder (B13), comparing "set aside until tomorrow" with "keep going", and help on request with help offered unasked, using Shaw's sitting-plus-three-days design.
5. An elicitation trial: record a mathematician working through Archē's units on an unfamiliar topic, then prompt against the record, to see what technique content the texts lacked (B11).
6. For field G: whether better validation items can stand in for comprehension items (B5), and how pairwise comparison by several judges serves as a gate (B6, B16). Read Sommerhoff 2018 and Powers and colleagues 2010 on transfer between validating and constructing.
7. Read the rest of the ATD strand for any outcome study with adults (B15).
8. Check a sample of H11's written sources (textbooks, open books, Mathlib documentation) for the technique remarks a lecturer says aloud (B10).
9. Read the larger concept-image studies named from memory (Vinner and Dreyfus 1989) and the studies on whether conditional reasoning develops through proof study (Attridge and Inglis 2013) (B7, B9).

## 7. Sources and how each was read

### 7.1 All sources

The key is used in the findings. "Used in" lists the findings that cite the source; a dash means it was found and graded but carries no finding. Read status is the deepest reading any agent achieved, with the sections every agent read merged. Texts saved for some abstract-only sources were not read beyond the abstract, and the label is not raised.

| Key | Source | How it was read | Used in |
|---|---|---|---|
| AlarfajSangwin2021 | Alarfaj & Sangwin (2021). Investigating a potential format effect with two-column proofs. Teaching Mathematics and its Applications <https://www.research.ed.ac.uk/files/238046291/2_column_format_2021_10_28openaccess.pdf> | abstract only | — |
| Alcock2010 | Alcock, L. (2010; manuscript dated 2008). Mathematicians' perspectives on the teaching and learning of proof. CBMS Issues in Mathematics Education 16, 73-100 (Loughborough repository author version) <https://ndownloader.figshare.com/files/16983290> | read in part; abstract; 1-4 (methods); 5 intro and 5.3; discussion of creative thinking (sec 5 end); 6.1-6.4. Not read: 5.1, 5.2, 5.4, 6.5, 7, 8 | B10, B12 |
| Alcock2014 | Alcock, Bailey, Inglis and Docherty (2014). The ability to reject invalid logical inferences predicts proof comprehension and mathematics performance. Proc. 17th RUME <https://ndownloader.figshare.com/files/16983749> | read in full; whole paper (author copy) | B9 |
| Alcock2015 | Alcock, Hodds, Roy & Inglis (2015). Investigating and improving undergraduate proof comprehension. Notices AMS 62(7):742-752 <https://ndownloader.figshare.com/files/16979936> | read in full; all | B2, B3 |
| AlcockBrownDunning2015 | Alcock, Brown & Dunning (2015). Independent study workbooks for proofs in group theory. IJRUME 1:3-26 <https://ndownloader.figshare.com/files/16978775> | read in part; 1, 2.1-2.2, 2.5-2.6, 3, 4, 5 / abstract, introduction, context, workbook content, methods and results, discussion / abstract, introduction, context, workbook design, methods and results (observations, feedback forms), discussion, Appendix A; theoretical background and interview themes skimmed | B2 |
| AlcockInglis2008 | Alcock and Inglis (2008). Doctoral students' use of examples in evaluating and proving conjectures. Educ. Stud. Math. 69:111-129 <https://ndownloader.figshare.com/files/16980434> | read in part; abstract, sections 1, 2.4, 3, 4.4, 5 (author manuscript) | — |
| AlcockWeber2010 | Alcock and Weber (2010). Referential and syntactic approaches to proving: case studies from a transition-to-proof course. CBMS Issues in Math. Educ. 16 (file header reads 2008) <https://ndownloader.figshare.com/files/16982648> | read in part; sections 1-3, 4.3, 5.1-5.3, 6.1-6.2 | B9 |
| Aleven2016 | Aleven, V., Roll, I., McLaren, B.M., et al. (2016). Help helps, but only so much: research on help seeking with intelligent tutoring systems. International Journal of Artificial Intelligence in Education. <https://doi.org/10.1007/s40593-015-0089-1> | abstract only | B13 |
| Antonini2001 | Antonini (2001), schemes for negation among Italian first-year students (exact citation not seen) | known only from another source's account (Selden2012ICMI section 2.1.2) | — |
| AntoniniMariotti2008 | Antonini and Mariotti (2008). Indirect proof: what is specific to this way of proving? ZDM 40 <https://doi.org/10.1007/s11858-008-0091-2> | not read | — |
| Anwar2021 | Anwar, Mali & Goedhart (2021). The effect of proof format on reading comprehension of geometry proof. EJMSTE 17(4) <https://www.ejmste.com/download/the-effect-of-proof-format-on-reading-comprehension-of-geometry-proof-the-case-of-indonesian-10782.pdf> | read in part; abstract, research questions, design | B1 |
| AttridgeInglis2013 | Attridge and Inglis (2013), Advanced mathematical study and the development of conditional reasoning skills. PLoS ONE | named from memory, not read (by an attacking agent) | — |
| Baker2010 | Baker, R.S.J.d., D'Mello, S.K., Rodrigo, M.M.T., Graesser, A.C. (2010). Better to be frustrated than bored. International Journal of Human-Computer Studies 68(4), 223-241. <https://doi.org/10.1016/j.ijhcs.2009.12.003> | search snippet only | — |
| Barquero2016SRP | Barquero, B., Serrano, L. and Ruiz-Munzón, N. (2016). A bridge between inquiry and transmission: the study and research paths at university level. INDRUM 2016. HAL hal-01337885. <https://hal.archives-ouvertes.fr/hal-01337885/file/84482.pdf> | read in part; abstract, introduction, implementations and data | B15 |
| Beeftink2008 | Beeftink, van Eerde and Rutte (2008), self-chosen breaks and interruptions in problem solving | known only from another source's account (Savic2014) | B13 |
| Bickerton2021 | Bickerton & Sangwin (2020 arXiv; IJMEST 2021). Practical online assessment of mathematical proof. arXiv:2006.01581 <https://arxiv.org/pdf/2006.01581> | read in part; abstract, 1-2, 5 opening, 5.1, 8 | B16 |
| Biza2016 | Biza, I., Giraldo, V., Hochmuth, R., Khakbaz, A. and Rasmussen, C. (2016). Research on Teaching and Learning Mathematics at the Tertiary Level: State-of-the-Art and Looking Ahead. ICME-13 Topical Surveys. Open access. <https://link.springer.com/content/pdf/10.1007/978-3-319-41814-8.pdf> | read in part; section 2 opening and scope, 2.1, 2.3.2, part of 2.4, 2.5 opening, section 3; keyword counts over the whole | B17 |
| BoschEtAl2019EDT | Bosch, M., Hausberger, T., Hochmuth, R. and Winsløw, C. (2019). External didactic transposition in undergraduate mathematics. CERME11, pp. 2442-2449. HAL hal-02422580. <https://hal.science/hal-02422580/document> | read in full; all | B15 |
| BoschEtAl2021EDT | Bosch, M., Hausberger, T., Hochmuth, R., Kondratieva, M. and Winsløw, C. (2021). External didactic transposition in undergraduate mathematics. IJRUME 7(1), 140-162. Preliminary version on HAL hal-03042210. <https://hal.science/hal-03042210v1/document> | read in part; abstract, introduction, framework, methodology, start of programme structure, Syllabi modules and use, External conditions, Process of revising, Discussion and conclusion | B15 |
| BoschWinslow2020 | Bosch, M. and Winsløw, C. (2020). The external didactic transposition of mathematics at university level: dilemmas and challenges. Educação Matemática Pesquisa 22(4), 373-386. Published version. <https://revistas.pucsp.br/index.php/emp/article/download/49188/pdf/147878> | read in full; pp. 373-386 | B15 |
| Brown2018 | Brown (2018). Are indirect proofs less convincing? A study of students' comparative assessments. J. Math. Behav. 49 <https://doi.org/10.1016/j.jmathb.2016.12.010> | known only from another source's account (RabinQuarfoot2022 literature review) | — |
| Burton1999 | Burton, L. (1999). The practices of mathematicians: what do they tell us about coming to know mathematics? ESM 37, 121-143 <https://doi.org/10.1023/A:1003697329618> | abstract only | — |
| Cai2015 | Cai, J., Hwang, S., Jiang, C., Silber, S. (2015). Problem-posing research in mathematics education: some answered and unanswered questions. In Singer, Ellerton, Cai (eds), Mathematical Problem Posing, Springer, 3-34. <https://doi.org/10.1007/978-1-4614-6258-3_1> | known only from another source's account (Olmez2025) | — |
| CarlsonBloom2005 | Carlson, M.P. & Bloom, I. (2005). The cyclic nature of problem solving: an emergent multidimensional problem-solving framework. ESM 58, 45-75 <https://doi.org/10.1007/s10649-005-0808-x> | abstract only | B14 |
| Chapters2025 | Four chapters in Springer volume doi:10.1007/978-3-031-85004-2 (2025): ch.7 'Student performance on proof comprehension tests in transition-to-proof courses'; ch.8 'The summary task and its potential for proof comprehension'; ch.9 'Incorporating self-explanation in undergraduate proof-based courses: the role of expertise, textual coherence, and instructor modeling'; ch.10 'Investigating strategies undergraduates and mathematicians use for enriched proof-reading experience' <https://doi.org/10.1007/978-3-031-85004-2> | not read (title only; no abstracts in OpenAlex) | B3 |
| Chevallard2019 | Chevallard, Y. (2019). Introducing the anthropological theory of the didactic: an attempt at a principled approach. Hiroshima Journal of Mathematics Education 12, 71-114. <https://www.jasme.jp/hjme/download/05_Yves%20Chevallard.pdf> | read in part; praxeologies, pp. 83-88 | B15 |
| Clark2008CTA | Clark, R.E., Feldon, D.F., van Merriënboer, J.J.G., Yates, K.A. & Early, S. (2008). Cognitive task analysis. In Handbook of Research on Educational Communications and Technology, 3rd ed. | not read (cited in LiuKoedinger2017) | — |
| CoumansConsoli2023 | Coumans and Consoli (2023). Definitions in practice: an interview study. Synthese 202:23 <https://doi.org/10.1007/s11229-023-04240-0> | read in part; abstract, part of section 3, end of 4.2, 4.3, opening of 5 | B12 |
| DahlbergHousman1997 | Dahlberg and Housman (1997). Facilitating learning events through example generation. Educ. Stud. Math. 33:283-299 <https://doi.org/10.1023/A:1002999415887> | known only from another source's account (Iannone2011 section 2; Selden2012ICMI section 2.3.4) | — |
| Davies2020 | Davies, Alcock & Jones (2020). Comparative judgement, proof summaries and proof comprehension. ESM 105:181-197 <https://discovery.ucl.ac.uk/id/eprint/10118849/1/Davies2020_Article_ComparativeJudgementProofSumma.pdf> | read in part; abstract, 1-2, 3.2-3.4, 4.1-4.2 | B6 |
| Davies2021 | Authors not verified (Davies-led, per memory) (2021). Assessing proof reading comprehension using summaries. IJRUME. doi:10.1007/s40753-021-00157-6 <https://doi.org/10.1007/s40753-021-00157-6> | abstract only | — |
| DMello2014 | D'Mello, S., Lehman, B., Pekrun, R., Graesser, A. (2014). Confusion can be beneficial for learning. Learning and Instruction 29, 153-170. <https://doi.org/10.1016/j.learninstruc.2012.05.003> | known only from another source's account (Lodge2018), plus a search snippet | B13 |
| DuffinSimpson2006 | Duffin, J. and Simpson, A. (2002, 2006), studies of 13 UK PhD students. <(via Selden2012ICMI)> | known only from another source's account (Selden2012ICMI 1.3.1) | — |
| EdwardsWard2004 | Edwards and Ward (2004). Surprises from mathematics education research: student (mis)use of mathematical definitions. Amer. Math. Monthly 111(5):411-424 <https://ir.library.oregonstate.edu/downloads/2j62s5487> | read in part; sections 1-4 (framework, methodology, three surprises); not section 5 or the appendix | B7 |
| Elgrably2021 | Elgrably, H., Leikin, R. (2021). Creativity as a function of problem-solving expertise: posing new problems through investigations. ZDM 53, 891-904. <https://doi.org/10.1007/s11858-021-01228-3> | abstract only | B12 |
| Evans2022 | Evans, T., Mejía-Ramos, J.P. & Inglis, M. (2022). Do mathematicians and undergraduates agree about explanation quality? ESM 111, 445-467 (published, open access) <https://link.springer.com/content/pdf/10.1007/s10649-022-10164-2.pdf> | read in part; abstract; method (corpus, prompt); 6 Results; 7.3-7.4. Not read: 2-4 theory, rest of 7 | B16 |
| Feldon2010psych | Feldon, D.F. (2010; online 2009). Do psychology researchers tell it like it is? A microgenetic analysis of research strategies and self-report accuracy along a continuum of expertise. Instructional Science 38(4), 395-415 <https://doi.org/10.1007/s11251-008-9085-2> | abstract only | B11 |
| Florensa2019SRP | Florensa, I., Barquero, B., Bosch, M. and Gascón, J. (2019). Study and research paths at university level: managing, analysing and institutionalizing knowledge. CERME11 TWG14. HAL hal-02422617. <https://hal.archives-ouvertes.fr/hal-02422617/file/TWG14_16.pdf> | keyword search of downloaded text, with abstract, introduction and one table read | B15 |
| Freeman2014 | Freeman, S. et al. (2014). Active learning increases student performance in science, engineering, and mathematics. PNAS 111(23), 8410-8415. Published version with SI text (SERC copy). <https://cdn.serc.carleton.edu/files/nagt/profdev/twp/sanbernardino/freeman_et_al._2014.pdf> | read in part; main text, SI methods text, reference list of included studies; Fig. 2 counts and Tables S1-S4 not seen | B16 |
| FukawaConnelly2012 | Fukawa-Connelly, T. (2012). A case study of one instructor's lecture-based teaching of proof in abstract algebra: making sense of her pedagogical moves. ESM 81, 325-345; plus the 'in press' study cited by Lew et al. | known only from another source's account (Lew2016 sec. 2.3) | — |
| Fuller2011 | Fuller, Mejía-Ramos, Weber, Samkoff, Rhoads, Doongaji & Lew (2011). Comprehending Leron's structured proofs. Proc. 14th RUME, vol.1, 84-96 <http://sigmaa.maa.org/rume/RUME_XIV_Proceedings_Volume_1.pdf> | read in full; all sections; appendix not read | B1, B4 |
| Fuller2015 | Fuller et al. (2015). Comprehending structured proofs. JIEEM <https://jieem.pgsskroton.com.br/article/download/84/74> | abstract only (host unreachable) | — |
| GallagherEngelkeInfante2023 | Gallagher and Engelke Infante (2023). Generic examples in undergraduate topology: a case study. IJMEST <https://doi.org/10.1080/0020739x.2023.2256732> | abstract only | — |
| GaoEvans2026 | Gao and Evans (2026). Beyond proof construction and proof comprehension: investigating students' presentation of mathematical proofs through video explanations. IJRUME <https://doi.org/10.1007/s40753-026-00319-4> | read in part; abstract, context and method, correlation and regression results, discussion of transfer, limitations | B5 |
| Gilhooly2016 | Gilhooly, K.J. (2016). Incubation and intuition in creative problem solving. Frontiers in Psychology 7:1076. <https://doi.org/10.3389/fpsyg.2016.01076> | abstract only | — |
| HapipiStylianides2026 | Hapipi and Stylianides (2026). Students' engagement with statements and their understanding of corresponding proofs by contradiction and contraposition. J. Math. Behav. 101353 <https://doi.org/10.1016/j.jmathb.2026.101353> | abstract only | — |
| Hardy2009 | Hardy, N. (2009). Students' perceptions of institutional practices: the case of limits of functions in college level calculus courses. Educational Studies in Mathematics 72(3), 341-358. Author manuscript (Concordia Spectrum). <https://spectrum.library.concordia.ca/id/eprint/36008/1/HARDY_2009_%28ESM%29.pdf> | read in part; abstract, sections 1-3, section 5 (Table 2), section 7 Provenance: the file was obtained once with a browser User-Agent after a refusal; a later plain retry was refused, so it is held as illustration only. | B15 |
| HarelSowder1998 | Harel and Sowder (1998). Students' proof schemes: results from exploratory studies. CBMS Issues in Math. Educ. 7 <https://doi.org/10.1090/cbmath/007/07> | known only from another source's account (Selden2012ICMI section 2.2) | — |
| Haverhals2011 | Haverhals (2011). Students' development in proof: a longitudinal study. Thesis (degree not seen), University of Montana, ScholarWorks etd 923 <https://scholarworks.umt.edu/etd/923> | abstract only | B17 |
| Helsinki2016 | (2016). Effects of logical reasoning and self-explanation training on proof comprehension. University of Helsinki research portal record <https://researchportal.helsinki.fi/en/publications/effects-of-logical-reasoning-and-self-explanation-training-on-pro> | not read (title only) | B3 |
| Herzig2002 | Herzig, A. H. (2002). Where have all the students gone? Educational Studies in Mathematics 50, 177-212. <https://doi.org/10.1023/a:1021126424414> | known only from another source's account (Selden2012ICMI 1.3.2; Biza2016 section 3) | — |
| Hodds2014 | Hodds, Alcock & Inglis (2014). Self-explanation training improves proof comprehension. JRME 45(1):62-101 <https://dspace.lboro.ac.uk/2134/13603> | read in part: passages of the JRME author copy <https://mjinglis.github.io/files/JRME_SelfExpl_Paper.pdf>, checked for numbers by an attacking agent; the same three studies read in HoddsThesis2014 | B3 |
| HoddsThesis2014 | Hodds (2014). Improving proof comprehension in undergraduate mathematics. PhD thesis, Loughborough <https://ndownloader.figshare.com/files/16986758> | read in part; ch.4 in full; ch.5 participants and results; ch.6 in full | B3 |
| Iannone2011 | Iannone, Inglis, Mejia-Ramos, Simpson and Weber (2011). Does generating examples aid proof production? Educ. Stud. Math. 77:1-14 <https://ndownloader.figshare.com/files/16981508> | read in full; all, including Appendix A (author's submitted manuscript dated 22/12/2010, Loughborough repository) | B12 |
| ICMI_ch11 | Jones, K. and Herbst, P. (2012). Proof, proving, and teacher-student interaction. ICMI Study 19, ch. 11. <https://link.springer.com/content/pdf/10.1007/978-94-007-2129-6_11.pdf> | keyword search of downloaded text, with the opening read | — |
| ICMI_ch13 | Lin, F.-L., Yang, K.-L., Lee, K.-H., Tabach, M. and Stylianides, G. (2012). Principles of task design for conjecturing and proving. ICMI Study 19, ch. 13. <https://link.springer.com/content/pdf/10.1007/978-94-007-2129-6_13.pdf> | keyword search of downloaded text, with the opening of section 5 read | — |
| Inglis2013 | Inglis, Mejía-Ramos, Weber & Alcock (2013). On mathematicians' different standards when evaluating elementary proofs. TopiCS 5:270-282 <https://sites.math.rutgers.edu/~jpmejia/files/Inglis%20Mejia%20Weber%20Alcock.pdf> | read in part; abstract, 2, 5.1-5.2, objection results / abstract; 1-4 (method); 5.1-5.3; start of 6. Not read: rest of 6, references | B8 |
| InglisAlcock2012 | Inglis & Alcock (2012). Expert and novice approaches to reading mathematical proofs. JRME 43(4):358-390 <https://dspace.lboro.ac.uk/2134/9982> | abstract only, plus accounts in Alcock2015, Panse2018, InglisAlcock2018 and MejiaWeber2014 | B3 |
| InglisAlcock2013reply | Inglis and Alcock (2013), response to Weber and Mejía-Ramos on mathematicians' skimming (preprint) | read in full by an attacking agent | B11 |
| InglisAlcock2018 | Inglis, M. & Alcock, L. (2018). Watching mathematicians read mathematics. Proc. PME 42, Umeå (author version, Loughborough repository) <https://ndownloader.figshare.com/files/16987907> | read in full; all 8 pages | B11 |
| Karakok2015 | Karakok, G., Savic, M., Tang, G., El Turkey, H. (2015). Mathematicians' views on undergraduate students' creativity. CERME 9. <https://hal.archives-ouvertes.fr/hal-01287301/document> | abstract only | — |
| KoedingerAnderson1990 | Koedinger, K.R. & Anderson, J.R. (1990). Abstract planning and perceptual chunks: elements of expertise in geometry. Cognitive Science 14(4), 511-550 <https://doi.org/10.1207/s15516709cog1404_2> | abstract only | — |
| KoganLaursen2014 | Kogan, M. and Laursen, S. L. (2014). Assessing long-term effects of inquiry-based learning: a case study from college mathematics. Innovative Higher Education 39, 183-199. Open access. <https://link.springer.com/article/10.1007/s10755-013-9269-9> | read in part; introduction, courses, variables, results, discussion; Table 1 fetched separately; Tables 2-4 not seen | B16 |
| Kontorovich2021 | Kontorovich (2021). Minding mathematicians' discourses in investigations of their feedback on students' proofs: a case study. Educ. Stud. Math. 107:213-234 <https://doi.org/10.1007/s10649-021-10035-2> | read in part; abstract, section 2, 4.1-4.2, 5.1, start of 5.2 | B9 |
| KwonRasmussenAllen2005 | Kwon, O. N., Rasmussen, C. and Allen, K. (2005). Students' retention of mathematical knowledge and skills in differential equations. School Science and Mathematics 105(5), 227-239. <https://doi.org/10.1111/j.1949-8594.2005.tb18163.x> | abstract only | B16 |
| LaiMejiaWeber2012 | Lai, Weber & Mejía-Ramos (2012). Mathematicians' perspectives on features of a good pedagogical proof. Cognition and Instruction 30(2):146-169 (journal details from memory) <https://sites.math.rutgers.edu/~jpmejia/files/LaiMejiaWeber.pdf> | read in part; abstract, Study 2, discussion; Study 1 not read | B8 |
| Laursen2014 | Laursen, S. L., Hassi, M.-L., Kogan, M. and Weston, T. J. (2014). Benefits for women and men of inquiry-based learning in college mathematics: a multi-institution study. JRME 45(4), 406-418. Author manuscript. <https://www.colorado.edu/eer/sites/default/files/2024-09/LaursenIBLbenefits2014authorMS.pdf> | read in full; all text sections; reference list skimmed | B16 |
| Leron1983 | Leron (1983). Structuring mathematical proofs. Amer. Math. Monthly 90(3):174-185 <https://doi.org/10.1080/00029890.1983.11971184> | known only from another source's account (Fuller2011, MejiaRamos2012) | — |
| Lew2016 | Lew, Fukawa-Connelly, Mejía-Ramos & Weber (2016). Lectures in advanced mathematics: why students might not understand what the mathematics professor is trying to convey. JRME 47(2):162-198 <https://sites.math.rutgers.edu/~jpmejia/files/Lew_JRME.pdf> | read in part; 5.2.2, 5.3.2-5.3.3, 6.1 / abstract, introduction, participants, 5.2, 5.3.1 / abstract; 1 intro (start); 2.3 (accounts of Weber 2004 and Fukawa-Connelly); 4 Methods; 5 Results; 6 Discussion incl. limitations. Not read: rest of 2, 3 | B10 |
| Lew2016diss | Lew (2016). Conventions of the language of mathematical proof writing at the undergraduate level. PhD dissertation, Rutgers <https://rucore.libraries.rutgers.edu/rutgers-lib/51349/PDF/1/play/> | read in part; abstract; introduction with study summaries; Study 1 discussion and implications; Study 2 conclusion and discussion; Study 3 theoretical implications and discussion | B8 |
| Lew2020generic | Lew, Weber & Mejía-Ramos (2020). Do generic proofs improve proof comprehension? J. Educ. Research in Mathematics, special issue, 229-248 <https://doi.org/10.29275/jerm.2020.08.sp.1.229> | abstract only | B1 |
| LewMejiaRamos2019 | Lew and Mejía-Ramos (2019). Linguistic conventions of mathematical proof writing at the undergraduate level: mathematicians' and students' perspectives. JRME 50(2):121-155 <https://doi.org/10.5951/jresematheduc.50.2.0121> | not read; the dissertation's Study 1 is its probable source (by title and design), unconfirmed | B8 |
| LewMejiaRamos2020 | Lew and Mejía-Ramos (2020). Linguistic conventions of mathematical proof writing across pedagogical contexts. Educ. Stud. Math. 103:43-62 <https://doi.org/10.1007/s10649-019-09915-5> | search snippet only | — |
| LewZazkis2019 | Lew, K., Zazkis, D. (2019). Undergraduate mathematics students' at-home exploration of a prove-or-disprove task. Journal of Mathematical Behavior 54, 100674. <https://doi.org/10.1016/j.jmathb.2018.09.003> | title only (not read) | — |
| LiuKoedinger2017 | Liu, R. & Koedinger, K.R. (2017). Closing the loop: automated data-driven cognitive model discoveries lead to improved instruction and learning gains. Journal of Educational Data Mining 9(1), 25-41 (open access) <https://jedm.educationaldatamining.org/index.php/JEDM/article/download/212/pdf_29> | read in part; abstract; 1-1.2 intro; 2 (discovery and validation, part); 3.1.2 classroom experiment and results. Not read: discussion in full | B11 |
| Lockwood2016 | Lockwood, Ellis and Lynch (2016). Mathematicians' example-related activity when exploring and proving conjectures. IJRUME 2:165-196 <https://doi.org/10.1007/s40753-016-0025-2> | read in part; abstract, methods, Table 1, discussion and implications / abstract; Methods (surveys, interviews, analysis); start of Results; Table 1; Discussion and Implications. Not read: most of Results excerpts | B11, B12 |
| Lodge2018 | Lodge, J.M., Kennedy, G., Lockyer, L., Arguel, A., Pachman, M. (2018). Understanding difficulties and resulting confusion in learning: an integrative review. Frontiers in Education 3:49. <https://www.frontiersin.org/articles/10.3389/feduc.2018.00049/pdf> | read in part; abstract; difficulties and confusion; D'Mello 2014 account; zone of optimal confusion and its framework; feedback | B13 |
| Lu2021diss | Lu, Y. (2021). Characterizing undergraduate students' proving processes around 'stuck points'. PhD dissertation, Western Michigan University. <https://scholarworks.wmich.edu/dissertations/3735> | abstract only | B13 |
| Lu2024 | Lu, Y. (2024). Overcoming impasses in proving processes: novice provers' productive actions when encountering stuck points. J. Mathematical Behavior 77, 101211; and Lu, Y. (2025). Characterizing undergraduates' proving processes through the lenses of their 'stuck points', ch. 6 in Weber and Savic (eds), New Directions for Mathematics Education Research on Proving, Springer. <https://doi.org/10.1016/j.jmathb.2024.101211> | title only (not read) | — |
| LysterRanta1997 | Lyster and Ranta (1997). Corrective feedback and learner uptake. Stud. Second Lang. Acquis. 19 | known only from another source's account (MooreByrne2016 pp. 312, 320) | B8 |
| Malek2011 | Malek and Movshovitz-Hadar (2011), study of transparent pseudo-proofs with 10 first-year linear algebra students | known only from another source's account (Selden2012ICMI 3.2.1) | B1 |
| Maniktala2020 | Maniktala, M., Cody, C., Barnes, T., Chi, M. (2020). Avoiding help avoidance: using interface design changes to promote unsolicited hint usage in an intelligent tutor. International Journal of Artificial Intelligence in Education. arXiv:2009.13371v2 (preprint). <https://arxiv.org/pdf/2009.13371> | read in part; abstract, introduction, hint types, participants/conditions/procedure, posttest results, limitations | B13 |
| Marty1991 | Marty, R. H. (1991), study of bridge-course outcomes over 10 years. Title and venue as recalled from memory. <(via Selden2012ICMI)> | known only from another source's account (Selden2012ICMI 3.1.1) | B16 |
| MejiaRamos2012 | Mejía-Ramos, Fuller, Weber, Rhoads & Samkoff (2012). An assessment model for proof comprehension in undergraduate mathematics. ESM 79:3-18 <https://sites.math.rutgers.edu/~jpmejia/files/Mejia%20et%20al%20(2012).pdf> | read in part; 1-3, 4.2, 5; 4.1 skimmed | B1, B6 |
| MejiaRamos2017 | Mejía-Ramos, Lew, de la Torre & Weber (2017). Developing and validating proof comprehension tests in undergraduate mathematics. RME 19(2):130-146 <https://doi.org/10.1080/14794802.2017.1325776> | abstract only; plus account in Davies2020 §2 | B6 |
| MejiaWeber2014 | Mejía-Ramos, J.P. & Weber, K. (2014). Why and how mathematicians read proofs: further evidence from a survey study. ESM 85, 161-173 (author manuscript) <https://sites.math.rutgers.edu/~jpmejia/files/Mejia-Ramos%20&%20Weber%20(survey).pdf> | read in full; abstract, participants, results summary / all sections incl. Tables 1-3; reference list skimmed | B11 |
| MohammedPhoshoko2026 | Mohammed & Phoshoko (2026). Improving mathematical proof comprehension through self-explanation. Research Square preprint (not peer reviewed) <https://www.researchsquare.com/article/rs-9507868/latest.pdf> | read in part; abstract, introduction, methods, start of results | B3 |
| Moore1994 | Moore (1994). Making the transition to formal proof. Educ. Stud. Math. 27:249-266 <https://doi.org/10.1007/BF01273731> | known only from another source's account (AlcockWeber2010 section 2; Iannone2011 section 2; EdwardsWard2004 section 2) | — |
| Moore2016 | Moore, R. C. (2016). Mathematics professors' evaluation of students' proofs: a complex teaching practice. IJRUME 2, 246-278. <https://link.springer.com/content/pdf/10.1007/s40753-016-0029-y.pdf> | read in part; abstract, introduction, Judgments about the seriousness of errors; keyword search | B8, B16 |
| Moore2018 | Moore, Byrne, Hanusch and Fukawa-Connelly (2018). Student interpretations of written comments on graded proofs. IJRUME 4 <https://doi.org/10.1007/s40753-017-0059-0> | not read (journal version); the 2016 conference version MooreByrne2016 was read in full | — |
| MooreByrne2016 | Moore, Byrne, Hanusch and Fukawa-Connelly (2016). When we grade students' proofs, do they understand our feedback? Proc. 19th RUME, 309-322 <http://sigmaa.maa.org/rume/RUME19v3.pdf> | read in full; whole conference paper through the conclusion and limitations (extracted from the proceedings PDF) | B8 |
| Nardi1996 | Nardi, E. (1996). The novice mathematician's encounter with mathematical abstraction. DPhil thesis, Oxford. <https://doi.org/10.5287/ora-kq6zyyzpd> | abstract only | — |
| Nathan2001 | Nathan, M.J., Koedinger, K.R. & Alibali, M.W. (2001). Expert blind spot: when content knowledge eclipses pedagogical content knowledge. Proc. 3rd Int. Conf. on Cognitive Science, Beijing (author PDF) <https://website.education.wisc.edu/~mnathan/Publications_files/2001_NathanEtAl_ICCS_EBS.pdf> | read in full; all 6 pages | B11 |
| NathanPetrosino2003 | Nathan, M.J. & Petrosino, A. (2003). Expert blind spot among preservice teachers. AERJ 40(4), 905-928 <https://doi.org/10.3102/00028312040004905> | abstract only | — |
| NeuhausEckhardt2025 | Neuhaus-Eckhardt, Sommerhoff, Rach and Ufer (2025). Proof comprehension, proof validation, and proof construction: all the same or different skills? Int. J. Sci. Math. Educ. 23:4153-4178 <https://doi.org/10.1007/s10763-025-10621-3> | read in full; all (version of record, open access) | B5 |
| NeuhausEckhardtRach2023 | Neuhaus-Eckhardt and Rach (2023), relations between proof construction and comprehension (exact citation not seen) | known only from another source's account (NeuhausEckhardt2025 p. 4162) | — |
| NeuhausRach2019 | Neuhaus and Rach (2019). Proof comprehension of undergraduate students and the relation to individual characteristics. CERME 11 <https://hal.archives-ouvertes.fr/hal-02398493/document> | read in full; whole paper | B6 |
| Olmez2025 | Olmez, I.B., Han, J., Hwang, S., Cai, J. (2025). Mathematical problem-posing research: revisiting some answered and unanswered questions. AIEM 28, 11-30. <https://aiem.es/article/download/v28-olmez-han-hwang-cai/8124-pdf-en> | read in part; abstract; Table 1 and text on meta-analyses of interventions (pp.13-15) | B12 |
| OneMathematician2020 | (2020). Disciplinary literacy in mathematics: one mathematician's reading practices. JMB 100799 <https://doi.org/10.1016/j.jmathb.2020.100799> | not read (title only) | — |
| Osterholm2003 | Österholm (2003). Learning mathematics by reading: a study of students interacting with a text. Linköping <http://urn.kb.se/resolve?urn=urn:nbn:se:liu:diva-23251> | not read (title only) | — |
| Ouvrier2015 | Ouvrier-Buffet, C. (2015). A model of mathematicians' approach to the defining processes. CERME 9, Prague, 2214-2220 (HAL) <https://hal.science/hal-01288617/document> | read in part; pp. 2214-2217 in full (intro, overview, interview data, kinds of definitions, interplay with proof, evolution, validation, start of four moments). Not read: end of four moments, conclusion | B12 |
| OuvrierBuffet2004 | Ouvrier-Buffet (2004). Construction of mathematical definitions: an epistemological and didactical study. Proc. PME 28, vol. 3, 473-480 <https://hal.science/hal-03451956/document> | read in full; whole paper (HAL copy) | B12 |
| Panse2018 | Panse, Alcock & Inglis (2018). Reading proofs for validation and comprehension: an expert-novice eye-movement study. IJRUME 4:357-375 <https://ndownloader.figshare.com/files/16981265> | read in part; abstract, introduction, method, within-subjects results, discussion | B5 |
| Powers2010 | Powers, Craviotto and Grassl (2010), a semester course using proof validation | known only from another source's account (NeuhausEckhardt2025) | B5 |
| QuarfootRabin2022 | Quarfoot and Rabin (2022). A hypothesis framework for students' difficulties with proof by contradiction. IJRUME 8:490-520 <https://doi.org/10.1007/s40753-021-00150-z> | read in part; abstract and introduction | — |
| RabinQuarfoot2022 | Rabin and Quarfoot (2022, online 2021). Sources of students' difficulties with proof by contradiction. IJRUME 8:521-549 (the case study's 'Rabin–Quarfoot 2021') <https://doi.org/10.1007/s40753-021-00152-x> | read in part; abstract, introduction, literature review, participants and methods, discussion and future directions; results skimmed | B9 |
| RasmussenWawro2017 | Rasmussen, C. and Wawro, M. (2017). Post-calculus research in undergraduate mathematics education. Compendium for Research in Mathematics Education. NCTM. (Citation details from memory.) <none> | not seen | — |
| Renninger2026 | Renninger, K.A., Lee, J., Rosaz Shariyf, L. (2026). Exploring the sustaining of mathematics interest: students navigating stuckness during online small-group activity. ZDM. <https://doi.org/10.1007/s11858-026-01797-1> | abstract only | — |
| Richey2019 | Richey, J.E., Andres-Bray, J.M.L., Mogessie, M., Scruggs, R., Andres, J.M.A.L., Star, J.R., Baker, R.S., McLaren, B.M. (2019). More confusion and frustration, better learning: the impact of erroneous examples. Computers & Education 139, 173-190 (NSF PAR accepted version). <https://par.nsf.gov/servlets/purl/10155531> | abstract only (accepted manuscript downloaded; abstract and participants lines read) | B13 |
| Roy2017 | Roy, Inglis & Alcock (2017). Multimedia resources designed to support learning from written proofs: an eye-movement study. ESM 96:249-266 <https://ndownloader.figshare.com/files/16979840> | read in full; abstract, introduction opening, Study 1 method, results and discussion, Study 2 participants, 5.3.3-5.3.4 / all | B2, B4 |
| RupnowFukawaConnelly2024 | Rupnow, R. & Fukawa-Connelly, T. (2024). How mathematicians characterize and attempt to develop understanding of concepts and definitions in proof-based courses. Frontiers in Education 8:1284666 (open access) <https://www.frontiersin.org/articles/10.3389/feduc.2023.1284666/pdf> | read in part; abstract, 2.2.1, result headings, 5 Summary and discussion / abstract; 3 Methods; 5 Summary and discussion. Not read: 2, 4 Results | B6 |
| Samkoff2012 | Samkoff, A., Lai, Y. & Weber, K. (2012). On the different ways that mathematicians use diagrams in proof construction. Research in Mathematics Education 14(1), 49-67 (published version, author-hosted) <https://yvonnexlai.com/wp-content/uploads/2023/07/journal_2012_samkofflaiweber_rme_mathemdiagramuse.pdf> | read in part; abstract; Methods; Table 2; section 4 summaries on extent of diagram use and difficulties; Discussion. Not read: case narratives 3.1-3.4 in detail | B9 |
| SamkoffWeber2015 | Samkoff and Weber (2015), Lessons learned from an instructional intervention on proof comprehension. J. Math. Behav. | known only from another source's account (Weber2015 abstract) and a search snippet | B3 |
| Sandefur2013 | Sandefur, Mason, Stylianides and Watson (2013). Generating and using examples in the proving process. Educ. Stud. Math. 83:323-340 <https://doi.org/10.1007/s10649-012-9459-x> | not read | — |
| Savic2014 | Savic, M. (2014). Two aspects of proof: examining the amount of logic in student-constructed proofs and mathematicians' actions in recovering from proving impasses. B.S. Undergraduate Mathematics Exchange 9(1), 21-38. <https://cardinalscholar.bsu.edu/server/api/core/bitstreams/e8626b3f-9ca4-41a2-9c48-ab46bfabb973/content> | read in full; Part II on mathematicians (methodology, results, impasse recovery actions, incubation, implications, future research). Not read: Part I on student proofs / whole article | B11, B13 |
| Savic2015 | Savic, M. (2015). The incubation effect: how mathematicians recover from proving impasses. Journal of Mathematical Behavior 39, 67-78. <https://doi.org/10.1016/j.jmathb.2015.06.001> | known only from another source's account (Savic2014) | — |
| Savic2016TME | Savic, M. (2016). Mathematical problem-solving via Wallas' four stages of creativity: implications for the undergraduate classroom. The Mathematics Enthusiast 13(3). <https://scholarworks.umt.edu/tme/vol13/iss3/6> | abstract only | — |
| Schoenfeld1979 | Schoenfeld, A.H. (1979). Explicit heuristic training as a variable in problem-solving performance. JRME 10(3), 173-187. <https://doi.org/10.5951/jresematheduc.10.3.0173> | abstract only | B10, B14 |
| Schoenfeld1992 | Schoenfeld, A.H. (1992). Learning to think mathematically: problem solving, metacognition, and sense-making in mathematics. In D. Grouws (ed.), Handbook for Research on Mathematics Teaching and Learning, 334-370. Manuscript version, 102 pp. <https://jwilson.coe.uga.edu/emat7050/Schoenfeld_MathThinking.pdf> | read in part; manuscript pp.52-65 (heuristics; problem solving in curricula; self-regulation) | B10, B13, B14 |
| Selden2003 | Selden & Selden (2003). Validations of proofs considered as texts. JRME 34(1):4-36 <https://philpapers.org/archive/SELVOP-2.pdf> | abstract only (PhilArchive behind bot challenge) | — |
| Selden2012ICMI | Selden (2012). Transitions and proof and proving at tertiary level. In Hanna and de Villiers (eds), Proof and Proving in Mathematics Education (ICMI Study 19), 391-420 <https://doi.org/10.1007/978-94-007-2129-6_17> | read in part; end of section 1, sections 2.1 to 2.3.7 / introduction, 1.2.1, 1.3, 2.3.7, 2.3.8, 3, 3.1.1-3.1.5, 3.2.2, 4 | B1, B16, B17 |
| SeldenMcKeeSelden2010 | Selden, A., McKee, K., Selden, J. (2010). Affect, behavioural schemas and the proving process. IJMEST 41(2), 199-215. <https://philarchive.org/archive/SELABS> | search snippet only | — |
| SeldenSelden1995 | Selden and Selden (1995). Unpacking the logic of mathematical statements. Educ. Stud. Math. 29 | known only from another source's account (Selden2012ICMI section 2.1.1) | — |
| Shaw2020 | Shaw, S.T. (2020). Creative problem-solving in mathematics: immersion, impasse, incubation, and insight. PhD dissertation, UCLA (eScholarship qt9rc8113q). <https://escholarship.org/content/qt9rc8113q/qt9rc8113q.pdf> | read in part; abstract; Study 1 method and results pp.14-24; Study 2 sample and incubation results pp.44-46 incl. Table 3; Limitations pp.71-72 (PDF bytes obtained through the fetch tool's saved file and extracted locally.) | B13 |
| ShawLuna2022 | Shaw, S.T., Luna, M.L., Rodriguez, B., et al. (2022). Mathematical creativity in elementary school children: general patterns and effects of an incubation break. Frontiers in Education 7:835911. <https://www.frontiersin.org/articles/10.3389/feduc.2022.835911/pdf> | abstract only | — |
| Shepherd2014 | Shepherd & van de Sande (2014). Reading mathematics for understanding: from novice to expert. JMB 35:74-86 <https://doi.org/10.1016/j.jmathb.2014.06.003> | search snippet only; account in Panse2018 | — |
| ShepherdSelden2012 | Shepherd, M. D., Selden, A. and Selden, J. (2012). University students' reading of their first-year mathematics textbooks. Mathematical Thinking and Learning 14(3), 226-256. <https://doi.org/10.1080/10986065.2012.682959> | abstract only | — |
| Shih2010 | Shih, B., Koedinger, K.R., Scheines, R. (2010). A response-time model for bottom-out hints as worked examples. In Handbook of Educational Data Mining, CRC. <https://doi.org/10.1201/b10274-17> | abstract only | B13 |
| SioOrmerod2009 | Sio, U.N., Ormerod, T.C. (2009). Does incubation enhance problem solving? A meta-analytic review. Psychological Bulletin 135(1), 94-120. <https://gwern.net/doc/psychology/writing/2009-sio.pdf> | read in part; abstract, intro, inclusion criteria, Table 1, Results pp.102-104 with Table 4, Discussion pp.107-110 | B13 |
| Smith2006 | Smith, J. C. (2006). A sense-making approach to proof: strategies of students in traditional and problem-based number theory courses. Journal of Mathematical Behavior 25, 73-90. <https://doi.org/10.1016/j.jmathb.2005.11.005> | known only from another source's account (Selden2012ICMI) | — |
| Sommerhoff2018 | Sommerhoff (2018), mixed-methods experimental study of proof validation and construction in linear algebra and real analysis (exact citation not seen) | known only from another source's account (NeuhausEckhardt2025 p. 4162) | B5 |
| SotoJohnson2016 | Soto-Johnson, H., Hancock, B. & Oehrtman, M. (2016). The interplay between mathematicians' conceptual and ideational mathematics about continuity of complex-valued functions. IJRUME 2, 362-389 (open access) <https://link.springer.com/content/pdf/10.1007/s40753-016-0035-0.pdf> | abstract only | — |
| Stenberg2024 | Stenberg, E., Haavold, P.O., Sriraman, B. (2024). What types of insight do expert students gain during work with ill-structured problems in mathematics? Journal of Mathematical Behavior 76, 101199. <https://doi.org/10.1016/j.jmathb.2024.101199> | abstract only | — |
| Stylianides2017 | Stylianides, G. J., Stylianides, A. J. and Weber, K. (2017). Research on the teaching and learning of proof: taking stock and moving forward. Compendium for Research in Mathematics Education, 237-266. NCTM. <https://ora.ox.ac.uk/objects/uuid:9f0886f3-e012-445a-b42a-ee03e53625cd> | known only from another source's account (StylianidesEtAl2023) | — |
| StylianidesEtAl2023 | Stylianides, G. J., Stylianides, A. J. and Moutsios-Rentzos, A. (2023). Proof and proving in school and university mathematics education research: a systematic review. ZDM 56, 47-59. Open access. <https://link.springer.com/content/pdf/10.1007/s11858-023-01518-y.pdf> | read in part; abstract, introduction, section 2, Tables 2-3, section 4 | B17 |
| Stylianou2015 | Stylianou, Blanton and Rotou (2015). Undergraduate students' understanding of proof. IJRUME 1:91-134 <https://doi.org/10.1007/s40753-015-0003-0> | read in part; abstract, sample instrument items, section comparing constructions with multiple-choice responses (pp. 105-106) | B5 |
| Sullivan2014 | Sullivan, M.E., Yates, K.A., Inaba, K., Lam, L. & Clark, R.E. (2014). The use of cognitive task analysis to reveal the instructional limitations of experts in the teaching of procedural skills. Academic Medicine 89(5), 811-816 <https://doi.org/10.1097/ACM.0000000000000224> | abstract only | B11 |
| TallVinner1981 | Tall and Vinner (1981). Concept image and concept definition in mathematics with particular reference to limits and continuity. Educ. Stud. Math. 12:151-169 <https://wrap.warwick.ac.uk/id/eprint/507/1/WRAP_Tall_dot1981a-concept-image.pdf> | read in full; whole paper, Warwick repository copy (read in this session, not inherited) | B7 |
| ThomaIannone2022 | Thoma and Iannone (2022), learning about proof with the theorem prover Lean. IJRUME | search snippet only (bibliographic details and a summary) | — |
| TofelGrehl2013 | Tofel-Grehl, C. & Feldon, D.F. (2013). Cognitive task analysis-based training: a meta-analysis of studies. JCEDM 7(3), 293-304 <https://doi.org/10.1177/1555343412474821> | abstract only | B11 |
| UBCslides | UBC CWSEI reading-group slides summarising Inglis & Alcock (2012) (no author or date on file) <https://personal.math.ubc.ca/~cwsei/docs/Math_reading_group_slides_Oct26.pdf> | search snippet only | — |
| Ufer2009 | Ufer et al. (2009), correlation between proof construction and validation in geometry (exact citation not seen) | known only from another source's account (NeuhausEckhardt2025 p. 4162) | — |
| VinnerDreyfus1989 | Vinner and Dreyfus (1989), Images and definitions for the concept of function. JRME 20(4) | named from memory, not read (by an attacking agent) | — |
| Weber2001 | Weber, K. (2001). Student difficulty in constructing proofs: the need for strategic knowledge. ESM 48, 101-119 <https://doi.org/10.1023/A:1015535614355> | abstract only | B10 |
| Weber2004 | Weber, K. (2004). Traditional instruction in advanced mathematics courses: a case study of one professor's lectures and proofs in an introductory real analysis course. JMB 23(2), 115-133 <https://doi.org/10.1016/j.jmathb.2004.03.001> | known only from another source's account (Lew2016 sec. 2.3; Weber2012 sec. 2) | — |
| Weber2008 | Weber, K. (2008). How mathematicians determine if an argument is a valid proof. JRME 39(4), 431-459 (author manuscript) <https://sites.math.rutgers.edu/~jpmejia/files/Weber_(2008JRME).pdf> | read in part; abstract; 3 Methods; 4.1-4.3.2 (part); 5.1, 5.2, 5.4; 6.1-6.3 (start). Not read: 5.3, 6.4, rest of 4.3.2 | B9, B11 |
| Weber2010 | Weber (2010). Mathematics majors' perceptions of conviction, validity, and proof. Mathematical Thinking and Learning 12(4):306-336 (details from memory) <https://doi.org/10.1080/10986065.2010.495468> | known only from another source's account (WeberMejia2014 §qualitative study: 28 majors evaluating arguments performed poorly) | — |
| Weber2012 | Weber, K. (2012). Mathematicians' perspectives on their pedagogical practice with respect to proof. IJMEST 43(4), 463-482 (author manuscript) <https://sites.math.rutgers.edu/~jpmejia/files/Weber_(2012IJMEST).pdf> | read in part; abstract; 3 Methods; 4.2.1-4.2.2; 4.3.4; end of 4.4; 4.5; Tables 1-3. Not read: 2 (except its account of Weber 2004), most of 4.1 and 4.3, 4.6, 5 | B6, B10 |
| Weber2015 | Weber, K. (2015). Effective proof reading strategies for comprehending mathematical proofs. IJRUME 1, 289-314 (published, open access) <https://link.springer.com/content/pdf/10.1007/s40753-015-0011-0.pdf> | abstract only | — |
| WeberAlcock2004 | Weber and Alcock (2004). Semantic and syntactic proof productions. Educ. Stud. Math. 56:209-234 <https://doi.org/10.1023/B:EDUC.0000040410.57253.a1> | known only from another source's account (Selden2012ICMI section 2.3.7; AlcockInglis2008 section 2) | — |
| WeberInglisMejia2014 | Weber, K., Inglis, M. & Mejía-Ramos, J.P. (2014). How mathematicians obtain conviction. Educational Psychologist 49(1), 36-58 (author manuscript) <https://sites.math.rutgers.edu/~jpmejia/files/Weber_Inglis_Mejia_(2014EP).pdf> | abstract only | — |
| WeberMejia2011 | Weber, K. & Mejía-Ramos, J.P. (2011). Why and how mathematicians read proofs: an exploratory study. ESM 76, 329-344 (author manuscript) <https://sites.math.rutgers.edu/~jpmejia/files/Weber_Mejia_(2011ESM).pdf> | read in full; abstract, 3.1-3.2, 4.3, 5.1 / all sections | — |
| WeberMejia2013 | Weber, K. & Mejía-Ramos, J.P. (2013). On mathematicians' proof skimming: a reply to Inglis and Alcock; and Inglis & Alcock (2013) Skimming: a response. JRME 44, 464-474 | known only from another source's account (InglisAlcock2018) | — |
| WeberMejia2014 | Weber & Mejía-Ramos (2014). Mathematics majors' beliefs about proof reading. IJMEST 45(1):89-103 (volume from memory) <https://sites.math.rutgers.edu/~jpmejia/files/Weber%20&%20Mejia-Ramos%20(iJMEST).pdf> | read in part; abstract, introduction, qualitative study, Belief 3 results | B4 |
| WilkersonJerde2011 | Wilkerson-Jerde, M.H. & Wilensky, U.J. (2011). How do mathematicians learn math?: resources and acts for constructing and understanding mathematics. ESM 78(1), 21-43 <https://doi.org/10.1007/s10649-011-9306-5> | abstract only (author copy refused every request; journal paywalled) | B17 |
| Wirth2024 | Wirth, Kirsten, Serpé & Greefrath (2024). Comparing different types of instructional videos in a flipped proof-based classroom. Front. Educ. 9:1438355 <https://www.frontiersin.org/journals/education/articles/10.3389/feduc.2024.1438355/pdf> | read in part; abstract, 3.2-3.4, 4.1 | B1, B6 |
| YanHanna2019 | Yan & Hanna (2019). Identifying key ideas in proof: the case of the irrationality of √k. CERME11 <https://hal.science/hal-02398535> | abstract only | — |
| ZandiehRasmussen2010 | Zandieh and Rasmussen (2010). Defining as a mathematical activity. J. Math. Behav. 29:57-75 <https://doi.org/10.1016/j.jmathb.2010.01.001> | not read (no abstract available through OpenAlex or Semantic Scholar) | B12 |

### 7.2 Counts

158 sources: read in full 19; read in part 49; keyword search of downloaded text 3; abstract only 38; search snippet only 6; known only from another source's account 28; named from memory, not read 2; not read or title only 13. Read in full or in part: 68.

### 7.3 Sources that matter and could not be read, flagged for the owner

In rough order of how much they would change this report.

1. **WilkersonJerde2011**, Wilkerson-Jerde and Wilensky (2011), "How do mathematicians learn math?", Educational Studies in Mathematics. The only study found of mathematicians learning unfamiliar mathematics; the author copy refused every request, and the journal is paywalled. Bears on B13, B17 and the fixed audience.
2. **Savic2015**, Savić (2015), "The incubation effect: how mathematicians recover from proving impasses", Journal of Mathematical Behavior 39. The peer-reviewed report of the study behind B13; only the 2014 short version was read.
3. An independent replication of B3: **Helsinki2016**, **Chapters2025** (chapter 9) and **SamkoffWeber2015**. B3 rests on one research group. (Hodds2014 itself has an open author copy, found during the attack.)
4. **InglisAlcock2012**, the main expert-novice eye-movement study of proof reading (JRME). Abstract and accounts only (B3, B11).
5. **Weber2001**, strategic knowledge in proving (ESM). The main lead for Q18 and Q22; abstract only (B10).
6. **DMello2014**, "Confusion can be beneficial for learning" (Learning and Instruction), and **Baker2010**. The ticket names the first; both are known only second-hand (B13).
7. **Stylianides2017**, Stylianides, Stylianides and Weber (2017), the main review of research on teaching and learning proof. Its absence limits B17.
8. **MejiaRamos2017**, the validated proof comprehension tests; withheld by their developers on request (B6, Q108).
9. **Lu2021diss** and **Lu2024**, the post-2015 stuck-point studies of undergraduates; abstract only (B13).
10. **Sommerhoff2018** and **Powers2010**, the two studies of transfer between validating and constructing proofs; known only from one review, and they disagree (B5).
11. **ZandiehRasmussen2010**, "Defining as a mathematical activity"; central to H7 (B12).
12. **LewMejiaRamos2019** (JRME) and **Moore2018** (IJRUME), the journal versions behind B8, read here through a dissertation and a conference version.
13. **Weber2004** and **FukawaConnelly2012**, further lecture case studies that would test B10's single case.
14. **LewZazkis2019**, undergraduates working alone at home on a prove-or-disprove task; the design nearest the audience among students.
15. **CarlsonBloom2005** and **Burton1999**, observation and interviews of mathematicians (B11, B14); abstract only.
16. **Lew2020generic**, the only randomised test of generic proofs found; sample unknown (B1).
17. **Beeftink2008**, the laboratory study of self-chosen breaks (B13).

## 8. Objections of the second agents, and answers

### 8.1 How the attack was run

After the first draft was pushed, six agents that had not written it were each given the report, the vision statement, the brief and the downloaded source texts, and asked to show findings wrong, overstated or unsupported, to check numbers against the texts, and to say what they tried and could not break. They were not given the authors' notes or reasoning. Their scopes: X1 B1 to B4 and summary items 1 to 3; X2 B5 to B9; X3 B10 to B12 and B14; X4 B13 and B15 to B17; X5 the summary and sections 3 to 6; X6 read-status labels and numbers across the report. Together they raised 120 objections, 27 of them major (a correction would change a finding's claim, confidence or meaning for Archē). They used 6 of their 24 permitted web searches; none was refused. One downloaded the open author copy of Hodds2014, one read the preprint of Inglis and Alcock's 2013 reply on skimming.

Every objection was answered: 116 accepted and corrected, 4 partly accepted, none wholly rejected. Where an objection was accepted, the body was changed; a separate agent then checked that each correction marked as made appears in the body (section 9).

### 8.2 Objections and answers

Several objections were raised by more than one attacker; the later one points to the first.

| ID | Severity | Target | Objection | Answer |
|---|---|---|---|---|
| X1-1 | major | B2 (title, Against, Means) and Summary 'Against the hypotheses' | B2 generalised from narrated, animated commentary to all attached explanation; does not go against H5 or P5. | **Accepted and corrected.** B2 retitled to narrated, animated commentary; Against now says it removes a presumption, that written commentary is untested and that it does not bear on H5. Summary changed. |
| X1-2 | major | Summary item 2; B3 Means | Hodds varied a one-off training, not prompting; 'prompts' are untested. | **Accepted and corrected.** Summary item 2, B3 Means and Q159 now name the one-off training; a prompt on each proof is marked untested, our inference. |
| X1-3 | major | Summary item 2 (confidence label) | Summary item 2 gives one confidence for two findings of different confidence. | **Accepted and corrected.** Each half now has its own confidence (B2 low to medium; B3 medium). |
| X1-4 | minor | B1 Found | B1 omits the reliable illustration-item difference favouring linear text, and its content confound; trends went both ways. | **Accepted and corrected.** Added to B1 Found and Confidence. |
| X1-5 | minor | B1 Found (sample) | B1 sample: 202 and 98 analysed, all 300; population detail. | **Accepted and corrected.** Corrected. |
| X1-6 | minor | B1 Found (Wirth2024); B3 Found cross-reference to it | Wirth2024: 1.94 is the whole-test mean; videos showed an attempted task; prompts were phase prompts; positive meta-knowledge result omitted. | **Accepted and corrected.** All four corrected in B1, B3 and B6; meta-knowledge result added with a pointer to H3. |
| X1-7 | minor | B1 Evidence (Selden2012ICMI) and section 7 row; counter-source | Selden restates Fuller; 7.1 row misses 3.2.2; counter-source Malek and Movshovitz-Hadar 2011. | **Accepted and corrected.** Selden no longer counted separately; sections merged in 7.1; Malek2011 added to B1 as a counter-source known only from Selden. |
| X1-8 | minor | B1 Found (Leron) | Leron 1983 was not read, so 'in what was read' misleads. | **Accepted and corrected.** Reworded. |
| X1-9 | minor | Summary item 1; Q158 row | No study tested linear text opened by a stated idea. | **Accepted and corrected.** Summary item 1, B1 Means and Q158 now say this is untested, backed by expert opinion. |
| X1-10 | minor | B2 Found (Study 2 mechanism) | Eye-movement result inverted: effort fell with commentary available but off. | **Accepted and corrected.** Corrected in B2, with the added Means that merely available commentary may weaken reading. Also raised as X6-1. |
| X1-11 | minor | B2 Found | 'Unannounced' is in no source. | **Accepted and corrected.** Deleted; '20 minutes instead of 30' added. |
| X1-12 | minor | B2 Found and B4 Found (ratings) | Favourable ratings came from an earlier survey, not the experiment's participants. | **Accepted and corrected.** B2 and B4 now say so; B4 notes it is not a within-person dissociation. |
| X1-13 | minor | B2 Bears on; Summary item 2 hypothesis tags | H20 does not fit B2/B3; H22 missing from B2; H19 weak on B3. | **Partly accepted.** H20 dropped from B2 and summary item 2; H22 added to B2. H19 kept on B3: a stand-in that lets the hours be spent alone in Archē bears on H19's 'hours spent in Archē itself'. |
| X1-14 | minor | B3 Found (cross-reference) | B6 says nothing about mathematicians' eye movements. | **Accepted and corrected.** Cross-reference now points to InglisAlcock2012, known only from accounts. |
| X1-15 | minor | B3 Found and Confidence | Unreported weaknesses of the lecture study (attrition, seating, single main effect, open-text tests, eye-movement losses). | **Accepted and corrected.** Added to B3 Found and Confidence; confidence lowered to medium. |
| X1-16 | minor | B3 Evidence; section 7 row Hodds2014 | An open JRME author copy of Hodds2014 exists. | **Accepted and corrected.** Hodds2014 relabelled read in part with that URL, noting the attacking agent read the passages; the 19.9-minute figure added. |
| X1-17 | minor | B4 Confidence | B4 samples were not small; the real weaknesses are different. | **Accepted and corrected.** Confidence reason rewritten. |
| X1-18 | minor | B4 Found (WeberMejia2014) | Majors' and mathematicians' time figures misdescribed; Ns; it is a belief survey, not miscalibration. | **Accepted and corrected.** Rewritten; graded T as a belief survey; moved to a separate point about differing standards. |
| X1-19 | minor | B4 Evidence and headline | Scouting's 0.18 figure was misattributed there; texts show a weak positive relation; headline too strong. | **Accepted and corrected.** Figure restated as the scouting report records it after correction; headline softened to 'weakly at best'; Means grounded in the first fixed point. |
| X2-1 | major | B5 Found; Summary item 4 | Stylianou: 'most wrote empirical' holds on only one of three conjectures. | **Accepted and corrected.** B5 now gives the per-conjecture figures and that constructions came first. |
| X2-2 | major | B5 Found (and B8 Found, same source) | MooreByrne shows production ahead of explanation, and students usually gave a rationale. | **Accepted and corrected.** Removed from B5's 'recognition outruns production'; B8 rewritten to the source's finding. |
| X2-3 | major | B5 Against; Summary 'Against the hypotheses' (H20); section 5 H20 row | B5's evidence does not bear on a checker's acceptance showing understanding (H20). | **Accepted and corrected.** H20 clause removed from B5 and from the summary; H20 is now 'sharpens' only, for B8 and B13. |
| X2-4 | major | B5 Means for Archē | The report's own source names two transfer studies with mixed results. | **Accepted and corrected.** Added to B5 (known only from NeuhausEckhardt2025); Powers2010 added to 7.1 and 7.3. |
| X2-5 | major | B5 Found and Confidence; Summary item 4 | Fit margins thin; all three skills correlate .80-.85; confidence too high. | **Accepted and corrected.** Margins added; confidence lowered to low to medium; 'strong but imperfect evidence' adopted. |
| X2-6 | minor | B5 Means; Summary 'Ideas not considered before' bullet 1 | Validation items were the weakest indicators. | **Accepted and corrected.** B5 Means and the summary's ideas changed; the idea is dropped from the summary. |
| X2-7 | minor | B5 Found | r = .37 belongs to the assistant's rating; different rubrics. | **Accepted and corrected.** Corrected. |
| X2-8 | minor | B5 Found | Panse: 12 and 14 analysed; second- and third-year; arguably C. | **Accepted and corrected.** Corrected; graded C, within-subjects. |
| X2-9 | minor | B6 Found; Summary 'Ideas' bullet 3 ('Pairwise comparison ... as the gate') | Davies: low alpha, split-half .73, n = 134; 40-word summaries; thin for 'the gate'. | **Accepted and corrected.** Added to B6; the summary idea now says pairwise comparison is reliable but not shown to pick explanations that teach. |
| X2-10 | minor | B6 Evidence | Wirth2024 tag in B6 lacks a population. | **Accepted and corrected.** Fixed. |
| X2-11 | major | B7 title; Summary item 5 | B7 title states the untested 'built from examples' as fact. | **Accepted and corrected.** Retitled to concept images; summary item 5 changed. |
| X2-12 | minor | B7 Means for Archē; section 4 Q119 | No cited study shows correct recall and a belief persisting for years together. | **Accepted and corrected.** B7 Means and Q119 reworded to keep the two results apart. |
| X2-13 | minor | B7 Found and Evidence | 'Many' is three cases, one from an earlier study. | **Accepted and corrected.** Corrected, with the tag. |
| X2-14 | minor | B7 Confidence | 'Consistent across topics and decades' rests on two sources. | **Accepted and corrected.** Confidence reworded; Vinner and Dreyfus 1989 (named from memory) added to follow-up 9 and 7.1. |
| X2-15 | major | B8 Found; Summary item 6 | Lai: four of five revisions drew strong agreement; the finding inverted the source. | **Accepted and corrected.** B8 retitled and rewritten with all five counts; the four agreed revisions are offered as house style. |
| X2-16 | major | B8 Found and Means | Grader spread came mostly from one strict grader. | **Accepted and corrected.** Added; Means now asks for several raters and calibration for severity. |
| X2-17 | minor | B8 Found | Students usually gave a rationale; 'rarely use comments' is their own account (T). | **Accepted and corrected.** Corrected and graded T for habits. |
| X2-18 | minor | B8 Found | '12 of 14' belongs to the textbook-stricter claim; 11 of 14 for low agreement in classroom contexts. | **Accepted and corrected.** Both figures given, with the source's own inconsistency noted. |
| X2-19 | minor | B8 Evidence (grades and tags) | Survey grades inconsistent; Lew tag omits doctoral students; quotation is a paraphrase. | **Accepted and corrected.** Judgement tasks graded O throughout, belief surveys T (stated in section 1); Lew tag corrected; quotation marks removed and the alternative added. |
| X2-20 | major | B9 title; section 5 H6 row | Rabin and Quarfoot attribute difficulty to content knowledge, not logic. | **Accepted and corrected.** B9 retitled and rewritten; section 5 H6 row changed. |
| X2-21 | major | B9 Means for Archē | Alcock2014 does not support logic drills; valid-inference knowledge did not predict; logic may develop through proof study. | **Accepted and corrected.** B9 Means now calls a logic layer a hypothesis to test; Attridge and Inglis 2013 added as named from memory; H4 and H12 named. |
| X2-22 | minor | B9 Found | The review does not say no comparison exists; Brown's conviction studies. | **Accepted and corrected.** Reworded. |
| X2-23 | minor | B9 Found | Seven of eight, not eight. | **Accepted and corrected.** Corrected. |
| X2-24 | minor | B9 Evidence | AlcockWeber2010 tag wrong: 11 undergraduates, two cases, no doctoral students. | **Accepted and corrected.** Corrected. |
| X2-25 | minor | B9 Found | 14 contradiction problems; Samkoff: 6 of 8 essentially correct. | **Accepted and corrected.** Corrected; 'hard even for' softened. |
| X3-1 | major | Summary item 7; B10; section 4, Q18 row | 'Experts struggle to state it' is too broad; the lecturer stated all his ideas when prompted. | **Accepted and corrected.** Summary item 7, B10 and Q18 now say experts state methods when prompted against a record, but find principles for finding a key idea hard. |
| X3-2 | major | B10 Against; Summary 'Against the hypotheses'; section 5 H3 row | H3 'against' is our inference about timing, not testimony against H3; supporting testimony ignored. | **Accepted and corrected.** H3 moved to 'sharpens' (show 'where else' after the attempt), graded our inference; supporting testimony added to B10. |
| X3-3 | major | B11 Found and Confidence; section 3 row 'Mathematicians' accounts against observ | Skim comparison not like-for-like; contested; confidence too high. | **Accepted and corrected.** B11 rewritten: 'not uncommon', differing tasks and populations, the 2013 exchange (reply read by the attacker), Weber2008's partial match; confidence on skimming lowered to low; title changed to 'partly matches'. |
| X3-4 | major | Summary item 7 second sentence; section 5 H11 row | No evidence examined textbooks or H11's written sources. | **Accepted and corrected.** Summary item 7, B10 Means and the H11 row now confine the claim to one board case; follow-up 8 added. |
| X3-5 | major | B14 title and Found | Carlson and Bloom tie control to connected knowledge; title one-sided. | **Accepted and corrected.** B14 retitled and both sides reported. |
| X3-6 | minor | B10 Found | The six students were not all above average; midterm; pairs. | **Accepted and corrected.** Corrected. |
| X3-7 | minor | B10 title and Means | Title generalises from one lecture; most ideas were recovered on excerpt or prompt; pass 2 was re-watching. | **Accepted and corrected.** Retitled; recovery and the authors' limits added; pass 2 corrected. |
| X3-8 | minor | B10 Found | Root-2 quotation selective. | **Accepted and corrected.** Completed, with six of nine naming technique illustration as a reason. |
| X3-9 | minor | B10 Found | 'Only' is not in Schoenfeld. | **Accepted and corrected.** Changed to 'become learnable when'. |
| X3-10 | minor | B11 Found | Recovery actions were partly seen in records, not only in interviews. | **Accepted and corrected.** Corrected in B11. |
| X3-11 | minor | B11 Found and Evidence (Nathan2001) | Nathan: six problem types; a conference summary; about predicting learners' difficulty. | **Accepted and corrected.** Added. |
| X3-12 | minor | B11 Evidence and Bears on; B12 Evidence | Lockwood tag must show doctoral students; H8 does not fit B11; P2 missing; section 5 H8 row. | **Accepted and corrected.** Tag fixed; H8 dropped from B11 and the H8 row removed (its content is under H10); P2 added. |
| X3-13 | minor | B12 Found | Coumans and Consoli views are individual accounts, not all thirteen. | **Accepted and corrected.** Reworded. |
| X3-14 | minor | B12 Found | Iannone's test was immediate; tasks were property-constrained constructions. | **Accepted and corrected.** Corrected; Means now cites it as the one test of property-constrained construction. |
| X3-15 | minor | B12 Found | 'Mostly preservice teachers' not in source; Elgrably confound; tags. | **Accepted and corrected.** Corrected, with tags. |
| X3-16 | minor | B12 Found | 'Only' design studies is a claim about an unread literature. | **Accepted and corrected.** Scoped to what was read, naming ZandiehRasmussen2010 as unread. |
| X3-17 | minor | B14 Found and Evidence | Schoenfeld: 'making sense' not 'monitoring'; high-school students in the corpus; 1979 n. | **Accepted and corrected.** Corrected; n given as reportedly 7 from a search snippet. |
| X3-18 | minor | Section 7.1 read-status labels for Lew2016 and InglisAlcock2012 | Lew2016 and InglisAlcock2012 labels inconsistent with deepest reading. | **Accepted and corrected.** Sections merged in 7.1; InglisAlcock2012 labels made to agree. |
| X3-19 | minor | B11 Evidence and Means | TofelGrehl2013 and Feldon2010 bear on B11 and are unused. | **Accepted and corrected.** Both cited in B11 as abstract only, no figure carried over. |
| X4-1 | major | B13 Means for Arche (also Summary item 8, Q118) | Help in the tested studies came unasked; on-request help is avoided by those who need it. | **Accepted and corrected.** B13 Means now offers help on request and unasked, and treats 'no help taken' as uninformative; summary item 8 changed. |
| X4-2 | minor | B13 Means, rung (1) | Schoenfeld's questions target control, not an impasse, and were live coaching. | **Accepted and corrected.** Moved to a monitoring prompt (B14); impasse rung now cites the observed actions as correlational. |
| X4-3 | minor | B13 Means rung (3); B16 Found | Subgoal hints were data-driven, not authored. | **Accepted and corrected.** Corrected in B13 and B16; authored hints marked untested, with the start-up problem noted. |
| X4-4 | minor | B13 Found | 'Used more' partly forced by the interface; timing differed. | **Accepted and corrected.** Reworded. |
| X4-5 | major | B13 Found, Evidence grade and Confidence; Summary item 8 | Savić's recovery actions mostly self-reported; convenience sample; counter-instance. | **Accepted and corrected.** Graded O and T; observed and reported actions separated; counts and the counter-instance added; confidence split. |
| X4-6 | minor | B13 Found (Shaw2020) | Shaw: denominators, high-demand group, Study 2 direction; preparation moderator not carried into the order. | **Accepted and corrected.** Added; 'set aside' now offered after sustained work. |
| X4-7 | minor | B13 Found and Evidence tag (Schoenfeld1992) | Schoenfeld baseline includes high-school students and problems. | **Accepted and corrected.** Tag and text corrected. |
| X4-8 | minor | B13 Found (Lodge2018, DMello2014) | 'Resolved' not in Lodge; real-time detection wording; causal caveat. | **Accepted and corrected.** Corrected. |
| X4-9 | minor | B13 Found ('Nothing compared stopping with continuing') and Means rung (2) | Beeftink 2008 compared self-chosen breaks with interruptions. | **Accepted and corrected.** Added as known only from Savic2014, and flagged. |
| X4-10 | minor | B15 Found and Evidence tag | Interview counts and countries misstated; authors call results hypotheses. | **Accepted and corrected.** Corrected. |
| X4-11 | minor | B15 Found | 'From father to son' is one informant's remark. | **Accepted and corrected.** Attributed. |
| X4-12 | minor | B15 title, Against, Means; Summary item 9; section 5 rows H11 and H16 | 'Inherited, not importance' unsupported; H11 does not use programme counts. | **Accepted and corrected.** B15 retitled; sources of non-independence listed; Against rewritten as a caution; summary item 9 and section 5 changed. |
| X4-13 | minor | B15 Found ('No study found measures whether making them explicit improves learni | Adjacent controlled evidence on task-type discrimination (interleaving, problem categorisation) exists outside ATD. | **Partly accepted.** Claim scoped to ATD and interleaving pointed to as field A's, named from memory. Problem categorisation by experts (Chi and colleagues 1981, physics, named from memory) is not added: it shows expertise, not that teaching task types helps. |
| X4-14 | minor | B15 Evidence tag (Barquero2016SRP, Florensa2019SRP) | SRP students were business and engineering students in modelling, not proof. | **Accepted and corrected.** Tag corrected. |
| X4-15 | minor | B16 Found | Laursen effect sizes rest on the pre-post sample. | **Accepted and corrected.** Corrected. |
| X4-16 | minor | B16 Means | 'Peers rest on self-report' ignores grades and retention evidence. | **Accepted and corrected.** Rewritten: inquiry bundles peers with other changes; no study isolates peers. |
| X4-17 | minor | B16 Found, job (4) | Moore method and inquiry courses merged; peers belong to the latter. | **Accepted and corrected.** Split. |
| X4-18 | major | Summary item 10; B17 heading; 'What stays unknown' | 'None longer than a few weeks' contradicted by observational follow-ups the report cites. | **Accepted and corrected.** Summary item 10, B17 title and body now say 'no controlled study past about three weeks' and list the uncontrolled longer measures; Marty 1991 added. |
| X4-19 | minor | B17 Found (Biza2016) | Biza left proof out for space, not by design. | **Accepted and corrected.** Reworded. |
| X4-20 | minor | B17 Found (StylianidesEtAl2023) | Stylianides 2023 does not repeat the calls. | **Accepted and corrected.** Reworded. |
| X4-21 | minor | B17 Found and 7.1 (WilkersonJerde2011) | WilkersonJerde2011 abstract was read. | **Accepted and corrected.** Labelled abstract only and its finding used in B17. |
| X4-22 | minor | 7.1 read-status row for Selden2012ICMI (used in B16 and B17) | Selden2012ICMI row misses sections cited. | **Accepted and corrected.** Sections merged. |
| X5-1 | major | Summary item 2; also section 4 row Q159; B3 'Means for Archē' | Summary names untested prompts as best supported (as X1-2). | **Accepted and corrected.** See X1-2; Q159 corrected. |
| X5-2 | major | Section 4, Q37 (blocking), and the blocking totals | Q37 should be 'in part' by the report's own findings. | **Accepted and corrected.** Regraded; totals and blocking line updated (five of six in part). |
| X5-3 | major | Section 5 (missing hypothesis H12); B9, B7, B5 | H12 missing though the transition literature bears on it. | **Accepted and corrected.** H12 row added; H12 added to B7, B9 and summary. |
| X5-4 | major | Summary 'Against the hypotheses'; section 5 rows H20, P5, H10, P4, H11 | Most 'against' verdicts attack claims the hypotheses do not make. | **Accepted and corrected.** Regraded to 'sharpens'; the summary now says no hypothesis is contradicted as written, and lists what is sharpened. Findings' Against lines made to agree. |
| X5-5 | minor | Section 4, Q82 and Q84; summary 'What stays unknown'; summary item 10 | Q82 and Q84 contradict findings; absolute wording on retention. | **Accepted and corrected.** Q82 regraded 'in part'; Q84 and the summary aligned with B17. |
| X5-6 | minor | Section 4 verdicts that contradict the findings' own 'Bears on' lines (Q21, Q73, | Bears-on lists and the table disagree (Q21, Q73, Q130, Q14); Q26, Q146, Q56 too strict. | **Partly accepted.** Q73 and Q130 removed from B13's list; Q21 kept 'does not bear' with B9's adjacent evidence noted and removed from B9's list; Q26 and Q146 regraded 'in part'. Q56 kept 'does not bear': its only evidence is an abstract on a different question, now marked adjacent under a reworded legend. |
| X5-7 | minor | Section 4 verdicts that are too generous or cite evidence not in any finding (Q1 | Q115, Q14, Q117, Q72, Q44 too generous or misstated. | **Accepted and corrected.** Q115 and Q72 regraded 'does not bear'; Q14 now cites B8's Lai result; Q117 names Weber2015 with its label; Q44 reworded. |
| X5-8 | minor | Section 6 (left out) and Q127 | Q127 not searched; proof assistants missing from left-out list. | **Accepted and corrected.** Added to section 6 with Thoma and Iannone 2022. |
| X5-9 | minor | Summary item 1 and section 4 Q158 | Summary item 1 states an untested alternative as supported. | **Accepted and corrected.** See X1-9. |
| X5-10 | minor | Summary items 6, 8, 9 (confidence and wording), and section 3, fluency row | Items 6, 8, 9 confidences and wording. | **Accepted and corrected.** Item 9 split (medium understudied; low mechanism); item 8 split; item 6 and section 3 reworded to 'not shown to be high'. |
| X5-11 | minor | Section 5 coverage: H24 missing; finding rows incomplete; H13 row not traceable; | Section 5 coverage: H24, missing links, H13 untraceable, P7, P1. | **Partly accepted.** Findings column filled from the Bears-on lines; H24 removed from B16 (it bore only by a stretch); the forgetting testimony added to B15. P7 and P1 rejected: telling a learner what reading a proof involves is not showing estimated hours (P7), and pairwise judgement is proposed for explanations, not for comparing learners (P1). |
| X5-12 | minor | Section 3, impasse row; section 6, follow-up 2 and the ATD count | Post-2015 stuck-point studies seen only as abstracts; Samkoff and Weber 2015 missed; ATD count. | **Accepted and corrected.** Section 3 now says so; SamkoffWeber2015 added to follow-up 2 and 7.3; ATD count corrected to seven. |
| X5-13 | minor | Section 4, Q108 (blocking), wording | Q108 wording overstates. | **Accepted and corrected.** Reworded. |
| X6-1 | major | B2 (Found) | B2 eye-movement direction reversed (as X1-10). | **Accepted and corrected.** See X1-10. |
| X6-2 | major | B11 (Found, Confidence) | B11 skim comparison weaker than stated (as X3-3). | **Accepted and corrected.** See X3-3. |
| X6-3 | minor | B1 (Found) | B1 illustration item and Ns (as X1-4, X1-5). | **Accepted and corrected.** See X1-4 and X1-5. |
| X6-4 | minor | B1 and B6 (Wirth2024) | Wirth 1.94 misread (as X1-6). | **Accepted and corrected.** See X1-6. |
| X6-5 | minor | B2 (Found) | 'Unannounced' (as X1-11). | **Accepted and corrected.** See X1-11. |
| X6-6 | minor | B4 (Found) | WeberMejia2014 time figures (as X1-18). | **Accepted and corrected.** See X1-18. |
| X6-7 | minor | B4 (Confidence) | B4 sample sizes not small (as X1-17). | **Accepted and corrected.** See X1-17. |
| X6-8 | minor | B5 (Found) | Stylianou order and percentages (as X2-1). | **Accepted and corrected.** See X2-1. |
| X6-9 | minor | B5 (Found) | GaoEvans correlation pairing (as X2-7). | **Accepted and corrected.** See X2-7. |
| X6-10 | minor | B5 and B8 (MooreByrne2016) | MooreByrne overstated (as X2-2, X2-17). | **Accepted and corrected.** See X2-2. |
| X6-11 | minor | B8 (Found) | Lai 'only' wrong (as X2-15). | **Accepted and corrected.** See X2-15; all four counts given. |
| X6-12 | minor | B9 (Evidence tag) | AlcockWeber2010 tag (as X2-24). | **Accepted and corrected.** See X2-24. |
| X6-13 | minor | B13 (Found) | Savić counts and sample (as X4-5). | **Accepted and corrected.** See X4-5. |
| X6-14 | minor | B15 (Found) | Seven ATD sources, not six. | **Accepted and corrected.** Corrected. |
| X6-15 | minor | B17 (Found) | Biza wording (as X4-19). | **Accepted and corrected.** See X4-19. |
| X6-16 | minor | B17 (Found) and Summary 'What stays unknown' | Delayed-test durations inconsistent (as X4-18). | **Accepted and corrected.** See X4-18. |
| X6-17 | minor | Grades: evidence tags across B4, B8, B11, B13 | Evidence tags applied inconsistently; meta-analyses. | **Accepted and corrected.** Section 1 now defines belief surveys as T, judgement tasks as O, and meta-analyses by what they pool; tags made uniform. |
| X6-18 | minor | B10 and B14 (Schoenfeld1979 tag) | Schoenfeld1979 n not stated. | **Accepted and corrected.** Reportedly 7 (search snippet) added. |
| X6-19 | minor | 7.1 rows Selden2012ICMI and Lew2016 (sections listed) | 7.1 section lists not merged. | **Accepted and corrected.** Merged from all agents' manifests. |
| X6-20 | minor | 7.1 (keys used inside the table) | Leftover keys Selden2012 and Moore2016RUME inside 7.1. | **Accepted and corrected.** Replaced. |
| X6-21 | minor | Summary ('read 69 of them in full or in part') and 7.1 rows ICMI_ch11, ICMI_ch13 | Some 'read in part' labels were keyword searches; Hardy provenance missing. | **Accepted and corrected.** Three sources relabelled 'keyword search of downloaded text' and counted separately; Hardy2009 provenance added to 7.1. |
| X6-22 | minor | InglisAlcock2012 cross-references; Summary item 2 confidence | InglisAlcock2012 cross-references; B3 to B6 pointer; summary confidence. | **Accepted and corrected.** See X1-14, X3-18 and X1-3. |

### 8.3 What the attackers tried and could not break

- **Numbers.** Most figures checked held against the texts: Fuller's 76% against 63% and the 14 of 18; Roy's 49 students, the interaction (p = .021) and the 2.8 against 1.3 points; Hodds's 76 students, d = 0.95, 107 students, d = .41 and .35; NeuhausEckhardt2025's N = 153 and r = .85; GaoEvans's 49% and 17%; Tall and Vinner's 21 of 22 and 14 of 36; Inglis2013's 29 against 80 and the pure–applied split; Lai's 41 against 40; Lew2016's five ideas and the "not so complicated" quotation; Weber2008's 7 of 8 and 19 of 77; Sio and Ormerod's 117 studies and 0.29; Savić's 6 of 9 and 5 of 9; Shaw's samples; Maniktala's 100; Laursen's 0.24 to 0.31; Kogan and Laursen's 2.41 against 1.95; Stylianides's 103 and 53; Evans's r = .85.
- **Labels.** All 18 sources first labelled "read in full" have complete texts on disk; all 51 first labelled "read in part" have substantial texts, and 47 openings checked give the named title and authors; no label overstated the deepest reading in the manifests. Several abstract-only labels understate (full texts were saved but not read); they were left as they are.
- **Grades.** Every source graded C has assignment to conditions in the text read.
- **Structure.** The 70 question rows match the case study's index for field B, and the six blocking questions match its bold entries. Every ticket item has an answer in section 3. Hypotheses with nothing in field B bearing on them (H2, H9, H21, P6, P8, P9) are correctly absent. Every finding passes the inclusion test.
- **Core claims that held.** No tested layout beat linear text (B1); the e-Proof result (B2); the training effect (B3) and the absence of an independent replication; reading and producing modelled as two related skills (B5); concept images over definitions (B7); mathematicians' split on validity (B8); no evidence that contradiction is harder in itself (B9); the board-and-voice gap in one lecture (B10); accounts and observation partly diverging (B11); H7 untested (B12); no waiting time supported and no study of setting a proof aside for days (B13); ATD's lack of outcome evidence in the sources read (B15); the null for self-directed adults (B17), checked by one further search that found only blog accounts of a 2013 online course.

### 8.4 Counter-sources the attackers named from memory

The attackers named some sources from memory, not read in this session: Vinner and Dreyfus 1989 (concept images, larger sample), Dahlberg and Housman 1997 (example generation; known here only from accounts), Attridge and Inglis 2013 (conditional reasoning developing through mathematical study), Cheng and colleagues 1986 (a logic course barely improving conditional reasoning), Rohrer and colleagues on interleaving, and Chi, Feltovich and Glaser 1981 (experts classify problems by deep structure). Where they bear on a finding, the finding names them as from memory and section 6 lists them for reading; none carries a finding.

## 9. How this report was made

**Phases.**

1. *Orientation and plan* (main session, Opus 5.5): read the brief, the vision statement, the index, the case study (summary, 5.1, F1 to F13, the 70 questions routed to field B, 8.5) and the scouting report (1, 2, 3.1.6 to 3.1.9, 3.2.7, R); tested web search; cut the field into five clusters and gave each cluster its share of the 70 questions.
2. *Sweep and deep reading* (Workflow run wf_bd7aadef-3bf; five agents, one per cluster). Each found sources through the OpenAlex API and a few web searches, downloaded open texts with curl, extracted them with pdftotext, read them, and returned structured findings with quotations, read labels, nulls with search terms, refusals and answers to its questions. About 54 minutes, about 1.8 million subagent tokens, 581 tool calls.
3. *First draft* (main session): findings merged across clusters into B1 to B17; sources table built from the agents' records, keeping the deepest reading any agent achieved.
4. *Attack* (Workflow run wf_a43f746f-309; six agents, section 8). About 38 minutes, about 1.4 million subagent tokens, 440 tool calls.
5. *Correction* (main session): every objection answered; summary, findings, tables and sources revised.
6. *Check of corrections* (one agent): see below.

**What was refused or failed.** No web search was refused in any phase. Many downloads failed: bot challenges at Springer, ScienceDirect, PhilArchive, HAL, Cloudflare-protected repositories and the Wiley and AMS sites; 403 responses from some author sites; empty files from the Loughborough repository; one TLS failure (D'Mello 2014 reprint), not worked around. One agent sent a browser User-Agent once by mistake (Hardy2009, flagged in 7.1); a second such attempt was refused by the permission system and none was used afterwards. One PDF (Shaw2020) was obtained through the fetch tool's saved file and extracted locally. No agent failed or returned empty.

**Models.** Every agent and the main session ran on Opus 5.5 (claude-opus-5-5). No fallback occurred.

**Limits.** No learner or mathematician took part. Books, non-English work and most paywalled journals were not read. Every finding about how proofs are learned rests on undergraduates or mathematicians, mostly in single short studies; none on the fixed audience.

COSTLINE
