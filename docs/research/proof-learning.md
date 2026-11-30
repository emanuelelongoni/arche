<!-- STATE
Milestone: first draft (30 Nov 2026, about 18:55 UTC). Session started 17:52 UTC.
Done: plan; sweep workflow wf_bd7aadef-3bf (5 agents, complete; results in scratchpad sweep.json, source texts under scratchpad sources/C1..C5, not durable); first draft of every section except 8 (objections) and 9 (cost record).
Attack workflow wf_a43f746f-309 launched 18:58 UTC (six attackers; resume with resumeFromRunId if it stalls).
Next: attack workflow (separate agents try to break each finding, the summary, the question table and the source labels), then corrections, section 8, section 9, final commit "Field B report: complete".
If resuming from a fresh session: the source texts are gone; attackers must re-download sources they check, by the URLs in section 7.
-->

# Field B report

Research on how proof-based mathematics is learned at university level, read for what it says to Archē.

## Summary for the owner

**What was done.** Five agents swept the field in five clusters, found 150 sources, and read 69 of them in full or in part from downloaded text. Separate agents then attacked the draft (section 8). No learner was studied.

**Findings, and what each means for Archē.**

1. *Laying a proof out in levels, or around an example, did not beat plain text* (B1; H4, H6, P5). Linear text with a stated idea is as well supported as any layout. Medium confidence.
2. *Commentary written for one proof did not help and hurt retention; a short generic training to explain each line to oneself helped* (B2, B3; H5, H20, P3, P5). The cheapest default, generic self-explanation prompts, is the best supported. It needs no live AI. Medium confidence; one research group, short proofs.
3. *Learners' sense of understanding, and what they like, do not track measured understanding* (B4; H15, H22, P2). Medium.
4. *Reading a proof and producing one are separate, closely related skills; recognising or explaining a proof overstates later production* (B5; H20, H22, P2). The profile needs separate "read" and "produced" states, and production evidence should be delayed and unprompted. Medium.
5. *Learners reason from images built from examples, not from definitions, for years* (B7; H1, H15). "Statement fully intelligible" cannot be certified by recall of a definition. Medium.
6. *Mathematicians do not share one standard of validity, of acceptable gaps, or of proof language for students* (B8; H10, H20, P4). "Reviewed" and any judge need a stated house standard. Medium.
7. *The technique layer is said aloud, not written, and experts struggle to state it* (B10, B11; H3, H11). Written sources will under-specify techniques; making the library needs observation of experts at work and data from learners. Low to medium.
8. *At an impasse, mathematicians working alone from notes moved on, tried examples, reused methods and took breaks; no study tests setting a proof aside for days, and a short break did nothing on a mathematical puzzle* (B13; H18, H20). Offer a prompt towards a productive action and "move on and return" before any hint; use no fixed waiting time. Low.
9. *Programmes are an inherited, informal consensus* (B15; H11, H16). Count programmes and textbooks as earlier selections, not independent votes. Medium that it is understudied; low on mechanism.
10. *The field has few intervention studies, none longer than a few weeks on proof skill, and none of the fixed audience* (B17). It settles few design questions. Prototypes must.

**Against the hypotheses.** No hypothesis is overturned. Evidence goes against: the belief that attaching more explanation to a proof helps (P5, H5); that a checker passing a learner's proof shows understanding (H20); that "reviewed by a human" is one standard (H10, P4); H11 in its strong form, that written sources suffice for techniques (our inference); and H3's promise to name every technique's other uses, which removes the choice that measures selection (H3 against H22, testimony).

**What stays unknown.** Anything about adults studying for years; retention of proof skill beyond three weeks; whether any format helps long proofs; how long to leave a learner stuck; whether practising definition-making (H7) works.

**Ideas not considered before.**
- Validation items ("is this valid; where is the error?") may stand in for comprehension items.
- A hint given as a subgoal inserted into the learner's own proof, to be justified before use.
- Pairwise comparison by several judges as the gate for prose no machine can check.
- Lew's four-pass test (recall, re-read, excerpt, direct prompt) of whether a unit conveys its technique.
- Correct counts across programmes for shared ancestry.
- Every evaluation of a presentation needs a delayed test; liking and immediate scores mislead.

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

**Labels.** H1 to H27 are the hypotheses of the vision statement. P1 to P9 are its nine unruled proposals, numbered in its order as the case study numbers them (P2 the profile is drawn only from ordinary work; P3 AI is spent when a unit is made, not when a learner acts; P4 three visible content states; P5 a unit is one thing of one kind, with explanations, worked examples and exercises attached and the lesson computed). Q01 to Q165 are the case study's questions. B1 to B17 are this report's findings. "R" is the design question of ticket #33, what must stand in for a teacher and peers.

**Grades.** Each finding carries a tag in square brackets: the kind of evidence, then who was studied.

- Kind: `C` controlled study (random or quasi-random assignment to conditions); `O` observation (interviews, think-aloud, eye movements, surveys of behaviour, correlations, case studies); `T` expert testimony (what people say about their own practice or views, and reviews); `I` our own inference.
- Who: school pupils, undergraduates, mathematicians, or "other:" named exactly. "Mathematicians" includes doctoral students only where the source does; the tag says so.

No source studied the fixed audience, adults who study proof-based mathematics for years for its own sake. Each finding says how far its population is from that audience.

**How sources were read.** Section 7 gives each source one label, the best that any agent in this session actually achieved: *read in full* (text downloaded and extracted, then read); *read in part* (extracted text of some sections, named); *abstract only*; *search snippet only*; *known only from another source's account* (that source named); *not read*. Accounts produced by a fetch tool count as abstract or summary at most. Where two agents read a source to different depths, the deeper reading is given and the shallower noted. Sources that matter and could not be read are flagged for the owner in section 7.3.

**Effect sizes.** d and g are the difference between two groups in standard deviations: about 0.2 is small, 0.5 medium, 0.8 large. r is a correlation, from −1 to 1.

## 2. Findings

Each finding gives what was found, the evidence and its grade, the hypotheses it bears on, where the evidence goes against one, what it means for Archē, and the confidence held. Objections raised against each and the answers are in section 8 under the same number.

### B1. Laying a proof out in levels, or around an example, did not beat plain text

**Found.** In a randomised online study, 300 mathematics majors and minors were recruited and read either a linear proof or Leron's structured version (main idea at the top level, details in modules below), one proof each; 200 were analysed for one proof and 98 for the other. Structured readers did better on one item only: picking the best summary, for one of the two proofs (76% against 63%, p < .05; 74% against 67% for the other, not significant). On justification, transfer and illustration items there was no reliable difference, and the trend favoured the linear version. Fourteen of 18 interviewed students said the structured proofs "jumped around". The authors suggest a linear proof that opened with a summary might do as well. Telling readers how the format works raised liking, not scores. Leron's own case for structured proofs rests on no data in what was read. A generic proof (the argument worked through one example) was popular with students but did not improve comprehension in a randomised experiment (abstract only). Three instructional videos of one linear algebra proof (plain, with named heuristic phases, or with embedded self-explanation prompts) gave no difference in comprehension (157 analysed), and all groups scored low on items about the whole proof (mean 1.94 of 5).

**Evidence.** Fuller2011 `[C; undergraduates; two short proofs, one sitting]`; Lew2020generic `[C; undergraduates; abstract only]`; Wirth2024 `[C; other: first-semester mathematics and mathematics-teacher students]`; Selden2012ICMI, which reports that levelled proofs have no empirical support `[T]`. A quasi-experiment with prospective teachers in Indonesia found larger gains in reading geometry proofs when three formats were taught instead of one (Anwar2021 `[C, quasi; other: prospective secondary teachers]`); it is confounded with instruction and is not counted.

**Bears on.** H4, H6, H5, P5; Q158, Q140, Q61.

**Against.** It goes against any expectation that showing a proof's idea as a separate top layer, or cutting a proof into separately placed modules, improves understanding. It does not go against H6 as a way of storing proofs: an idea can be held apart from its packaging and still be shown as a summary sentence before linear text.

**Means for Archē.** The default display of a proof can be linear text opened by a sentence stating the idea and the framework. A level-by-level view has no support as the default; if offered, it is an option to test. Whether cutting proofs into separately stored units costs comprehension (the "jumping around" complaint) is our inference, untested.

**Confidence.** Medium that structured layout gives no general advantage on a first reading; low beyond that (two short proofs, an immediate test, readers new to the format).

### B2. Commentary written for one proof did not help, and hurt retention

**Found.** In a randomised study, 49 second- and third-year real-analysis students studied one unseen proof (Cauchy's generalised mean value theorem) for 15 minutes, either as an e-Proof (a lecturer's audio commentary on each part, with greying-out, boxes and arrows) or as the printed proof. Immediate comprehension was the same (no main effect of group). Two weeks later, in an unannounced test, the e-Proof group had lost more (2.8 against 1.3 points out of 18; a time-by-group interaction). In a second, eye-movement study (34 students, four proofs), readers put less effort into the text when the audio was on, and comprehension did not differ. Students rated e-Proofs favourably. The authors recommend generic resources "in the first instance". Separately, written workbooks that walk a student line by line through the proof of Lagrange's theorem were liked, and most students said they had never taken a proof apart that way; no learning outcome was measured, and the authors say nothing can be concluded about understanding.

**Evidence.** Roy2017 `[C; undergraduates; one proof in Study 1]`; Alcock2015 (overview by the same group) `[T]`; AlcockBrownDunning2015 `[O; undergraduates, 21 feedback forms, self-report]`.

**Bears on.** P5, H5, H20, P3; Q159, Q66.

**Against.** It goes against the assumption, implicit in P5 and H5, that more explanation attached to a proof is better. One study of one proof by one designer is thin, but it is the only controlled test found.

**Means for Archē.** Proof-specific commentary should not be authored at scale on the assumption that it helps. Any attached explanation needs a delayed test to evaluate, since the harm appeared only at two weeks. Learner ratings cannot be the criterion (B4).

**Confidence.** Low to medium: randomised but small, one proof, an interaction and no main effect; the groups sat in different rooms.

### B3. A short generic training in explaining each line to oneself improved comprehension of short proofs

**Found.** A 15 to 20 minute training booklet taught students to explain each line of a proof in terms of earlier lines and prior knowledge (not to paraphrase), with one worked example and one practice proof. In the laboratory (76 students, years 1 to 3), trained readers understood a short number-theory proof better than a control group who read about history (d about 0.95, with study time as a covariate). In a lecture-theatre study (107 first-year students, allocated by even or odd student number), the effect was d about 0.41 immediately and about 0.35 on a different proof about three weeks later. Trained readers gave more explanations based on principles and moved their eyes more between lines, the pattern seen in mathematicians (B6). In a different study, a self-explanation sequence embedded in a video did not help (B1), and students who had been trained in self-explanation still often failed, three months later, to write a near-identical proof (B5).

**Evidence.** HoddsThesis2014, read in part, which contains the three studies of Hodds2014 `[C; undergraduates; 8-9 line elementary number-theory proofs, one sitting, at most three weeks]`; Alcock2015 `[T]`. No independent replication was read: the citation chase found only same-group work, one unreviewed 2026 preprint with instruction bundled in (MohammedPhoshoko2026, set aside), and two unread leads (Helsinki2016, Chapters2025).

**Bears on.** H19, H20, P3, P5, H22; R (#33); Q117, Q159.

**Against.** None.

**Means for Archē.** The best-supported default activity for a first reading is generic: teach self-explanation once, then prompt "explain each line from what came before". It costs nothing per proof and no live AI, which suits P3. It is the nearest tested stand-in for a tutor for a learner alone. Nothing shows it works for long proofs, for proofs beyond elementary number theory, or over years.

**Confidence.** Medium to high for first readings of short elementary proofs by undergraduates; low elsewhere. One group; the experimenter was present; the delayed test used a different proof, so it shows a lasting reading habit, not retention of a proof.

### B4. Learners' sense of understanding, and their liking, did not track measured understanding

**Found.** In the structured-proof study, readers' self-rated understanding correlated negatively with their comprehension scores for both proofs (r = −0.54 and −0.185; no tests reported). In the e-Proof study, the format students rated favourably gave worse retention (B2). Format directions raised liking, not scores (B1). Mathematics majors believe understanding a proof means being able to justify each step, and expect to spend 17 to 20 minutes on a proof, against 30 to 37 minutes for mathematicians (survey of 175 majors and 83 mathematicians).

**Evidence.** Fuller2011 `[O; undergraduates]`; Roy2017 `[C; undergraduates]`; WeberMejia2014 `[O; undergraduates and mathematicians, survey]`. The scouting report's pooled figure for texts (a correlation of 0.18 between readers' judgements and their comprehension, over 115 studies, none on proofs) points the same way.

**Bears on.** H15, H22, P2; the first fixed point ("never by the feeling of it").

**Against.** It goes against any use of a learner's self-judgement as the test of H15's "statement fully intelligible", and against ranking library units by learner approval.

**Means for Archē.** The profile must not read self-ratings as evidence of understanding. Library units and explanations must not be chosen by learners' votes or satisfaction. A learner may need to be told how long reading a proof properly takes.

**Confidence.** Medium for the direction; the correlations are from small samples without tests.

### B5. Reading a proof and producing one are separate, closely related skills, and recognition overstates production

**Found.** In a psychometric study of 153 beginning students in Germany, the model that fitted best had one skill for reading (comprehension and validation together) and one for construction, correlated at r = .85; a single "proof skill" fitted worse. A model pairing construction with validation was nearly as good, by about two points of an information criterion. In eye-movement data, reading a proof to check it and reading it to understand it looked the same, in mathematicians and in undergraduates (16 of each). Three studies show recognition or supported explanation outrunning later production. Most of 60 students said a deductive argument was closest to what they would write, yet most wrote empirical arguments. First-year students who explained a supplied outline of "root 6 is irrational" scoring about 90% (peer rating) were asked about three months later to prove that root 10 is irrational: the mean was 49%, 17% wrote a complete proof, and the correlation with the earlier explanation score was r = .37. Eight advanced students carried out a professor's corrections to proofs without being able to say why they were needed.

**Evidence.** NeuhausEckhardt2025 `[O; undergraduates; elementary number theory; cross-sectional]`; Panse2018 `[O; undergraduates and mathematicians; two proofs]`; Stylianou2015 `[O; undergraduates]`; GaoEvans2026 `[O; undergraduates; no control group]`; MooreByrne2016 `[O; undergraduates, 8; other people's proofs]`.

**Bears on.** H20, H22, H15, P2; Q80, Q117, Q142; the scouting report's open question whether reading and writing proofs are separate skills.

**Against.** It goes against a reading of H20 in which a checker accepting a learner's proof shows understanding, and against any profile that infers production from reading.

**Means for Archē.** Each proof needs at least two states in the profile, "read" and "produced", and evidence for one cannot stand in for the other, though reading evidence is informative. "Produced" should require delayed, unprompted production. Cheap validation items ("is this valid; where is the error?") may measure reading as well as comprehension items do. Nothing found says whether practising one skill transfers to the other.

**Confidence.** Medium that the skills are distinct but related for beginners on elementary material; low on the size of the gap and for other populations.

### B6. Understanding a proof has named facets; measures of it agree only modestly, and there is no outside criterion

**Found.** From interviews with 9 mathematicians and the literature, Mejía-Ramos and colleagues built a model of proof comprehension with three local facets (meaning of terms; logical status and framework; justification of claims) and four holistic ones (summary by its main ideas; modular structure; transfer of its method; illustration with examples). They say the facets are not a hierarchy. Mathematicians also named two kinds the model left out: where a proof stops being routine, and why the obvious approach fails. Empirically, local and holistic comprehension did not separate in one study (64 students). Measures agree modestly: expert pairwise judgements of students' written summaries of a proof were reliable (0.86) but correlated only r = .28 with a multiple-choice comprehension test, which correlated r = .55 with course score (143 students, one proof). In the video study, holistic items stayed low whatever the format. Mathematicians say they check students' understanding by asking for a similar proof or for reproduction, and say this is shallow. Thirteen mathematicians who teach proof courses gave differing accounts of what understanding a concept means.

**Evidence.** MejiaRamos2012 `[T; mathematicians, 9]`; NeuhausRach2019 `[O; undergraduates]`; Davies2020 `[O; undergraduates]`; Wirth2024 `[C]`; Weber2012 `[T; mathematicians, 9]`; RupnowFukawaConnelly2024 `[T; mathematicians, 13]`. The validated test itself (MejiaRamos2017) was seen as an abstract only and is withheld by its developers.

**Bears on.** H1, H22, P2; Q108 (blocking), Q141, Q142, Q32.

**Against.** None.

**Means for Archē.** The seven facets are a ready list for the profile's facets of a proof and a template for items, close to H1. The two left-out kinds are candidate roles for explanations (Q141). Facets should be confirmed in data, not fixed from theory. For Q108, field B has no validated outside criterion of understanding: Archē must build its own, with delayed tests and several measures.

**Confidence.** Medium as a description; the model was not validated in the paper that proposed it.

### B7. Learners reason from images built from examples, not from definitions, and the images last

**Found.** Students who can state a definition often do not use it. Twenty-one of 22 final-year students, who had used the epsilon-delta definition for two years, judged a false theorem about limits of composite functions true and kept that answer when pressed. Of 36 entering students, 14 said the limit of 1 + 9/10 + … + 9/10^n is 2 and yet that 0.999… is less than 1; 13 of those 14 then said 0.999… = 1 when it was asked as a fraction. A group-theory student spent over twenty minutes trying to recall how to compute cosets rather than read the definition in front of her, and read it only when pointedly prompted. Many competent students treat definitions as reports of how a word is used, not as stipulations. That a diet of typical examples narrows the image is Tall and Vinner's conjecture, untested; four students called a sequence some of whose terms equal its limit "two sequences".

**Evidence.** TallVinner1981 `[O; undergraduates, mostly on arrival, and 22 final-year]`; EdwardsWard2004 `[O; undergraduates, 8 interviewed]`.

**Bears on.** H1, H15, H22, H4; Q01 (blocking), Q07, Q113, Q115, Q119, Q134.

**Against.** It goes against certifying H15's "statement fully intelligible" by recall of definitions.

**Means for Archē.** Items for a definition must set the learner's likely image against the definition: tempting false statements, edge examples, and equivalent formulations asked in different forms. The library should hold tempting false statements (Q07) and examples at the edges (Q134; conjecture only). A false belief can coexist with correct recall for years, so the profile may need to record it as an entry of its own (Q119). Teaching what a definition is (a stipulation) may belong near the start (Q05).

**Confidence.** Medium: consistent across topics and decades, small samples, no intervention.

### B8. Mathematicians do not share one standard of validity, of acceptable gaps, or of proof language for students

**Found.** Of 109 research-active mathematicians (56 of them doctoral students), 29 judged an elementary calculus proof valid and 80 invalid; those who accepted it almost never changed their verdict when shown the objection, and the split related to pure or applied research. Asked whether adding a justification of a final step made a proof better for undergraduates, 41 of 110 said better and 40 said worse; there was strong agreement only that an opening sentence stating the proof's framework helps and that extraneous calculation hurts. Four professors grading seven student proofs differed by 3 or more points out of 10 on five of them, and judged the student's thinking, not only the text: one said she could not judge without "talking with the student about the error". Proof writing has conventions of register (how new objects are introduced; natural-language grammar), held more strictly for textbooks than for blackboards or students; for 12 of 14 kinds of breach, mathematicians' agreement on student proofs was not significantly high. Students who receive written comments carry out explicit corrections without grasping why, misread comments that only ask for clarification, and rarely use comments unless made to revise. That study borrowed its feedback categories from second-language research; the claim that recasts and corrections do not lead to improvement comes from language learners and is analogy here.

**Evidence.** Inglis2013 `[O; mathematicians including doctoral students]`; LaiMejiaWeber2012 `[T; other: 110 respondents, 77 of them doctoral students]`; Moore2016 `[O; mathematicians, 4]`; Lew2016diss, which contains the studies of LewMejiaRamos2019 and 2020 `[O; mathematicians and undergraduates]`; MooreByrne2016 `[O; undergraduates, 8; analogy from LysterRanta1997]`.

**Bears on.** H10, H20, P4, H1, H8; Q10, Q28, Q116, Q160, Q63.

**Against.** It goes against treating "reviewed by a human" (H10, P4) as one well-defined standard, and against a judge (H20) that has no stated standard to apply.

**Means for Archē.** The library needs a written house standard: which gaps are acceptable, which conventions of language apply, and that the library's text and a learner's text may meet different standards. "Reviewed" should record who reviewed and against what. Messages from a checker should give the logical reason, separate logic from readability, and require revision. Any human gold standard for a judge carries spreads of the size above. Fluency in the register of proof (H1) is a teachable topic, but no intervention was found.

**Confidence.** Medium that standards differ; how much mathematicians disagree on conventions is uncertain (agreement not significantly high is not disagreement).

### B9. The difficulty of the logical packaging lies mainly in the logic beneath it

**Found.** No study compared the difficulty of proof by contradiction with direct proof, and one review states none exists. In one introduction-to-proof course (72 students, 11 or more contradiction problems), errors traced mostly to knowledge of the content and to quantifiers (wrong negations, implicit quantifiers ignored), and by the end of the term students handled the common types. In 112 first-year students, rejecting invalid inferences (denying the antecedent, affirming the consequent) predicted proof comprehension and course marks; endorsing valid modus tollens did not. One student chose contradiction from the surface wording of a statement. Eight mathematicians validating proofs first identified the proof's technique or structure, then checked lines. Turning a picture into a proof was hard even for 8 mathematicians: 4 of 8 proofs were fully correct. A research topologist separated "the spark of insight" from writing the proof for a reader.

**Evidence.** RabinQuarfoot2022 `[O; undergraduates; one course, taught by an author]`; Alcock2014 `[O; undergraduates]`; AlcockWeber2010 `[O; undergraduates and other: doctoral students; four cases]`; Weber2008 `[O; mathematicians, 8; think-aloud]`; Samkoff2012 `[O; mathematicians, 8; one task]`; Kontorovich2021 `[T; mathematicians, 1]`.

**Bears on.** H6, H3, H1; Q05, Q14, Q21.

**Against.** None. The case study's "direct easier than contradiction: unclear" stays unclear.

**Means for Archē.** H6's split of idea from packaging matches what experts do (they name the packaging first) and what they say. The skill to train for packaging is mostly beneath the library: negating quantified statements and knowing which conditional inferences are valid. That supports a layer of logic units or drills beneath the library (Q05). Idea and packaging need separate support; a picture is not a substitute for the step that makes it rigorous.

**Confidence.** Medium that no evidence shows contradiction is harder in itself; low on any positive claim.

### B10. The technique layer is said aloud, not written, and learners do not pick it up from a proof

**Found.** An acclaimed real-analysis lecturer meant one ten-minute proof to convey five ideas, four of them methods: show a sequence is Cauchy when there is no candidate limit; how a Cauchy proof is set up; the triangle inequality and a geometric series as tools for keeping quantities small. Only the setup was part of the written proof; the rest was said aloud. Two weeks later, six above-average students recalled none of these ideas from their notes; one took "small" to mean "not so complicated". Asked why he would present the proof that root 2 is irrational, a professor said he had never thought about it and was not sure he could say what it contains. Five instructors of a transition course found it hard to state principles for finding the key idea. Doctoral students differed from undergraduates in strategic knowledge: which techniques are powerful and when a fact is likely to be useful (abstract only). Schoenfeld argues that heuristics like "examine special cases" are learnable only when split into finer strategies, each tied to the cue that calls for it, and that routine exercises hide the problem of choosing, since the context names the technique.

**Evidence.** Lew2016 `[O; undergraduates, 6, and one mathematician; one lecture]`; Weber2012 `[T; mathematicians, 9]`; Alcock2010 `[T; mathematicians, 5]`; Weber2001 `[O; undergraduates and other: doctoral students; abstract only]`; Schoenfeld1992 `[T; review]`; Schoenfeld1979 `[C; undergraduates; abstract only]`.

**Bears on.** H3, H11, H4, P5; Q18 (blocking), Q22, Q30, Q69, Q162.

**Against.** H3 says every proof and exercise shows where else its techniques appear. Schoenfeld's testimony, and the case study's Q69, say that naming the technique removes the choice that a measure of selection needs. This is testimony against H3's "so no learner has to think of asking" as a rule for all items, not against H3's priority on techniques.

**Means for Archē.** A library of polished proofs holds what went on the board, not the method the expert meant to teach. Technique content (a cue, a set-up, tools) must be written explicitly, beside or apart from the proof, and its idioms defined. A technique unit should probably hold its cue (Q22, Q162). Items that measure selection must leave the technique unnamed. Lew's four passes (free recall, re-reading, an isolated excerpt, a direct prompt) are a ready test of whether a unit conveys its technique.

**Confidence.** Low to medium: one vivid case, testimony, and a review about problem solving rather than proof.

### B11. What mathematicians say about their methods partly disagrees with what they are seen to do

**Found.** Most mathematicians say they skim a proof for its main idea before reading line by line (over 90% of 118, more than half of them doctoral students). Eye movements of 10 mathematicians reading a paper of their choice showed no such skim; the authors allow that the skim measured may not be what mathematicians mean. Think-aloud partly confirmed other reports: 7 of 8 mathematicians identified the technique first, and in 19 of 77 uncertain steps accepted a step on examples alone. Mathematicians' reported ways of choosing examples (boundary cases, increasing generality, trying to break a conjecture) were also seen in task-based interviews, though the coding of the first interviews came from the survey. Mathematicians working alone took impasse-recovery actions "more or less automatically", and these surfaced only in later interviews. From outside mathematics: experts' unprompted accounts of a procedure leave much out (three surgeons covered 44% of a task list unprompted and 66% prompted; abstract only, no figure carries over); high-school mathematics teachers' rankings of algebra problem difficulty were unrelated to students' performance (tau = 0, 39 teachers), while middle-school teachers' rankings were accurate. In school geometry, learners' data revealed that one skill in an expert model was two, and a tutor redesigned on that split did better in a randomised trial (d = 0.47).

**Evidence.** MejiaWeber2014 `[T; mathematicians including doctoral students]`; InglisAlcock2018 `[O; mathematicians, 10]`; Weber2008 `[O; mathematicians, 8]`; Lockwood2016 `[O and T; mathematicians]`; Savic2014 `[O; mathematicians, 9]`; Sullivan2014 `[O; other: 3 surgeons; abstract only]`; Nathan2001 `[O; other: school mathematics teachers]`; LiuKoedinger2017 `[C; school pupils]`.

**Bears on.** H3, H7, H8, H11; how the library is made.

**Against.** It goes against an unstated assumption that mathematicians' accounts can be transcribed straight into technique units or reading flows.

**Means for Archē.** Making technique and definition units needs a step beyond reading texts or asking experts: observe experts working through Archē's own units, then ask prompted questions afterwards, since each method caught what the other missed. Learners' ordinary work (P2) can show where one technique unit hides two. How much an elicitation recovers can only be learned by trying it.

**Confidence.** Medium on the skim disagreement (0 of 10 observed against over 90% reported); low for transfer of the elicitation literature to proof.

### B12. Making examples, definitions and conjectures can be named and set, but its teaching is untested

**Found.** Mathematicians report, and were seen to use, strategic example choices: boundary cases, sets of increasing generality, examples picked for a property, and attempts to break a conjecture. Thirteen research mathematicians held several equivalent definitions of one concept and chose by purpose (abstract definitions for short proofs, concrete ones for intuition) and by background and taste. Interviewed mathematicians describe definitions as coming after exploration and driven by proof. In the one randomised test (53 students), generating examples of a new concept for 20 minutes did not improve later proof production over reading worked solutions to the same tasks (a small non-significant difference favouring reading, wide interval). Defining as a task has evidence only from design studies of two or three students per group. One instructor uses an exercise that a machine could check: build an object that satisfies all but one clause of a definition. Problem-posing research says nothing about posing conjectures or definitions in proof-based mathematics: meta-analyses pool school pupils and mostly preservice teachers, and the nearest study found olympiad students out-posing majors who had just taken a 52-hour course.

**Evidence.** Lockwood2016 `[O and T; mathematicians]`; CoumansConsoli2023 `[T; mathematicians, 13]`; Ouvrier2015 `[T; mathematicians, 8]`; Iannone2011 `[C; undergraduates]`; OuvrierBuffet2004 `[O; other: first-year science students]`; Alcock2010 `[T]`; Olmez2025 `[T; review]`; Elgrably2021 `[O; abstract only]`.

**Bears on.** H7, H4, H5, P5; Q02, Q27, Q134.

**Against.** It goes against the common recommendation to have learners generate examples rather than study them, on the one measure tested. H7 itself stays untested, not refuted.

**Means for Archē.** Example-choosing and defining moves can be written as units or prompts, and some can be practised with checkable items (build an object meeting all but one clause; classify examples and non-examples). Holding several characterisations of a concept, each with its purpose, matches practice (Q02). No evidence says practising these moves helps.

**Confidence.** Low to medium as description; low on teaching.

### B13. At an impasse: what mathematicians do, what the experiments show, and what the desk might offer

**Found.** Nine PhD mathematicians worked alone through unfamiliar written notes on semigroups (definitions, requests for examples, theorems), about 2 hours of logged work over about 20 hours elapsed. Six of nine reached an impasse on one of the last two theorems. They recovered by reusing a method from earlier, drawing on a "mental database" of techniques, moving on through the notes and coming back (5 of 9), building examples or counterexamples, and taking breaks, walks or sleep; they "almost always had a new idea" on returning. Nothing compared stopping with continuing. In laboratory puzzles, setting a problem aside helps on average (117 comparisons, 3,606 participants, effect 0.29), with large variation, more after longer preparation; insight problems "do not always benefit". On a mathematics puzzle, two randomised studies of about 230 and 260 undergraduates found no gain from a 2.5-minute break; in one, the group without a break solved more in the next three days (64% against 44%), which the second study did not replicate. No study of setting a proof aside for hours or days was found. Ten transition-course students working on proofs met stuck points; setting a goal, proving something related and linking it back occurred only where progress was made (two cases compared; abstract only). In Schoenfeld's videotapes, about 60% of student attempts followed "read, decide quickly, pursue regardless"; after a semester of live coaching with three questions (What exactly are you doing? Why? How does it help you?), fewer than 20% did, with more success; no control group. In a logic-proof tutor (100 analysed), a hint placed as a subgoal in the learner's own proof, which the learner must justify, was used more than a text hint after one minute of inactivity, and low-proficiency students who got it wrote shorter proofs faster (an interaction only; timing confounded). Taking a final "bottom-out" hint can act as a worked example (abstract only). On confusion and frustration: one experiment found induced and resolved confusion followed by better learning (D'Mello and colleagues 2014, known only from a review); the review says the point where confusion turns to frustration or boredom differs between individuals and cannot yet be found in real time; in 598 sixth-graders, combined confusion and frustration correlated negatively with learning (abstract only).

**Evidence.** Savic2014 `[O; mathematicians, 9; no comparison]`; SioOrmerod2009 `[C; other: laboratory participants on puzzles of minutes]`; Shaw2020 `[C; undergraduates; one puzzle; unpublished dissertation, read in part]`; Lu2021diss `[O; undergraduates; abstract only]`; Schoenfeld1992 `[O; undergraduates; author's own course]`; Maniktala2020 `[C; undergraduates; propositional logic proofs]`; Shih2010, Aleven2016 `[abstract only]`; Lodge2018 `[T; review]`; DMello2014 `[C; known only from Lodge2018]`; Richey2019 `[O; school pupils; abstract only]`.

**Bears on.** H18, H20, H19, H22; Q52, Q118, Q130, Q73.

**Against.** Shaw2020 goes against any reading of H18 or H20 in which a short break in a sitting reliably helps.

**Means for Archē (our inference).** At an impasse the desk can offer, in this order and at the learner's call: (1) a generic written prompt towards a productive action (Schoenfeld's three questions; "set a goal, prove something related, link it back"; "try an example or a counterexample; reuse an earlier method"); (2) "move on through the material and return", as most of the mathematicians did, with setting the problem aside for a day offered, not imposed; (3) a hint written when the unit was made, given as a subgoal the learner must justify; (4) the next step of the stored proof. Only (3) needs per-proof authoring; none needs live AI (P3). The profile records which level was reached; taking help is not simply failure. No source gives a waiting time: use none, with long inactivity or rapid flitting as soft cues. The order is untested, and whether setting a proof aside for days helps is for a prototype to settle (Shaw's sitting-plus-three-days design could be reused).

**Confidence.** Medium for the description of what mathematicians did; low for every causal claim about breaks and prompts on proofs.

### B14. Heuristics and monitoring are skills of their own

**Found.** A mathematician given a hard problem spent over half his time analysing and monitoring, and abandoned unfruitful paths; students rarely did. Schoenfeld calls this control: deciding what to pursue and when to stop. Twelve mathematicians observed on four problems cycled through orientation, planning, executing and checking, with a sub-cycle of conjecture, test and evaluation (abstract only). Explicit training in five heuristics improved students' performance on similar but not identical problems (1979, abstract only).

**Evidence.** Schoenfeld1992 `[O and T; undergraduates and one mathematician]`; CarlsonBloom2005 `[O; mathematicians, 12; abstract only]`; Schoenfeld1979 `[C; undergraduates; abstract only]`.

**Bears on.** H3, H20, H22; Q18, Q22.

**Against.** None.

**Means for Archē.** A profile that records only techniques misses control. Monitoring could be prompted at stuck points (B13) and observed in work. Problems, not proofs, were studied.

**Confidence.** Low to medium.

### B15. University programmes are an inherited, informal consensus, and their tasks are not written down

**Found.** Almost all research on university mathematics teaching takes the content as given; the authors of the institutional strand (the anthropological theory of the didactic, ATD) call studies of how it is selected "not very numerous". In interviews, 4 and then 10 mathematicians who had designed programmes in five countries described the process as "very informal, with no systematic and explicit organisational principles", ordered by logical dependency and changed mainly in a crisis. The authors conjecture that textbooks draw more on earlier textbooks than on scholarly sources. Syllabi list notions, theorems and techniques with "very little reference to what the students are asked to do"; the tasks live in exercise lists and past exams handed down "from father to son". ATD models knowledge as a type of task, a technique, a discourse that justifies it, and a theory; each technique has a scope smaller than its type of task. Archē's unit kinds (H4) lack the type of task and the scope. No study found measures whether making them explicit improves learning: the theory is illustrated on school arithmetic, the one learner study is of 28 college calculus students aged 17 to 18 grouping limit tasks by surface routine (held as illustration only), and ATD's university interventions (study and research paths, in business and engineering modelling courses) report case analyses and "viability", not learning. No ATD study of adults was found in the six ATD sources read; much of the strand was not read (section 6).

**Evidence.** BoschWinslow2020 `[T; position paper]`; BoschEtAl2019EDT, BoschEtAl2021EDT `[T; mathematicians, 4 and 10, chosen partly for proximity to the authors]`; Chevallard2019 `[T; theory]`; Hardy2009 `[O; other: college students aged 17-18; illustration only]`; Barquero2016SRP, Florensa2019SRP `[O; undergraduates; case analysis]`; Biza2016 `[T; survey]`.

**Bears on.** H11, H16, H4, H3, H13; Q132.

**Against.** It goes against reading H11's "union of leading programmes" as many independent judgements, and against treating H16's "equivalent of an honours degree" as a validated target.

**Means for Archē.** Counts across programmes and textbooks partly measure inheritance, not importance; correct for shared ancestry before using them for importance or defaults. Exercises cannot be harvested from syllabi; if Archē wants types of task or exercises of known provenance, it must author them. Adding "type of task" and a stated "scope" to technique units is a coherent option that matches H3, with ATD's justifying discourse as a "why it works" explanation; only a prototype can say whether it helps. Assessments define what is learned: whatever Archē's items never ask will tend not to be learned (our inference from the strand).

**Confidence.** Medium that programme content is understudied; low on any mechanism, and low on the value of task types and scopes.

### B16. What the person opposite the learner does, and what has stood in for them

**Found.** Across the material the person opposite does six jobs. (1) The lecturer selects and orders content, writes the polished proof, and says the method aloud (B10). (2) Tutors work inherited exercises (B15). (3) Graders judge proofs while inferring the student's thinking, and would ask the student (B8). (4) In inquiry and Moore-method courses, the teacher supplies notes of definitions and statements and critiques attempts; peers critique and offer alternatives. (5) Coaches ask "what are you doing, why, how does it help?" until the student asks it alone (B13). (6) Interviewers' probing recovered what people did not volunteer (B11). Inquiry-based learning in college mathematics raised self-reported gains (effects 0.24 to 0.31 over 902 students; not randomised; not content tests), and over the next two years had modest effects on grades, with low achievers in an inquiry introduction-to-proof course earning higher later grades (2.41 against 1.95). The large active-learning meta-analysis of 225 STEM studies contains, by title, one abstract-algebra study and no other proof course found. Stand-ins tried: generic self-explanation training (helped; B3); recorded lecturer commentary (worse retention; B2); line-by-line workbooks (liked, unevaluated; B2); prompts embedded in video (no gain; B1); machine-marked comprehension items and faded proofs (feasible, no outcomes); a logic tutor with authored subgoal hints (B13); several judges' pairwise comparison of explanations (reliable for mathematicians and for undergraduates, who agreed with each other at r = .85).

**Evidence.** Laursen2014 `[O; undergraduates; quasi-experiment, self-report]`; KoganLaursen2014 `[O; undergraduates; academic records]`; Freeman2014 `[I on a meta-analysis; title screen]`; Selden2012ICMI `[T]`; Bickerton2021 `[T; design report]`; Evans2022 `[O; mathematicians and undergraduates]`; and the sources of B1 to B13.

**Bears on.** R (#33), H19, H20, H24, P2, P3.

**Against.** None directly. The job least replaced by any stand-in found is the grader's follow-up question: deciding what a flawed written proof shows about understanding (our inference from Moore2016). That bears on P2, a profile drawn only from ordinary written work.

**Means for Archē.** For #33: the method layer the lecturer says aloud must be written into the library (B10); the coach's questions can be written prompts, untested as written (B13); generic self-explanation is the best-tested stand-in (B3); a follow-up exchange, whether with a person, a live judge or a designed item that asks "why", is the open gap. The case for peers rests on self-reported gains, not measured understanding. This report leaves the ruling to #33.

**Confidence.** Medium on the list of jobs; low on any stand-in beyond B3.

### B17. The field has little causal evidence, almost nothing over months, and nothing on the fixed audience

**Found.** A systematic review of 103 journal papers on proof (2018 to 2022), 53 at university level, repeats earlier calls for intervention studies. The main international survey of tertiary mathematics education excluded proof research by design. Effectiveness studies of transition-to-proof courses are few, and the Moore method is "only a little researched". The longest controlled follow-up on proof found here is about three weeks (B3); the longest delayed comprehension test is two weeks (B2). One thesis followed 9 students for a year and found no common path in learning to prove (abstract only). No study of self-directed adults learning proof-based mathematics was found under a dozen searches (terms in the cluster notes; for example "self-study proof-based mathematics adults", "autodidact mathematics learning", "Open University pure mathematics distance learning students proof"). The nearest evidence to the audience is the nine mathematicians working alone from notes (B13) and a study of mathematicians and graduate students making sense of an unfamiliar proof in geometric topology, which could not be read (WilkersonJerde2011, flagged).

**Evidence.** StylianidesEtAl2023 `[T; review]`; Biza2016 `[T]`; Selden2012ICMI `[T]`; Haverhals2011 `[O; undergraduates; abstract only]`; the nulls recorded by all five sweep agents `[O; documents read, no people studied]`.

**Bears on.** H13, H16, H17, H22, H23; every hypothesis that rests on long study.

**Against.** None; it is an absence.

**Means for Archē.** Field B describes difficulties well and settles few design questions. Decay rates for the profile (H17, H23) must come from field A or a prototype. Nothing supports a fixed developmental sequence for learning to prove. Prototypes with delayed tests are the way to settle most of what B leaves open.

**Confidence.** Medium that the gap is real; searches were limited to indexed English-language work.

## 3. The topics the ticket asked for

| Ticket item | Answer, in short | Findings |
|---|---|---|
| Fluency in the written language of proof; whether reading and writing are separate skills; second-language feedback categories | Conventions of register exist and depend on context; mathematicians do not agree on a standard for students; no teaching intervention found. Reading and writing behave as two skills correlated at about .85 (one study, beginners); recognition overstates production. The feedback study's second-language categories are graded as analogy. | B5, B8 |
| What undergraduates and mathematicians do at an impasse; incubation, graded by replication and distance; hint, prompt or setting aside | Mathematicians working alone moved on, reused methods, tried examples, took breaks. The incubation effect is replicated for puzzles of minutes (0.29), not tested for proofs over days; a short break did nothing on a mathematics puzzle in two randomised studies. Recommended order: prompt, move on and return, subgoal hint, next step (our inference). | B13 |
| Confusion and frustration; how long to leave a learner at an impasse | No waiting time is supported. Resolution matters, thresholds differ by person, and long inactivity or rapid flitting are possible markers. D'Mello 2014 could not be read and is flagged. | B13 |
| The institutional strand (ATD): how programme content was selected; task types and technique scope; evidence for adults | Content is an informal, inherited consensus, barely studied. Task type and scope are coherent additions with no outcome evidence. No ATD evidence beyond case and document analysis, and none for adults, in what was read. | B15 |
| Mathematicians' accounts against observation; knowledge elicitation | Reports of skimming were not seen in eye movements; technique-first validation and example choices were. Expert accounts leave out steps, as in other fields; no percentage carries over. | B11, B10 |
| Studies that vary how a proof is presented | Structured, generic and video formats did not beat plain text; proof-specific commentary hurt retention; generic self-explanation helped. | B1, B2, B3 |
| Problem solving (heuristics, metacognitive control) and problem posing | Heuristics are learnable when tied to cues; control is a separate skill; posing research says nothing about conjectures or definitions in proof-based mathematics. | B10, B14, B12 |
| The person opposite the learner | Six jobs; generic self-explanation is the best-tested stand-in; the grader's follow-up question has none. | B16 |

## 4. The first case study's questions

The case study routed 70 questions to field B, six of them blocking (marked ★). For each: whether field B, as found, answers it, answers it in part, or does not bear on it. No question is fully answered. "Does not bear" means nothing found bears on it, not that nothing could. Findings named are where the evidence is.

| Q | Verdict | Evidence, in short | Where |
|---|---|---|---|
| ★Q01 | in part | Learner side only: equivalent formulations do not behave as one item for learners (0.999… and the geometric series). No test for when two formulations are one library statement. | B7 |
| Q02 | in part | Mathematicians hold several characterisations and choose by purpose and person (testimony); students misunderstand what a definition is. | B12, B7 |
| Q03 | does not bear | — | |
| Q04 | does not bear | No rule for when a small fact is a unit. | |
| Q05 | in part | The layer beneath carries much difficulty: quantifiers, negation, conditional inference, introducing objects, what a definition is. Where to teach it is not said. | B9, B7, B8 |
| Q07 | in part | Tempting false statements are believed and defended for years; holds them, says nothing on representation. | B7 |
| Q09 | does not bear | — | |
| Q10 | in part | Conventions depend on context and on what was graded; state house conventions wherever a key depends on them. | B8 |
| Q14 | in part | Mathematicians treated presentational variants as one proof; nothing on the axes asked. | B8 |
| ★Q18 | in part | Supports making techniques explicit, with cues; warns that neither asking mathematicians nor reading proofs yields the list. No selection rule. | B10, B11, B14 |
| Q20 | does not bear | — | |
| Q21 | does not bear | Experts name the packaging first; no test of technique identity. | B9 |
| Q22 | in part | Cues are what experts hold and novices lack; Schoenfeld ties each learnable strategy to its cue (testimony; problems, not proofs). | B10 |
| Q23 | does not bear | — | |
| Q26 | does not bear | — | |
| Q27 | in part | Example and defining moves can be named; an all-but-one-clause item can be checked; bare example generation did not help. | B12 |
| Q28 | in part | Accepting a named method is expert behaviour; which gaps are acceptable is contested. Nothing on what a collapsed step shows about a learner. | B8 |
| Q30 | in part | Idioms not shared by learners ("small", "toolbox") were misread; nothing on who should name. | B10 |
| Q31 | does not bear | — | |
| ★Q32 | in part | Only negatively: prompted or handed performance overstates unprompted; item types for one proof exist (transfer, summary, modules). No study measures seeing that two theorems or proofs are one. | B5, B6, B7 |
| Q35 | in part | Mathematicians distinguish following the logic from seeing the idea (testimony); Lew's passes test whether a learner picked up an idea. Nothing on checking such a reason. | B10, B11 |
| ★Q37 | does not bear | Prior knowledge correlates with comprehension (r = .46); no threshold for "intelligible" or "within reach". | |
| Q39 | does not bear | — | |
| Q40 | does not bear | — | |
| Q41 | in part | Prior knowledge, conditional reasoning and concept images predict proof performance (correlations); nothing tests gating. | B5, B7, B9 |
| Q43 | does not bear | — | |
| ★Q44 | does not bear | Every format study used one proof per reader; no study compares first proofs or one against several. | |
| Q45 | does not bear | — | |
| Q52 | in part | No waiting time is supported; mathematicians spread unaided work over about 20 hours; what counts as "found" is not addressed. | B13 |
| Q55 | does not bear | — | |
| Q56 | does not bear | Adjacent, abstract only: engaging with a statement before reading its indirect proof helped. | |
| Q59 | does not bear | — | |
| Q61 | in part | A generic proof (carried by an example) did not help (abstract only); "illustrate with examples" is a comprehension facet. | B1, B6 |
| Q63 | in part | One mathematician is a weak gate (experts split; a mathematician's explanation ranked worst); several judges' pairwise comparison was reliable, though not shown to produce understanding. | B8, B16 |
| Q66 | in part | Animated, narrated commentary lowered effort and retention; nothing on non-visual forms. | B2 |
| Q67 | does not bear | — | |
| Q69 | in part | Naming the technique removes the demand to choose it (testimony): keep unseen instances unnamed when measuring selection. | B10 |
| Q72 | in part | The Moore method and workbooks hold a proof both as text and as a task; which holds the record is not said. Our inference. | B16 |
| Q73 | does not bear | — | |
| Q74 | does not bear | Faded proofs are described, with no outcomes. | |
| Q80 | in part | Reading and producing are separate facets; do not assert "knows the theorem" from statement or reading items. | B5 |
| Q82 | does not bear | No study of what is retained of a proof over time. | B17 |
| Q84 | does not bear | No decay rates; the longest delayed proof test is two weeks. | B17 |
| Q89 | does not bear | — | |
| ★Q108 | in part | No validated outside criterion exists: measures agree modestly, graders differ, self-ratings mislead, mathematicians cannot state what understanding is. Archē must build and validate its own, with delayed tests. | B6, B8, B4 |
| Q112 | does not bear | — | |
| Q113 | in part | Learners' confusions are a real, findable source of near neighbours; no test of completeness. | B7 |
| Q114 | does not bear | — | |
| Q115 | in part | Images formed in a narrow context failed in a broader one (observation); no comparison of holding each level. | B7 |
| Q116 | in part | Experts do not share a standard of gaps; a rule must be stated, not found. | B8 |
| Q117 | in part | Only reading with generic self-explanation has controlled support; "attempt before reading" and "split into sub-proofs" are observed strategies; separate "read" and "produced" states. | B3, B5 |
| Q118 | in part | Generic prompts, "move on and return", subgoal hints and the stored step all need no live AI; taking help is not failure. | B13 |
| Q119 | in part | Specific false beliefs coexist with correct recall and persist, which argues for recording them as entries. | B7 |
| Q121 | does not bear | — | |
| Q124 | does not bear | — | |
| Q127 | does not bear | Not searched. | |
| Q130 | does not bear | — | |
| Q132 | in part | Sources copy each other, so "the usual proof" partly measures inheritance (our inference from B15). | B15 |
| Q134 | in part | Mathematicians choose boundary and increasing-generality examples; typical examples may narrow images (conjecture). Nothing on how many. | B12, B7 |
| Q139 | does not bear | — | |
| Q140 | in part | A summary first helped only summary recognition; commentary beside the proof hurt retention; experts favour an opening framework sentence. | B1, B2, B8 |
| Q141 | in part | Comprehension facets imply roles; mathematicians add "where it becomes non-routine" and "why the obvious approach fails". | B6 |
| Q142 | in part | For proofs, reading and producing separate; local and holistic did not. Derive facets from data. | B5, B6 |
| Q146 | does not bear | — | |
| Q150 | does not bear | — | |
| Q158 | in part | Linear text with a stated idea is as good as a levelled layout on current evidence. | B1 |
| Q159 | in part | Proof-specific commentary did no better and retained worse; generic prompts helped (separate studies). | B2, B3 |
| Q160 | in part | The standard a judge should apply is unsettled; correct text can be produced without understanding. No study of the direction of a judge's error. | B8, B5 |
| Q161 | does not bear | — | |
| Q162 | in part | What experts want a technique to convey: a cue, a set-up, tools; nothing on failures, relatives or slot counts. | B10 |

**Totals.** Answers: 0. In part: 37. Does not bear: 33. Of the six blocking questions, four are answered in part (Q01, Q18, Q32, Q108) and two not at all (Q37, Q44).

## 5. What the findings say about each hypothesis

Only hypotheses and proposals that a finding bears on are listed. "Supports" means evidence is consistent with it; "sharpens" means evidence says how it should be read; "against in part" means some evidence goes against it as written.

| | Verdict | Findings |
|---|---|---|
| H1 | Sharpens: fluency includes using the definition as the authority, and the register of proof; understanding a proof has seven named facets. | B6, B7, B8 |
| H3 | Supports the priority on techniques; sharpens what a technique unit holds (cue, set-up, tools); against in part on showing every use, which removes selection (testimony). | B10, B11, B14 |
| H4 | No evidence that cutting a proof into modules helps; task type and technique scope are candidate additions (theory). | B1, B15 |
| H5 | Several routes and explanations match expert practice; attaching proof-specific commentary did not help. | B2, B8 |
| H6 | Supports idea and packaging as a split experts make; showing the idea as a separate top layer gave no gain; packaging difficulty is in the logic beneath. | B1, B9 |
| H7 | Untested. Moves can be named and some practised with checkable items; bare example generation did not help. | B12 |
| H8 | Experts' review is not one standard. | B8, B11 |
| H10 | Against in part: "reviewed" is not one standard. | B8 |
| H11 | Against in part, strong form, our inference: written sources under-specify techniques, and programmes are inherited, not independent. | B10, B11, B15 |
| H13 | Weak support from programme designers' testimony that course-and-exam closure leads to forgetting; no evidence over years. | B15, B17 |
| H15 | Sharpens: "fully intelligible" cannot be certified by recall or self-judgement. | B4, B7 |
| H16 | No validated programme exists to calibrate computed curricula against. | B15 |
| H17, H23 | No decay rates for proof knowledge in field B. | B17 |
| H18 | No evidence on which theorems to find alone or for how long; impasse behaviour described. | B13 |
| H19 | Generic self-explanation is a tested stand-in; peers' value rests on self-report. | B3, B16 |
| H20 | Against in part: a checker passing a proof does not show understanding; messages need reasons; hints as subgoals fit. | B5, B8, B13 |
| H22 | Sharpens: separate read and produced states; no outside criterion; self-ratings fail. | B4, B5, B6 |
| P2 | The grader's follow-up question has no stand-in; reading work cannot vouch for producing. | B5, B16 |
| P3 | Generic prompts, subgoal hints written in advance and checkable items need no live AI. | B3, B13 |
| P4 | Against in part: "reviewed by a human" needs to say by whom and against what. | B8 |
| P5 | Against in part: attached proof-specific commentary did not help; the lesson's pieces need delayed tests. | B1, B2 |

## 6. What was left out, and follow-ups

**Left out, by choice or budget.**

- Most of the ATD literature at university: Winsløw 2008, 2011 and 2014; González-Martín on textbooks; Hochmuth on analysis; the 2024 handbook and encyclopaedia entries; "A critical look at ATD" (2024). Section B15's "no outcome evidence" holds only for the six ATD sources read.
- Proof schemes (Harel and Sowder), Moore 1994 and the transition-to-proof classics, known only through Selden's review.
- Generic proofs at university (Sandefur and colleagues 2013; Gallagher and Engelke Infante 2023), lecture studies beyond one case (Weber 2004; Fukawa-Connelly 2012), and textbook-reading studies (Shepherd, Selden and Selden 2012; Weinberg and Wiesner 2011; Österholm 2003).
- Proof Blocks and other autogradable proof tasks (to field G and the design question on exercises).
- Hints generated by language models (Pardos and Bhandari 2024; to field H).
- Productive failure (to field A).
- Books (Schoenfeld 1985; Burton 2004; Pólya; Mason, Burton and Stacey) and non-English work.

**Follow-ups proposed.**

1. Fetch and read the flagged sources in section 7.3, above all Wilkerson-Jerde and Wilensky 2011 (mathematicians learning unfamiliar mathematics), Savić 2015, Inglis and Alcock 2012, Weber 2001, D'Mello and colleagues 2014, and the Stylianides, Stylianides and Weber 2017 review.
2. Look for an independent replication of self-explanation training for proofs (B3), including the 2016 Helsinki study and the 2025 Springer volume's chapters.
3. A prototype test with delayed measures: linear text with a stated idea, generic self-explanation prompts, and attached commentary, on proofs longer than a dozen lines.
4. A prototype test of the impasse ladder (B13), comparing "set aside until tomorrow" with "keep going", using Shaw's sitting-plus-three-days design.
5. An elicitation trial: record a mathematician working through Archē's units on an unfamiliar topic, then a prompted interview, to see what technique content the texts lacked (B11).
6. For field G: whether validation items can stand in for comprehension items (B5), and how pairwise comparison by several judges serves as a gate (B6, B16).
7. Read the rest of the ATD strand for any outcome study with adults (B15).

## 7. Sources and how each was read

### 7.1 All sources

The key is used in the findings. "Used in" lists the findings that cite the source; a dash means it was found and graded but carries no finding. Read status is the deepest reading any agent achieved; where another agent read it less deeply, that is noted.

| Key | Source | How it was read | Used in |
|---|---|---|---|
| AlarfajSangwin2021 | Alarfaj & Sangwin (2021). Investigating a potential format effect with two-column proofs. Teaching Mathematics and its Applications <https://www.research.ed.ac.uk/files/238046291/2_column_format_2021_10_28openaccess.pdf> | abstract only | — |
| Alcock2010 | Alcock, L. (2010; manuscript dated 2008). Mathematicians' perspectives on the teaching and learning of proof. CBMS Issues in Mathematics Education 16, 73-100 (Loughborough repository author version) <https://ndownloader.figshare.com/files/16983290> | read in part; abstract; 1-4 (methods); 5 intro and 5.3; discussion of creative thinking (sec 5 end); 6.1-6.4. Not read: 5.1, 5.2, 5.4, 6.5, 7, 8 | B10, B12 |
| Alcock2014 | Alcock, Bailey, Inglis and Docherty (2014). The ability to reject invalid logical inferences predicts proof comprehension and mathematics performance. Proc. 17th RUME <https://ndownloader.figshare.com/files/16983749> | read in full; whole paper (author copy) | B9 |
| Alcock2015 | Alcock, Hodds, Roy & Inglis (2015). Investigating and improving undergraduate proof comprehension. Notices AMS 62(7):742-752 <https://ndownloader.figshare.com/files/16979936> | read in full (accepted manuscript); all | B2, B3 |
| AlcockBrownDunning2015 | Alcock, Brown & Dunning (2015). Independent study workbooks for proofs in group theory. IJRUME 1:3-26 <https://ndownloader.figshare.com/files/16978775> | read in part (accepted manuscript); 1, 2.1-2.2, 2.5-2.6, 3, 4, 5 | B2 |
| AlcockInglis2008 | Alcock and Inglis (2008). Doctoral students' use of examples in evaluating and proving conjectures. Educ. Stud. Math. 69:111-129 <https://ndownloader.figshare.com/files/16980434> | read in part; abstract, sections 1, 2.4, 3, 4.4, 5 (author manuscript) | — |
| AlcockWeber2010 | Alcock and Weber (2010). Referential and syntactic approaches to proving: case studies from a transition-to-proof course. CBMS Issues in Math. Educ. 16 (file header reads 2008) <https://ndownloader.figshare.com/files/16982648> | read in part; sections 1-3, 4.3, 5.1-5.3, 6.1-6.2 | B9 |
| Aleven2016 | Aleven, V., Roll, I., McLaren, B.M., et al. (2016). Help helps, but only so much: research on help seeking with intelligent tutoring systems. International Journal of Artificial Intelligence in Education. <https://doi.org/10.1007/s40593-015-0089-1> | abstract only | B13 |
| Antonini2001 | Antonini (2001), schemes for negation among Italian first-year students (exact citation not seen) | known only from another source's account (Selden2012 section 2.1.2) | — |
| AntoniniMariotti2008 | Antonini and Mariotti (2008). Indirect proof: what is specific to this way of proving? ZDM 40 <https://doi.org/10.1007/s11858-008-0091-2> | not read | — |
| Anwar2021 | Anwar, Mali & Goedhart (2021). The effect of proof format on reading comprehension of geometry proof. EJMSTE 17(4) <https://www.ejmste.com/download/the-effect-of-proof-format-on-reading-comprehension-of-geometry-proof-the-case-of-indonesian-10782.pdf> | read in part (published version); abstract, research questions, design | B1 |
| Baker2010 | Baker, R.S.J.d., D'Mello, S.K., Rodrigo, M.M.T., Graesser, A.C. (2010). Better to be frustrated than bored. International Journal of Human-Computer Studies 68(4), 223-241. <https://doi.org/10.1016/j.ijhcs.2009.12.003> | search snippet only | — |
| Barquero2016SRP | Barquero, B., Serrano, L. and Ruiz-Munzón, N. (2016). A bridge between inquiry and transmission: the study and research paths at university level. INDRUM 2016. HAL hal-01337885. <https://hal.archives-ouvertes.fr/hal-01337885/file/84482.pdf> | read in part; abstract, introduction, implementations and data | B15 |
| Bickerton2021 | Bickerton & Sangwin (2020 arXiv; IJMEST 2021). Practical online assessment of mathematical proof. arXiv:2006.01581 <https://arxiv.org/pdf/2006.01581> | read in part (arXiv preprint); abstract, 1-2, 5 opening, 5.1, 8 | B16 |
| Biza2016 | Biza, I., Giraldo, V., Hochmuth, R., Khakbaz, A. and Rasmussen, C. (2016). Research on Teaching and Learning Mathematics at the Tertiary Level: State-of-the-Art and Looking Ahead. ICME-13 Topical Surveys. Open access. <https://link.springer.com/content/pdf/10.1007/978-3-319-41814-8.pdf> | read in part; section 2 opening and scope, 2.1, 2.3.2, part of 2.4, 2.5 opening, section 3; keyword counts over the whole | B15, B17 |
| BoschEtAl2019EDT | Bosch, M., Hausberger, T., Hochmuth, R. and Winsløw, C. (2019). External didactic transposition in undergraduate mathematics. CERME11, pp. 2442-2449. HAL hal-02422580. <https://hal.science/hal-02422580/document> | read in full; all | B15 |
| BoschEtAl2021EDT | Bosch, M., Hausberger, T., Hochmuth, R., Kondratieva, M. and Winsløw, C. (2021). External didactic transposition in undergraduate mathematics. IJRUME 7(1), 140-162. Preliminary version on HAL hal-03042210. <https://hal.science/hal-03042210v1/document> | read in part; abstract, introduction, framework, methodology, start of programme structure, Syllabi modules and use, External conditions, Process of revising, Discussion and conclusion | B15 |
| BoschWinslow2020 | Bosch, M. and Winsløw, C. (2020). The external didactic transposition of mathematics at university level: dilemmas and challenges. Educação Matemática Pesquisa 22(4), 373-386. Published version. <https://revistas.pucsp.br/index.php/emp/article/download/49188/pdf/147878> | read in full; pp. 373-386 | B15 |
| Brown2018 | Brown (2018). Are indirect proofs less convincing? A study of students' comparative assessments. J. Math. Behav. 49 <https://doi.org/10.1016/j.jmathb.2016.12.010> | known only from another source's account (RabinQuarfoot2022 literature review) | — |
| Burton1999 | Burton, L. (1999). The practices of mathematicians: what do they tell us about coming to know mathematics? ESM 37, 121-143 <https://doi.org/10.1023/A:1003697329618> | abstract only | — |
| Cai2015 | Cai, J., Hwang, S., Jiang, C., Silber, S. (2015). Problem-posing research in mathematics education: some answered and unanswered questions. In Singer, Ellerton, Cai (eds), Mathematical Problem Posing, Springer, 3-34. <https://doi.org/10.1007/978-1-4614-6258-3_1> | known only from another source's account (Olmez2025) | — |
| CarlsonBloom2005 | Carlson, M.P. & Bloom, I. (2005). The cyclic nature of problem solving: an emergent multidimensional problem-solving framework. ESM 58, 45-75 <https://doi.org/10.1007/s10649-005-0808-x> | abstract only (another agent: search snippet only) | B14 |
| Chapters2025 | Four chapters in Springer volume doi:10.1007/978-3-031-85004-2 (2025): ch.7 'Student performance on proof comprehension tests in transition-to-proof courses'; ch.8 'The summary task and its potential for proof comprehension'; ch.9 'Incorporating self-explanation in undergraduate proof-based courses: the role of expertise, textual coherence, and instructor modeling'; ch.10 'Investigating strategies undergraduates and mathematicians use for enriched proof-reading experience' <https://doi.org/10.1007/978-3-031-85004-2> | not read (title only; no abstracts in OpenAlex) | B3 |
| Chevallard2019 | Chevallard, Y. (2019). Introducing the anthropological theory of the didactic: an attempt at a principled approach. Hiroshima Journal of Mathematics Education 12, 71-114. <https://www.jasme.jp/hjme/download/05_Yves%20Chevallard.pdf> | read in part; praxeologies, pp. 83-88 | B15 |
| Clark2008CTA | Clark, R.E., Feldon, D.F., van Merriënboer, J.J.G., Yates, K.A. & Early, S. (2008). Cognitive task analysis. In Handbook of Research on Educational Communications and Technology, 3rd ed. | not read (cited in LiuKoedinger2017) | — |
| CoumansConsoli2023 | Coumans and Consoli (2023). Definitions in practice: an interview study. Synthese 202:23 <https://doi.org/10.1007/s11229-023-04240-0> | read in part; abstract, part of section 3, end of 4.2, 4.3, opening of 5 | B12 |
| DahlbergHousman1997 | Dahlberg and Housman (1997). Facilitating learning events through example generation. Educ. Stud. Math. 33:283-299 <https://doi.org/10.1023/A:1002999415887> | known only from another source's account (Iannone2011 section 2; Selden2012 section 2.3.4) | — |
| Davies2020 | Davies, Alcock & Jones (2020). Comparative judgement, proof summaries and proof comprehension. ESM 105:181-197 <https://discovery.ucl.ac.uk/id/eprint/10118849/1/Davies2020_Article_ComparativeJudgementProofSumma.pdf> | read in part (published version); abstract, 1-2, 3.2-3.4, 4.1-4.2 | B6 |
| Davies2021 | Authors not verified (Davies-led, per memory) (2021). Assessing proof reading comprehension using summaries. IJRUME. doi:10.1007/s40753-021-00157-6 <https://doi.org/10.1007/s40753-021-00157-6> | abstract only | — |
| DMello2014 | D'Mello, S., Lehman, B., Pekrun, R., Graesser, A. (2014). Confusion can be beneficial for learning. Learning and Instruction 29, 153-170. <https://doi.org/10.1016/j.learninstruc.2012.05.003> | known only from another source's account (Lodge2018), plus a search snippet | B13 |
| DuffinSimpson2006 | Duffin, J. and Simpson, A. (2002, 2006), studies of 13 UK PhD students. <(via Selden2012ICMI)> | known only from another source's account (Selden2012ICMI 1.3.1) | — |
| EdwardsWard2004 | Edwards and Ward (2004). Surprises from mathematics education research: student (mis)use of mathematical definitions. Amer. Math. Monthly 111(5):411-424 <https://ir.library.oregonstate.edu/downloads/2j62s5487> | read in part; sections 1-4 (framework, methodology, three surprises); not section 5 or the appendix | B7 |
| Elgrably2021 | Elgrably, H., Leikin, R. (2021). Creativity as a function of problem-solving expertise: posing new problems through investigations. ZDM 53, 891-904. <https://doi.org/10.1007/s11858-021-01228-3> | abstract only | B12 |
| Evans2022 | Evans, T., Mejía-Ramos, J.P. & Inglis, M. (2022). Do mathematicians and undergraduates agree about explanation quality? ESM 111, 445-467 (published, open access) <https://link.springer.com/content/pdf/10.1007/s10649-022-10164-2.pdf> | read in part; abstract; method (corpus, prompt); 6 Results; 7.3-7.4. Not read: 2-4 theory, rest of 7 | B16 |
| Feldon2010psych | Feldon, D.F. (2010; online 2009). Do psychology researchers tell it like it is? A microgenetic analysis of research strategies and self-report accuracy along a continuum of expertise. Instructional Science 38(4), 395-415 <https://doi.org/10.1007/s11251-008-9085-2> | abstract only | — |
| Florensa2019SRP | Florensa, I., Barquero, B., Bosch, M. and Gascón, J. (2019). Study and research paths at university level: managing, analysing and institutionalizing knowledge. CERME11 TWG14. HAL hal-02422617. <https://hal.archives-ouvertes.fr/hal-02422617/file/TWG14_16.pdf> | read in part; abstract, introduction, table of implementations; keyword search | B15 |
| Freeman2014 | Freeman, S. et al. (2014). Active learning increases student performance in science, engineering, and mathematics. PNAS 111(23), 8410-8415. Published version with SI text (SERC copy). <https://cdn.serc.carleton.edu/files/nagt/profdev/twp/sanbernardino/freeman_et_al._2014.pdf> | read in part; main text, SI methods text, reference list of included studies; Fig. 2 counts and Tables S1-S4 not seen | B16 |
| FukawaConnelly2012 | Fukawa-Connelly, T. (2012). A case study of one instructor's lecture-based teaching of proof in abstract algebra: making sense of her pedagogical moves. ESM 81, 325-345; plus the 'in press' study cited by Lew et al. | known only from another source's account (Lew2016 sec. 2.3) | — |
| Fuller2011 | Fuller, Mejía-Ramos, Weber, Samkoff, Rhoads, Doongaji & Lew (2011). Comprehending Leron's structured proofs. Proc. 14th RUME, vol.1, 84-96 <http://sigmaa.maa.org/rume/RUME_XIV_Proceedings_Volume_1.pdf> | read in full (published proceedings); all sections; appendix not read | B1, B4 |
| Fuller2015 | Fuller et al. (2015). Comprehending structured proofs. JIEEM <https://jieem.pgsskroton.com.br/article/download/84/74> | abstract only (host unreachable) | — |
| GallagherEngelkeInfante2023 | Gallagher and Engelke Infante (2023). Generic examples in undergraduate topology: a case study. IJMEST <https://doi.org/10.1080/0020739x.2023.2256732> | abstract only | — |
| GaoEvans2026 | Gao and Evans (2026). Beyond proof construction and proof comprehension: investigating students' presentation of mathematical proofs through video explanations. IJRUME <https://doi.org/10.1007/s40753-026-00319-4> | read in part; abstract, context and method, correlation and regression results, discussion of transfer, limitations | B5 |
| Gilhooly2016 | Gilhooly, K.J. (2016). Incubation and intuition in creative problem solving. Frontiers in Psychology 7:1076. <https://doi.org/10.3389/fpsyg.2016.01076> | abstract only | — |
| HapipiStylianides2026 | Hapipi and Stylianides (2026). Students' engagement with statements and their understanding of corresponding proofs by contradiction and contraposition. J. Math. Behav. 101353 <https://doi.org/10.1016/j.jmathb.2026.101353> | abstract only | — |
| Hardy2009 | Hardy, N. (2009). Students' perceptions of institutional practices: the case of limits of functions in college level calculus courses. Educational Studies in Mathematics 72(3), 341-358. Author manuscript (Concordia Spectrum). <https://spectrum.library.concordia.ca/id/eprint/36008/1/HARDY_2009_%28ESM%29.pdf> | read in part; abstract, sections 1-3, section 5 (Table 2), section 7 | B15 |
| HarelSowder1998 | Harel and Sowder (1998). Students' proof schemes: results from exploratory studies. CBMS Issues in Math. Educ. 7 <https://doi.org/10.1090/cbmath/007/07> | known only from another source's account (Selden2012 section 2.2) | — |
| Haverhals2011 | Haverhals (2011). Students' development in proof: a longitudinal study. Thesis (degree not seen), University of Montana, ScholarWorks etd 923 <https://scholarworks.umt.edu/etd/923> | abstract only | B17 |
| Helsinki2016 | (2016). Effects of logical reasoning and self-explanation training on proof comprehension. University of Helsinki research portal record <https://researchportal.helsinki.fi/en/publications/effects-of-logical-reasoning-and-self-explanation-training-on-pro> | not read (title only) | B3 |
| Herzig2002 | Herzig, A. H. (2002). Where have all the students gone? Educational Studies in Mathematics 50, 177-212. <https://doi.org/10.1023/a:1021126424414> | known only from another source's account (Selden2012ICMI 1.3.2; Biza2016 section 3) | — |
| Hodds2014 | Hodds, Alcock & Inglis (2014). Self-explanation training improves proof comprehension. JRME 45(1):62-101 <https://dspace.lboro.ac.uk/2134/13603> | known only from another source's account (HoddsThesis2014, Alcock2015) | B3 |
| HoddsThesis2014 | Hodds (2014). Improving proof comprehension in undergraduate mathematics. PhD thesis, Loughborough <https://ndownloader.figshare.com/files/16986758> | read in part; ch.4 in full; ch.5 participants and results; ch.6 in full | B3 |
| Iannone2011 | Iannone, Inglis, Mejia-Ramos, Simpson and Weber (2011). Does generating examples aid proof production? Educ. Stud. Math. 77:1-14 <https://ndownloader.figshare.com/files/16981508> | read in full; all, including Appendix A (author's submitted manuscript dated 22/12/2010, Loughborough repository) | B12 |
| ICMI_ch11 | Jones, K. and Herbst, P. (2012). Proof, proving, and teacher-student interaction. ICMI Study 19, ch. 11. <https://link.springer.com/content/pdf/10.1007/978-94-007-2129-6_11.pdf> | read in part; opening; keyword search (no tertiary studies) | — |
| ICMI_ch13 | Lin, F.-L., Yang, K.-L., Lee, K.-H., Tabach, M. and Stylianides, G. (2012). Principles of task design for conjecturing and proving. ICMI Study 19, ch. 13. <https://link.springer.com/content/pdf/10.1007/978-94-007-2129-6_13.pdf> | read in part; keyword search; section 5 opening | — |
| Inglis2013 | Inglis, Mejía-Ramos, Weber & Alcock (2013). On mathematicians' different standards when evaluating elementary proofs. TopiCS 5:270-282 <https://sites.math.rutgers.edu/~jpmejia/files/Inglis%20Mejia%20Weber%20Alcock.pdf> | read in part (author's preprint); abstract, 2, 5.1-5.2, objection results | B8 |
| InglisAlcock2012 | Inglis & Alcock (2012). Expert and novice approaches to reading mathematical proofs. JRME 43(4):358-390 <https://dspace.lboro.ac.uk/2134/9982> | abstract only; accounts in Alcock2015 and Panse2018 (another agent: known only from another source's account) | — |
| InglisAlcock2018 | Inglis, M. & Alcock, L. (2018). Watching mathematicians read mathematics. Proc. PME 42, Umeå (author version, Loughborough repository) <https://ndownloader.figshare.com/files/16987907> | read in full; all 8 pages | B11 |
| Karakok2015 | Karakok, G., Savic, M., Tang, G., El Turkey, H. (2015). Mathematicians' views on undergraduate students' creativity. CERME 9. <https://hal.archives-ouvertes.fr/hal-01287301/document> | abstract only | — |
| KoedingerAnderson1990 | Koedinger, K.R. & Anderson, J.R. (1990). Abstract planning and perceptual chunks: elements of expertise in geometry. Cognitive Science 14(4), 511-550 <https://doi.org/10.1207/s15516709cog1404_2> | abstract only | — |
| KoganLaursen2014 | Kogan, M. and Laursen, S. L. (2014). Assessing long-term effects of inquiry-based learning: a case study from college mathematics. Innovative Higher Education 39, 183-199. Open access. <https://link.springer.com/article/10.1007/s10755-013-9269-9> | read in part; introduction, courses, variables, results, discussion; Table 1 fetched separately; Tables 2-4 not seen | B16 |
| Kontorovich2021 | Kontorovich (2021). Minding mathematicians' discourses in investigations of their feedback on students' proofs: a case study. Educ. Stud. Math. 107:213-234 <https://doi.org/10.1007/s10649-021-10035-2> | read in part; abstract, section 2, 4.1-4.2, 5.1, start of 5.2 | B9 |
| KwonRasmussenAllen2005 | Kwon, O. N., Rasmussen, C. and Allen, K. (2005). Students' retention of mathematical knowledge and skills in differential equations. School Science and Mathematics 105(5), 227-239. <https://doi.org/10.1111/j.1949-8594.2005.tb18163.x> | abstract only | — |
| LaiMejiaWeber2012 | Lai, Weber & Mejía-Ramos (2012). Mathematicians' perspectives on features of a good pedagogical proof. Cognition and Instruction 30(2):146-169 (journal details from memory) <https://sites.math.rutgers.edu/~jpmejia/files/LaiMejiaWeber.pdf> | read in part (author's preprint); abstract, Study 2, discussion; Study 1 not read (another agent: abstract only) | B8 |
| Laursen2014 | Laursen, S. L., Hassi, M.-L., Kogan, M. and Weston, T. J. (2014). Benefits for women and men of inquiry-based learning in college mathematics: a multi-institution study. JRME 45(4), 406-418. Author manuscript. <https://www.colorado.edu/eer/sites/default/files/2024-09/LaursenIBLbenefits2014authorMS.pdf> | read in full; all text sections; reference list skimmed | B16 |
| Leron1983 | Leron (1983). Structuring mathematical proofs. Amer. Math. Monthly 90(3):174-185 <https://doi.org/10.1080/00029890.1983.11971184> | known only from another source's account (Fuller2011, MejiaRamos2012) | — |
| Lew2016 | Lew, Fukawa-Connelly, Mejía-Ramos & Weber (2016). Lectures in advanced mathematics: why students might not understand what the mathematics professor is trying to convey. JRME 47(2):162-198 <https://sites.math.rutgers.edu/~jpmejia/files/Lew_JRME.pdf> | read in part (author's manuscript); 5.2.2, 5.3.2-5.3.3, 6.1 | B10 |
| Lew2016diss | Lew (2016). Conventions of the language of mathematical proof writing at the undergraduate level. PhD dissertation, Rutgers <https://rucore.libraries.rutgers.edu/rutgers-lib/51349/PDF/1/play/> | read in part; abstract; introduction with study summaries; Study 1 discussion and implications; Study 2 conclusion and discussion; Study 3 theoretical implications and discussion | B8 |
| Lew2020generic | Lew, Weber & Mejía-Ramos (2020). Do generic proofs improve proof comprehension? J. Educ. Research in Mathematics, special issue, 229-248 <https://doi.org/10.29275/jerm.2020.08.sp.1.229> | abstract only | B1 |
| LewMejiaRamos2019 | Lew and Mejía-Ramos (2019). Linguistic conventions of mathematical proof writing at the undergraduate level: mathematicians' and students' perspectives. JRME 50(2):121-155 <https://doi.org/10.5951/jresematheduc.50.2.0121> | not read; the dissertation's Study 1 is its probable source (by title and design), unconfirmed | B8 |
| LewMejiaRamos2020 | Lew and Mejía-Ramos (2020). Linguistic conventions of mathematical proof writing across pedagogical contexts. Educ. Stud. Math. 103:43-62 <https://doi.org/10.1007/s10649-019-09915-5> | search snippet only | — |
| LewZazkis2019 | Lew, K., Zazkis, D. (2019). Undergraduate mathematics students' at-home exploration of a prove-or-disprove task. Journal of Mathematical Behavior 54, 100674. <https://doi.org/10.1016/j.jmathb.2018.09.003> | title only (not read) | — |
| LiuKoedinger2017 | Liu, R. & Koedinger, K.R. (2017). Closing the loop: automated data-driven cognitive model discoveries lead to improved instruction and learning gains. Journal of Educational Data Mining 9(1), 25-41 (open access) <https://jedm.educationaldatamining.org/index.php/JEDM/article/download/212/pdf_29> | read in part; abstract; 1-1.2 intro; 2 (discovery and validation, part); 3.1.2 classroom experiment and results. Not read: discussion in full | B11 |
| Lockwood2016 | Lockwood, Ellis and Lynch (2016). Mathematicians' example-related activity when exploring and proving conjectures. IJRUME 2:165-196 <https://doi.org/10.1007/s40753-016-0025-2> | read in part; abstract, methods, Table 1, discussion and implications | B11, B12 |
| Lodge2018 | Lodge, J.M., Kennedy, G., Lockyer, L., Arguel, A., Pachman, M. (2018). Understanding difficulties and resulting confusion in learning: an integrative review. Frontiers in Education 3:49. <https://www.frontiersin.org/articles/10.3389/feduc.2018.00049/pdf> | read in part; abstract; difficulties and confusion; D'Mello 2014 account; zone of optimal confusion and its framework; feedback | B13 |
| Lu2021diss | Lu, Y. (2021). Characterizing undergraduate students' proving processes around 'stuck points'. PhD dissertation, Western Michigan University. <https://scholarworks.wmich.edu/dissertations/3735> | abstract only | B13 |
| Lu2024 | Lu, Y. (2024). Overcoming impasses in proving processes: novice provers' productive actions when encountering stuck points. J. Mathematical Behavior 77, 101211; and Lu, Y. (2025). Characterizing undergraduates' proving processes through the lenses of their 'stuck points', ch. 6 in Weber and Savic (eds), New Directions for Mathematics Education Research on Proving, Springer. <https://doi.org/10.1016/j.jmathb.2024.101211> | title only (not read) | — |
| LysterRanta1997 | Lyster and Ranta (1997). Corrective feedback and learner uptake. Stud. Second Lang. Acquis. 19 | known only from another source's account (Moore2016RUME pp. 312, 320) | B8 |
| Maniktala2020 | Maniktala, M., Cody, C., Barnes, T., Chi, M. (2020). Avoiding help avoidance: using interface design changes to promote unsolicited hint usage in an intelligent tutor. International Journal of Artificial Intelligence in Education. arXiv:2009.13371v2 (preprint). <https://arxiv.org/pdf/2009.13371> | read in part; abstract, introduction, hint types, participants/conditions/procedure, posttest results, limitations | B13 |
| Marty1991 | Marty, R. H. (1991), study of bridge-course outcomes over 10 years. Title and venue as recalled from memory. <(via Selden2012ICMI)> | known only from another source's account (Selden2012ICMI 3.1.1) | — |
| MejiaRamos2012 | Mejía-Ramos, Fuller, Weber, Rhoads & Samkoff (2012). An assessment model for proof comprehension in undergraduate mathematics. ESM 79:3-18 <https://sites.math.rutgers.edu/~jpmejia/files/Mejia%20et%20al%20(2012).pdf> | read in part (author's preprint); 1-3, 4.2, 5; 4.1 skimmed | B6 |
| MejiaRamos2017 | Mejía-Ramos, Lew, de la Torre & Weber (2017). Developing and validating proof comprehension tests in undergraduate mathematics. RME 19(2):130-146 <https://doi.org/10.1080/14794802.2017.1325776> | abstract only; plus account in Davies2020 §2 | B6 |
| MejiaWeber2014 | Mejía-Ramos, J.P. & Weber, K. (2014). Why and how mathematicians read proofs: further evidence from a survey study. ESM 85, 161-173 (author manuscript) <https://sites.math.rutgers.edu/~jpmejia/files/Mejia-Ramos%20&%20Weber%20(survey).pdf> | read in full; all sections incl. Tables 1-3; reference list skimmed (another agent: read in part) | B11 |
| MohammedPhoshoko2026 | Mohammed & Phoshoko (2026). Improving mathematical proof comprehension through self-explanation. Research Square preprint (not peer reviewed) <https://www.researchsquare.com/article/rs-9507868/latest.pdf> | read in part (preprint); abstract, introduction, methods, start of results | B3 |
| Moore1994 | Moore (1994). Making the transition to formal proof. Educ. Stud. Math. 27:249-266 <https://doi.org/10.1007/BF01273731> | known only from another source's account (AlcockWeber2010 section 2; Iannone2011 section 2; EdwardsWard2004 section 2) | — |
| Moore2016 | Moore, R. C. (2016). Mathematics professors' evaluation of students' proofs: a complex teaching practice. IJRUME 2, 246-278. <https://link.springer.com/content/pdf/10.1007/s40753-016-0029-y.pdf> | read in part; abstract, introduction, Judgments about the seriousness of errors; keyword search | B8, B16 |
| Moore2018 | Moore, Byrne, Hanusch and Fukawa-Connelly (2018). Student interpretations of written comments on graded proofs. IJRUME 4 <https://doi.org/10.1007/s40753-017-0059-0> | not read (journal version); the 2016 conference version Moore2016RUME was read in full | — |
| MooreByrne2016 | Moore, Byrne, Hanusch and Fukawa-Connelly (2016). When we grade students' proofs, do they understand our feedback? Proc. 19th RUME, 309-322 <http://sigmaa.maa.org/rume/RUME19v3.pdf> | read in full; whole conference paper through the conclusion and limitations (extracted from the proceedings PDF) | B5, B8 |
| Nardi1996 | Nardi, E. (1996). The novice mathematician's encounter with mathematical abstraction. DPhil thesis, Oxford. <https://doi.org/10.5287/ora-kq6zyyzpd> | abstract only | — |
| Nathan2001 | Nathan, M.J., Koedinger, K.R. & Alibali, M.W. (2001). Expert blind spot: when content knowledge eclipses pedagogical content knowledge. Proc. 3rd Int. Conf. on Cognitive Science, Beijing (author PDF) <https://website.education.wisc.edu/~mnathan/Publications_files/2001_NathanEtAl_ICCS_EBS.pdf> | read in full; all 6 pages | B11 |
| NathanPetrosino2003 | Nathan, M.J. & Petrosino, A. (2003). Expert blind spot among preservice teachers. AERJ 40(4), 905-928 <https://doi.org/10.3102/00028312040004905> | abstract only | — |
| NeuhausEckhardt2025 | Neuhaus-Eckhardt, Sommerhoff, Rach and Ufer (2025). Proof comprehension, proof validation, and proof construction: all the same or different skills? Int. J. Sci. Math. Educ. 23:4153-4178 <https://doi.org/10.1007/s10763-025-10621-3> | read in full; all (version of record, open access) (another agent: abstract only) | B5 |
| NeuhausEckhardtRach2023 | Neuhaus-Eckhardt and Rach (2023), relations between proof construction and comprehension (exact citation not seen) | known only from another source's account (NeuhausEckhardt2025 p. 4162) | — |
| NeuhausRach2019 | Neuhaus and Rach (2019). Proof comprehension of undergraduate students and the relation to individual characteristics. CERME 11 <https://hal.archives-ouvertes.fr/hal-02398493/document> | read in full; whole paper (another agent: abstract only) | B6 |
| Olmez2025 | Olmez, I.B., Han, J., Hwang, S., Cai, J. (2025). Mathematical problem-posing research: revisiting some answered and unanswered questions. AIEM 28, 11-30. <https://aiem.es/article/download/v28-olmez-han-hwang-cai/8124-pdf-en> | read in part; abstract; Table 1 and text on meta-analyses of interventions (pp.13-15) | B12 |
| OneMathematician2020 | (2020). Disciplinary literacy in mathematics: one mathematician's reading practices. JMB 100799 <https://doi.org/10.1016/j.jmathb.2020.100799> | not read (title only) | — |
| Osterholm2003 | Österholm (2003). Learning mathematics by reading: a study of students interacting with a text. Linköping <http://urn.kb.se/resolve?urn=urn:nbn:se:liu:diva-23251> | not read (title only) | — |
| Ouvrier2015 | Ouvrier-Buffet, C. (2015). A model of mathematicians' approach to the defining processes. CERME 9, Prague, 2214-2220 (HAL) <https://hal.science/hal-01288617/document> | read in part; pp. 2214-2217 in full (intro, overview, interview data, kinds of definitions, interplay with proof, evolution, validation, start of four moments). Not read: end of four moments, conclusion | B12 |
| OuvrierBuffet2004 | Ouvrier-Buffet (2004). Construction of mathematical definitions: an epistemological and didactical study. Proc. PME 28, vol. 3, 473-480 <https://hal.science/hal-03451956/document> | read in full; whole paper (HAL copy) | B12 |
| Panse2018 | Panse, Alcock & Inglis (2018). Reading proofs for validation and comprehension: an expert-novice eye-movement study. IJRUME 4:357-375 <https://ndownloader.figshare.com/files/16981265> | read in part (accepted manuscript); abstract, introduction, method, within-subjects results, discussion | B5 |
| QuarfootRabin2022 | Quarfoot and Rabin (2022). A hypothesis framework for students' difficulties with proof by contradiction. IJRUME 8:490-520 <https://doi.org/10.1007/s40753-021-00150-z> | read in part; abstract and introduction | — |
| RabinQuarfoot2022 | Rabin and Quarfoot (2022, online 2021). Sources of students' difficulties with proof by contradiction. IJRUME 8:521-549 (the case study's 'Rabin–Quarfoot 2021') <https://doi.org/10.1007/s40753-021-00152-x> | read in part; abstract, introduction, literature review, participants and methods, discussion and future directions; results skimmed | B9 |
| RasmussenWawro2017 | Rasmussen, C. and Wawro, M. (2017). Post-calculus research in undergraduate mathematics education. Compendium for Research in Mathematics Education. NCTM. (Citation details from memory.) <none> | not seen | — |
| Renninger2026 | Renninger, K.A., Lee, J., Rosaz Shariyf, L. (2026). Exploring the sustaining of mathematics interest: students navigating stuckness during online small-group activity. ZDM. <https://doi.org/10.1007/s11858-026-01797-1> | abstract only | — |
| Richey2019 | Richey, J.E., Andres-Bray, J.M.L., Mogessie, M., Scruggs, R., Andres, J.M.A.L., Star, J.R., Baker, R.S., McLaren, B.M. (2019). More confusion and frustration, better learning: the impact of erroneous examples. Computers & Education 139, 173-190 (NSF PAR accepted version). <https://par.nsf.gov/servlets/purl/10155531> | abstract only (accepted manuscript downloaded; abstract and participants lines read) | B13 |
| Roy2017 | Roy, Inglis & Alcock (2017). Multimedia resources designed to support learning from written proofs: an eye-movement study. ESM 96:249-266 <https://ndownloader.figshare.com/files/16979840> | read in full (repository version); all (another agent: read in part) | B2, B4 |
| RupnowFukawaConnelly2024 | Rupnow, R. & Fukawa-Connelly, T. (2024). How mathematicians characterize and attempt to develop understanding of concepts and definitions in proof-based courses. Frontiers in Education 8:1284666 (open access) <https://www.frontiersin.org/articles/10.3389/feduc.2023.1284666/pdf> | read in part; abstract; 3 Methods; 5 Summary and discussion. Not read: 2, 4 Results | B6 |
| Samkoff2012 | Samkoff, A., Lai, Y. & Weber, K. (2012). On the different ways that mathematicians use diagrams in proof construction. Research in Mathematics Education 14(1), 49-67 (published version, author-hosted) <https://yvonnexlai.com/wp-content/uploads/2023/07/journal_2012_samkofflaiweber_rme_mathemdiagramuse.pdf> | read in part; abstract; Methods; Table 2; section 4 summaries on extent of diagram use and difficulties; Discussion. Not read: case narratives 3.1-3.4 in detail | B9 |
| Sandefur2013 | Sandefur, Mason, Stylianides and Watson (2013). Generating and using examples in the proving process. Educ. Stud. Math. 83:323-340 <https://doi.org/10.1007/s10649-012-9459-x> | not read | — |
| Savic2014 | Savic, M. (2014). Two aspects of proof: examining the amount of logic in student-constructed proofs and mathematicians' actions in recovering from proving impasses. B.S. Undergraduate Mathematics Exchange 9(1), 21-38. <https://cardinalscholar.bsu.edu/server/api/core/bitstreams/e8626b3f-9ca4-41a2-9c48-ab46bfabb973/content> | read in full; whole article (another agent: read in part) | B11, B13 |
| Savic2015 | Savic, M. (2015). The incubation effect: how mathematicians recover from proving impasses. Journal of Mathematical Behavior 39, 67-78. <https://doi.org/10.1016/j.jmathb.2015.06.001> | known only from another source's account (Savic2014) (another agent: not read) | — |
| Savic2016TME | Savic, M. (2016). Mathematical problem-solving via Wallas' four stages of creativity: implications for the undergraduate classroom. The Mathematics Enthusiast 13(3). <https://scholarworks.umt.edu/tme/vol13/iss3/6> | abstract only | — |
| Schoenfeld1979 | Schoenfeld, A.H. (1979). Explicit heuristic training as a variable in problem-solving performance. JRME 10(3), 173-187. <https://doi.org/10.5951/jresematheduc.10.3.0173> | abstract only | B10, B14 |
| Schoenfeld1992 | Schoenfeld, A.H. (1992). Learning to think mathematically: problem solving, metacognition, and sense-making in mathematics. In D. Grouws (ed.), Handbook for Research on Mathematics Teaching and Learning, 334-370. Manuscript version, 102 pp. <https://jwilson.coe.uga.edu/emat7050/Schoenfeld_MathThinking.pdf> | read in part; manuscript pp.52-65 (heuristics; problem solving in curricula; self-regulation) | B10, B13, B14 |
| Selden2003 | Selden & Selden (2003). Validations of proofs considered as texts. JRME 34(1):4-36 <https://philpapers.org/archive/SELVOP-2.pdf> | abstract only (PhilArchive behind bot challenge) | — |
| Selden2012ICMI | Selden (2012). Transitions and proof and proving at tertiary level. In Hanna and de Villiers (eds), Proof and Proving in Mathematics Education (ICMI Study 19), 391-420 <https://doi.org/10.1007/978-94-007-2129-6_17> | read in part; end of section 1, sections 2.1 to 2.3.7 | B1, B16, B17 |
| SeldenMcKeeSelden2010 | Selden, A., McKee, K., Selden, J. (2010). Affect, behavioural schemas and the proving process. IJMEST 41(2), 199-215. <https://philarchive.org/archive/SELABS> | search snippet only | — |
| SeldenSelden1995 | Selden and Selden (1995). Unpacking the logic of mathematical statements. Educ. Stud. Math. 29 | known only from another source's account (Selden2012 section 2.1.1) | — |
| Shaw2020 | Shaw, S.T. (2020). Creative problem-solving in mathematics: immersion, impasse, incubation, and insight. PhD dissertation, UCLA (eScholarship qt9rc8113q). <https://escholarship.org/content/qt9rc8113q/qt9rc8113q.pdf> | read in part (raw PDF bytes obtained through the WebFetch tool's saved binary after curl was refused; text extracted with pdftotext and read directly, not a tool summary); abstract; Study 1 method and results pp.14-24; Study 2 sample and incubation results pp.44-46 incl. Table 3; Limitations pp.71-72 | B13 |
| ShawLuna2022 | Shaw, S.T., Luna, M.L., Rodriguez, B., et al. (2022). Mathematical creativity in elementary school children: general patterns and effects of an incubation break. Frontiers in Education 7:835911. <https://www.frontiersin.org/articles/10.3389/feduc.2022.835911/pdf> | abstract only | — |
| Shepherd2014 | Shepherd & van de Sande (2014). Reading mathematics for understanding: from novice to expert. JMB 35:74-86 <https://doi.org/10.1016/j.jmathb.2014.06.003> | search snippet only; account in Panse2018 (another agent: known only from another source's account) | — |
| ShepherdSelden2012 | Shepherd, M. D., Selden, A. and Selden, J. (2012). University students' reading of their first-year mathematics textbooks. Mathematical Thinking and Learning 14(3), 226-256. <https://doi.org/10.1080/10986065.2012.682959> | abstract only | — |
| Shih2010 | Shih, B., Koedinger, K.R., Scheines, R. (2010). A response-time model for bottom-out hints as worked examples. In Handbook of Educational Data Mining, CRC. <https://doi.org/10.1201/b10274-17> | abstract only | B13 |
| SioOrmerod2009 | Sio, U.N., Ormerod, T.C. (2009). Does incubation enhance problem solving? A meta-analytic review. Psychological Bulletin 135(1), 94-120. <https://gwern.net/doc/psychology/writing/2009-sio.pdf> | read in part; abstract, intro, inclusion criteria, Table 1, Results pp.102-104 with Table 4, Discussion pp.107-110 | B13 |
| Smith2006 | Smith, J. C. (2006). A sense-making approach to proof: strategies of students in traditional and problem-based number theory courses. Journal of Mathematical Behavior 25, 73-90. <https://doi.org/10.1016/j.jmathb.2005.11.005> | known only from another source's account (Selden2012ICMI) | — |
| Sommerhoff2018 | Sommerhoff (2018), mixed-methods experimental study of proof validation and construction in linear algebra and real analysis (exact citation not seen) | known only from another source's account (NeuhausEckhardt2025 p. 4162) | — |
| SotoJohnson2016 | Soto-Johnson, H., Hancock, B. & Oehrtman, M. (2016). The interplay between mathematicians' conceptual and ideational mathematics about continuity of complex-valued functions. IJRUME 2, 362-389 (open access) <https://link.springer.com/content/pdf/10.1007/s40753-016-0035-0.pdf> | abstract only | — |
| Stenberg2024 | Stenberg, E., Haavold, P.O., Sriraman, B. (2024). What types of insight do expert students gain during work with ill-structured problems in mathematics? Journal of Mathematical Behavior 76, 101199. <https://doi.org/10.1016/j.jmathb.2024.101199> | abstract only | — |
| Stylianides2017 | Stylianides, G. J., Stylianides, A. J. and Weber, K. (2017). Research on the teaching and learning of proof: taking stock and moving forward. Compendium for Research in Mathematics Education, 237-266. NCTM. <https://ora.ox.ac.uk/objects/uuid:9f0886f3-e012-445a-b42a-ee03e53625cd> | known only from another source's account (StylianidesEtAl2023) | — |
| StylianidesEtAl2023 | Stylianides, G. J., Stylianides, A. J. and Moutsios-Rentzos, A. (2023). Proof and proving in school and university mathematics education research: a systematic review. ZDM 56, 47-59. Open access. <https://link.springer.com/content/pdf/10.1007/s11858-023-01518-y.pdf> | read in part; abstract, introduction, section 2, Tables 2-3, section 4 | B17 |
| Stylianou2015 | Stylianou, Blanton and Rotou (2015). Undergraduate students' understanding of proof. IJRUME 1:91-134 <https://doi.org/10.1007/s40753-015-0003-0> | read in part; abstract, sample instrument items, section comparing constructions with multiple-choice responses (pp. 105-106) | B5 |
| Sullivan2014 | Sullivan, M.E., Yates, K.A., Inaba, K., Lam, L. & Clark, R.E. (2014). The use of cognitive task analysis to reveal the instructional limitations of experts in the teaching of procedural skills. Academic Medicine 89(5), 811-816 <https://doi.org/10.1097/ACM.0000000000000224> | abstract only | B11 |
| TallVinner1981 | Tall and Vinner (1981). Concept image and concept definition in mathematics with particular reference to limits and continuity. Educ. Stud. Math. 12:151-169 <https://wrap.warwick.ac.uk/id/eprint/507/1/WRAP_Tall_dot1981a-concept-image.pdf> | read in full; whole paper, Warwick repository copy (read in this session, not inherited) | B7 |
| TofelGrehl2013 | Tofel-Grehl, C. & Feldon, D.F. (2013). Cognitive task analysis-based training: a meta-analysis of studies. JCEDM 7(3), 293-304 <https://doi.org/10.1177/1555343412474821> | abstract only | — |
| UBCslides | UBC CWSEI reading-group slides summarising Inglis & Alcock (2012) (no author or date on file) <https://personal.math.ubc.ca/~cwsei/docs/Math_reading_group_slides_Oct26.pdf> | search snippet only | — |
| Ufer2009 | Ufer et al. (2009), correlation between proof construction and validation in geometry (exact citation not seen) | known only from another source's account (NeuhausEckhardt2025 p. 4162) | — |
| Weber2001 | Weber, K. (2001). Student difficulty in constructing proofs: the need for strategic knowledge. ESM 48, 101-119 <https://doi.org/10.1023/A:1015535614355> | abstract only (another agent: known only from another source's account) | B10 |
| Weber2004 | Weber, K. (2004). Traditional instruction in advanced mathematics courses: a case study of one professor's lectures and proofs in an introductory real analysis course. JMB 23(2), 115-133 <https://doi.org/10.1016/j.jmathb.2004.03.001> | known only from another source's account (Lew2016 sec. 2.3; Weber2012 sec. 2) (another agent: not read) | — |
| Weber2008 | Weber, K. (2008). How mathematicians determine if an argument is a valid proof. JRME 39(4), 431-459 (author manuscript) <https://sites.math.rutgers.edu/~jpmejia/files/Weber_(2008JRME).pdf> | read in part; abstract; 3 Methods; 4.1-4.3.2 (part); 5.1, 5.2, 5.4; 6.1-6.3 (start). Not read: 5.3, 6.4, rest of 4.3.2 (another agent: abstract only) | B9, B11 |
| Weber2010 | Weber (2010). Mathematics majors' perceptions of conviction, validity, and proof. Mathematical Thinking and Learning 12(4):306-336 (details from memory) <https://doi.org/10.1080/10986065.2010.495468> | known only from another source's account (WeberMejia2014 §qualitative study: 28 majors evaluating arguments performed poorly) | — |
| Weber2012 | Weber, K. (2012). Mathematicians' perspectives on their pedagogical practice with respect to proof. IJMEST 43(4), 463-482 (author manuscript) <https://sites.math.rutgers.edu/~jpmejia/files/Weber_(2012IJMEST).pdf> | read in part; abstract; 3 Methods; 4.2.1-4.2.2; 4.3.4; end of 4.4; 4.5; Tables 1-3. Not read: 2 (except its account of Weber 2004), most of 4.1 and 4.3, 4.6, 5 | B6, B10 |
| Weber2015 | Weber, K. (2015). Effective proof reading strategies for comprehending mathematical proofs. IJRUME 1, 289-314 (published, open access) <https://link.springer.com/content/pdf/10.1007/s40753-015-0011-0.pdf> | abstract only (another agent: known only from another source's account) | — |
| WeberAlcock2004 | Weber and Alcock (2004). Semantic and syntactic proof productions. Educ. Stud. Math. 56:209-234 <https://doi.org/10.1023/B:EDUC.0000040410.57253.a1> | known only from another source's account (Selden2012 section 2.3.7; AlcockInglis2008 section 2) | — |
| WeberInglisMejia2014 | Weber, K., Inglis, M. & Mejía-Ramos, J.P. (2014). How mathematicians obtain conviction. Educational Psychologist 49(1), 36-58 (author manuscript) <https://sites.math.rutgers.edu/~jpmejia/files/Weber_Inglis_Mejia_(2014EP).pdf> | abstract only | — |
| WeberMejia2011 | Weber, K. & Mejía-Ramos, J.P. (2011). Why and how mathematicians read proofs: an exploratory study. ESM 76, 329-344 (author manuscript) <https://sites.math.rutgers.edu/~jpmejia/files/Weber_Mejia_(2011ESM).pdf> | read in full; all sections (another agent: read in part) | — |
| WeberMejia2013 | Weber, K. & Mejía-Ramos, J.P. (2013). On mathematicians' proof skimming: a reply to Inglis and Alcock; and Inglis & Alcock (2013) Skimming: a response. JRME 44, 464-474 | known only from another source's account (InglisAlcock2018) | — |
| WeberMejia2014 | Weber & Mejía-Ramos (2014). Mathematics majors' beliefs about proof reading. IJMEST 45(1):89-103 (volume from memory) <https://sites.math.rutgers.edu/~jpmejia/files/Weber%20&%20Mejia-Ramos%20(iJMEST).pdf> | read in part (author's preprint); abstract, introduction, qualitative study, Belief 3 results | B4 |
| WilkersonJerde2011 | Wilkerson-Jerde, M.H. & Wilensky, U.J. (2011). How do mathematicians learn math?: resources and acts for constructing and understanding mathematics. ESM 78(1), 21-43 <https://doi.org/10.1007/s10649-011-9306-5> | abstract only (another agent: search snippet only) | B17 |
| Wirth2024 | Wirth, Kirsten, Serpé & Greefrath (2024). Comparing different types of instructional videos in a flipped proof-based classroom. Front. Educ. 9:1438355 <https://www.frontiersin.org/journals/education/articles/10.3389/feduc.2024.1438355/pdf> | read in part (published version); abstract, 3.2-3.4, 4.1 | B1, B6 |
| YanHanna2019 | Yan & Hanna (2019). Identifying key ideas in proof: the case of the irrationality of √k. CERME11 <https://hal.science/hal-02398535> | abstract only | — |
| ZandiehRasmussen2010 | Zandieh and Rasmussen (2010). Defining as a mathematical activity. J. Math. Behav. 29:57-75 <https://doi.org/10.1016/j.jmathb.2010.01.001> | not read (no abstract available through OpenAlex or Semantic Scholar) | — |

### 7.2 Counts

150 sources: read in full 18; read in part 51; abstract only 38; search snippet only 5; known only from another source's account 25; not read or title only 13.

### 7.3 Sources that matter and could not be read, flagged for the owner

In rough order of how much they would change this report.

1. **WilkersonJerde2011**, Wilkerson-Jerde and Wilensky (2011), "How do mathematicians learn math?", Educational Studies in Mathematics. The only study found of mathematicians learning unfamiliar mathematics; the author copy refused every request, and the journal is paywalled. Bears on B13, B17 and the fixed audience.
2. **Savic2015**, Savić (2015), "The incubation effect: how mathematicians recover from proving impasses", Journal of Mathematical Behavior 39. The peer-reviewed report of the study behind B13; only the 2014 short version was read.
3. **Hodds2014** (JRME), and an independent replication of it: **Helsinki2016** and **Chapters2025** (chapter 9). B3 rests on the thesis version and on one research group.
4. **InglisAlcock2012**, the main expert-novice eye-movement study of proof reading (JRME). Known from accounts only (B6, B11).
5. **Weber2001**, strategic knowledge in proving (ESM). The main lead for Q18 and Q22; abstract only (B10).
6. **DMello2014**, "Confusion can be beneficial for learning" (Learning and Instruction), and **Baker2010**. The ticket names the first; both are known only second-hand (B13).
7. **Stylianides2017**, Stylianides, Stylianides and Weber (2017), the main review of research on teaching and learning proof. Its absence limits B17.
8. **MejiaRamos2017**, the validated proof comprehension tests; withheld by their developers on request (B6, Q108).
9. **Lu2021diss** and **Lu2024**, the post-2015 stuck-point studies of undergraduates; abstract only (B13).
10. **Sommerhoff2018**, the only experimental test of transfer between validating and constructing proofs found; not located (B5).
11. **ZandiehRasmussen2010**, "Defining as a mathematical activity"; central to H7 (B12).
12. **LewMejiaRamos2019** (JRME) and **Moore2018** (IJRUME), the journal versions behind B8, read here through a dissertation and a conference version.
13. **Weber2004** and **FukawaConnelly2012**, further lecture case studies that would test B10's single case.
14. **LewZazkis2019**, undergraduates working alone at home on a prove-or-disprove task; the design nearest the audience among students.
15. **CarlsonBloom2005** and **Burton1999**, observation and interviews of mathematicians (B11, B14); abstract only.
16. **Lew2020generic**, the only randomised test of generic proofs found; sample unknown (B1).

## 8. Objections of the second agents, and answers

To be written after the attack.

## 9. How this report was made

To be completed. Phases so far: orientation and plan (main session); sweep and deep reading by five agents in one workflow (run wf_bd7aadef-3bf, about 54 minutes, about 1.8 million subagent tokens, 581 tool calls, no failed agents; two agents at a time on a 4-CPU machine).
