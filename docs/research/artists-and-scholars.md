# Field N report

Ticket #26, first research wave: how artists, other creative workers and researchers in the humanities are best taught, and what of that applies to mathematics.

## Summary for the owner

**What was done.** Four agents searched four parts of the field (studio and critique, teaching writing, judging creative and written work, forming humanities scholars); four checked every quotation; one filled gaps; five attacked the findings (91 objections, answered in section 8); one checked the corrections. Of 76 sources, 12 were read in full and 39 in part. None studied self-taught adults over years, and none studied proof.

**Findings, what each means for Archē, and confidence.**

1. **Judges can agree and still depart from experts, and reported reliability can be inflated** (N1; Q93, Q160, H22). Novices tracked experts on stories (.71) but not poems (.22); random judgements reached a reported reliability of 0.89 in a simulation. *Means:* agreement is necessary, not sufficient; check any judge against known answers. In mathematics, peer judgement of explanations tracked experts well. *Confidence:* medium on the principle; low on domain patterns.
2. **An essay scorer was fooled upward by surface features in its developer's own challenge study; language-model graders erred both ways** (N2; Q160, Q93, H20, H22, P2). *Means:* test any judge on flawed proofs written to fool it, held out and renewed; an error rate belongs to one model and prompt. *Confidence:* medium.
3. **Peers' accuracy as judges depended on method and setting** (N3; Q93). Averages of four or more guided peers using rubrics matched an instructor in one study. *Means:* if learners ever judge each other, use several, measured against a key. *Confidence:* low.
4. **Reviewing others' work improved one's own writing in one small randomised study; watching peers improved creative products in two** (N4; P3, Q93, Q27). *Means:* judging stored proofs with planted, keyed flaws is a candidate exercise needing no live judge; untested on proofs, where undergraduates judge flaws poorly (judging-proofs F7). *Confidence:* low to medium.
5. **Historians' single-document reading moves, taught with teacher support, gained; relational moves showed no detectable gain under weak delivery** (N5; H3, H7, Q18, Q27). *Means:* single-proof reading moves can be named and taught; whether "where else" can is open. *Confidence:* low.
6. **Grammar teaching did worse than its alternatives; sentence combining, a production drill, beat it** (N6; H3, Q18). *Means:* practise a technique by producing with it, not by naming it. *Confidence:* low to medium.
7. **Generic creativity training moved tests more than products; creative-writing instruction moved writing quality** (N7; H7, H18, Q27). Problem finding was visible in what art students did. *Means:* nothing tests making definitions or conjectures; recording what a learner does while making is an untested lead, open to gaming. *Confidence:* low.
8. **In one architecture school critics did less diagnostic work than they claimed, and students performed understanding** (N8; H19, H22, P3, Q90). *Means:* assent is weak evidence; a written expert think-aloud keeps a tutor's modelling but not live answers. *Confidence:* low.
9. **Formation takes many years with a teacher, supervisor or partner involved; nothing measured self-taught adults** (N9; H13, H19, H24, Q90). *Confidence:* low.

**Against the hypotheses.** Weakly, the solitary reading of H19 (N9), as the report on R found. Otherwise the field sharpens: H20 needs a measured, adversarially tested error rate for any judge (N1, N2); H22 should not count assent (N8); H3's "where else" is untested as teaching (N5).

**What stays unknown.** Whether any of this holds for proofs or for adults studying alone for years; whether judging planted-flaw proofs teaches proving; how problem finding in mathematics is trained.

**Ideas not considered before** (refinements of other reports' ideas).
- Challengers rewarded for getting flawed proofs passed, predictions recorded first, added to the seeded test set for Q160 (N2).
- Two models side by side, focusing on the weaker: weak writers gained most in one field experiment, though matching showed no effect in one randomised study across two creative domains (N4).
- Recording what a learner does while making a definition, if it can be made hard to game (N7).
- Franklin's reconstruction drill as a precedent for field A's delayed reconstruction, with a key per step instead of self-comparison (N9).

## Contents

1. What this report is, and how to read it
2. Findings N1 to N9
3. What applies to mathematics and what does not
4. The case study's questions
5. What the evidence says about each hypothesis
6. What was left out, and follow-ups
7. Sources that matter and could not be read
8. Objections and answers
9. Sources and how each was read
10. How this report was made

## 1. What this report is, and how to read it

### 1.1 Scope

Field N is how artists, other creative workers and humanities scholars are formed: studio, critique, master class, the writing workshop, the seminar, the tutorial and doctoral supervision. Ticket #26 asks what of this bears on Archē's aim. Crafts that train technique apart from repertoire, or train people beside stronger machines, are field J's; this report does not survey instrumental technique or deliberate practice, and touches technique only where the teaching of writing and art separates parts from wholes (N6).

The search was built backward from Archē's questions, not forward from the field: Q27 and H7 (can making moves be practised without judging free text?), Q93 and Q160 (how reliable are judges of open work, and which way do they err?), Q18 (does practising parts help the whole?), H19, H22 and P3 (what does the person in the room do, and can it be written in advance?), and H13 (how long does formation take, and what of self-taught adults?). A general survey of art education would fail the inclusion test.

### 1.2 Labels and terms

H1 to H27 are the vision statement's hypotheses. P1 to P9 are its nine unruled proposals in the order listed (as numbered in the case study, section 1.2): P1 no points or leaderboards; P2 the profile drawn from ordinary work after the entrance examination; P3 AI spent when a unit is made, so no live AI in an ordinary sitting; P4 three content states; P5 a unit is one thing of exactly one kind; P6 every connection carries a checkable reason; P7 estimated hours kept out of the daily view; P8 Archē's own Lean project; P9 gaps set the build order. Q01 to Q165 are the case study's questions. N1 to N9 are this report's findings; A1 to A5 are the attacking agents of section 8. R is the design question on what must stand in for a teacher and peers (cited as "the report on R").

Terms used:

- *Crit* (critique, jury): a session in which a student shows work to tutors, visiting critics and usually peers, who comment on it; in architecture it is often public and marked.
- *Studio*: teaching in which students make work over weeks in a shared room and are critiqued as they go.
- *Consensual Assessment Technique (CAT)*: experts in a domain rate creative products independently, on their own sense of quality, with no rubric; the average is the score.
- *Inter-rater reliability*: how far judges agree. It says nothing by itself about whether they are right. *Spearman-Brown*: a formula that converts the reliability of a panel of one size into that of another, so panels of different sizes can be compared.
- *Comparative judgement (CJ)*: judges see two pieces of work and pick the better; many such choices give a rank order. *Adaptive* CJ chooses the next pair from the choices so far. *Scale separation reliability (SSR)* is the reliability figure CJ studies usually report.
- *Rubric*: written criteria and levels for marking.
- *Automated essay scoring*: software that scores essays, trained on human scores; *e-rater* is the scorer of one large testing body (ETS).
- *Effect size*: a difference between groups in standard deviations; 0.2 is small, 0.5 moderate, 0.8 large by convention. *Eta squared* is the share of variance explained.
- *Problem finding*: choosing or forming the problem to work on, before solving it.
- *Signature pedagogy*: the characteristic form of teaching through which a profession forms its members (Shulman's term).

### 1.3 How evidence is graded

Each finding ends with a label in square brackets: the kind of evidence, who was studied, the hypotheses and questions it bears on, and the source keys of section 9.

- **Kind.** *Controlled study* (random or controlled allocation; a meta-analysis is graded by the designs it pools); *observation* (interviews, questionnaires, think-aloud, measurement studies of raters, and every non-randomised comparison of classes or cohorts, as in the report on field C); *expert testimony* (a practitioner's or scholar's account, a theory, a review's narrative claim, a critic's argument); *our own inference*.
- **Who was studied.** School pupils, undergraduates, mathematicians, or "other:" with the population named. Almost nothing here is about mathematicians; nothing is about adults who teach themselves an art or discipline over years with a measure of learning.
- Every step from a source to Archē is our own inference, marked "*For Archē*", and each finding ends with "*Transfers to mathematics*".

### 1.4 How sources were read

Section 9 labels each source by how it was read in this session: **read in full** (downloaded, text extracted and read through); **read in part** (which part is said); **abstract only**; **search snippet only**; **known only from another source's account**. No label rests on a fetch tool's summary. Every quotation carrying a finding was checked against the extracted text by an agent other than the one that found it, and the attackers checked them again (sections 8, 10). Absences read "not found by these searches".

## 2. Findings

### A. Judging open work

#### N1. Judges of open work can agree and still depart from experts; how far novices fell from experts varied by domain and rater; reported reliability can be inflated

*Agreement among experts.* Expert panels rating creative products independently and without rubrics "typically exceed .70, and often range as high as the .90s" in reliability, by a narrative review whose underlying studies were not read here; the review says the technique has also been applied to mathematical word problems and puzzles [Kaufman2008, review section]. Thirteen expert judges agreed well on the relative creativity of 8th-graders' stories, personal narratives and poems with no rubric, less well in pairs, least on poems [Baer2004].

*Novices against experts.* 106 college students and 10 published poets rated 205 short poems. The two groups' mean ratings correlated r = .216, and the students rated higher (4.47 against 3.09 on a 1 to 6 scale) [Kaufman2008]. The students' agreement across all 106 raters was high (alpha .935); converted by Spearman-Brown to a panel of ten, it fell to .575, against the experts' .832 (the paper also prints .804 for the experts, though ten experts need no conversion). Per rater, the implied reliability is about .12 for the students and .33 for the experts: the novices agreed less with each other than the experts did, and the authors say that once corrected "nonexpert judges did not" agree at a suitable level. They also say the large novice panel shared "a common metric", consistent but not the experts', and conclude that the "validity of the ratings ... cannot be assured merely by high interrater reliability alone" while reliability "is, of course, required" first [Kaufman2008]. On 203 short stories by the same writers, novices and experts correlated .71, which the authors still read as a reason for caution; random ten-novice panels averaged .56, from .22 to .76 [Kaufman2009; Kaufman2013]. They explain the gap between stories and poems by novices' familiarity with fiction, and say the question "can only be answered by separate studies in each domain" [Kaufman2009]. A later paper added 41 "quasi-experts" (12 advanced undergraduate and graduate students active in creativity research, 10 elementary-education majors, 10 secondary-education or English majors and 9 English teachers), who correlated .89 with the experts on the stories. In a second study, of five mousetrap designs, 31 first-year engineering students correlated .52 with 15 professional engineers on overall creativity and 274 psychology students .29; across the five rating scales the expert-novice correlation ran from about .16 (genesis) to .79 (relevance and effectiveness, the scale closest to whether a design works). With five designs none of these figures is precise. The authors read the results as showing larger differences in a more codified domain [Kaufman2013]; with two domains and five designs, this report does not treat that as a finding. Eight gifted high-school writers correlated .77 and .78 with 13 judges (teachers, writers and psychologists) on 55 texts [Kaufman2005].

*Inflated reliability of comparative judgement.* In a simulation, adaptive pairing inflated the reported SSR: with random judgements (true reliability zero), SSR reached 0.89 after one random and fifteen adaptive rounds. Bramley concludes that SSR is "at best misleading and at worst worthless as an indicator of scale reliability" where a significant amount of adaptivity was used, and that reliability should be estimated by correlating separate judge groups or with outside measures; he adds that this does not make the earlier studies worthless, since many correlated well with outside measures [Bramley2015]. On GCSE English essays an adaptive study reported 0.97 where an all-play-all re-estimate on a subset gave 0.84, while a non-adaptive study gave 0.72 yet correlated slightly higher with the principal examiner's marks [BramleyVitello2019, abstract]. In an International Baccalaureate trial reported by a proponent of the method, two panels ranking the same essays each reported SSR 0.95, and their rank orders correlated 0.64; the same author says that in two mathematics studies, where separate judge groups correlated 0.86 and 0.87, the method "appeared to be operating as intended" [Kimbell2022]. Bramley gives those two studies as 0.72 to 0.87, against above 0.95 for conventional marking of such tasks [Bramley2015]. A re-analysis of 101 CJ datasets found about ten comparisons per item generally enough and SSR usable as a proxy at a threshold of .8 rather than .7, both from its 64 non-adaptive sessions [Kinnear2025]; an earlier meta-analysis of 49 assessments in education found .70 needed 10 to 14 comparisons per item and .90 needed 26 to 37 [Verhavert2019, abstract].

*Rubrics and exemplars.* A review of 46 higher-education rubric studies found no relation between the type or quality of a rubric and the reliability, validity or learning reported; most reported positive results, and the reviewer suspects publication bias [Brookhart2018]. An earlier review of 75 studies says reliable scoring can be raised by rubrics that are analytic, specific to the task and "complemented with exemplars and/or rater training", but that rubrics "do not facilitate valid judgment ... per se" [JonssonSvingby2007, abstract]. Sadler argues that neither descriptions nor exemplars suffice alone and that "a combination of verbal descriptions and associated exemplars" conveys a standard [Sadler1989].

*For Archē.* Agreement among judges is necessary but not sufficient evidence that their verdicts are right. A panel can agree and share a standard that is not the right one, and a reported reliability can be inflated by the way pairs are chosen. For Q160 the evidence that counts is agreement with known answers: a seeded set where a checkable answer exists (Q160 option c), and expert readers as the reference only where none does. That a judge agreeing with itself across repeated runs adds little is the judging-proofs report's finding (its F5), not this field's. In mathematics itself, peer comparative judgement of short calculus explanations agreed with experts at r = 0.77, and novices with no calculus at 0.64 (judging-proofs report, F7); undergraduates and mathematicians agreed on explanation quality at r = .85 (field B report). So the novices' poor showing on poems does not obviously carry over to mathematical explanations; proof validity itself is untested by any of this. If Archē ever ranks explanations by comparative judgement, it should report reliability between separate judge groups, not SSR from adaptive pairing.

*Transfers to mathematics:* partly. Reliability is not validity in any field. The domain figures rest on few studies by one group; the mathematics evidence above is about explanations, not proofs.

[observation (rater-comparison measurement studies), simulation, expert testimony; other: college students, published poets and writers, engineers and engineering students, gifted high-school writers, examiners; no mathematicians; bears on Q93, Q160, Q90, H20, H22, P5; Kaufman2008, Kaufman2009, Kaufman2013, Kaufman2005, Baer2004, Bramley2015, BramleyVitello2019, Kimbell2022, Kinnear2025, Verhavert2019, Brookhart2018, JonssonSvingby2007, Sadler1989]

#### N2. One machine scorer of essays was fooled upward by surface features in its developer's own challenge study; language-model graders erred in both directions

The testing body behind e-rater invited 27 challengers (15 undergraduates, 6 of them in a natural-language-processing course and 9 learning English as a second language; 3 of its own writing specialists; linguists and others), gave them a written description of the scorer's features and cue words, and let them write 63 essays meant to fool it, with no time limit. Predictions that e-rater would score an essay too high came true 26 times in 30; predictions that it would score too low, 10 times in 24. Of the 26, 8 were off by 2 points or more against the two readers' average, 12 by 1 to 1.5 and 6 by half a point, when the readers themselves agreed exactly only 52% of the time. A short response repeated 37 times got e-rater's top score of 6 and the bottom score of 1 from both readers. e-rater also scored some essays lower than the readers by about a point, and the developers judged that fooling it "is apparently not as easy as some observers have supposed", since many attempts "backfired". On these essays the two readers correlated .82 with each other and e-rater .42 and .37 with them [Powers2001]. In a postscript, the developers say new filters would probably stop many of the successful challenges, and they conclude that the scorer "is not yet ready to 'go it alone'" without human readers [Powers2001].

A critic's generator of meaningless essays from one to three keywords had all 38 of its essays scored 4 to 6 of 6 by the same scorer's practice service, 16 of them 6. He argues that length and rare long words act as proxies, that students "can be ... taught" to insert such features, and that the developer's later detector [Cahill2018] catches the generator but "almost certainly will not" catch students using the same strategies [Perelman2020]. He reports the developer's own studies finding e-rater scoring mainland Chinese test takers over half a point higher than human readers (d = 0.60), which those researchers suggest may come from memorised coached text, and African American test takers, especially men, lower [Perelman2020, reporting Bridgeman2012 and Ramineni2012].

Language models as essay graders: a synthesis of 65 studies (2022 to August 2025) found agreement with human raters from 0.00 to 0.97 (quadratic weighted kappa, coded in 38 studies), many below the usual 0.70 benchmark, with no pooled estimate; the range within one study could be as wide as between studies, and agreement was higher with a detailed rubric and writing examples [LiH2025]. GPT-4 grading 60 master's essays in political science matched teachers' mean grade but squeezed grades toward the middle (best prompt: kappa 0.18, 35% exact agreement; other prompts lower) [Lundgren2024]. Two abstracts from one group disagree on direction: in the earlier, both models scored essays lower than human raters, one much lower [KunduBarbosa2024]; in the later, models scored short or underdeveloped essays higher and long essays with minor errors lower [Mathew2026].

*For Archē.* The judging-proofs report found model judges passing many flawed proofs (its F2, F3). The essay field adds a method and its limits. The method: people who know how the judge works try to get flawed work passed, and record their predictions first. The limits, from the same study: a challenge set tests only the flaws its writers imagine, not the error rate on learners' ordinary mistakes; once the judge is patched against it, passing it says little, so it must be held out and renewed; and the developers themselves kept human readers beside the scorer. Language-model graders erred upward or downward by setting, so any measured error rate belongs to one model, prompt and kind of task and must be re-measured when these change. Whether learners who only see a judge's verdicts learn to write to it was not studied here; the critic argues they can be taught to, and the judging-proofs report cites pupils gaming a tutor (our inference). If they do, a judged profile (H22, P2) inherits the bias.

*Transfers to mathematics:* partly. An essay has no fixed standard of validity, so "fooled" is measured against human readers; a proof judge can be tested against known flaws, a stronger test than the essay field has.

[observation (adversarial challenge study; demonstration; agreement studies), expert testimony (a critic's argument); other: invited challengers (undergraduates, test developers, linguists), test takers, master's students' essays, school and second-language essays; bears on Q160, Q93, H20, H22, P2; Powers2001, Perelman2020, Bridgeman2012, Ramineni2012, LiH2025, Lundgren2024, KunduBarbosa2024, Mathew2026]

#### N3. Peers' accuracy as judges depended on method and setting

In a medical-school course, about 260 second-year students marking peers' essays against a rubric bunched their marks at the top; they placed two of the three essays the teacher judged substandard lower, but passed all three. The next year's cohort (about 230), reading the same nine criteria, ranked its own essays by comparative judgement; marks were then set from the rank by two essays the teacher graded, and on that scale the cohort's three weak essays fell below the pass line. Agreement with the teacher was r = .61 against .26 for the rubric cohort, with SSR .63. The authors say the two methods "cannot be compared directly", and that students judging by comparison "do not develop their ability to identify substandard work" [VanMeenen]. In two cohorts of nine postgraduates on a module for health professionals, marking oral presentations against a 14-criterion sheet, peer marks correlated above 0.85 with the examiners'; the cohort not told its marking would be scored marked lower than the examiners (a paired analysis gives an interval excluding zero), the cohort told so slightly higher; the authors warn of possible selection bias [Steverding2016]. The averaged grades of four or more peers, given guidance, "carefully constructed rubrics" and incentives, were reliable and as valid as an instructor's, across 708 students in 16 courses [ChoSchunnWilson2006, abstract]. Peer and teacher ratings correlated about .63 on average across studies; agreement was lower when peer assessment was computer-assisted, anonymous, compulsory, undergraduate or medical [Li2016, abstract].

*For Archē.* If other learners ever judge a proof (Q93 option d), these studies suggest several of them, trained, measured against a key. The conditions that lowered agreement (online, anonymous, compulsory) are close to an online platform's. H24 defers contact between learners, so this is for later.

*Transfers to mathematics:* partly. None of these tasks had a right answer as a proof does. In mathematics, peers judging proofs passed 38% of incorrect drafts, while peer comparative judgement of calculus explanations agreed with experts at r = 0.77 (judging-proofs report, F7).

[observation (non-randomised cohort comparisons; reliability analyses); undergraduates, other: medical students, postgraduate health professionals; bears on Q93, Q160; VanMeenen, Steverding2016, ChoSchunnWilson2006, Li2016]

### B. Learning to make by judging and by watching

#### N4. Reviewing others' work improved one's own writing in one small randomised study; watching peers at work improved creative products in two; the evidence that giving beats receiving is mixed

*Reviewing.* In a randomised study, 61 undergraduates were assigned to review peers' papers (rating and commenting), to read the same papers, or to no treatment; all then wrote a paper of the same genre on a new topic, and the reviewers' papers were of higher quality than both other groups' [ChoMacArthur2011, abstract]. Within the reviewing group, comments that detected problems and suggested fixes correlated with outcomes; this was not tested causally. A meta-analysis gives the contrast between reviewing and no treatment (two of the three arms, N = 40) as g = 1.24 (95% interval 0.57 to 1.90) and codes the papers as lab reports [Huisman2019, Table 1]. The same meta-analysis of 24 studies of peer feedback on academic writing found it beat no feedback (0.91, from two studies, one of them the Cho and MacArthur reviewing arm, so this is not independent support) and self-assessment (three studies), and found no significant difference from teacher feedback (0.46, interval −0.44 to 1.36, three studies; a fourth without an effect size favoured teachers) [Huisman2019]. In a semester-long study of 91 students in nine classes at an intensive English institute, "givers" who reviewed anonymous papers but received no feedback "made more significant gains in their own writing" than "receivers", the lower-proficiency givers most; the abstract does not say how students were allocated [LundstromBaker2009, abstract]. In an eight-week course, students who gave peer feedback and students who received it improved their essays equally [Huisman2018], whose authors describe the Lundstrom and Baker study as training without real exchange. Across subjects and levels, self-assessment and peer-assessment interventions raised performance by similar amounts (175 studies), so this meta-analysis does not single out judging others' work; in studies with a control group, peer assessment gave g = 0.29, far less than in before-and-after designs [Yan2022]. A teacher at a UK university had computing students mark previous students' work against the rubric in class before doing their own; over four years final marks rose from 58.3% to 71.6%, on a trend already rising and with the rubric, materials and exemplars changed along the way [Bennett2017].

*Watching.* In a field experiment with 214 fourteen-year-olds over six sessions (classes allocated semi-randomly, three per arm, analysed at student level), observing peer models write did not beat writing on text quality overall. Learners watched a weak and a good model side by side and focused on one: weak learners gained from focusing on the weak model, good learners on the good; on a new task, weak learners gained more from observing than from writing. The author calls the effects small [Braaksma2002]. In correlational and case-study data from the same programme, evaluating the observed writers and explaining that evaluation went with gains [Braaksma2002]. In a randomised study of 131 tenth-graders, a single one-hour observation lesson per domain improved collages over plain practice (by 0.48 and 0.71 standard deviations in the two observation arms) but not poems, though both observation arms revised their poems more; matching models to learners showed no effect there [Groenendijk2012, chapter 3]. In a second randomised study, 61 ninth-grade volunteers (about a quarter of those invited) who watched 17 edited recordings of real peers thinking aloud with prompts to evaluate and explain made more creative designs than those given direct strategy instruction with practice (eta squared .085, three sessions of 150 minutes), with no difference in technique; the observation arm started higher on intrinsic motivation [Groenendijk2012, chapter 4]. A review reports that learning to revise by watching readers respond to a text beat revising it oneself [Kellogg2008, reporting Couzijn and Rijlaarsdam]; Braaksma, replicating related studies in classrooms, found no main effect and suggests the laboratory effects may have come from video presentation and pacing [Braaksma2002].

*The theory behind it.* Sadler argues that a learner improves only by holding a concept of quality like the teacher's, comparing their own work with it while producing, and having moves to close the gap; that this knowledge is "caught" through "prolonged engagement in evaluative activity shared with and under the tutelage of a person who is already something of a connoisseur"; and that evaluative expertise is necessary but not sufficient for improvement, since the ability to evaluate "is not necessarily matched by the ability to produce" [Sadler1989]. A review of 40 exemplar studies, most with post-test-only designs, found exemplars combined with rubrics or peer and self-assessment could improve performance, and recommends drafting before seeing exemplars [ToPanaderoCarless2022, abstract].

*For Archē.* The judging-proofs report found undergraduates judge others' flawed proofs poorly (its F7), and the exercises report found one weak lead (quasi-experimental, abstract only) that proof-validation practice raised proof writing. The writing field gives a randomised version of the general idea: judging others' work improved one's own. An Archē exercise would differ from the studies: stored proofs with planted flaws whose location is keyed when the unit is made (P3), rather than live peer papers. The location of the flaw can be scored by the key; a free-text fix cannot be, so it stays unscored practice or goes to whatever Q93 decides. Prepared model videos (role-played from scripts in one study, edited from real recordings in the other) worked in two randomised studies of creative tasks, which supports preparing model processes in advance. Sadler's account presumes a connoisseur alongside; a stored key and exemplars are Archē's untested substitute.

*Transfers to mathematics:* partly. The randomised evidence for reviewing is one small study of lab reports known by its abstract; a flawed proof has a determinate flaw, which makes the key easier to write than for an essay.

[controlled study (one small randomised study of reviewing, by abstract; two randomised studies of observation in creative tasks; one semi-randomised field experiment), meta-analyses of mixed designs, observation, expert testimony; undergraduates, school pupils, other: learners of English as a second language at an intensive English institute; bears on P3, Q93, Q27, Q90; ChoMacArthur2011, LundstromBaker2009, Huisman2019, Huisman2018, Yan2022, Bennett2017, Braaksma2002, Groenendijk2012, Kellogg2008, Sadler1989, ToPanaderoCarless2022]

#### N5. Historians' reading moves that act on one document were named and taught with teacher support, and measured mostly without judging free text, with gains; no gain was detected on moves that relate documents to others

Historians reading documents about one battle read the source line before the text almost every time; strong high-school seniors did so less than a third of the time. Historians outside the period (a Japan specialist, a medievalist) read the same way, and two students knew more of the period's facts than one historian. Wineburg attributes the gap mainly to beliefs about what a text is, and says knowing more facts explains little; the experts questioned the documents, the students sought the right answer in them [Wineburg1991].

A six-month curriculum in five San Francisco high schools named and modelled four such moves (sourcing, contextualisation, corroboration, close reading) in document-based lessons. Against ordinary textbook teaching, it raised historical thinking, transfer of the moves to contemporary texts, factual knowledge and general reading comprehension (partial eta squared .03 to .09; 236 eleventh-graders enrolled, 182 analysed) [Reisman2012]. The comparison was not randomised. The analysis was at student level with five classes per arm; the author says a multilevel model "would have been preferable, but was not possible", and by our reading this makes the p-values optimistic. The author's twice-weekly presence and coaching were confounded with the treatment. Practice was supported by teachers' questions and feedback; the moves were then measured by 22 multiple-choice items and 8 short written answers scored 0 or 1 by a human against narrow criteria (second rater on 10%: kappa .94), and the author concedes the tests did not capture students' grasp of the discipline's way of knowing. In subscales assembled afterwards from items of two tests, the gains were significant for the moves that work on one document (sourcing, 25 items; close reading, 7 items) and not for the relational moves (contextualisation, 10 items; corroboration, 8 items), which link a text to other texts or to prior knowledge. No test compared the effects across moves and no subscale effect sizes for the null moves are reported, so this is a difference in significance, not a measured difference in effect. Teachers often gave no feedback on students' use of the strategies after reading, and whole-class discussion was "extremely rare"; the author concludes that "the question of how to teach contextualization and corroboration effectively remains unanswered" [Reisman2012]. She suggests the materials carried much of the effect, while noting it was larger with skilled teachers. Reisman's review names another classroom study that taught historians' heuristics, including corroboration, to 200 eleventh-graders (Nokes, Dole and Hacker 2007); it was not read here.

In the teaching of writing, explicit teaching of strategies for planning and revising had among the largest effects on writing quality, as rated by judges, in a meta-analysis of school writing (0.82, tied with teaching summarisation; 1.14 for one structured model, 0.62 for the rest, with wide variation) [GrahamPerin2007].

*For Archē.* H3 and H7 assume that techniques and making moves can be named and practised. The history field shows named reading moves taught explicitly to school pupils, with practice supported by a teacher, measured mostly without judging free text, and with gains that transferred to new texts. Reading moves Archē would name for one proof ("check where each hypothesis is used", "find the step the argument turns on") are of the single-document kind that responded. Making moves ("read off what the proof used, and name it") produce something new and are not covered by this study. H3's "where else its techniques appear" resembles the relational kind, on which this curriculum, delivered with little feedback or discussion, showed no detectable gain; whether showing such connections teaches them is untested here.

*Transfers to mathematics:* partly. The moves are reading moves on documents, not proving moves, and the pupils were school pupils; the single-document versus relational split is our reading of how proof moves sort.

[observation (expert-novice think-aloud; non-randomised comparison); meta-analysis of experimental and quasi-experimental studies; other: 8 historians (6 with doctorates, 2 doctoral candidates) and 8 high-school seniors; school pupils; bears on H3, H7, Q18, Q27; Wineburg1991, Reisman2012, GrahamPerin2007]

#### N6. Grammar teaching did worse than the alternatives it was compared with; sentence combining, a production drill, beat it

In a meta-analysis of writing instruction for school pupils (grades 4 to 12), grammar teaching was on average no more effective than any alternative it was compared with (overall −0.32 from 11 effect sizes, 7 of them negative; cluster means −0.43 to 0.04); the one strongly positive study taught grammar in the context of writing. Grammar was the control condition for all but one effect size, so the figure says the alternatives beat grammar teaching, not that grammar teaching harmed writing against none; the authors ask for caution, and about a third of these effect sizes came from randomised studies. Sentence combining, in which pupils practise building complex sentences from simple ones, improved whole compositions moderately (0.50; five effect sizes, all positive), but its comparison was "primarily" grammar teaching, so the two figures are largely the same comparisons seen from both sides [GrahamPerin2007]. In the early grades, text-structure instruction (explicit knowledge about texts, 0.59) and transcription (0.55) both improved writing in one meta-analysis [Graham2012, abstract]; another found no significant pooled effect of transcription because studies varied widely [Kim2021, abstract]. In creativity training, programmes that built component skills systematically had larger effects than holistic ones, a moderator across studies whose outcomes were mostly tests [Scott2004 via Birdi2016].

*For Archē.* The contrast the writing evidence supports is between knowledge about the text (grammar) and a drill that produces text (sentence combining), not between practice inside and apart from the whole; sentence combining is itself a drill done apart from compositions, and text-structure knowledge helped young writers. For Q18 this suggests practising a technique by producing with it (writing steps that use it), in short exercises or inside proofs, rather than by naming or identifying it. It does not decide inside against beside: field A's report recommends drilling routine blocks beside whole proofs (its A13), which a production drill satisfies.

*Transfers to mathematics:* partly. School writing, many studies decades old; grammar is knowledge about language, which may differ from a proof technique.

[meta-analyses of experimental and quasi-experimental studies; school pupils; bears on H3, Q18, Q67 (weakly); GrahamPerin2007, Graham2012, Kim2021, Birdi2016]

#### N7. Generic creativity training moved tests more than products across studies, while creative-writing instruction moved writing quality; problem finding was visible in what art students did

*Seen in process.* In a 1971 report from a larger study of 31 advanced art students, observed while arranging still-life objects and drawing them, "discovery-oriented behavior at the problem-formulation stage", coded by observers, went with the originality of the drawing as rated by an expert panel, but not with its craftsmanship [CsikszentmihalyiGetzels1971, abstract and first pages]. A later account by a student of one author adds that the 31 had 27 objects and about an hour, that those who explored longest were more often successful as artists years later (27 of the 31 traced), and that 8 of the 11 who explored least had left art [Sawyer, reporting Getzels1976]. A book from the same long study says the discovery-oriented students "seemed to gain the most recognition", but that "there was much more to becoming a successful artist ... than a problem-finding orientation": those who fared better were also more gregarious and better able to withstand the art world's pressures [Freeman1994, summary]. The follow-up interval is given variously across accounts and was not confirmed.

*Trained.* A meta-analysis of 70 studies of creativity training, mostly with children and students, found average effects of 0.75 on divergent-thinking tests and 0.84 on problem-solving tests, but 0.35 on creative performance (products) and 0.24 on attitudes; these averages come from different studies measuring different outcomes, not from one study measuring both. Training that emphasised problem identification, idea generation, combining concepts, critical and convergent thinking and identifying constraints did best; expressive activities, imagery and metaphors related negatively to effects, and courses where much time went on unconstrained exploration did worse than structured analysis. More practice and longer training went with larger effects [Scott2004 via Birdi2016]; another meta-analysis, of 34 controlled studies, found larger effects for adults and none of length [Ma2006 via Birdi2016]. Domain-specific instruction moved real products: explicit creativity and imagery instruction raised elementary pupils' writing quality (0.70) [Graham2012, abstract], and a meta-analysis of creative-writing interventions in secondary school found 0.88 on writing quality, with high variation [tenPeze2024]; studying model texts gave small gains (0.25) [GrahamPerin2007].

Instructing people to construct or restate the problem before solving: in a randomised study of 65 three-person student teams, instructed teams' solutions were only marginally more original (p = .078 as reported, apparently one-tailed; eta squared .03) and no better in quality, though the abstract says they "generated more original ideas" [ReiterPalmonMurugavel2018]. An earlier study of 195 undergraduates, with allocation not stated in its abstract, reports that problem-construction ability predicted solution quality and originality and does not report the effect of the instructions; its authors later cite it as showing one [ReiterPalmon1997, abstract; ReiterPalmonMurugavel2018]. Sixty-eight business people randomly assigned to a creative problem-solving course improved on measures of problem finding on a task like the training's [Fontenot1993, abstract].

*Imitation.* Of 30 undergraduates without drawing training, in three groups over three sessions of about 90 minutes, the 10 who first copied an artist's abstract drawings and then drew their own improved more from pre-test, as rated by two professional artists blind to group, than the 10 who drew their own throughout; the raters differed in level, and the third group was excluded from the creativity analysis [IshibashiOkada2004]. How groups were allocated was not stated. No controlled test of classical imitation exercises in writing was found by these searches [Twomey2003].

*In scholarship.* The Carnegie Initiative on the Doctorate, which studied doctoral programmes in mathematics, English, history and three other fields, says of graduate faculty in general that learning to ask good questions is "often more hoped for and assumed than designed into instruction" [Walker2008]. Its research director notes, of education doctorates, that research problems are sometimes simply assigned, and suggests learning what makes a good question by seeing and evaluating examples, as in journal clubs [Golde2007]. Professional artists interviewed in one study set themselves challenges and rules to break routine [ChemiJensen2014].

*For Archē.* H7 says ways of making definitions and conjectures are seen and practised. Nothing in this field tests making definitions or conjectures. What it shows is that generic creativity training raises test scores on average more than products, that domain-specific instruction did move products in writing, and that structured analysis did better than open exploration. The one team experiment on problem construction read in full found a marginal effect; a randomised course improved problem finding on a near task. For Q27 the art study suggests a lead: record what the learner does while making (variants tried, hypotheses dropped, examples tested), not only the result. But in that study the behaviour was coded by observers; Archē would need rules to read such records, the records were validated only as a correlate of originality in one cohort, and counts of variants invite gaming (N2). Copying a worked definition-making and then making one's own is the drawing study's design, untested in mathematics. The exercises report found no measured learning for defining and conjecturing at university level (its F17); nothing here contradicts it.

*Transfers to mathematics:* partly. Creativity tests are generic; a conjecture has a truth value that a drawing lacks, which makes some judging easier (is it false?) and some no easier (is it interesting?).

[observation (one small cohort, partly second-hand); meta-analyses of mixed designs, two known only through a secondary account; controlled studies (two randomised, one read in full and one by abstract; one with allocation not stated; one small with allocation not stated); expert testimony; other: art students, children and students in creativity training, business adults, undergraduates, school pupils, doctoral programmes; bears on H7, H18, Q27, Q52; CsikszentmihalyiGetzels1971, Getzels1976, Sawyer, Freeman1994, Scott2004, Ma2006, Birdi2016, Graham2012, tenPeze2024, GrahamPerin2007, ReiterPalmonMurugavel2018, ReiterPalmon1997, Fontenot1993, IshibashiOkada2004, Twomey2003, Walker2008, Golde2007, ChemiJensen2014]

### C. The person in the room

#### N8. In one architecture school critics did less diagnostic work than they said, and students performed understanding; tutors and master-class students describe demonstration as valuable; in one discussion approach talk rose far more than comprehension

*The crit.* In a year-long ethnography of one UK architecture school, critics who all described their role as supportive dialogue were observed generally judging and directing, hardest on the weakest students; 3 of 9 supported very weak students with diagnostic questions and remedies, mostly academics who had studied how students learn. Students often agreed with critics without understanding them; they said the judgmental formality of the jury pushed them to "be seen" to understand; only the most acculturated had a reflective dialogue [Webster2007]. In interviews at three UK institutions, design students said they were often too anxious during their own crit to hear or remember what was said, and were dropped into crits without training in giving or using feedback; the big crit's one cited benefit was seeing the whole group's work [Blair2006]. Elsewhere, in nine crits of three students in one master's studio, tutors' talk went with evaluation, reformulation and synthesis, and the authors describe tutors as leading the questioning [MilovanovicGero2020]: not every studio fits the Webster picture. Shulman counts public performance and some emotional risk as necessary to a signature pedagogy, with anxiety managed so it does not paralyse [Shulman2005].

*The master class and the tutorial.* Conservatoire students rated it very useful when the master performed to demonstrate (mean 4.32 of 5), almost as useful when they could ask questions (4.27), and agreed most strongly (4.73) that the master should feel free to address interpretation and performance communication; some said peers stayed away because they did not see they could learn from others' performances [Creech2009]. Twenty Oxford tutors described tutorials in four ways; in one, the tutor demonstrates how a member of the discipline would approach a topic. A tutor from the Mathematical and Physical Sciences division (discipline not stated) described showing an experienced practitioner's strategies and not being frightened by a first failure; a Life and Environmental Sciences tutor described answering students' own unseen questions "cold" so they see how [AshwinTutors]. These are tutors' own accounts, not observations. Twenty-eight Oxford undergraduates held four nested conceptions of the tutorial, from "the tutor explains what I don't know" to a joint exchange; the study measured no learning [Ashwin2005].

*Discussion.* A meta-analysis of nine approaches to classroom discussion of texts (42 studies, mostly grades 4 to 6) found that several raised both student talk and comprehension. In one approach, in single-group designs, the amount of talk rose by about four standard deviations while most comprehension measures rose by under half of one, though critical thinking and reasoning rose by about two and a half; the authors conclude that "increasing talk is not enough; rather, a particular kind of talk is necessary". Effects shrank sharply in designs with comparison groups and on standardised tests, and about 70% of studies were by an approach's own developers [Murphy2009].

*For Archē.* The report on R lists ten jobs a teacher or partner does. In the one school where actions were set against claims, critics did the judging job far more than the diagnostic-questioning job, and students hid not understanding behind agreement, under a public, judged ritual that Archē does not have. For H22 this is an illustration, not the main evidence: that self-report and assent are weak evidence rests on the report on field G. For P3: tutors describe demonstrating how an expert approaches a problem, including false starts, and a written expert think-aloud can keep that modelling; it loses the live part, answering the learner's own unseen questions, and students rated question-and-answer sessions almost as highly as demonstration (4.27 against 4.32). The diagnostic questioning few critics did is a job a library written in advance would lack; whether it improves learning was not measured here, and the report on field C found the Moscow teachers place the substance there.

*Transfers to mathematics:* partly. The tutors quoted include one from a science division that contains mathematics; the rest are designers, musicians, historians and school pupils. These are mostly descriptions of practice, not tests of it.

[observation (ethnography; interviews; protocol analysis; questionnaire; phenomenographic interviews), meta-analysis of mixed designs, expert testimony; other: architecture and design students and critics, conservatoire students, Oxford tutors, undergraduates, school pupils; bears on H19, H22, P3, Q90; Webster2007, Blair2006, MilovanovicGero2020, Shulman2005, Creech2009, AshwinTutors, Ashwin2005, Murphy2009]

#### N9. Formation in these fields takes many years, with a teacher, supervisor or partner involved; nothing measured how self-taught adults form

*Length.* US research doctorates in the humanities and arts took a median 9.7 years from starting graduate school in 2024 (11.3 from the bachelor's, 6.8 from starting the doctoral programme), against 6.1, 7.0 and 5.3 in mathematics and statistics; the humanities were slower in every year shown since 1974, with a caveat that field codes changed in 2021 [NSF2025]. How much of that time is supervised was not measured; in English doctorates the months of reading for the examination can leave students to "disappear from the department" [Golde2007]. A review puts the development of writing skill at more than two decades, counted from childhood, and says most college-educated writers stop short of professional level [Kellogg2008]. An architecture student may take part in 250 to 350 crits over four or five years (an estimate known second-hand) [Goldschmidt via TessierAubryBoyer]. The claim that composers need about ten years before a first masterwork was found only as a search snippet [Hayes1989].

*Self-taught adults.* No study measured how adults who teach themselves an art, a craft of writing or a humanities discipline progress over years; one search for independent scholars found only an opinion piece on their barriers. The nearest sources are descriptive. Ten women painters, studied for their self-directed learning, described it as part of daily life, organised under "influential people, developing vision, and problem solving" [Avril1985, abstract]. Online amateur writers, most of them adults, talked through early ideas privately with small trusted groups and sent drafts to trusted readers; they met those partners through public comments, social events and reaching out, which was "never easy or guaranteed" [ChengFrens2022]. In fan-fiction communities, an ethnography described public reviews (about a third shallow praise, over half with targeted feedback) as mentoring spread across many readers [Evans2017]. Across about a million authors on one site, accumulated reviews predicted a gain in vocabulary range that was significant but explained almost no variance, and each review predicted a slight decrease on the next chapter; the authors read this as support for reviewing, note that their automatic measure is noisy, and find that receiving about 650 reviews predicted the same gain as one year of maturing, which itself barely registered [Frens2018].

*Supervision and a precedent.* Doctoral supervisors' concepts of their role (managing the project, bringing the student into the discipline, developing critical thinking, emancipation, relationship) were drawn from the literature and refined through interviews with 12 supervisors; no outcomes were measured [Lee2008]. In English doctoral programmes, a reading list negotiated around the student's interests is read for months and examined orally, and the standards of that examination vary widely [Golde2007]. Franklin describes an exercise he designed after his father's criticism of his writing: take short notes on each sentence of a model essay, wait some days, rewrite it without the book, compare with the original and correct; he also shuffled the notes and restored their order [Franklin].

*For Archē.* H13 (a subject lived with for years) matches how long these fields take, but these are programmes with courses, examinations and an end, and the times measure institutions, not growth of understanding. No field found here forms people alone: every formation involved a teacher, supervisor or partner at some point (how much of the time was measured nowhere), which agrees with the report on R. H24 imagines learners with matching profiles finding each other and talking off the platform; amateur writers did find trusted partners through public contact, with difficulty, which is weakly consistent with it; mass public reviewing, a different thing, predicted little on a crude measure. Franklin's exercise is a precedent for field A's delayed proof reconstruction and for the exercises report's proof-ordering items; comparing one's reconstruction with the stored proof is self-judging, so as evidence it stays weak (Q90), and a different valid reconstruction would not match the stored one.

*Transfers to mathematics:* partly. Times to degree measure credentialing; the amateur-writing data are mostly about adolescents and an automatic measure of text.

[observation (national census; ethnography; large-scale correlational study; interviews), expert testimony; other: US doctorate recipients, self-directed amateur writers (adolescents and adults), self-directed women painters, doctoral supervisors, one self-taught writer; bears on H13, H19, H24, Q90; NSF2025, Golde2007, Kellogg2008, TessierAubryBoyer, Hayes1989, Avril1985, ChengFrens2022, Evans2017, Frens2018, Lee2008, Franklin]

## 3. What applies to mathematics and what does not

**Applies.**

- *Reliability is not validity* (N1). General to all judging; it bears on any judge Archē uses for proofs, explanations or learners' definitions.

**Applies in part.**

- *Adversarial testing of judges* (N2). The method carries over, and proofs allow a stronger test than essays because a planted flaw is a known error; but a challenge set covers only the flaws its writers imagine.
- *Peers as judges* (N3). Only if H24's deferral is lifted; peer judging of proofs passed many flawed drafts in mathematics.
- *Judging others' work as practice* (N4). One small randomised study, of lab reports; undergraduates judge flawed proofs poorly, and evaluating is not necessarily matched by producing.
- *Naming single-document moves* (N5). One non-randomised study of reading moves on documents; proof-reading moves may sort differently.
- *Practising by producing* (N6). School writing; it agrees with field A. There is a tension with N5, which names moves explicitly: naming may help reading moves while practice of a technique still needs production.
- *Problem finding* (N7). Whether a conjecture is true can sometimes be checked, by a counterexample or a proof, which art lacks; whether it is interesting cannot, and that is where the creative fields' expert panels apply, needing experts Archē does not have in a sitting.
- *The person in the room* (N8). What tutors describe demonstrating can be written; what critics failed to do (diagnose) is hard in any field.
- *Public performance* (N8). The public, marked crit has no counterpart if P1 and H24's deferral stand; its one benefit students named, seeing peers' work, does have one (N4); and the interview evidence on its value is mostly negative.

**Does not apply, and why.**

- *Taste and style.* Much of what the crit, the workshop and the master class teach is a field's taste, for which the expert panel is the standard. In mathematics validity has a standard more independent of the panel, though mathematicians differ at the margin (the scouting report records 109 research-active mathematicians disagreeing on one calculus proof, abstract only); taste enters in what is worth proving and how to explain it (H1's "illuminates"), so the panel model of quality applies to explanations and to the choice of conjectures more than to correctness.
- *Credentialed formation times* (N9). Years to a doctorate include teaching, funding and labour-market effects; they measure the institution, not the growth of understanding.

## 4. The case study's questions

The case study routes only Q27 to field N. The merge check noted that judging written proofs (Q93, Q160) and technique-versus-repertoire questions (Q18, Q67) are close to how essays and creative work are judged and taught; they are answered here too, with Q52 and Q90, which the field also touches.

| Question | Verdict | Evidence and what it suggests |
|---|---|---|
| **Q27** (making moves as units; practised without judging free text) | Answers in part | Named reading moves on one document were measured mostly by fixed-response items after teacher-supported practice, with gains (N5); this does not test judge-free practice, nor making moves. Process might be recorded without judging the product (N7), but needs rules to read, was validated only as a correlate in one cohort, and invites gaming. Judging others' attempts may teach making (N4). Consistent with option (c), with its drawback (recognition in place of production) unremoved; does not settle whether making moves are units of the same kind as proving techniques (an owner ruling). |
| **Q93** (who judges a written answer; blocks the design) | Answers in part | No judge of open work validated for errors in the generous direction was found by these searches; agreement is not correctness (N1); one machine scorer was fooled upward and its developers kept human readers beside it (N2); averages of four or more trained peers using rubrics matched an instructor in one study, and paired comparison raised peer-teacher agreement in one non-randomised comparison (N3). In a judging exercise, the location of a planted flaw can be keyed, but a free-text fix goes to whatever Q93 decides (N4). Bears on options (a), (b) and (d); does not say who should judge proofs. |
| **Q160** (which way a judge should err, and how its error is measured) | Answers in part | Supports option (c), with authors trying to fool the judge and recording predictions, held out from its tuning and renewed (N2). Language-model graders erred both ways by setting, so the measured rate belongs to one configuration (N2). In one small retrospective comparison, peers told their marking would be scored marked higher than peers not told (N3). Reliability figures must not stand in for error rates (N1); self-agreement is the judging-proofs report's F5. |
| **Q18** (which moves get a technique unit; blocks the design) | Bears weakly | Single-document reading moves responded to explicit teaching in one study; relational moves showed no detectable gain, under weak delivery (N5). Practise techniques by producing with them (N6). No rule for which moves get units. |
| **Q67** (repeats, non-instances, spacing in technique practice) | Bears weakly | Practise by producing with the technique (N6). Nothing on numbers of repeats, non-instances or spacing. |
| Q52 (which results to find for oneself, and what counts as found) | Bears weakly | Problem finding went with originality and, by second-hand accounts that name other factors, later careers in one art cohort (N7). Finding known results is a presented-problem task that field N barely covers. |
| Q90 (may self-assessment move a profile entry) | Bears weakly | No study here measured how accurate self-assessment is; one source notes it has been criticised as inaccurate (Yan2022, citing others). Novices consistent with each other yet far from experts (N1) and assent without understanding (N8) are consistent with option (b). Self-assessment as practice, which helped performance (N4), is a separate use Q90 does not ask about. |
| Q129 and the other H7 questions | Does not bear | |

## 5. What the evidence says about each hypothesis

| Hypothesis | Verdict from field N | Findings |
|---|---|---|
| H3 (techniques understood like theorems; "where else" shown) | Sharpened: naming single-document reading moves had gains in one non-randomised study, and no gain was detected on relational moves under weak delivery; nothing tests showing "where else"; practise techniques by producing, not naming | N5, N6 |
| H7 (making definitions and conjectures seen and practised) | Touched: generic creativity training moved tests; domain-specific instruction moved products in writing; named reading moves had gains in one study (N5); nothing on making definitions or conjectures | N7, N5 |
| H13 (no courses; a subject lived with for years) | Touched on duration only: these fields form people over many years, but in programmes with courses and endpoints; neither supports nor tests "no courses" | N9 |
| H18 (finding theorems for oneself) | Touched: problem finding is observable and went with originality in one cohort; field N barely covers finding known results | N7 |
| H19 (hours spent in Archē, learner chooses) | Weakly against the solitary reading of H19: every formation found involved a teacher, supervisor or partner at some point; nothing on the interface or on learner choice | N9, N8 |
| H20 (the system checks a typed proof) | Sharpened, checking clause only: if the check uses a judge of prose, its error rate must be measured against known answers, adversarially and per configuration, before its verdicts count; nothing on recognising techniques or widening repertoire | N1, N2 |
| H22 (faithful profile with stated confidence) | Sharpened: agreement among judges, and a learner's assent, are weak evidence; a judge's biases pass into a judged profile | N1, N2, N8 |
| H24 (public profiles, learners find each other) | Touched; weakly consistent: amateur writers found trusted partners through public contact, with difficulty; mass public reviewing, a different thing, predicted little | N9 |
| P2 (profile from ordinary work) | Touched: a judge's biases would pass into a profile drawn from judged work | N2 |
| P3 (no live AI in an ordinary sitting) | Sharpened, mostly our inference: prepared model videos (role-played from scripts, or edited real recordings) improved creative products in two randomised studies; judging stored flawed proofs is untested; live answers to a learner's own questions and diagnostic questioning are what a prepared library would lack; Sadler's account presumes a connoisseur alongside, for which a stored key and exemplars are an untested substitute | N4, N8 |
| P5 (one thing of one kind) | Touched: quality is conveyed by criteria together with exemplars (Sadler), so explanations may need exemplars attached | N1 |

Other hypotheses: no evidence from this field. P1 is not touched: the gaming risk of N2 attaches to any judge's verdict, which P1 does not remove.

## 6. What was left out, and follow-ups

**Left out, by scope.** Instrumental technique, deliberate practice and training beside machines (field J). Interleaving of painters' styles (field A).

**Left out for lack of time or access.** Literary scholars' reading moves (only historians were searched); outcome evidence for university seminars; Schön's studio books, Palfreyman's *The Oxford Tutorial*, Clark's *Academic Charisma* and the cognitive-apprenticeship framework of Collins, Brown and Newman; the Carnegie study's survey chapters, which cover mathematics departments; composition teaching in music; the atelier and academy drawing traditions; art-history connoisseurship; language-model scoring of creativity tasks; threshold concepts in doctoral education beyond one biology study; all work not in English (one Spanish translation aside).

**Proposed follow-ups.**

1. *For a prototype:* does judging planted-flaw proofs, with the flaw's location keyed, improve the learner's own proofs more than reading the same proofs? This joins Cho and MacArthur's contrast (judging against reading) to keyed planted flaws, a different intervention whose closest proof-level evidence is one quasi-experiment in the exercises report (N4).
2. *For the judging-proofs question:* a held-out challenge set of flawed proofs written by people or agents rewarded for getting them passed, with predictions recorded, renewed after any tuning (N2).
3. *For field B or C:* are proof-reading moves of the single-proof kind (where each hypothesis is used) and connections of the relational kind (where else this technique works) taught with different success? (N5)
4. *For field B:* how problem finding in mathematics is observed or trained (mathematical problem posing), and whether process records predict anything (N7).
5. *For the second wave:* the Carnegie Initiative's comparison of doctoral formation in mathematics and English, from its survey appendices (N9).

## 7. Sources that matter and could not be read

For the owner to fetch, most important first:

1. Cho and MacArthur (2011), "Learning by reviewing", *Journal of Educational Psychology* 103(1), 73–84: the main randomised evidence of N4 (abstract only).
2. Getzels and Csikszentmihalyi (1976), *The Creative Vision*, and the later reports of the art-student study (Csikszentmihalyi and Getzels 1988, *Creativity and problem finding in art*): the problem-finding study of N7 and its follow-up interval.
3. Scott, Leritz and Mumford (2004), *Creativity Research Journal* 16(4): the training meta-analysis of N6 and N7 (known only through Birdi).
4. Nokes, Dole and Hacker (2007), a classroom study teaching historians' heuristics including corroboration, cited by Reisman (N5; not read).
5. Walker, Golde and colleagues (2008), *The Formation of Scholars*, chapters 4 to 6 and survey appendices, which include mathematics departments.
6. Verhavert and colleagues (2019), meta-analysis of comparative-judgement reliability (abstract only).
7. Wineburg (1991b), "Historical problem solving", *Journal of Educational Psychology* 83(1): the methods of the expert-novice study (distinct from the paper keyed Wineburg1991).
8. Jonsson and Svingby (2007), the review of rubric reliability, and Lundstrom and Baker (2009) (both abstract only).

## 8. Objections and answers

Five attacking agents (A1 to A5), none of which wrote the draft, were each assigned findings and sections: A1 N1 and N3; A2 N2 and section 3; A3 N4 and N6; A4 N5 and N7; A5 N8, N9 and the summary. Each had to give a verdict on every assigned finding; all did (none "stands" unchanged: N2, N4 and N9 "stand with corrections", the rest "overstated"). They raised 91 objections. Each is answered below; "accepted" means the body was corrected as stated. A separate agent then checked every answer against the body: 80 corrections were complete; 9 were incomplete (mostly the summary or a label lagging the body) and 2 had introduced a new error (a misreading of one questionnaire item, and the source count). All 11 were then fixed, along with mismatched hypothesis tags it found between labels, rows and summary.

### A1 (N1, N3)

| # | Objection | Answer |
|---|---|---|
| A1-1 | The report's own numbers (.71 stories, .22 poems, .29 designs on five items) do not order domains by codification; the authors explain stories against poems by familiarity. | Accepted and corrected. "The more codified the field" is removed as a finding; the authors' explanations are reported as theirs, untested. |
| A1-2 | Selective reporting: on relevance and effectiveness, novices correlated .79 with engineers; across scales .16 to .79. | Accepted and corrected. The range is reported, with the imprecision of five designs. |
| A1-3 | The repository holds mathematics evidence against the prediction (peer CJ of calculus explanations .77, novices .64; field B .85; Kimbell's mathematics studies "operating as intended"). | Accepted and corrected. The prediction is deleted and this evidence added to "For Archē". |
| A1-4 | Novices agreed only when 106 were pooled; per rater about .12; authors say they did not agree at a suitable level. | Accepted and corrected. |
| A1-5 | The authors present .71 as a reason for caution; ten-novice panels averaged .56. | Accepted and corrected. |
| A1-6 | The source's .804 for ten experts is internally inconsistent with .832. | Accepted and corrected; .832 is used, .804 noted. |
| A1-7 | "Completely worthless" is not verbatim, and Bramley's caveat is omitted. | Accepted and corrected. |
| A1-8 | "Not evidence" overstates: reliability is necessary but not sufficient; no N1 source tests a judge agreeing with itself; expert readers are themselves agreement. | Accepted and corrected. Self-agreement now cited to the judging-proofs report's F5; expert readers named as the reference only where no checkable answer exists. |
| A1-9 | "Ranking pairs caught the failures the rubric passed" is wrong: different essays, a different cohort, fail line set by the teacher, authors say the methods cannot be compared, SSR .63. | Accepted and corrected in N3, the summary and the Q93 row. |
| A1-10 | Steverding: the paired analysis shows the unscored group significantly harsh; students were postgraduates; full text read; peer-examiner r > .85; selection bias warning. | Accepted and corrected, including the label in section 9. |
| A1-11 | Cho, Schunn and Wilson's peers used rubrics; "708 students", not undergraduates; the Q93 row misattributes. | Accepted and corrected. |
| A1-12 | Li2016's moderators that lower agreement describe an online platform; F7's peer CJ figure in mathematics is omitted. | Accepted and corrected. |
| A1-13 | N1 and N3 sharpen H20 rather than go against it; N3 does not bear on H20. | Accepted and corrected in the summary and section 5. |
| A1-14 | "Depended on its incentive" is causal language on 9 against 9; self-agreement is not tested. | Accepted and corrected in the Q160 row. |
| A1-15 | N3 says nothing on H24 matching; Sadler calls for descriptions together with exemplars, not instead. | Accepted and corrected: N3 removed from the H24 row, P5 row reworded and P5 added to N1's label. |

### A2 (N2, section 3)

| # | Objection | Answer |
|---|---|---|
| A2-1 | Kundu and Barbosa found models scoring lower than humans; only Mathew reports the short-higher pattern; "fooled upward" holds only for e-rater. | Accepted and corrected in N2's title, body and summary. |
| A2-2 | That learners will write to a judge is stated as observed fact; the challengers were told the features; Powers says fooling was not easy; Perelman's claim is argument. | Accepted and corrected: marked as our inference with its basis; Perelman graded as expert testimony; "backfired" added. |
| A2-3 | P1 does not remove a judge's verdict; N2 does not bear on P1. | Accepted and corrected: P1 removed from N2; the risk moved to H22 and P2. |
| A2-4 | The postscript (patched filters), the limitations and "not ready to go it alone" are omitted; the seeded set is not new. | Accepted and corrected: limits added to "For Archē" and the Q93 row; section 3 moves the method to "applies in part"; the idea is credited as a refinement. |
| A2-5 | H20 does not claim an unmeasured prose judge; the verdict should be "sharpened", checking clause only. | Accepted and corrected. |
| A2-6 | "Came true" counts direction only; sizes of discrepancy and downward misses omitted. | Accepted and corrected. |
| A2-7 | Section 3 files under "applies" findings whose own transfer lines say "partly"; N5/N6 tension unstated; N3 missing. | Accepted and corrected. |
| A2-8 | Using P1 and H24 as settled to exclude public performance is circular; seeing peers' work has a counterpart; the evidence is mostly negative interviews. | Accepted and corrected. |
| A2-9 | Validity standards differ at the margin among mathematicians; truth of a conjecture can only sometimes be checked; panels need experts Archē lacks. | Accepted and corrected. |
| A2-10 | "No judge ... is validated" should read "not found by these searches". | Accepted and corrected. |
| A2-11 | N2's tags H25, P3 and P1 are unjustified. | Accepted and corrected: tags now Q160, Q93, H20, H22, P2. |
| A2-12 | Second-hand sources lack section 9 rows; groups not named; d = 0.60. | Accepted and corrected. |
| A2-13 | The challengers were mostly undergraduates, not experts. | Accepted and corrected. |
| A2-14 | LiH2025 compares with human raters, not teachers; within-study variation and rubric conditions omitted. | Accepted and corrected; "per configuration" added. |
| A2-15 | "Paragraph" and "paragraphs" repeated 37 times disagree. | Accepted and corrected: "a short response repeated 37 times". |

### A3 (N4, N6)

| # | Objection | Answer |
|---|---|---|
| A3-1 | The meta-analytic "beat no feedback" includes Cho and MacArthur; the teacher comparison is non-significant and wide. | Accepted and corrected. |
| A3-2 | Groenendijk did not confirm model similarity; matching is not a finding. | Accepted and corrected: N4 reports both; the idea is reworded. |
| A3-3 | Comment types are a within-group correlation; a free-text fix needs a judge. | Accepted and corrected: flaw location keyed, the fix unscored practice or routed to Q93. |
| A3-4 | Planted-flaw proofs are not the Cho and MacArthur design. | Accepted and corrected in N4 and follow-up 1. |
| A3-5 | Sadler's mechanism presumes a connoisseur. | Accepted and corrected: the clause is quoted and its consequence stated. |
| A3-6 | Yan2022: self-assessment worked as well as peer; g = 0.29 in controlled designs. | Accepted and corrected. |
| A3-7 | Braaksma's allocation was semi-random, three classes per arm, student-level analysis; effects small. | Accepted and corrected. |
| A3-8 | Groenendijk's dose was one lesson per domain; chapter 4 used volunteers. | Accepted and corrected. |
| A3-9 | Braaksma failed to reproduce Couzijn's main effect and names a pacing confound. | Accepted and corrected. |
| A3-10 | Summary item 4 attributes F7 to "the case-study reports". | Accepted and corrected. |
| A3-11 | Huisman2018 label omits pp. 957 and 964. | Accepted and corrected. |
| A3-12 | Grammar was the control in nearly every comparison; the two numbers are one contrast from both sides. | Accepted and corrected in N6's title, body and summary. |
| A3-13 | Sentence combining is itself a drill apart from compositions; "inside proofs" does not follow; field A recommends drills beside proofs. | Accepted and corrected. |
| A3-14 | Text-structure instruction (0.59) and transcription (0.55) helped; Scott's componential moderator favours parts. | Accepted and corrected. |
| A3-15 | "Never better" overstates cluster means. | Accepted and corrected. |
| A3-16 | "Medium" confidence is generous. | Accepted and corrected: low to medium, design mix stated. |
| A3-17 | N6 does not bear on Q67's questions. | Accepted and corrected: Q67 "bears weakly", kept in N6's tag only as "Q67 (weakly)", and removed from section 1.1. |
| A3-18 | Nothing here measures self-assessment accuracy; "supports option (b)" is not earned. | Accepted and corrected: Q90 "bears weakly", Yan's line cited. |
| A3-19 | The P3 row presents inferences as findings; scripted videos are the real support. | Accepted and corrected. |
| A3-20 | N4 does not bear on H20. | Accepted and corrected: H20 removed; P3, Q93 lead. |

### A4 (N5, N7)

| # | Objection | Answer |
|---|---|---|
| A4-1 | The relational null cannot be separated from weak delivery; the author leaves it unanswered. | Accepted and corrected in N5, the summary and section 5. |
| A4-2 | The split rests on significant against not significant, with no interaction test and no subscale effect sizes. | Accepted and corrected. |
| A4-3 | Nokes, Dole and Hacker (2007), named by Reisman, taught corroboration and was not read. | Accepted and corrected: named in N5 and section 7. |
| A4-4 | The author does not concede optimistic p-values; that is our reading. | Accepted and corrected. |
| A4-5 | Reisman measured after teacher-supported practice; it does not show judge-free practice; "read off what the proof used" is a making move. | Accepted and corrected in N5 and the Q27 row. |
| A4-6 | A null on teaching strategies cannot be "against" H3's display of connections. | Accepted and corrected: H3 "sharpened"; the summary line removed. |
| A4-7 | Q18 gets no rule from one study; N6 omitted from the row. | Accepted and corrected: "bears weakly", N5 and N6 cited. |
| A4-8 | Writing-strategy effects were judged free text and varied widely; summary said "without". | Accepted and corrected. |
| A4-9 | "Two students knew more than one historian"; section 7's Wineburg entry is a different paper. | Accepted and corrected. |
| A4-10 | Domain-specific instruction moved products (0.70, 0.88); Scott's contrast is across studies. | Accepted and corrected in N7's title, body and summary. |
| A4-11 | RP1997's abstract states no allocation and no instruction result; its authors later cite it as positive; label miscounts randomised studies. | Accepted and corrected. |
| A4-12 | Process was coded by observers; counts need rules and invite gaming. | Accepted and corrected in N7 and the Q27 row. |
| A4-13 | Scott's structured-analysis and length findings omitted. | Accepted and corrected. |
| A4-14 | Fontenot's positive randomised result omitted from "For Archē". | Accepted and corrected. |
| A4-15 | The 1971 paper is not the first report; 27 of 31 traced. | Accepted and corrected. |
| A4-16 | The copying result is 10 against 10, change scores, about 90-minute sessions. | Accepted and corrected. |
| A4-17 | Q52 concerns finding known results; career claim second-hand with other factors; Golde writes of education doctorates and suggests a method. | Accepted and corrected. |
| A4-18 | H7 "supported in part" overstates; cross-references inconsistent. | Accepted and corrected: H7 "touched"; N4 and N5 rows and tags made to agree. |
| A4-19 | Walker's statement is general, not about the six fields. | Accepted and corrected. |

### A5 (N8, N9, summary)

| # | Objection | Answer |
|---|---|---|
| A5-1 | Only Webster compares claims with actions; tutorial and discussion contradict no one's claim; confidence too high. | Accepted and corrected: title narrowed, confidence low. |
| A5-2 | Murphy measured classroom talk, not evidence of understanding; talk indices understated gains; the 4 SD is one approach; Figure 2 conflicts with "in every case". | Accepted and corrected: Murphy no longer supports "fluent talk is weak evidence"; the sentence on talk-based measures is removed rather than reported with its internal conflict. |
| A5-3 | Tutors described, not seen; the "cold" demonstration is live; question-and-answer rated nearly as highly. | Accepted and corrected. |
| A5-4 | The tutor's division, not discipline, is known. | Accepted and corrected. |
| A5-5 | Milovanovic and Gero describe tutors leading questioning, which cuts the other way. | Accepted and corrected. |
| A5-6 | Webster's assent arose under a public ritual Archē lacks. | Accepted and corrected: H22 rests on field G; Webster is an illustration. |
| A5-7 | 9.7 years is under a decade; 6.8 against 5.3 omitted; supervision not measured; Kellogg counts from childhood. | Accepted and corrected. |
| A5-8 | Cheng and Frens show partners found through public contact, H24's mechanism; the evidence does not go against H24. | Accepted and corrected: H24 "touched; weakly consistent". |
| A5-9 | Frens's authors read the result as positive; noisy measure; a year of maturing also barely registered. | Accepted and corrected. |
| A5-10 | H13's duration evidence comes from programmes with courses and endpoints. | Accepted and corrected. |
| A5-11 | The H19 row gives no direction and says nothing on the interface. | Accepted and corrected: "weakly against the solitary reading". |
| A5-12 | The summary's "against" paragraph and section 5 disagree. | Accepted and corrected. |
| A5-13 | Novices' high agreement is an artefact of 106 raters; per rater they agreed less; .29 is psychology students. | Accepted and corrected (as A1-4). |
| A5-14 | Summary item 5 should say "mostly". | Accepted and corrected. |
| A5-15 | Summary item 6 "never" overstates. | Accepted and corrected. |
| A5-16 | The source counts in "What was done" are wrong. | Accepted and corrected from a count of section 9. |
| A5-17 | Franklin's drill is already in field A and the exercises report, and its comparison is self-judging. | Accepted and corrected: recast as a precedent with that limit. |
| A5-18 | The seeded set is already proposed; only adversarial authorship is new. | Accepted and corrected. |
| A5-19 | Braaksma's learners watched weak and good models side by side. | Accepted and corrected. |
| A5-20 | Tags H20, H24 (N8) and H17 (N9) have no supporting sentence. | Accepted and corrected: removed. |
| A5-21 | Avril's abstract does not say the painters lacked training; "influential people" is a heading. | Accepted and corrected. |
| A5-22 | Evans2017 label omits the results section used. | Accepted and corrected. |

## 9. Sources and how each was read

| Key | Source | How read |
|---|---|---|
| Ashwin2005 | Ashwin, P. (2005). Variation in students' experiences of the 'Oxford Tutorial'. *Higher Education* 50(4), 631–644. Author's manuscript, Lancaster EPrints 27328. | read in full (main text) |
| AshwinTutors | Ashwin, P. Variation in academics' accounts of tutorials. Author's manuscript, Lancaster EPrints 27326 (venue not verified). | read in part (abstract, introduction, categories 1–3) |
| Avril1985 | Avril, S. A. (1985). Self directed learning of ten women painters. MA thesis, University of Victoria. | abstract only |
| Baer2004 | Baer, J., Kaufman, J. C. & Gentile, C. A. (2004). Extension of the consensual assessment technique to nonparallel creative products. *Creativity Research Journal* 16(1), 113–117. | read in full |
| Bennett2017 | Bennett, S. (2017). Evaluating the effectiveness of Live Peer Assessment as a vehicle for the development of higher order practice in computer science education. PhD thesis, University of Hertfordshire. | read in part (abstract; cohort tables by search) |
| Birdi2016 | Birdi, K. (2016). Creativity training. In Sparrow et al. (eds), *Human Resource Management, Innovation and Performance*, Palgrave, 298–312 (submitted version, White Rose eprints 97334). | read in part (pp. 9–11) |
| Blair2006 | Blair, B. (2006). Perception, interpretation, impact: the learning value of formative feedback through the design studio critique. EdD thesis, Institute of Education, University of London (UCL Discovery 10019831). | read in part (abstract, methods, chapters 5–7 in part) |
| Bramley2015 | Bramley, T. (2015). Investigating the reliability of Adaptive Comparative Judgment. Cambridge Assessment Research Report. | read in full (main text) |
| BramleyVitello2019 | Bramley, T. & Vitello, S. (2019). The effect of adaptivity on the reliability coefficient in adaptive comparative judgement. *Assessment in Education* 26(1), 43–58; and their 2017 conference abstract. | abstract only (both) |
| Braaksma2002 | Braaksma, M. (2002). Observational learning in argumentative writing. PhD thesis, University of Amsterdam. | read in part (chapter 3 participants; chapter 6; checked further by an attacker) |
| Bridgeman2012 | Bridgeman, B., Trapani, C. & Attali, Y. (2012), on human and machine essay scores by group, as cited by Perelman. | known only from another source's account (Perelman2020) |
| Brookhart2018 | Brookhart, S. M. (2018). Appropriate criteria: key to effective rubrics. *Frontiers in Education* 3, 22. | read in part (abstract, introduction, results discussion, conclusions) |
| Cahill2018 | Cahill, A., Chodorow, M. & Flor, M. (2018), on a detector of generated essays (the BABEL advisory), as cited by Perelman. | known only from another source's account (Perelman2020) |
| ChemiJensen2014 | Chemi, T. & Jensen, J. B. (2014). How do artists learn and what can educators learn from them? *Akademisk Kvarter* 9. | read in part (abstract, method, one section) |
| ChengFrens2022 | Cheng, R. & Frens, J. (2022). Feedback exchange and online affinity: a case study of online fanfiction writers. *Proc. ACM HCI* 6 (CSCW2), 402. | read in part (abstract, method, sections 4.1 and 4.2) |
| ChoMacArthur2011 | Cho, K. & MacArthur, C. (2011). Learning by reviewing. *Journal of Educational Psychology* 103(1), 73–84. | abstract only; effect size known only from Huisman2019 |
| ChoSchunnWilson2006 | Cho, K., Schunn, C. D. & Wilson, R. W. (2006). Validity and reliability of scaffolded peer assessment of writing. *Journal of Educational Psychology* 98(4), 891–901. | abstract only |
| Creech2009 | Creech, A., Gaunt, H., Hallam, S. & Robertson, L. (2009). Conservatoire students' perceptions of master classes. *British Journal of Music Education* 26(3). | read in part (abstract, background, results, tables) |
| CsikszentmihalyiGetzels1971 | Csikszentmihalyi, M. & Getzels, J. W. (1971). Discovery-oriented behavior and the originality of creative products: a study with artists. *Journal of Personality and Social Psychology* 19(1), 47–52 (2014 Springer reprint). | read in part (abstract and first two pages) |
| Evans2017 | Evans, S., Davis, K., Evans, A. et al. (2017). More than peer production: fanfiction communities as sites of distributed mentoring. CSCW 2017. | read in part (abstract, theory, methods, results on story reviews including Table 1) |
| Fontenot1993 | Fontenot, N. A. (1993). Effects of training in creativity and creative problem finding upon business people. *Journal of Social Psychology* 133. | abstract only |
| Franklin | Franklin, B. *Autobiography*, section eight (Wikisource). | read in full (that section) |
| Freeman1994 | Freeman, M. (1994). *Finding the Muse*. Cambridge University Press; appendix "The Artists Project". | abstract only (publisher's summary) |
| Frens2018 | Frens, J., Davis, R., Lee, J., Zhang, D. & Aragon, C. (2018). Reviews matter: how distributed mentoring predicts lexical diversity on Fanfiction.net. arXiv:1809.10268. | read in full |
| Getzels1976 | Getzels, J. W. & Csikszentmihalyi, M. (1976). *The Creative Vision*. Wiley. | known only from another source's account (Sawyer) |
| Golde2007 | Golde, C. M. (2007). Signature pedagogies in doctoral education. *Educational Researcher* 36(6), 344–351. | read in full |
| Goldschmidt | Goldschmidt, G. et al. (2010), on the number of crits in architecture education. | known only from another source's account (TessierAubryBoyer) |
| Graham2012 | Graham, S., McKeown, D., Kiuhara, S. & Harris, K. R. (2012). A meta-analysis of writing instruction for students in the elementary grades. *Journal of Educational Psychology* 104(4). | abstract only |
| GrahamPerin2007 | Graham, S. & Perin, D. (2007). A meta-analysis of writing instruction for adolescent students. *Journal of Educational Psychology* 99(3), 445–476. | read in part (abstract, inclusion criteria, Tables 1, 3, 4 and 5, results pp. 461–464, discussion p. 466) |
| Groenendijk2012 | Groenendijk, T. (2012). *Learning to be creative: the effects of observational learning on students' design products and processes*. PhD thesis, University of Amsterdam. Chapter 3 is an adapted version of Groenendijk, Janssen, Rijlaarsdam & van den Bergh (2013), *British Journal of Educational Psychology* 83; chapter 4 an adapted version of the paper in *Learning and Instruction* 28 (2013). The published versions were not read. | read in part (chapters 3 and 4) |
| Hayes1989 | Hayes, J. R. (1989). *The Complete Problem Solver*, 2nd ed. Erlbaum. | search snippet only |
| Huisman2018 | Huisman, B., Saab, N., van Driel, J. & van den Broek, P. (2018). Peer feedback on academic writing: undergraduate students' peer feedback role, peer feedback perceptions and essay performance. *Assessment & Evaluation in Higher Education* 43(6). | read in part (pp. 957–964) |
| Huisman2019 | Huisman, B., Saab, N., van den Broek, P. & van Driel, J. (2019). The impact of formative peer feedback on higher education students' academic writing: a meta-analysis. *AEHE* 44(6), 863–880. | read in part (introduction, Table 1, results, discussion) |
| IshibashiOkada2004 | Ishibashi, K. & Okada, T. (2004). How copying artwork affects students' artistic creativity. *Proceedings of the 26th Annual Conference of the Cognitive Science Society*. | read in part (abstract, method, creativity result) |
| JonssonSvingby2007 | Jonsson, A. & Svingby, G. (2007). The use of scoring rubrics: reliability, validity and educational consequences. *Educational Research Review* 2(2), 130–144. | abstract only |
| Kaufman2005 | Kaufman, J. C., Gentile, C. A. & Baer, J. (2005). Do gifted student writers and creative writing experts rate creativity the same way? *Gifted Child Quarterly* 49(3), 260–265. | read in part (abstract, method in part, results) |
| Kaufman2008 | Kaufman, J. C., Baer, J., Cole, J. C. & Sexton, J. D. (2008). A comparison of expert and nonexpert raters using the Consensual Assessment Technique. *Creativity Research Journal* 20(2), 171–178. | read in part (abstract, introduction, method, results, discussion in part) |
| Kaufman2009 | Kaufman, J. C., Baer, J. & Cole, J. C. (2009). Expertise, domains, and the Consensual Assessment Technique. *Journal of Creative Behavior* 43(4). | read in part (abstract, method, results, discussion) |
| Kaufman2013 | Kaufman, J. C., Baer, J., Cropley, D. H., Reiter-Palmon, R. & Sinnett, S. (2013). Furious activity vs. understanding: how much expertise is needed to evaluate creative work? *Psychology of Aesthetics, Creativity, and the Arts* 7(4), 332–340. | read in part (abstract, both studies' method and results, discussion opening) |
| Kellogg2008 | Kellogg, R. T. (2008). Training writing skills: a cognitive developmental perspective. *Journal of Writing Research* 1(1), 1–26. | read in part (abstract, sections 3, 5.3–5.5) |
| Kim2021 | Kim, Y.-S. G., Yang, D., Reyes, M. & Connor, C. M. (2021), meta-analysis of writing instruction in the early grades. *Educational Research Review*. | abstract only |
| Kimbell2022 | Kimbell, R. (2022). Examining the reliability of Adaptive Comparative Judgement (ACJ) as an assessment tool in educational settings. *International Journal of Technology and Design Education* 32, 1515–1529. | read in part (abstract, the challenge, the mathematics and IB results, conclusions) |
| Kinnear2025 | Kinnear, G., Jones, I. & Davies, B. (2025). Comparative judgement as a research tool: a meta-analysis of application and reliability. *Behavior Research Methods* 57, 222. | read in part (abstract, introduction, reliability sections, discussion opening, limitations) |
| KunduBarbosa2024 | Kundu, A. & Barbosa, D. (2024). Are large language models good essay graders? arXiv:2409.13120. | abstract only (one table checked by an attacker) |
| Lee2008 | Lee, A. (2008). How are doctoral students supervised? Concepts of doctoral research supervision. *Studies in Higher Education* 33(3), 267–281. | read in part (abstract, introduction, Table 1, method) |
| Li2016 | Li, H., Xiong, Y., Zang, X. et al. (2016). Peer assessment in the digital age: a meta-analysis comparing peer and teacher ratings. *AEHE* 41(2). | abstract only |
| LiH2025 | Li, H., Chen, C. H., Fan, K. et al. (2025). Agreement between large language models and human raters in essay scoring: a research synthesis. arXiv:2512.14561. | read in part (abstract, introduction, agreement passages) |
| LundstromBaker2009 | Lundstrom, K. & Baker, W. (2009). To give is better than to receive: the benefits of peer review to the reviewer's own writing. *Journal of Second Language Writing* 18(1), 30–43. | abstract only |
| Lundgren2024 | Lundgren, M. (2024). Large language models in student assessment: comparing ChatGPT and human graders. arXiv:2406.16510. | read in part (abstract, introduction, results by search) |
| Ma2006 | Ma, H.-H. (2006). A synthetic analysis of the effectiveness of single components and packages in creativity training programs. *Creativity Research Journal* 18(4). | known only from another source's account (Birdi2016) |
| Mathew2026 | Mathew, J. G., Taher, S., Kundu, A. & Barbosa, D. (2026). LLMs do not grade essays like humans. arXiv:2603.23714. | abstract only |
| MilovanovicGero2020 | Milovanovic, J. & Gero, J. (2020). Modeling design studio pedagogy: a mentored reflective practice. *Proceedings of DESIGN 2020*. | read in full (figures not seen) |
| Murphy2009 | Murphy, P. K., Wilkinson, I. A. G., Soter, A. O., Hennessey, M. N. & Alexander, J. F. (2009). Examining the effects of classroom discussion on students' comprehension of text: a meta-analysis. *Journal of Educational Psychology* 101(3), 740–764. | read in part (abstract, approaches, method summary, Table 2, moderator results, discussion) |
| Nokes2007 | Nokes, J. D., Dole, J. A. & Hacker, D. J. (2007), a classroom intervention teaching historians' heuristics, as described by Reisman. | known only from another source's account (Reisman2012) |
| NSF2025 | National Center for Science and Engineering Statistics (2025). Survey of Earned Doctorates 2024, NSF 25-349, Table 1-12. | read in full (the table) |
| Perelman2020 | Perelman, L. (2020). The BABEL Generator and e-rater: 21st century writing constructs and automated essay scoring. *Journal of Writing Assessment* 13(1). | read in part (pp. 1–4 of 9, and the passage on subgroup differences) |
| Powers2001 | Powers, D. E., Burstein, J. C., Chodorow, M., Fowles, M. E. & Kukich, K. (2001). Stumping e-rater: challenging the validity of automated essay scoring. ETS Research Report RR-01-03. | read in part (abstract, procedure, results, discussion, limitations, postscript, Table 1) |
| Ramineni2012 | Ramineni, C., Trapani, C., Williamson, D., Davey, T. & Bridgeman, B. (2012), on e-rater and human scores by group, as cited by Perelman. | known only from another source's account (Perelman2020) |
| Reisman2012 | Reisman, A. (2012). Reading like a historian: a document-based history curriculum intervention in urban high schools. *Cognition and Instruction* 30(1), 86–112 (accepted manuscript). | read in part (main text; not the tables and appendices) |
| ReiterPalmon1997 | Reiter-Palmon, R., Mumford, M. D., Boes, J. O. & Runco, M. A. (1997). Problem construction and creativity: the role of ability, cue consistency, and active processing. *Creativity Research Journal* 10. | abstract only |
| ReiterPalmonMurugavel2018 | Reiter-Palmon, R. & Murugavel, V. (2018). The effect of problem construction on team process and creativity. *Frontiers in Psychology* 9, 2098. | read in full |
| Sadler1989 | Sadler, D. R. (1989). Formative assessment and the design of instructional systems. *Instructional Science* 18, 119–144. | read in part (abstract, introduction, pp. 127–130, 135–136, 139, conclusion) |
| Sawyer | Sawyer, K. Essay on the 1960s art-school study (Spanish version on Psychology Today Colombia of an MIT Press Reader essay). | read in full (in Spanish translation) |
| Scott2004 | Scott, G., Leritz, L. E. & Mumford, M. D. (2004). The effectiveness of creativity training: a quantitative review. *Creativity Research Journal* 16(4), 361–388. | known only from another source's account (Birdi2016) |
| Shulman2005 | Shulman, L. S. (2005). Signature pedagogies in the professions. *Daedalus* 134(3), 52–59. | read in part (opening, studio, public performance, uncertainty sections) |
| Steverding2016 | Steverding, D., Tyler, K. M. & Sexton, D. W. (2016). Evaluation of marking of peer marking in oral presentation. *Perspectives on Medical Education* 5, 103. | read in full (by the attacking agent; the sweep read the abstract and summary box) |
| tenPeze2024 | ten Peze, A. (2024). *Creative writing: thinking beyond the standard text*, chapter 5 (meta-analysis). PhD thesis, University of Amsterdam. | read in part (abstract, results 3.2, discussion 4.3) |
| TessierAubryBoyer | Tessier, V. & Aubry-Boyer, M.-P. Turbulence in crit assessment: from the design workshop to online learning (ERIC EJ1352505). | read in part (abstract, introduction) |
| ToPanaderoCarless2022 | To, J., Panadero, E. & Carless, D. (2022). A systematic review of the educational uses and effects of exemplars. *AEHE* 47(8), 1167–1182. | abstract only |
| Twomey2003 | Twomey, T. (2003). Imitation and adaptability in the first-year composition classroom. MA thesis, Virginia Tech. | read in part (pp. 18–20, 64–65) |
| VanMeenen | Van Meenen, F., Coertjens, L., Van Nes, M.-C. & Verschuren, F. Peer overmarking and insufficient diagnosticity: the impact of the rating method for peer assessment. Accepted preprint, UCLouvain DIAL (journal and year not verified). | read in part (abstract, method, results, first half of discussion) |
| Verhavert2019 | Verhavert, S., Bouwer, R., Donche, V. & De Maeyer, S. (2019). A meta-analysis on the reliability of comparative judgement. *Assessment in Education* 26(5), 541–562. | abstract only |
| Walker2008 | Walker, G. E., Golde, C. M., Jones, L., Bueschel, A. C. & Hutchings, P. (2008). *The Formation of Scholars*. Jossey-Bass. | read in part (publisher's sample: contents, opening of chapter 1) |
| Webster2007 | Webster, H. (2007). The analytics of power: re-presenting the design jury. *Journal of Architectural Education* 60(3), 21–27 (author's final version). | read in full (body and conclusions) |
| Wineburg1991 | Wineburg, S. S. (1991). On the reading of historical texts: notes on the breach between school and academy. *American Educational Research Journal* 28(3), 495–519. | read in part (opening, method, "An epistemology of text") |
| Yan2022 | Yan, Z., Lao, H., Panadero, E., Fernández-Castilla, B., Yang, L. & Yang, M. (2022). Effects of self-assessment and peer-assessment interventions on academic performance: a meta-analysis. *Educational Research Review* 37, 100484. | read in part (abstract, sections 4.2 and the design moderator) |

Reports of this wave cited: the judging-proofs report (`judging-proofs.md`, F2, F3, F5, F7), the exercises report (`exercises.md`, F17), the report on R (`teacher-and-peers.md`), and the reports on fields A (`learning-and-memory.md`, A13), B (`proof-learning.md`), C (`mathematicians-accounts.md`) and G (`measuring-understanding.md`); the scouting report for the mathematicians' disagreement on one proof (Inglis and colleagues 2013, abstract only there). They are cited as reports, not as sources read afresh.

Gathered but not used in a finding: Dannels and Norris (2008, abstract only), Ishiguro and Okada (2012, abstract only), Oh and colleagues (2013, through Tessier and Aubry-Boyer), Pollitt (2012, abstract only), Sawicki and colleagues (2025, read in part), Bangert-Drowns and colleagues (2004, abstract only), Graham, Hebert and Harris (2015, abstract only), Chrisman (2015, abstract only), Holbrook and colleagues (2008, abstract only from an unofficial copy), Colombo and Rodas (2023, read in part), Feldon and colleagues (2017, read in part), Nicol, Thomson and Breslin (2014, abstract only), Wigert and colleagues (2024, abstract only), Arreola and Reiter-Palmon (2016, abstract only).

## 10. How this report was made

**Phases.**

1. *Plan* (main session): read the brief, the vision statement, the index, the case study's questions for this field and the reports of this wave that border it (exercises, judging proofs, R, A); wrote a plan built backward from Q27, Q93, Q160, Q18, Q67, H19, H20, P3 and H13.
2. *Sweep and quote check* (workflow wf_8af93c68-7a8, 8 agents): four search agents, one per stream (studio and critique; teaching of writing; judging creative and written work; formation of humanities scholars), each followed in a pipeline by a separate agent that checked every quotation against the downloaded text and graded each of the 108 claims as supported, overstated, unsupported or wrong. About half were overstated in some detail and corrected in the draft; none was found fabricated.
3. *Gap-fill* (1 agent): Lundstrom and Baker, Csikszentmihalyi and Getzels 1971, the Groenendijk thesis, experiments on problem construction, Jonsson and Svingby.
4. *Draft* (main session).
5. *Attack* (workflow wf_14514106-a79, 5 agents): each finding assigned to one attacker by name, with a verdict required for each; the script checked that every assigned finding received a verdict (all did). 91 objections, answered in section 8.
6. *Corrections* (main session), then a *correction check* (1 agent; a first run was lost when the container restarted, and was run again), then fixes.

**What was refused or failed.** No web search was refused. Four Semantic Scholar API queries were refused for rate limiting. Many downloads were refused by publisher or repository bot challenges or failed (among them Scott and colleagues 2004, the Writing Next report, Lundstrom and Baker, Cho and MacArthur, Jonsson and Svingby, Verhavert and colleagues, Shulman's journal copy and The Creative Vision); the sources that matter among them are listed in section 7. No agent failed; one checking agent's run was lost to a container restart and repeated.

**Cost record.**

- Agent runs: 16 (sweep and quote check 8, gap-fill 1, attack 5, correction check 2 including the lost run). At most 5 ran at once (the attack); at most 4 search-heavy agents ran at once (the sweep).
- Subagent tokens: about 3.3 million recorded (sweep and check 1.80M, gap-fill 0.23M, attack 0.99M, correction check 0.29M), plus an unrecorded amount for the lost run.
- Elapsed: about 2 hours (23:29 UTC on 30 November to 01:27 UTC on 1 December 2026), including a container restart at about 01:05 that cost about ten minutes.
- Models: the main session ran on claude-opus-5-5, the model the brief named, and the session record shows no fallback; the agents inherited the session's model (not verified per agent). A reviewer model (claude-fable-5-2) was consulted twice by the main session, before the plan and before the final commit.
- Web searches: about 62 (sweep 52, gap-fill 8, attack 2); none refused.
- Workflow tool: worked for both workflows.

**Limits.** No source studied the fixed audience. Most sources were read in part or as abstracts; three of the meta-analyses that carry findings (Scott and colleagues; Ma; Graham and colleagues 2012) were known only through another account or an abstract. Searches were in English, with one Spanish translation. The field is large, and the streams were cut to Archē's questions, so much of it was not covered (section 6).
