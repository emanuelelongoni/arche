<!-- STATE
Milestone: first draft (pushed). Started 23:29 UTC, 30 November 2026.
Done: plan; sweep and quote check (workflow wf_8af93c68-7a8, 8 agents, all completed); draft of every section from the checked notes.
Running or next: one gap-fill agent (Cho and MacArthur full text, Lundstrom and Baker, Csikszentmihalyi and Getzels 1971, training of problem construction, Groenendijk 2013, Jonsson and Svingby); fold its results in; then the attack (every finding N1 to N9 assigned to an attacker), answers and corrections, a check that corrections appear in the body, final.
Scratch notes and downloaded texts live outside the repository and are lost if this machine is reclaimed; a fresh session would need to re-download the sources listed in section 9 to attack this draft.
-->

# Field N report

Ticket #26, first research wave: how artists, other creative workers and researchers in the humanities are best taught, and what of that applies to mathematics.

## Summary for the owner

**What was done.** Four agents searched four parts of the field (studio and critique, the teaching of writing, the judging of creative and written work, and the formation of humanities scholars); four others checked every quotation against the downloaded text; one more filled gaps. 81 claims were gathered from about 75 sources, of which 7 were read in full, about 30 in part, and the rest as abstracts or through another source's account (section 9). The attack is recorded in section 8. No source studied adults who teach themselves an art or a humanities discipline over years with any measure of learning, and none studied proof.

**Findings, what each means for Archē, and confidence.**

1. **Judges of open work can agree with each other and still be wrong, and the more codified the field, the further non-experts fall from experts** (N1; Q93, Q160, H20, H22). Novices judging short stories tracked experts well (r = .71) but judging poems or engineering designs poorly (.22, .29), while agreeing among themselves. Reported reliability of comparative judgement can be inflated: random judgements reached 0.89 in one simulation. *Means:* agreement among judges, or a judge with itself, is not evidence that a verdict on a proof is right; only a check against a known answer is. Mathematics is a codified field, where this pattern predicts that non-expert judging does worst. *Confidence:* medium for the pattern; low for proofs.
2. **Machine scorers of essays were fooled upward by surface features, and the developers' own adversarial test found it** (N2; Q160, H20, P3). Invited challengers predicted over-scoring correctly 26 times in 30; a paragraph repeated 37 times got the top mark from the machine and the bottom mark from both readers. Recent language-model graders of essays range from no agreement with teachers to near-perfect, by study. *Means:* any judge Archē uses should face an adversarial challenge set before use, and learners who see a judge's verdicts will learn to write to it. *Confidence:* medium.
3. **Peer judges erred lenient under a rubric; ranking pairs caught the failures the rubric passed; averages of several peers matched an instructor** (N3; Q93, H24). *Means:* if other learners ever judge (Q93 option d), use several, have them compare pairs, and measure against a key. *Confidence:* low to medium; few studies.
4. **Judging others' work improved learners' own work in one randomised study, and peer feedback beat no feedback and self-assessment in a small meta-analysis** (N4; H20, P3, Q90). Undergraduates who reviewed peers' papers wrote better papers than those who read the same papers. *Means:* a learner judging stored proofs, some with planted flaws whose answers are known, is an exercise that needs no live judge and may teach proving. Untested on proofs; the case-study reports found undergraduates judge flawed proofs poorly. *Confidence:* low to medium.
5. **Expert moves that act on one text were named, taught and measured without free-text judging, and improved; moves that relate texts to others did not** (N5; H3, H7, Q18, Q27). Historians' "source first" move was taught explicitly to school pupils with gains; the moves that connect a document to other documents and to context showed no gain. *Means:* moves like "read off what the proof used" can be named and practised; H3's "where else" is the relational kind, for which explicit teaching was not shown to work. *Confidence:* low (one non-randomised study).
6. **Parts taught apart from the whole did not help the whole; parts practised by producing did** (N6; H3, Q18, Q67). Grammar taught apart from writing was never better than what it was compared with (overall effect −0.32); sentence combining, practised by writing, helped (0.50). *Means:* technique units should be practised inside producing proofs, not as labelled drills. *Confidence:* medium for school writing; low for proofs.
7. **Problem finding can be seen in what makers do, and training generation raises test scores far more than real products** (N7; H7, H18, Q27, Q52). Art students who spent longer exploring before drawing made work judged more original and were more often still artists years later (one cohort, second-hand). Creativity training moved tests by about 0.75 to 0.84 and products by 0.35. *Means:* H7's practice of making definitions and conjectures can be recorded from actions (variants tried, hypotheses dropped) without judging text, but practising such moves on short tasks is unlikely to show in real definitions. *Confidence:* low.
8. **The person in the room did less than claimed: critics mostly judged, students performed understanding, and talk outran comprehension** (N8; H19, H22, P3, H24). In one architecture school only 3 of 9 critics questioned weak students diagnostically; students agreed with critics they did not understand. Classroom discussion raised talk by up to four standard deviations and comprehension by far less. *Means:* a learner's assent or fluent talk is weak evidence for the profile; what tutors were seen to do well (show how an expert approaches a problem) can be written in advance. *Confidence:* low to medium.
9. **Formation in these fields takes a decade or more under supervision; nothing measured how self-taught adults form** (N9; H13, H24). US humanities doctorates take a median 9.7 years from starting graduate school (mathematics 6.1). In online amateur writing, received reviews predicted only negligible gains; amateurs sought feedback from small trusted groups. *Means:* H13 is consistent with these fields; H24's open matching resembles the large-scale reviewing that showed almost no effect. *Confidence:* low.

**Against the hypotheses.** N2, N3 and N1 go against trusting any judge's verdict on prose without a measured error rate (H20 as written). N5 goes against assuming that showing "where else" (H3) teaches the relational skill. N8 goes against treating what a learner says in dialogue as evidence (H22).

**What stays unknown.** Whether any of this holds for proofs or for adults studying alone for years; whether judging planted-flaw proofs teaches proving; how problem finding in mathematics is trained.

**Ideas that had not been considered.**
- Franklin's exercise: take notes on a model text, wait days, rebuild it without the text, compare and correct. It is a reconstruction drill for proofs with a built-in key (N9).
- An adversarial challenge set, written by people trying to fool the judge, as the test any judge must pass (N2).
- Models matched to the learner: weak writers learned most from watching weak models (N4).
- Recording problem finding from process (variants tried, time exploring) rather than judging the product (N7).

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

The search was built backward from Archē's questions, not forward from the field: Q27 and H7 (can making moves be practised without judging free text?), Q93 and Q160 (how reliable are judges of open work, and which way do they err?), Q18 and Q67 (does practising parts transfer to the whole?), H19, H20 and P3 (what does the person in the room do, and can it be written in advance?), and H13 (how long does formation take, and what of self-taught adults?). A general survey of art education would fail the inclusion test.

### 1.2 Labels and terms

H1 to H27 are the vision statement's hypotheses. P1 to P9 are its nine unruled proposals in the order listed (as numbered in the case study, section 1.2): P1 no points or leaderboards; P2 the profile drawn from ordinary work after the entrance examination; P3 AI spent when a unit is made, so no live AI in an ordinary sitting; P4 three content states; P5 a unit is one thing of exactly one kind; P6 every connection carries a checkable reason; P7 estimated hours kept out of the daily view; P8 Archē's own Lean project; P9 gaps set the build order. Q01 to Q165 are the case study's questions. N1 to N9 are this report's findings. R is the design question on what must stand in for a teacher and peers (its report is cited as "the report on R").

Terms used:

- *Crit* (critique, jury): a session in which a student shows work to tutors, visiting critics and usually peers, who comment on it; in architecture it is often public and marked.
- *Studio*: teaching in which students make work over weeks in a shared room and are critiqued as they go.
- *Consensual Assessment Technique (CAT)*: experts in a domain rate creative products independently, on their own sense of quality, with no rubric; the average is the score.
- *Inter-rater reliability*: how far judges agree. It says nothing about whether they are right.
- *Comparative judgement (CJ)*: judges see two pieces of work and pick the better; many such choices give a rank order. *Adaptive* CJ chooses the next pair from the choices so far. *Scale separation reliability (SSR)* is the reliability figure CJ studies usually report.
- *Rubric*: written criteria and levels for marking.
- *Automated essay scoring*: software that scores essays, trained on human scores; *e-rater* is the scorer of one large testing body (ETS).
- *Effect size*: a difference between groups in standard deviations; 0.2 is small, 0.5 moderate, 0.8 large by convention.
- *Problem finding*: choosing or forming the problem to work on, before solving it.
- *Signature pedagogy*: the characteristic form of teaching through which a profession forms its members (Shulman's term).

### 1.3 How evidence is graded

Each finding ends with a label in square brackets: the kind of evidence, who was studied, the hypotheses and questions it bears on, and the source keys of section 9.

- **Kind.** *Controlled study* (random or controlled allocation; a meta-analysis is graded by the designs it pools); *observation* (interviews, questionnaires, think-aloud, measurement studies of raters, and every non-randomised comparison of classes or cohorts, as in the report on field C); *expert testimony* (a practitioner's or scholar's account, a theory, a review's narrative claim); *our own inference*.
- **Who was studied.** School pupils, undergraduates, mathematicians, or "other:" with the population named. Almost nothing here is about mathematicians; nothing is about adults who teach themselves an art or discipline over years with a measure of learning.
- Every step from a source to Archē is our own inference, marked "*For Archē*", and each finding ends with "*Transfers to mathematics*".

### 1.4 How sources were read

Section 9 labels each source by how it was read in this session: **read in full** (downloaded, text extracted and read through); **read in part** (which part is said); **abstract only**; **search snippet only**; **known only from another source's account**. No label rests on a fetch tool's summary. Every quotation carrying a finding was checked against the extracted text by an agent other than the one that found it (section 10); where that check found a claim overstated, the wording below follows the check. Absences read "not found by these searches".

## 2. Findings

### A. Judging open work

#### N1. Judges of open work can agree with each other and still be wrong; the more codified the field, the further non-experts fall from experts, and reported reliability can be inflated

*Agreement among experts.* Expert panels rating creative products independently and without rubrics "typically exceed .70, and often range as high as the .90s" in reliability, by a narrative review whose underlying studies were not read here; the review says the technique has also been applied to mathematical word problems and puzzles [Kaufman2008, review section]. Thirteen expert judges agreed well on the relative creativity of 8th-graders' stories, personal narratives and poems with no rubric, less well in pairs, least on poems [Baer2004].

*Non-experts against experts, by domain.* The same 106 college students and 10 published poets rated 205 short poems: the two groups' mean ratings correlated r = .216, the students rated higher (4.47 against 3.09 on a 1 to 6 scale), and the students' reliability, standardised to 10 raters, was .575 against the experts' .804 [Kaufman2008]. The students' raw agreement among all 106 was high (.935), above the experts' raw .832: in the authors' words, the novices shared "a common metric", consistent but not the experts' [Kaufman2008, discussion]. The authors conclude that the "validity of the ratings ... cannot be assured merely by high interrater reliability alone". On 203 short stories by the same writers, novices and experts correlated .71 [Kaufman2009]. A later paper using the same story data added 41 "quasi-experts" (12 advanced undergraduate and graduate students active in creativity research, 10 elementary-education majors, 10 secondary-education or English majors and 9 English teachers), who correlated .89 with the experts; and in a second study of five mousetrap designs, 31 first-year engineering students correlated .52 with 15 professional engineers and 274 psychology students .29, some random ten-novice panels correlating negatively with the experts [Kaufman2013]. The authors read the difference as larger in the more codified domain; it rests on two domains and five designs. A further study found 8 gifted high-school writers correlating .77 and .78 with 13 judges (teachers, writers and psychologists) on 55 texts [Kaufman2005].

*Inflated reliability of comparative judgement.* In a simulation, adaptive pairing inflated the reported SSR: with judgements that were random (true reliability zero), SSR reached 0.89 after one random and fifteen adaptive rounds. Bramley concludes that SSR is "at best misleading and at worst completely worthless" wherever "a significant amount of adaptivity" was used, and that reliability should be estimated by correlating separate judge groups or with outside measures [Bramley2015]. Real essays bore this out: on GCSE English essays an adaptive study reported 0.97 where an all-play-all re-estimate on a subset gave 0.84, while a non-adaptive study gave 0.72 yet correlated slightly higher with the principal examiner's marks [BramleyVitello2019, abstract]. In an International Baccalaureate trial reported by the method's main proponent, two panels ranking the same essays each reported SSR 0.95, and their rank orders correlated 0.64 [Kimbell2022]. Where separate judge groups were correlated on mathematics tasks, Bramley gives 0.72 to 0.87 and Kimbell 0.86 and 0.87 for the same two studies, against above 0.95 for conventional marking of such tasks (Bramley's citation) [Bramley2015; Kimbell2022]. A re-analysis of 101 CJ datasets found about ten comparisons per item generally enough and SSR usable as a proxy at a threshold of .8 rather than .7, both from its 64 non-adaptive sessions [Kinnear2025]; an earlier meta-analysis of 49 assessments in education found .70 needed 10 to 14 comparisons per item and .90 needed 26 to 37 [Verhavert2019, abstract].

*Rubrics.* A review of 46 higher-education rubric studies found no relation between the type or quality of a rubric and the reliability, validity or learning reported; most studies reported positive results, and the reviewer suspects publication bias [Brookhart2018]. Sadler argues that criteria cannot be codified to mean the same in every context, and that quality must be shown in samples [Sadler1989; Sadler 2014 via Brookhart2018].

*For Archē.* The judging-proofs report found that no judge has been shown to know when it is wrong and that repeated sampling of a judge adds little (its F5). These fields show the same thing from the other side: a panel, or a machine run many times, can agree with itself and share a standard that is not the right one. Agreement is therefore not evidence of correctness for Q160; only agreement with a known answer is (a seeded set, Q160 option c, or two expert readers). The domain pattern, if it holds, predicts that mathematics, a highly codified field, is where non-expert judges depart furthest from experts. If Archē ever ranks explanations or proofs by comparative judgement (the report on field D found panels rank explanations reliably by paired comparison), it should report reliability between separate judge groups, not SSR from adaptive pairing.

*Transfers to mathematics:* partly. The point that reliability is not validity is general. The domain pattern rests on two papers by one group and on two domains in one of them; that mathematics behaves as a "codified" domain is our inference.

[observation (rater-comparison measurement studies), simulation, expert testimony; other: college students, published poets and writers, engineers, gifted high-school writers, examiners; no mathematicians; bears on Q93, Q160, Q108, H20, H22, P2; Kaufman2008, Kaufman2009, Kaufman2013, Kaufman2005, Baer2004, Bramley2015, BramleyVitello2019, Kimbell2022, Kinnear2025, Verhavert2019, Brookhart2018, Sadler1989]

#### N2. Machine scorers of essays were fooled upward by surface features, the developer's own adversarial test found it, and language-model graders vary from no agreement to near-perfect

The testing body behind e-rater invited 27 challengers (its own writing specialists, language-technology researchers and others) to write 63 essays meant to fool the scorer. Predictions that e-rater would score an essay too high came true 26 times in 30; predictions that it would score too low, 10 times in 24. An essay of paragraphs repeated 37 times got e-rater's top score of 6 and the bottom score of 1 from both human readers. On these essays the two readers correlated .82 with each other and e-rater .42 and .37 with them [Powers2001]. A critic's generator of meaningless essays from one to three keywords had all 38 of its essays scored 4 to 6 of 6 by the same scorer's practice service, 16 of them 6; the critic argues that length and rare long words act as proxies, and that the developer's later detector of such essays does not stop students using the same strategies [Perelman2020]. Studies the developer published, known here only through the critic, found e-rater scoring one national group of test takers over half a point higher than human readers did and another group lower [Perelman2020, reporting others].

Language models as essay graders: a synthesis of 65 studies (2022 to August 2025) found agreement with human raters from 0.00 to 0.97 (quadratic weighted kappa, coded in 38 studies), most above 0.30, with no pooled estimate, and called agreement highly dependent on context [LiH2025]. GPT-4 grading 60 master's essays in political science matched teachers' mean grade but squeezed grades toward the middle, with kappa 0.18 at best and 35% exact agreement [Lundgren2024]. Two abstracts by one group report models scoring short or underdeveloped essays higher than humans and long essays with minor errors lower [KunduBarbosa2024; Mathew2026].

*For Archē.* The judging-proofs report found model judges passing many flawed proofs and filling gaps silently (its F2, F3). The essay field adds two things. First, a method: the scorer's own developer invited people to try to fool it, and the predictions of over-scoring came true far more often than those of under-scoring. A challenge set written by people trying to get flawed proofs passed is a cheap test of any judge before use (Q160 option c, made adversarial). Second, a consequence for the aim: once learners see a judge's verdicts, the features it rewards become something to write to. That is the danger the aim names ("never by the feeling of it or by a score") and P1 guards against.

*Transfers to mathematics:* partly. An essay has no fixed standard of validity, so "fooled" is measured against human readers, not against truth; a proof judge can be tested against known flaws, which is a stronger test than the essay field has. The gaming point carries over directly as our inference.

[observation (adversarial challenge study; demonstration; agreement studies); other: invited challengers, test takers, master's students' essays, school and second-language essays; bears on Q160, Q93, H20, H25, P1, P3; Powers2001, Perelman2020, LiH2025, Lundgren2024, KunduBarbosa2024, Mathew2026]

#### N3. Peer judges marking against a rubric erred lenient; ranking pairs caught the failures the rubric passed; the average of several peers came close to an instructor

In a medical-school course, about 260 second-year students marking peers' essays against a rubric bunched their marks at the top and passed all three essays the teacher judged substandard; the next cohort (about 230) ranked essays by pairwise comparison, agreed better with the teacher, and caught all three [VanMeenen]. The two cohorts were not randomised. In two cohorts of nine students marking oral presentations, the cohort told that its peer marking would itself be scored marked slightly above the examiners, the other slightly below; neither difference from the examiners was significant, only the difference between cohorts [Steverding2016]. The averaged grades of four or more peers, given scaffolding, were reliable and as valid as an instructor's in 708 undergraduates across 16 courses [ChoSchunnWilson2006, abstract]. Peer and teacher ratings correlated about .63 on average across studies, more when peers wrote comments as well as scores and when raters had helped write the criteria [Li2016, abstract].

*For Archē.* If other learners ever judge a proof (the case study's Q93 option d), these studies suggest several of them, comparing pairs rather than marking against a rubric, measured against a key. H24 defers contact between learners, so this is for later.

*Transfers to mathematics:* partly. None of these tasks had a right answer as a proof does; peers judging proofs were found to pass 38% of incorrect drafts in the judging-proofs report (its F7).

[observation (non-randomised cohort comparisons; reliability analyses); undergraduates and other: medical students; bears on Q93, Q160, H24; VanMeenen, Steverding2016, ChoSchunnWilson2006, Li2016]

### B. Learning to make by judging and by imitating

#### N4. Judging others' work improved learners' own work in one randomised study; peer feedback beat no feedback and self-assessment in a small meta-analysis; observation helped when the model matched the learner

*Reviewing.* In a randomised study, 61 undergraduates were assigned to review peers' papers (rating and commenting), to read the same papers, or to no treatment; all then wrote a paper of the same genre on a new topic, and the reviewers' papers were of higher quality than both other groups' [ChoMacArthur2011, abstract]. A meta-analysis gives the reviewing-against-control contrast as g = 1.24 (95% interval 0.57 to 1.90, N = 40), and finds that, comments which detected problems and suggested fixes went with better outcomes within the reviewing group [Huisman2019, Table 1; ChoMacArthur2011, abstract]. The same meta-analysis of 24 studies of peer feedback on academic writing found it beat no feedback and self-assessment and could not be told apart from teacher feedback; each comparison rests on two or three studies [Huisman2019]. In an eight-week course, students who gave peer feedback and students who received it improved their essays equally [Huisman2018]; the claim that giving beats receiving (Lundstrom and Baker) comes from a training study without real exchange, known here only through this account. Across subjects and levels, self-assessment and peer-assessment interventions raised performance by similar amounts (175 studies) [Yan2022]. A teacher at a UK university had computing students mark previous students' work against the rubric in class, before doing their own; over four years final marks rose from 58.3% to 71.6%, on a trend already rising and with the rubric, materials and exemplars changed along the way [Bennett2017].

*Observing.* In a cluster-randomised field experiment with 214 fourteen-year-olds over six sessions, observing peer models write did not beat writing on text quality overall; weak learners gained from focusing on weak models, good learners from good models; and on a new task weak learners gained more from observing than from writing [Braaksma2002]. In correlational and case-study data from the same programme, evaluating the observed writers and explaining that evaluation went with learning gains [Braaksma2002]. A randomised test of observation in two creative domains (131 tenth-graders) improved products in visual art but not in poetry, where it "seemed to affect" the process only [Groenendijk2013, abstract]. A summary reports a study in which learning to revise by watching readers respond to a text beat revising it oneself [Kellogg2008, reporting Couzijn and Rijlaarsdam].

*The theory behind it.* Sadler argues that a learner improves only by holding a concept of quality like the teacher's, comparing their own work with it while producing, and having moves to close the gap; that this knowledge is "caught" through prolonged evaluation of samples; and that evaluative expertise is necessary but not sufficient for improvement, since the ability to evaluate "is not necessarily matched by the ability to produce" [Sadler1989]. A review of 40 exemplar studies, most with post-test-only designs, found exemplars combined with rubrics or peer and self-assessment could improve performance, and recommends drafting before seeing exemplars [ToPanaderoCarless2022, abstract].

*For Archē.* The judging-proofs report found undergraduates judge others' flawed proofs poorly (its F7) and the exercises report found a weak lead that proof-validation practice raised proof writing. The writing field gives the stronger version of that lead: judging others' work, with comments that locate problems, improved one's own writing in a randomised study. A learner judging stored proofs, some with planted flaws whose location is known, is an exercise that needs no live judge (the key is written when the unit is made, P3) and may teach proving; it should ask the learner to locate the flaw and say what would fix it, the comment types that went with gains. Observation suggests a second use of imperfect material: proofs at a learner's level, flaws and all, as models. Neither is tested on proofs.

*Transfers to mathematics:* partly. The randomised evidence is one small study of lab reports; a flawed proof has a determinate flaw, which makes the key easier to write than for an essay.

[controlled study (one randomised study; one cluster-randomised field experiment; one randomised two-domain study known by abstract), meta-analysis of mixed designs, observation, expert testimony; undergraduates, school pupils; bears on H20, H22, P3, Q90, Q93, H5; ChoMacArthur2011, Huisman2019, Huisman2018, Yan2022, Bennett2017, Braaksma2002, Groenendijk2013, Kellogg2008, Sadler1989, ToPanaderoCarless2022]

#### N5. Expert moves that act on one text were named, taught and measured with mostly fixed-response items, and improved; moves that relate a text to others did not

Historians reading documents about one battle read the source line before the text almost every time; strong high-school seniors did so less than a third of the time. Historians outside the period (a Japan specialist, a medievalist) read the same way, and some students knew more of the period's facts than some historians. Wineburg attributes the gap mainly to beliefs about what a text is, and says knowing more facts explains little; the experts questioned the documents, the students sought the right answer in them [Wineburg1991].

A six-month curriculum in five San Francisco high schools named and modelled four such moves (sourcing, contextualisation, corroboration, close reading) in document-based lessons. Against ordinary textbook teaching, it raised historical thinking, transfer of the moves to contemporary texts, factual knowledge and general reading comprehension (partial eta squared .03 to .09; 236 eleventh-graders enrolled, 182 analysed) [Reisman2012]. The comparison was not randomised; the analysis was at student level with five classes per arm, which the author concedes makes p-values optimistic; and the author's own twice-weekly presence and coaching were confounded with the treatment. The moves were measured by 22 multiple-choice items and 8 short written answers scored 0 or 1 by a human against narrow criteria (second rater on 10%: kappa .94); the author concedes the tests did not capture students' grasp of the discipline's way of knowing. The gains were confined to the moves that work on one document (sourcing, close reading); there was no significant gain on the relational moves (contextualisation, corroboration), which link a text to other texts or to prior knowledge, on subscales of 8 and 10 items. The author suggests explicit strategy teaching may not suit relational moves and that whole-class discussion, rare in the study, might [Reisman2012]. Teachers carried out the lessons with low fidelity; the author suggests the materials carried much of the effect, while noting it was larger with skilled teachers.

In the teaching of writing, explicit teaching of strategies for planning and revising, practised until used alone, had among the largest effects in a meta-analysis of school writing (0.82, tied with teaching summarisation; 1.14 for one structured model) [GrahamPerin2007].

*For Archē.* H3 and H7 assume that techniques and making moves can be named and practised. The history field shows named reading moves taught explicitly to school pupils, measured mostly without judging free text, with gains that transferred to new texts. The moves Archē would name for one proof ("read off what the proof used", "check where each hypothesis is used") are of the single-text kind that responded. H3's "where else its techniques appear" is of the relational kind that did not respond to explicit teaching; the author's guess is that it needs discussion. This is one study, but it is the only one found that taught and tested both kinds.

*Transfers to mathematics:* partly. The moves are reading moves on documents, not proving moves, and the pupils were school pupils; the single-text versus relational split is our reading of how proof moves sort.

[observation (expert-novice think-aloud; non-randomised comparison); meta-analysis of experimental and quasi-experimental studies; other: 8 historians (6 with doctorates, 2 doctoral candidates) and 8 high-school seniors; school pupils; bears on H3, H7, H1, Q18, Q27, Q67; Wineburg1991, Reisman2012, GrahamPerin2007]

#### N6. Parts taught apart from the whole did not improve the whole; a part practised by producing text did

In a meta-analysis of writing instruction for school pupils (grades 4 to 12), grammar taught apart from writing was not more effective than any treatment it was compared with (overall −0.32, from 11 effect sizes; comparison clusters from −0.43 to 0.04); the one strongly positive study taught grammar in the context of writing. Sentence combining, a part of writing practised by producing sentences, improved whole compositions moderately (0.50; five effect sizes, all positive), though its comparison was mostly grammar teaching [GrahamPerin2007]. Two meta-analyses of the early grades do not agree on whether teaching transcription (handwriting, spelling) improves composition: one found a significant effect, the other no significant pooled effect because studies varied widely [Graham2012, abstract; Kim2021, abstract]. In creativity training, programmes that built component skills systematically, with realistic exercises in the domain, had larger effects; this is a correlation across studies, not a comparison of part and whole teaching [Scott2004 via Birdi2016].

*For Archē.* Field A's report found that parts drilled apart generally fail when run together in the whole (its A13). The writing field adds a sharper contrast within one meta-analysis: a part taught as knowledge about the text (grammar) did not help, while a part practised by producing text (sentence combining) did. For Q18 and Q67 this suggests that a technique unit is practised by using it to produce proof steps, inside proofs, rather than by labelling or identifying it in isolation.

*Transfers to mathematics:* partly. School writing, mostly short studies; grammar is knowledge about language, which may differ from a proof technique.

[meta-analyses of experimental and quasi-experimental studies; school pupils; bears on H3, Q18, Q67, H16; GrahamPerin2007, Graham2012, Kim2021, Birdi2016]

#### N7. Problem finding can be seen in what makers do; training generation raises test scores far more than real products; how to teach it in scholarship is described as seldom designed

*Seen in process.* In a study of 31 art students at one school in the 1960s, given 27 objects to arrange and draw in about an hour, those who spent longer exploring and rearranging made drawings a panel of art critics judged more original; traced years later, they were more often successful as artists, and 8 of the 11 who explored least had left art [Getzels1976 via Sawyer]. The follow-up interval is given variously (five to seven years, or later) across accounts; the primary text was not read.

*Trained.* A meta-analysis of 70 studies of creativity training, mostly with children and students, found effects of 0.75 on divergent-thinking tests and 0.84 on problem-solving tests, but 0.35 on creative performance (products) and 0.24 on attitudes; content on problem identification, idea generation and combining concepts contributed most [Scott2004 via Birdi2016]. Another, of 34 controlled studies, found larger effects for adults than for children and none of training length [Ma2006 via Birdi2016]. In writing, explicit creativity and imagery instruction raised elementary pupils' writing quality (0.70) [Graham2012, abstract], studying model texts gave small gains (0.25) [GrahamPerin2007], and a meta-analysis of creative-writing interventions in secondary school found large but highly varied effects [tenPeze2024].

*Imitation.* In one small study, 30 undergraduates without drawing training drew for three days; those who first copied an artist's abstract drawings and then drew their own made later drawings that two professional artists, blind to group, rated more creative than those of students who drew their own throughout [IshibashiOkada2004]. How groups were allocated was not stated. No controlled test of classical imitation exercises in writing was found [Twomey2003].

*In scholarship.* The Carnegie Initiative on the Doctorate, which studied doctoral programmes in mathematics, English, history and three other fields, describes learning to ask good questions and design research as "often more hoped for and assumed than designed into instruction" [Walker2008]; its research director notes that problems are sometimes simply assigned to doctoral students [Golde2007]. Professional artists interviewed in one study set themselves challenges and rules to break routine [ChemiJensen2014].

*For Archē.* H7 says ways of making definitions and conjectures are seen and practised. These fields support that generation can be trained, as measured by tests, and warn that practice on short tasks shows much less in real products. For Q27, they suggest a judge-free record of making: what the learner did (variants tried, hypotheses dropped, examples tested), as the art study observed, rather than a verdict on what they wrote. Copying a worked definition-making and then making one's own is the drawing study's design, untested in mathematics. The exercises report found no measured learning for defining and conjecturing at university level (its F17); nothing here contradicts it.

*Transfers to mathematics:* partly. Creativity tests are generic; a definition or conjecture has a mathematical truth value that a drawing lacks, which makes some judging easier (is the conjecture true?) and some harder (is it interesting?).

[observation (one small longitudinal cohort, second-hand); meta-analyses of mixed designs, known through a secondary account; controlled study (small, allocation unstated); expert testimony; other: art students, children and students in creativity training, undergraduates, doctoral programmes; bears on H7, H18, Q27, Q52; Getzels1976, Sawyer, Scott2004, Ma2006, Birdi2016, Graham2012, GrahamPerin2007, tenPeze2024, IshibashiOkada2004, Twomey2003, Walker2008, Golde2007, ChemiJensen2014]

### C. The person in the room

#### N8. In critique, tutorial and discussion, the person in the room did less than claimed: critics mostly judged, students performed understanding, and talk outran comprehension

*The crit.* In a year-long ethnography of one UK architecture school, critics who all described their role as supportive dialogue were observed generally judging and directing, hardest on the weakest students; 3 of 9 supported very weak students with diagnostic questions and remedies, mostly academics who had studied how students learn. Students often agreed with critics without understanding them, to be seen to understand; only the most acculturated had a reflective dialogue [Webster2007]. In interviews at three UK institutions, design students said they were often too anxious during their own crit to hear or remember what was said, and were dropped into crits without training in giving or using feedback; the big crit's one cited benefit was seeing the whole group's work [Blair2006]. In protocol analysis of nine architecture crits, tutors' talk went with evaluating and reformulating, students' with presenting and explaining [MilovanovicGero2020]. Shulman counts public performance and some emotional risk as necessary to a signature pedagogy, with anxiety managed so it does not paralyse [Shulman2005].

*The master class and the tutorial.* Conservatoire students rated it very useful when the master performed to demonstrate (mean 4.32 of 5), and some said peers stayed away because they did not see they could learn from others' performances [Creech2009]. Twenty Oxford tutors described tutorials in four ways; in one, the tutor demonstrates how a member of the discipline would approach a topic: a tutor in the mathematical and physical sciences described showing an experienced practitioner's strategies and not being frightened by a first failure, and another answered students' own unseen questions "cold" to show how [AshwinTutors]. Twenty-eight Oxford undergraduates held four nested conceptions of the tutorial, from "the tutor explains what I don't know" to a joint exchange; the study measured no learning [Ashwin2005].

*Discussion.* A meta-analysis of nine approaches to classroom discussion of texts (42 studies, mostly grades 4 to 6) found large rises in student talk that were not matched by proportional gains in comprehension: in one approach talk rose by almost four standard deviations, comprehension by generally under half of one. Effects shrank sharply in designs with comparison groups and on standardised tests, and over 70% of studies were by an approach's own developers. Where a construct was measured both from talk and by an individual test, the individual test always showed the larger effect [Murphy2009].

*For Archē.* The report on R lists ten jobs a teacher or partner does. In these fields the person in the room was observed doing the judging job far more than the diagnostic-questioning job, and students hid not understanding behind agreement. Two consequences follow, as our inference. First, for H22: a learner's assent, or fluent talk about a proof, is weak evidence; an individual item is stronger, which agrees with the report on field G. Second, for P3: the job tutors and masters were seen to do and students valued, showing how an expert approaches a problem, including false starts, is the one most easily written when a unit is made, as a worked think-aloud. The diagnostic questioning that only a minority of critics did is the job a library cannot write in advance; the report on field C found the Moscow teachers place the substance there.

*Transfers to mathematics:* partly. One tutor quoted is a mathematician; the rest are designers, musicians, historians and school pupils. These are descriptions of practice, not tests of it.

[observation (ethnography; interviews; protocol analysis; questionnaire; phenomenographic interviews), meta-analysis of mixed designs, expert testimony; other: architecture and design students, conservatoire students, Oxford tutors (one in mathematical sciences), undergraduates, school pupils; bears on H19, H20, H22, H24, P3; Webster2007, Blair2006, MilovanovicGero2020, Shulman2005, Creech2009, AshwinTutors, Ashwin2005, Murphy2009]

#### N9. Formation in these fields takes a decade or more, mostly under a supervisor; nothing measured how self-taught adults form; large-scale amateur reviewing predicted negligible gains

*Length.* US research doctorates in the humanities and arts took a median 9.7 years from starting graduate school in 2024 (11.3 from the bachelor's), against 6.1 (7.0) in mathematics and statistics; the humanities were slower in every year shown since 1974, with a caveat that field codes changed in 2021 [NSF2025]. A review puts the development of writing skill at about two decades and says most college-educated writers stop short of professional level [Kellogg2008]. An architecture student may take part in 250 to 350 crits over four or five years (an estimate known second-hand) [Goldschmidt via TessierAubryBoyer]. The claim that composers need about ten years before a first masterwork was found only as a search snippet [Hayes1989].

*Self-taught adults.* No study measured how adults who teach themselves an art, a craft of writing or a humanities discipline progress over years; one search for independent scholars found only an opinion piece on their barriers. The nearest sources are descriptive: ten women painters who taught themselves did so as part of daily life by experimenting with solutions to identifiable problems [Avril1985, abstract]; online amateur writers, most of them adults, talked through early ideas privately with small trusted groups and sent drafts to trusted readers [ChengFrens2022]. In fan-fiction communities, an ethnography described public reviews (about a third shallow praise, over half with targeted feedback) as mentoring spread across many readers [Evans2017], but across about a million authors on one site, accumulated reviews predicted only a negligible gain in vocabulary range, and each review predicted a slight decrease on the next chapter [Frens2018]. Franklin's account describes an exercise a self-taught writer designed: take short notes on each sentence of a model essay, wait some days, rewrite it without the book, compare with the original and correct; he also shuffled the notes and restored their order to practise arrangement [Franklin].

*Supervision.* Doctoral supervisors' concepts of their role (managing the project, bringing the student into the discipline, developing critical thinking, emancipation, relationship) were drawn from the literature and refined through interviews with 12 supervisors; their own experience as students shaped how they supervise; no outcomes were measured [Lee2008]. In English doctoral programmes, a reading list negotiated around the student's interests is read for months and examined orally, and the standards of that examination vary widely between programmes [Golde2007].

*For Archē.* H13 (a subject lived with for years) matches how long these fields take, with a supervisor present nearly throughout; no field here forms people alone, which agrees with the report on R that the long traditions all have a person present. H24 imagines learners finding each other on the platform. In the largest data found, open reviewing among amateurs predicted almost nothing measurable, and amateurs themselves sought small trusted groups. Franklin's method is a ready exercise form for proofs: notes on a proof, a delay, reconstruction, comparison with the stored proof. Its self-comparison is weak evidence for the profile (Q90), but as practice it needs no judge.

*Transfers to mathematics:* partly. Times to degree measure credentialing, not understanding; the amateur-writing data are mostly about adolescents and an automatic measure of text.

[observation (national census; ethnography; large-scale correlational study; interviews), expert testimony; other: US doctorate recipients, self-directed amateur writers (adolescents and adults), self-taught women painters, doctoral supervisors, one self-taught writer; bears on H13, H17, H24, H22, Q90; NSF2025, Kellogg2008, TessierAubryBoyer, Hayes1989, Avril1985, ChengFrens2022, Evans2017, Frens2018, Franklin, Lee2008, Golde2007]

## 3. What applies to mathematics and what does not

**Applies, with care.**

- *Reliability is not validity* (N1). General to all judging; it bears on any judge Archē uses for proofs, explanations or learners' definitions.
- *Adversarial testing of judges and the gaming of scorers* (N2). The method carries over directly, and proofs allow a stronger test than essays because a planted flaw is a known error.
- *Judging others' work as practice* (N4). The mechanism (holding a concept of quality, locating problems) is not specific to writing; proofs make the key easier to write.
- *Parts practised by producing, not by labelling* (N6). Consistent with field A's general finding.
- *Naming single-text moves explicitly* (N5). The history moves are reading moves, as many proof moves are.

**Applies in part.**

- *Problem finding* (N7). Mathematics has a truth value for conjectures that art lacks: whether a conjecture is true can be checked; whether it is interesting cannot, and that part is where the creative fields' judging (expert panels) applies.
- *The person in the room* (N8). What tutors demonstrate can be written; what critics failed to do (diagnose) is the hard part in any field.

**Does not apply, and why.**

- *Taste and style.* Much of what the crit, the workshop and the master class teach is a field's taste, for which there is no right answer and the expert panel is the standard. In mathematics validity has a standard independent of the panel; taste enters only in what is worth proving and how to explain it (H1's "illuminates"), so the panel model of quality applies to explanations and to the choice of conjectures, not to whether a proof is correct.
- *Public performance and emotional risk* (Shulman, N8). Archē's learner studies alone, and P1 rules out comparison between learners; the crit's public element has no counterpart and the evidence for its value is testimony.
- *Credentialed formation times* (N9). Years to a doctorate include teaching, funding and labour-market effects; they measure the institution, not the growth of understanding.

## 4. The case study's questions

The case study routes only Q27 to field N. The merge check noted that judging written proofs (Q93, Q160) and technique-versus-repertoire questions (Q18, Q67) are close to how essays and creative work are judged and taught; they are answered here too, with Q52 and Q90, which the field also touches.

| Question | Verdict | Evidence and what it suggests |
|---|---|---|
| **Q27** (making moves as units; practised without judging free text) | Answers in part | Named moves that act on one text were taught and measured mostly by fixed-response items, with gains (N5). Generation training moves tests far more than products (N7). Process can be recorded without judging text (N7). Judging others' attempts may teach making (N4). Supports option (c) with process records added; does not settle whether such moves are units of the same kind as proving techniques (an owner ruling). |
| **Q93** (who judges a written answer; blocks the design) | Answers in part | No judge of open work in these fields is validated for errors in the generous direction; agreement is not correctness (N1); machine scorers were fooled upward by surface features (N2); several peers comparing pairs approached an instructor and caught failures a rubric passed (N3). Bears on options (a), (b) and (d); does not say who should judge proofs. |
| **Q160** (which way a judge should err, and how its error is measured) | Answers in part | Supports option (c), made adversarial: a challenge set written to fool the judge, as the essay scorer's developer did (N2). Error direction depended on the judge and on its incentive (N3). Reliability figures, including a judge's agreement with itself, must not stand in for error rates (N1). |
| **Q18** (which moves get a technique unit; blocks the design) | Answers in part | Single-text moves responded to explicit naming and teaching; relational moves did not (N5). This suggests naming moves a learner applies to one proof, and treating "where else" connections differently. It gives no rule for where techniques stop. |
| **Q67** (repeats, non-instances, spacing in technique practice) | Answers in part | Practise a part by producing with it, not as knowledge about it (N6). Nothing on numbers of repeats or spacing. |
| Q52 (which results to find for oneself, and what counts as found) | Bears weakly | Problem finding is visible in process and predicted later careers in one art cohort (N7); scholars describe question-asking as rarely taught (N7). No rule for choosing results. |
| Q90 (may self-assessment move a profile entry) | Bears weakly | Self- and peer-assessment interventions improved performance (N4), as practice; novices can be consistent with each other and wrong (N1), and students perform understanding (N8). Supports option (b): use self-assessment to measure calibration and as practice, not as evidence. |
| Q129 and the other H7 questions | Does not bear | |

## 5. What the evidence says about each hypothesis

| Hypothesis | Verdict from field N | Findings |
|---|---|---|
| H3 (techniques understood like theorems; "where else" shown) | Sharpened, and partly against: naming single-text moves worked; showing relational connections was not shown to teach them; parts practised by producing, not labelling | N5, N6 |
| H7 (making definitions and conjectures seen and practised) | Supported in part on tests, weak on products; record process, not only products | N7, N4 |
| H13 (no courses; a subject lived with for years) | Consistent: formation in these fields takes a decade or more, nearly always with a person present | N9 |
| H18 (finding theorems for oneself) | Touched: problem finding is observable and predicted careers in one cohort | N7 |
| H19 (hours spent in Archē, learner chooses) | Touched: the person in the room did less than claimed (N8); no field here forms people alone (N9) | N8, N9 |
| H20 (the system checks a typed proof) | Against relying on any judge of prose without a measured, adversarial error rate | N1, N2 |
| H22 (faithful profile with stated confidence) | Sharpened: agreement, assent and fluent talk are weak evidence; individual items stronger | N1, N8 |
| H24 (public profiles, learners find each other) | Against open matching as a means of learning: open amateur reviewing predicted negligible gains; amateurs sought small trusted groups | N9, N3 |
| P1 (no points or comparison) | Consistent: learners write to whatever a scorer rewards | N2 |
| P3 (no live AI in an ordinary sitting) | Sharpened: judging stored flawed proofs and expert think-alouds can be written in advance; diagnostic questioning cannot | N4, N8 |
| P5 (one thing of one kind) | Touched: quality is shown by exemplars, not codified criteria (Sadler), so explanations need exemplars attached | N1 |

Other hypotheses: no evidence from this field.

## 6. What was left out, and follow-ups

**Left out, by scope.** Instrumental technique, deliberate practice and training beside machines (field J). Interleaving of painters' styles (field A).

**Left out for lack of time or access.** Literary scholars' reading moves (only historians were searched); outcome evidence for university seminars; Schön's studio books, Palfreyman's *The Oxford Tutorial*, Clark's *Academic Charisma* and the cognitive-apprenticeship framework of Collins, Brown and Newman; the Carnegie study's survey chapters, which cover mathematics departments; composition teaching in music; the atelier and academy drawing traditions; art-history connoisseurship; language-model scoring of creativity tasks; threshold concepts in doctoral education beyond one biology study; all work not in English (one Spanish translation aside).

**Proposed follow-ups.**

1. *For a prototype:* does judging planted-flaw proofs, with the learner locating the flaw and proposing a fix, improve the learner's own proofs more than reading the same proofs? This is the Cho and MacArthur design moved to proofs (N4).
2. *For the judging-proofs question:* build an adversarial challenge set of flawed proofs written to be passed, and report each judge's pass rate on it (N2).
3. *For field B or C:* are proof-reading moves of the single-proof kind (where each hypothesis is used) and the relational kind (where else this technique works) taught with different success? (N5)
4. *For field B:* how problem finding in mathematics is observed or trained (mathematical problem posing), and whether process records predict anything (N7).
5. *For the second wave:* the Carnegie Initiative's comparison of doctoral formation in mathematics and English, from its survey appendices (N9).

## 7. Sources that matter and could not be read

For the owner to fetch, most important first:

1. Cho and MacArthur (2011), "Learning by reviewing", *Journal of Educational Psychology* 103(1), 73–84: the main randomised evidence of N4 (abstract only).
2. Getzels and Csikszentmihalyi (1976), *The Creative Vision*: the problem-finding study of N7 and its follow-up interval (known only second-hand).
3. Scott, Leritz and Mumford (2004), *Creativity Research Journal* 16(4): the training meta-analysis of N6 and N7 (known only through Birdi).
4. Groenendijk and colleagues (2013), on observational learning in creative domains (abstract only).
5. Walker, Golde and colleagues (2008), *The Formation of Scholars*, chapters 4 to 6 and survey appendices, which include mathematics departments.
6. Verhavert and colleagues (2019), meta-analysis of comparative-judgement reliability (abstract only).
7. Wineburg (1991), "Historical problem solving", *Journal of Educational Psychology* 83(1): the methods of the expert-novice study.
8. Jonsson and Svingby (2007), the review of rubric reliability.

## 8. Objections and answers

*To be written after the attack.*

## 9. Sources and how each was read

| Key | Source | How read |
|---|---|---|
| Ashwin2005 | Ashwin, P. (2005). Variation in students' experiences of the 'Oxford Tutorial'. *Higher Education* 50(4), 631–644. Author's manuscript, Lancaster EPrints 27328. | read in full (main text) |
| AshwinTutors | Ashwin, P. Variation in academics' accounts of tutorials. Author's manuscript, Lancaster EPrints 27326 (venue not verified). | read in part (abstract, introduction, categories 1–3) |
| Avril1985 | Avril, S. A. (1985). Self directed learning of ten women painters. MA thesis, University of Victoria. | abstract only |
| Baer2004 | Baer, J., Kaufman, J. C. & Gentile, C. A. (2004). Extension of the consensual assessment technique to nonparallel creative products. *Creativity Research Journal* 16(1), 113–117. | read in full |
| Bennett2017 | Bennett, S. (2017). Evaluating the effectiveness of Live Peer Assessment... PhD thesis, University of Hertfordshire. | read in part (abstract; cohort tables by search) |
| Birdi2016 | Birdi, K. (2016). Creativity training. In Sparrow et al. (eds), *Human Resource Management, Innovation and Performance*, Palgrave, 298–312 (submitted version, White Rose eprints 97334). | read in part (pp. 9–11) |
| Blair2006 | Blair, B. (2006). Perception, interpretation, impact: the learning value of formative feedback through the design studio critique. EdD thesis, Institute of Education, University of London (UCL Discovery 10019831). | read in part (abstract, methods, chapters 5–7 in part) |
| Bramley2015 | Bramley, T. (2015). Investigating the reliability of Adaptive Comparative Judgment. Cambridge Assessment Research Report. | read in full (main text) |
| BramleyVitello2019 | Bramley, T. & Vitello, S. (2019). The effect of adaptivity on the reliability coefficient in adaptive comparative judgement. *Assessment in Education* 26(1), 43–58; and their 2017 conference abstract. | abstract only (both) |
| Braaksma2002 | Braaksma, M. (2002). Observational learning in argumentative writing. PhD thesis, University of Amsterdam. | read in part (chapter 3 participants; chapter 6) |
| Brookhart2018 | Brookhart, S. M. (2018). Appropriate criteria: key to effective rubrics. *Frontiers in Education* 3, 22. | read in part (abstract, introduction, results discussion, conclusions) |
| ChemiJensen2014 | Chemi, T. & Jensen, J. B. (2014). How do artists learn and what can educators learn from them? *Akademisk Kvarter* 9. | read in part (abstract, method, one section) |
| ChengFrens2022 | Cheng, R. & Frens, J. (2022). Feedback exchange and online affinity: a case study of online fanfiction writers. *Proc. ACM HCI* 6 (CSCW2), 402. | read in part (abstract, method, section 4.1) |
| ChoMacArthur2011 | Cho, K. & MacArthur, C. (2011). Learning by reviewing. *Journal of Educational Psychology* 103(1), 73–84. | abstract only; effect size known only from Huisman2019 |
| ChoSchunnWilson2006 | Cho, K., Schunn, C. D. & Wilson, R. W. (2006). Validity and reliability of scaffolded peer assessment of writing. *Journal of Educational Psychology* 98(4), 891–901. | abstract only |
| Creech2009 | Creech, A., Gaunt, H., Hallam, S. & Robertson, L. (2009). Conservatoire students' perceptions of master classes. *British Journal of Music Education* 26(3). | read in part (abstract, background, results, tables) |
| Evans2017 | Evans, S., Davis, K., Evans, A. et al. (2017). More than peer production: fanfiction communities as sites of distributed mentoring. CSCW 2017. | read in part (abstract, theory, methods) |
| Franklin | Franklin, B. *Autobiography*, section eight (Wikisource). | read in full (that section) |
| Frens2018 | Frens, J., Davis, R., Lee, J., Zhang, D. & Aragon, C. (2018). Reviews matter: how distributed mentoring predicts lexical diversity on Fanfiction.net. arXiv:1809.10268. | read in full |
| Getzels1976 | Getzels, J. W. & Csikszentmihalyi, M. (1976). *The Creative Vision*. Wiley. | known only from another source's account (Sawyer) |
| Golde2007 | Golde, C. M. (2007). Signature pedagogies in doctoral education. *Educational Researcher* 36(6), 344–351. | read in full |
| Goldschmidt | Goldschmidt, G. et al. (2010), on the number of crits in architecture education. | known only from another source's account (TessierAubryBoyer) |
| Graham2012 | Graham, S., McKeown, D., Kiuhara, S. & Harris, K. R. (2012). A meta-analysis of writing instruction for students in the elementary grades. *Journal of Educational Psychology* 104(4). | abstract only |
| GrahamPerin2007 | Graham, S. & Perin, D. (2007). A meta-analysis of writing instruction for adolescent students. *Journal of Educational Psychology* 99(3), 445–476. | read in part (abstract, inclusion criteria, Table 1, results pp. 461–464, discussion p. 466) |
| Groenendijk2013 | Groenendijk, T., Janssen, T., Rijlaarsdam, G. & van den Bergh, H. (2013). The effect of observational learning on students' performance, processes, and motivation in two creative domains. *British Journal of Educational Psychology* 83. | abstract only |
| Hayes1989 | Hayes, J. R. (1989). *The Complete Problem Solver*, 2nd ed. Erlbaum. | search snippet only |
| Huisman2018 | Huisman, B., Saab, N., van Driel, J. & van den Broek, P. (2018). Peer feedback on academic writing: undergraduate students' peer feedback role... *Assessment & Evaluation in Higher Education* 43(6). | read in part (pp. 958–962) |
| Huisman2019 | Huisman, B., Saab, N., van den Broek, P. & van Driel, J. (2019). The impact of formative peer feedback on higher education students' academic writing: a meta-analysis. *AEHE* 44(6), 863–880. | read in part (introduction, Table 1, results, discussion) |
| IshibashiOkada2004 | Ishibashi, K. & Okada, T. (2004). How copying artwork affects students' artistic creativity. *Proceedings of the 26th Annual Conference of the Cognitive Science Society*. | read in part (abstract, method, creativity result) |
| Kaufman2005 | Kaufman, J. C., Gentile, C. A. & Baer, J. (2005). Do gifted student writers and creative writing experts rate creativity the same way? *Gifted Child Quarterly* 49(3), 260–265. | read in part (abstract, method in part, results) |
| Kaufman2008 | Kaufman, J. C., Baer, J., Cole, J. C. & Sexton, J. D. (2008). A comparison of expert and nonexpert raters using the Consensual Assessment Technique. *Creativity Research Journal* 20(2), 171–178. | read in part (abstract, introduction, method, results, discussion in part) |
| Kaufman2009 | Kaufman, J. C., Baer, J. & Cole, J. C. (2009). Expertise, domains, and the Consensual Assessment Technique. *Journal of Creative Behavior* 43(4). | read in part (abstract, method, results, discussion opening) |
| Kaufman2013 | Kaufman, J. C., Baer, J., Cropley, D. H., Reiter-Palmon, R. & Sinnett, S. (2013). Furious activity vs. understanding: how much expertise is needed to evaluate creative work? *Psychology of Aesthetics, Creativity, and the Arts* 7(4), 332–340. | read in part (abstract, both studies' method and results) |
| Kellogg2008 | Kellogg, R. T. (2008). Training writing skills: a cognitive developmental perspective. *Journal of Writing Research* 1(1), 1–26. | read in part (abstract, sections 3, 5.3–5.5) |
| Kim2021 | Kim, Y.-S. G., Yang, D., Reyes, M. & Connor, C. M. (2021). Writing instruction improves students' writing skills differentially... *Educational Research Review*. | abstract only |
| Kimbell2022 | Kimbell, R. (2022). Examining the reliability of Adaptive Comparative Judgement (ACJ) as an assessment tool in educational settings. *International Journal of Technology and Design Education* 32, 1515–1529. | read in part (abstract, the challenge, the IB result, conclusions) |
| Kinnear2025 | Kinnear, G., Jones, I. & Davies, B. (2025). Comparative judgement as a research tool: a meta-analysis of application and reliability. *Behavior Research Methods* 57, 222. | read in part (abstract, introduction, reliability sections, discussion opening, limitations) |
| KunduBarbosa2024 | Kundu, A. & Barbosa, D. (2024). Are large language models good essay graders? arXiv:2409.13120. | abstract only |
| Lee2008 | Lee, A. (2008). How are doctoral students supervised? Concepts of doctoral research supervision. *Studies in Higher Education* 33(3), 267–281. | read in part (abstract, introduction, Table 1, method) |
| Li2016 | Li, H., Xiong, Y., Zang, X. et al. (2016). Peer assessment in the digital age: a meta-analysis comparing peer and teacher ratings. *AEHE* 41(2). | abstract only |
| LiH2025 | Li, H., Chen, C. H., Fan, K. et al. (2025). Agreement between large language models and human raters in essay scoring: a research synthesis. arXiv:2512.14561. | read in part (abstract, introduction, agreement passage) |
| Lundgren2024 | Lundgren, M. (2024). Large language models in student assessment: comparing ChatGPT and human graders. arXiv:2406.16510. | read in part (abstract, introduction, results by search) |
| Ma2006 | Ma, H.-H. (2006). A synthetic analysis of the effectiveness of single components and packages in creativity training programs. *Creativity Research Journal* 18(4). | known only from another source's account (Birdi2016) |
| Mathew2026 | Mathew, J. G., Taher, S., Kundu, A. & Barbosa, D. (2026). LLMs do not grade essays like humans. arXiv:2603.23714. | abstract only |
| MilovanovicGero2020 | Milovanovic, J. & Gero, J. (2020). Modeling design studio pedagogy: a mentored reflective practice. *Proceedings of DESIGN 2020*. | read in full (figures not seen) |
| Murphy2009 | Murphy, P. K., Wilkinson, I. A. G., Soter, A. O., Hennessey, M. N. & Alexander, J. F. (2009). Examining the effects of classroom discussion on students' comprehension of text: a meta-analysis. *Journal of Educational Psychology* 101(3), 740–764. | read in part (abstract, approaches, method summary, moderator results, discussion) |
| NSF2025 | National Center for Science and Engineering Statistics (2025). Survey of Earned Doctorates 2024, NSF 25-349, Table 1-12. | read in full (the table) |
| Perelman2020 | Perelman, L. (2020). The BABEL Generator and e-rater: 21st century writing constructs and automated essay scoring. *Journal of Writing Assessment* 13(1). | read in part (pp. 1–4 of 9) |
| Powers2001 | Powers, D. E., Burstein, J. C., Chodorow, M., Fowles, M. E. & Kukich, K. (2001). Stumping e-rater: challenging the validity of automated essay scoring. ETS Research Report RR-01-03. | read in part (abstract, procedure, results, discussion, limitations) |
| Reisman2012 | Reisman, A. (2012). Reading like a historian: a document-based history curriculum intervention in urban high schools. *Cognition and Instruction* 30(1), 86–112 (accepted manuscript). | read in part (main text; not the tables and appendices) |
| Sadler1989 | Sadler, D. R. (1989). Formative assessment and the design of instructional systems. *Instructional Science* 18, 119–144. | read in part (abstract, introduction, pp. 127–130, 135–136, 139, conclusion) |
| Sawyer | Sawyer, K. Essay on the 1960s art-school study (Spanish version on Psychology Today Colombia of an MIT Press Reader essay). | read in full (in Spanish translation) |
| Scott2004 | Scott, G., Leritz, L. E. & Mumford, M. D. (2004). The effectiveness of creativity training: a quantitative review. *Creativity Research Journal* 16(4), 361–388. | known only from another source's account (Birdi2016) |
| Shulman2005 | Shulman, L. S. (2005). Signature pedagogies in the professions. *Daedalus* 134(3), 52–59. | read in part (opening, studio, public performance, uncertainty sections) |
| Steverding2016 | Steverding, D., Tyler, K. M. & Sexton, D. W. (2016). Evaluation of marking of peer marking in oral presentation. *Perspectives on Medical Education* 5, 103. | read in part (abstract, summary box) |
| tenPeze2024 | ten Peze, A. (2024). *Creative writing: thinking beyond the standard text*, chapter 5 (meta-analysis). PhD thesis, University of Amsterdam. | read in part (abstract, results 3.2, discussion 4.3) |
| TessierAubryBoyer | Tessier, V. & Aubry-Boyer, M.-P. Turbulence in crit assessment: from the design workshop to online learning (ERIC EJ1352505). | read in part (abstract, introduction) |
| ToPanaderoCarless2022 | To, J., Panadero, E. & Carless, D. (2022). A systematic review of the educational uses and effects of exemplars. *AEHE* 47(8), 1167–1182. | abstract only |
| Twomey2003 | Twomey, T. (2003). Imitation and adaptability in the first-year composition classroom. MA thesis, Virginia Tech. | read in part (pp. 18–20, 64–65) |
| VanMeenen | Van Meenen, F., Coertjens, L., Van Nes, M.-C. & Verschuren, F. Peer overmarking and insufficient diagnosticity: the impact of the rating method for peer assessment. Accepted preprint, UCLouvain DIAL (journal and year not verified). | read in part (abstract, method, results, first half of discussion) |
| Verhavert2019 | Verhavert, S., Bouwer, R., Donche, V. & De Maeyer, S. (2019). A meta-analysis on the reliability of comparative judgement. *Assessment in Education* 26(5), 541–562. | abstract only |
| Walker2008 | Walker, G. E., Golde, C. M., Jones, L., Bueschel, A. C. & Hutchings, P. (2008). *The Formation of Scholars*. Jossey-Bass. | read in part (publisher's sample: contents, opening of chapter 1) |
| Webster2007 | Webster, H. (2007). The analytics of power: re-presenting the design jury. *Journal of Architectural Education* 60(3), 21–27 (author's final version). | read in full (body and conclusions) |
| Wineburg1991 | Wineburg, S. S. (1991). On the reading of historical texts: notes on the breach between school and academy. *American Educational Research Journal* 28(3), 495–519. | read in part (opening, method, "An epistemology of text") |
| Yan2022 | Yan, Z., Lao, H., Panadero, E., Fernández-Castilla, B., Yang, L. & Yang, M. (2022). Effects of self-assessment and peer-assessment interventions on academic performance: a meta-analysis. *Educational Research Review* 37, 100484. | read in part (abstract, section 4.2) |

Gathered but not used in a finding: Dannels and Norris (2008, abstract only), Ishiguro and Okada (2012, abstract only), Oh and colleagues (2013, through Tessier and Aubry-Boyer), Pollitt (2012, abstract only), Sawicki and colleagues (2025, read in part), Bangert-Drowns and colleagues (2004, abstract only), Graham, Hebert and Harris (2015, abstract only), Chrisman (2015, abstract only), Holbrook and colleagues (2008, abstract only from an unofficial copy), Colombo and Rodas (2023, read in part), Feldon and colleagues (2017, read in part), Nicol, Thomson and Breslin (2014, abstract only).

## 10. How this report was made

*To be completed at the end.* Phases so far: plan; a workflow (wf_8af93c68-7a8) of four search agents, one per stream, each followed by a separate agent that checked every quotation against the extracted text and graded each claim as supported, overstated, unsupported or wrong (of 108 claims, about half were found overstated in some detail and corrected in this draft; none was found fabricated); one gap-fill agent.
