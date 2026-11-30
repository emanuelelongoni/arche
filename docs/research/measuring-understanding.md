<!-- STATE
Milestone: first draft pushed (30 November 2026). The attack is running.
Done: sweep workflow wf_7e0511ef-fe0 (four agents, finished). Its notes and downloads live in this session's scratchpad only; everything that matters from them is folded into this file.
Running: attack workflow wf_0472b28b-9ab (five agents, each attacking one group of findings against the sources). Its results live in this session's journal only.
Next: correct the body for objections that hold, write section 8, trim the summary to one page, check the corrections, then the final commit.
Resume: a fresh session reads this file, reruns the attack on sections 2 and 3, the summary and sections 5 and 6, and writes section 8.
-->

# Field G report

## Summary for the owner

**What was done.** Four agents searched four parts of field G (learner models; validity and sampling; the learner's own judgement and connections; questioning and forms that need no judge). About thirty sources were downloaded and read in full; the rest are labelled abstract only or worse (section 9). Nothing studied the fixed audience: adults who study proof-based mathematics for years for its own sake. Almost nothing studied proofs.

**Findings, and what each means for Archē.**

1. **A profile claim is an argument, and its weakest link is retention** (G1, G4; H22, H23). Success inside a sitting over-predicted success a week later in every model tested. *Means:* every entry carries its date, the way it was judged and the cue level; "held" is temporary. *Confidence:* high for the method, low for the size of the effect in mathematics.
2. **One or two items say little** (G2; H22, H17, P2). Doing well on one task and badly on another, and on one occasion and not another, was the largest source of error; one task gave dependability of about 0.04 to 0.3. *Means:* the case study's "held after two successes" can support only a dated record. Claims about an area need many varied tasks on several occasions (section 3.3 gives the rule and the arithmetic). *Confidence:* medium for the pattern, low for any number carried to Archē.
3. **Defensible claims are dated records and ordered levels, not a measured amount of understanding** (G3; H22, P1). Whether such attributes are quantities is disputed; order is agreed. "No evidence", "evidence old" and "the learner said I don't know" are three different states. *Confidence:* medium.
4. **Stated rules do about as well as fitted models, and fitted models need many learners** (G5, G6, G7, G11; H22, H23, P7). A count of correct answers nearly matched a fitted model; learned sequencing never beat sensible baselines on interconnected content; the right grain of measurement was found from data and differed from designers' units. *Means:* build the profile and the engine from stated rules; keep raw attempts so entries can be recomputed when units change; treat the grain of measurement as separate from the library's unit. *Confidence:* medium.
5. **The learner's own judgement is weak evidence of knowledge** (G12, G13; H22, H15, H21). Readers ranked their own understanding of texts barely above chance; learners marking their own work against a model answer overrated it by about 20 points. *Means:* "statement fully intelligible" in H15 cannot be self-judged; the opening self-report and uploads record exposure, not knowledge. *Goes against* H22's start from what the learner reports, as evidence. *Confidence:* high for texts, low for proofs (not measured; not found by these searches).
6. **No scalable direct measure of connections was found** (G15; H17, P6). Link-level measures record association against an expert's map, for at most about twenty concepts, and none checks a stated reason. *Means:* H17's record must rest on work on tasks that need both units. *Confidence:* low to medium.
7. **Follow-up questioning is said to catch what written work hides, but nobody has measured it** (G16; H22, P3). It is also how the person opposite the learner teaches. *Means:* a prepared follow-up tied to a step of the learner's answer is the part that survives P3; credit it with nothing until tested. *Confidence:* low.
8. **Forms that need no judge measure narrower things** (G17; H20, P3). Ordering proof lines was faster than writing proofs but did not add detectably to learning to write them; matching trials transferred to production in school algebra only; response time is unproven as evidence of mastery. *Confidence:* medium.
9. **Systems with data keep explicit review and placement** (G9, G10; P2, H23). Evidence that later work protects earlier units is weak and uncontrolled. *Means:* P2 needs a ruling on whether system-chosen probes are "ordinary work". *Confidence:* low.

**What stays unknown.** How fast proofs, techniques and connections fade; whether any of this holds for the fixed audience; how reliable any judge of a typed proof is (ticket #12); whether a profile can be validated against anything outside Archē's own items at a cost Archē can bear (G18).

**Ideas that had not been considered.**
- One randomly drawn item per sitting that the system does not choose, as a running check that stated confidence is truthful (G9).
- Inferring only downward along prerequisites ("holds X, so holds what X needs"), the safe direction (G9).
- Judging a learner's work against graded reference works from the library, instead of against other learners (G18).
- Evaluating the profile by forecasting later unaided work, not by fit to past answers (G4).
- An ordering item whose key accepts every order the proof's dependencies allow (G17).

## Contents

1. What this report is, and how to read it
2. Findings G1 to G18
3. Three constructions the ticket asks for: the argument behind H22, the form of a profile claim, and a sampling rule
4. The person opposite the learner (for ticket #33)
5. The case study's questions
6. What the evidence says about each hypothesis
7. What was left out, and follow-ups
8. Objections and answers
9. Sources and how each was read
10. How this report was made

## 1. What this report is, and how to read it

### 1.1 Scope

Field G is measuring understanding. This report covers how a learner's knowledge is modelled, estimated and argued for (the knowledge profile of H22); what the learner's own judgement and follow-up questioning can count as; whether connections between units can be measured (H17); and what forms that need no judge can measure. Two sibling reports take over parts of the field: judging written proofs (ticket #12) and exercises at every level (ticket #13). This report keeps only what bears on the profile, and points to them.

The **profile** is H22's "faithful picture of each learner's actual, present knowledge, with stated confidence". The **engine** is H23's one engine that reads the profile against the library. An **item** is one exercise or question; a **facet** is one way of knowing a unit (for a proof: follow, rebuild, produce, adapt, relate), as in the case study's section 3.6.

### 1.2 Labels

H1–H27 are the vision statement's hypotheses. P1–P9 are its nine unruled proposals, numbered in its order as the case study does (case study section 1.2): P1 no points or leaderboards and nothing compares learners; P2 after the entrance examination the profile is drawn only from ordinary work and shows where it does not know; P3 no live AI in an ordinary sitting; P4 three content states; P5 one thing of exactly one kind; P6 every connection carries a checkable reason; P7 estimated hours kept out of the daily view; P8 Archē's own Lean project; P9 gaps set build order. Q01–Q165 are the case study's questions. G1–G18 are this report's findings.

### 1.3 How evidence is graded

Each finding ends with a label in square brackets: the kind of evidence (controlled study, observation, expert testimony, our own inference), who was studied, the hypotheses it bears on, and the sources. "Our own inference" marks every step this report takes beyond what a source says. The populations are named exactly; "other: …" is used for anything that is not school pupils, undergraduates or mathematicians. No source studied adults who study proof-based mathematics for years for its own sake, so every finding reaches Archē's audience by inference.

### 1.4 How sources were read

Section 9 labels each source by how it was read in this session: **read in full** (downloaded, text extracted and read; reference lists skimmed), **read in part** (which part is said), **abstract only**, **search snippet only**, or **known only from another source's account**. A source the report leans on that could not be read is flagged for the owner to fetch. Every number in sections 2 and 3 taken from a source read in full was checked by the agent that read it against the extracted text. Absence claims read "not found by these searches", with the searches named in section 9 or in the finding.

## 2. Findings

### A. What a profile claim can be

#### G1. A profile claim is an interpretation to be argued link by link, and the weakest link is retention

**Found.** In argument-based validity theory, what is validated is not a test but a stated interpretation or use of its results. The interpretation is written out as a chain of inferences, each with its assumptions, and the argument "is no stronger than its weakest links". An assumption is in doubt when evidence goes against it, when a rival interpretation denies it, or when there is simply no evidence. A narrower interpretation "is likely to be more solid (although perhaps less interesting)" [Kane1990, read in full]. A practical guide names the inferences scoring, generalisation, extrapolation and implications, and calls the implications "the most important" [Cook2015, abstract only]. Section 3.1 writes H22's chain out in these terms, from the learner's work to the engine's decision. On the evidence found, the weakest link is **retention**: from "holds it now" to "will hold it later". Three standard knowledge-tracing models (models that update an estimate of mastery after each answer) fitted six sessions of a word-pair study well in hindsight. Trained on the first session, all three over-predicted performance a week later, by "58%, 51%, and 47%" (the units are not stated), and all mis-ordered the spacing conditions; trained on more sessions, they leaned towards predicting failure, and the bias then fell towards zero. The authors call it a "fallacy" to conflate "high-in-the-moment performance with a high chance of long-term retention" [Schuetze2025, read in full]. For typed proofs the scoring link has no support in what this report read; it is ticket #12's question.

**Bears on** H22, H23, H1, P2. **Against:** a profile word such as "held" or "understands" asserts the whole chain; a status computed from successes inside a sitting does not say what will be retained, which H23's first task (prevent un-learning) needs.

**Means for Archē.** Each kind of profile claim, and each engine decision that reads it, needs a short written argument naming its links, and validation effort goes to the weakest link first. Shown claims should be the narrowest that serve the engine (G3). Every entry carries its date. An in-sitting success is never read as retention.

**Confidence.** High as a way to organise the question; the framework supplies no data. Low for the size of the over-prediction in mathematics.

`[expert testimony (framework); observation (secondary analysis of a laboratory study); other: 88 students learning 48 Lithuanian–English word pairs (Schuetze2025); bears on H22, H23, H1, P2; sources Kane1990, Cook2015, Schuetze2025]`

#### G2. One or two items say little: varying tasks and occasions, not the judge, is the main source of error

**Found.** In generalizability studies (which split the variation in scores into its sources: the person, the task, the occasion, the rater and their interactions), the person-by-task interaction was the largest error, 48% to 82% of the variance, and trained raters added almost none. One task gave a dependability coefficient (the share of score variation due to real differences between people, from 0 to 1) of .15 to .32, and 8 to 35 tasks were needed to reach .80. Where occasions were also sampled (two tasks, in May and in October), the person-by-task-by-occasion interaction was 59% of the variance: a pupil did better on one task on one occasion and on the other task on the other. Even near-parallel tasks varied a lot [Shavelson1993, read in full]. In national medical examinations the error came mostly from items within a case, not from cases [Norman2006, abstract only]. A part score (a score on one unit inside a larger test) added information beyond the total score only with about 20 or more items and a part distinct from its neighbours (disattenuated correlation below about .85); with 10 items it rarely did [Sinharay2010rr, read in full]. The source is not consistent at one edge: its table shows some added value at 10 items when the correlation is .70, and its conclusion says none.

**Bears on** H22, H17, H15, P2. **Against:** the case study's working rule R19 ("held" means two successes on independent items, one uncued); in these populations two items, even on two occasions, gave very low dependability. It puts pressure on a fine-grained faithful picture drawn from ordinary work alone (H22 with P2), because ordinary work gives few varied items per unit and facet. It goes against a number on each unit, facet or connection (H17 as numbers) unless each has many items and is distinct.

**Means for Archē.** A status built from one or two items supports a dated record and nothing more. Any claim states how many task families and occasions it rests on. The profile samples across occasions, not only across items. Section 3.3 states a sampling rule, separately for one unit and for an area, with the arithmetic.

**Confidence.** Medium that the pattern holds widely (it recurs across subjects and job tasks); low for any number applied to Archē.

`[observation (generalizability studies; reanalysis of operational tests and simulations); school pupils (US grades 5–6, science and mathematics tasks); other: US Navy machinist mates and Marine riflemen; other: Canadian graduating medical students (abstract only); other: examinees of US large-scale tests, and simulated data; bears on H22, H17, H15, P2; sources Shavelson1993, Norman2006, Sinharay2010rr]`

#### G3. Defensible claims are dated records, ordered levels and proportions of a stated item class; a measured amount of understanding is disputed

**Found.** Evidence-centred design (a framework for building assessments) separates the **student model** (what is claimed about a learner, held as a probability distribution that starts uninformative), **evidence models** (rules that turn work into observations and accumulate them), and **task models** (families of tasks written to produce that evidence). The grain of the student model is chosen for the purpose of the assessment. Its simplest form is "the proportion of a domain of tasks a learner would answer correctly". The weights of evidence are calibrated on pretest data from a sample of learners [Mislevy2004, read in full]. Whether such attributes are quantities is disputed. Michell argues that psychometrics assumes quantity without testing it, that model fit is weak evidence because items are dropped until the model fits, that "Order is half of quantity", and that "It is too early to claim that psychological tests measure anything" [Michell2008, read in full]. Borsboom and Mellenbergh reply that the critique is "largely irrelevant" to item response theory, whose models are tested against data, and that such tests address quantity jointly with the other assumptions [BorsboomMellenbergh2004, abstract only]. Borsboom, Mellenbergh and van Heerden define a test as valid only if the attribute exists and causes the variation in scores, so validation studies how answers are produced [BMvH2004, abstract only]. Both sides accept that order is observed.

**Bears on** H22, H1, H17, P1, P2. **Against:** a reading of H22's "stated confidence" as a measured amount of understanding per unit.

**Means for Archē.** Section 3.2 gives five forms of claim. A dated record ("on date d, item i of family f at cue level c, judged by method m: verdict v") is always defensible. An ordered level (none, seen, held across varied items and occasions) is defensible on both sides of the dispute. A proportion of a stated class of unseen, uncued items is a claim about observable successes that the dispute does not touch, but it needs pooled calibration (G6). A latent number may serve the engine as internal machinery but is not shown as a measurement of understanding (our own inference). "No evidence", "evidence old" and the learner's own "I don't know" are distinct states, which P2's "shows where it does not know" needs (our own inference from G8 and Tio2016).

**Confidence.** The dispute is real and unresolved (high). Its weight for Archē is our own inference (medium).

`[expert testimony (design framework; theoretical dispute); none studied; bears on H22, H1, H17, P1, P2; sources Mislevy2004, Michell2008, BorsboomMellenbergh2004, BMvH2004]`

#### G4. A good fit to past answers does not make "mastered" mean what it says

**Found.** The standard review of learner models says they are compared mainly by how well they predict the next answer inside the same system, that the step from better prediction to meaningful parameters "is not sufficient", and that data collected adaptively can make a simple baseline look as accurate as better models [Pelanek2017, read in full]. Bayesian knowledge tracing (BKT, a two-state model: a learner has or has not learned a skill) is identifiable: with more than two answers per learner its parameters have a single best fit. The real problem is that when learning is not two-state, the best-fitting parameters contradict what "mastered" means. In a simulation, BKT fitted to a learner with ten levels treated a "mastered" learner as having a 56% chance of a correct answer where a truly mastered learner had 90%, so a tutor using it would give "far fewer problems" than needed. More learners do not cure a model of the wrong shape [DoroudiBrunskill2017, read in full]. Complex models can predict well while moving an estimate the wrong way after an answer [Pelanek2017]. G1's result adds that a good fit in hindsight over-predicted later retention [Schuetze2025].

**Bears on** H22, H23, P2, H1. **Against:** no hypothesis directly; it closes the easy route to H22's "stated confidence" through a fitted model.

**Means for Archē.** Stated confidence is truthful only if checked against something the system did not choose: later unaided work on fresh items (time-based cross-validation, which tests forecasts, not fit) and a randomly drawn held-out item (G9). Predictive fit on Archē's own items cannot alone show the profile faithful (Q108). If a model is used, the profile shown must move in the intuitive direction after each answer.

**Confidence.** Medium.

`[expert testimony (review); controlled study (simulation with known truth); other: simulated learners; other: tutor users in the reviewed studies, mostly school pupils and undergraduates; bears on H22, H23, P2, H1; sources Pelanek2017, DoroudiBrunskill2017, Schuetze2025]`

### B. How a profile is estimated

#### G5. A stated counting rule decides mastery about as well as a fitted model; the threshold and the evidence admitted matter more

**Found.** In simulations of 10,000 learners per scenario, the mastery rule of BKT given its true parameters (its best case) was only slightly better than "N consecutive correct", and the two declared mastery at nearly the same moment (correlations 0.74 to 0.99). On real data from Czech practice systems for grammar and arithmetic, changing the data admitted (adding response times) changed the estimates more than changing the model did. The authors conclude that what counts as evidence and where the threshold sits matter more than the model, and that mastery is "a temporary state that needs reassessment" [PelanekRihak2018, read in full]. A two-page poster on a school mathematics tutor found that 3 correct in a row predicted the next answer about as well as BKT at 95%; but of the 33 pupils who met the 3-in-a-row rule, 16 then failed a transfer question, and under 5-in-a-row 7 of 23 did (our arithmetic from its tables; n = 37 per table) [Kelly2015, read in full]. Both sources study isolated skills with short single-step items and model no forgetting.

**Bears on** H22, H1, H17, P2. **Against:** no hypothesis; it weakens any claim that a fitted model would make "held" more faithful than a stated rule, at least for simple items. Kelly's transfer result warns against reading "held" from near-identical items as understanding in H1's sense.

**Means for Archē.** The case study's "held" rule is a counting rule, and the evidence says such rules are not worse than a model; the design effort belongs in the count and in which evidence is admitted (uncued, independent, on separate occasions; G2). "Held" is temporary. Nothing here tested proofs, techniques or connections, so the rule stays an owner choice to be checked in a prototype (Q79).

**Confidence.** Medium for short single-step items; low for proofs; the poster's transfer result is low (n = 37).

`[controlled study (simulation with known truth; a small randomised comparison); observation (system logs); other: simulated learners; other: users of Czech practice systems for grammar and arithmetic; school pupils (a US mathematics tutor); bears on H22, H1, H17, P2; sources PelanekRihak2018, Kelly2015]`

#### G6. Every fitted estimator read draws on data pooled from many learners; rules with few or hand-set parameters come close

**Found.** BKT's parameters are population values per skill. ALEKS's starting probabilities come from past tests by many learners [Cosyn2021, read in full]. Half-life regression, a forgetting model, was fitted on 12.9 million word traces, and new courses with no data hit a "cold start"; its per-word features overfitted even at that scale, so some words' strength decayed fast whatever learners did [SettlesMeeder2016, read in full]. Learning factors analysis used 41 to 318 learners per dataset [KMS2012, read in full]. Evidence-centred design calibrates its weights on a pretest sample [Mislevy2004]; part scores need pooled data even to judge whether they add value [Sinharay2010rr]. Learned sequencing may need an "inordinate amount of data" [DAB2019, read in full]. Against this, rules with few or no fitted parameters came close wherever compared: "N correct" against BKT [PelanekRihak2018], and the hand-set Leitner box system had the best ranking quality in the Duolingo comparison [SettlesMeeder2016].

**Bears on** H22, H23, P1, P7. **Against:** any part of H22 or H23 that needs a calibrated probability per unit and per learner early on. With few learners per unit (Q109), calibration and fitted decay have no data for years. Not against a rule-based profile.

**Means for Archē.** Every mechanism the profile and the engine need can start on stated, author-set rules: counting rules, a hand-set review schedule, prerequisite inference. Pooled estimation is a later refinement where enough learners exist. Fitting a shared parameter from many learners' data shows no learner anyone else's standing, so it need not break P1; the owner should rule (our own inference).

**Confidence.** Medium.

`[our own inference, assembled from controlled simulations, observations and expert testimony in the sources named; other: mixed (simulated learners; Duolingo users; Czech practice-system users; tutor users; US pupils and college students on ALEKS); bears on H22, H23, P1, P7, Q109; sources PelanekRihak2018, SettlesMeeder2016, Cosyn2021, KMS2012, DAB2019, Mislevy2004, Sinharay2010rr]`

#### G7. The right grain for measurement is found from data and often differs from the designers' units

**Found.** Learning factors analysis, an automated search that re-cuts the knowledge components (skills) a tutor tracks, found a model that predicted held-out data better than the best human-made one in 11 of 11 datasets. The gains were local, and grain moved both ways: a tutor's 15 skills predicted worse than data-chosen models with 12 or 13. A too-coarse skill let pupils "graduate" without ever doing the hard, unscaffolded step. The distinction the search found was unexpected: only finding a radius from an area needed its own skill (54% correct against 80% forward), because it needs a square root, not because it runs a formula backwards [KMS2012, read in full]. Finer components mean fewer data per component and less stable estimates [Pelanek2017]. Whether a re-cut grain improves learning needs a further trial (Koedinger2013, not obtained).

**Bears on** H4, H17, H22, P5, H3. **Against:** the assumption that the library's unit (P5's one thing of one kind) is also the right unit of measurement. Not against P5 as a rule for organising the library.

**Means for Archē.** Keep the library's unit and the unit of measurement separate. Store raw attempts tagged with every unit, facet and form they touch, so that entries can be recomputed when the grain changes, as the tutor data repository in KMS2012 does with several skill models over one log (Q11 option (e)). A too-coarse entry can certify "held" while the hard part was never done, as the case study found for the tube lemma. Until data allow a test, the grain is an author's hypothesis and should be labelled so.

**Confidence.** Medium for tutor domains; low for proofs.

`[observation (secondary analysis of tutor logs, cross-validated); expert testimony (review); other: users of tutors and games in a public tutor-log repository (geometry, algebra, fractions, statistics, English; 41–318 learners per dataset); bears on H4, H17, H22, P5, H3; sources KMS2012, Pelanek2017]`

#### G8. Trained forgetting models exist for vocabulary over weeks and months; none found covers proofs or knowledge years old

**Found.** Half-life regression models the chance of recall as p = 2^(−Δ/h), where Δ is the time since last practice and h a half-life that grows with practice. On two weeks of Duolingo logs it cut error by at least 45% against the Leitner box system, but its live trials measured whether users came back, not whether they learned, and the half-life was capped at 9 months [SettlesMeeder2016, read in full]. ALEKS reports retention curves only up to about 70 days [Cosyn2021]. The learner-model review states, as an untested hypothesis, that forgetting matters much for memory and fluency and little for understanding [Pelanek2017]. G1 shows models over-predicting retention a week ahead [Schuetze2025]. Not found by these searches: any model of forgetting for proofs, techniques or connections, or for evidence years old (the cluster searched learner-model and spacing sources; it did not search specifically for proofs). The one decades-long field study of retained school mathematics [BahrickHall1991] could not be obtained.

**Bears on** H22, H23, H13, H16. **Against:** no hypothesis; it leaves Q84 open.

**Means for Archē.** No evidence-based decay rate exists for a statement, a proof or a technique. The honest options are to show the age of the evidence, or a stated, author-written decay marked as assumed, replaced only when Archē's own logs allow. Per-unit decay parameters overfitted even at Duolingo's scale; a small population should not fit them (Q109).

**Confidence.** Medium that the models read do not reach proofs or years; low on what decay for proofs is like.

`[observation (logs); controlled study (randomised trials on engagement, not learning); expert testimony; other: Duolingo users learning vocabulary; school pupils and college students on ALEKS; other: 88 laboratory students (Schuetze2025); bears on H22, H23, H13, H16; sources SettlesMeeder2016, Cosyn2021, Pelanek2017, Schuetze2025; BahrickHall1991 flagged, not read]`

#### G9. Adaptive placement over a prerequisite structure placed learners on 314 narrow items with at most 29 questions, checked against a random held-out item

**Found.** ALEKS's college placement test covers 314 narrow, procedural mathematics items. Prerequisite relations cut the possible knowledge states from 2^314 to about 10^23. Each question is chosen to split the probability over states roughly in half, so one answer moves many items never asked. The test stops at 30 questions (29 adaptive and one random "extra problem"); most tests end at the cap with some items left "uncertain", and these are left out of the learner's state. To check the test, each learner gets one randomly chosen item that the algorithm ignores. Over 2,775,432 placement tests the final probabilities predicted that answer with accuracy 0.814; items placed in the state were answered correctly 83.8% of the time, items outside it 10.2%, and uncertain items 44.9%. The measures changed little after about question 10. All this is the makers' own data; ALEKS treats periodic reassessment as "a core feature" [Cosyn2021, read in full].

**Bears on** H22, P2, H21, H15. **Against:** nothing tests P2, but the one system with data relies on explicit, system-chosen assessments, the design P2 restrains.

**Means for Archē.** A prerequisite structure can stretch about 30 answers across about 300 items, but only where the structure was refined on large data and items are narrow. Archē's units are coarser, its connections untested as implications, and its items proofs, so neither the size nor the accuracy carries over (Q85). Two ideas carry over. First, inference in the safe direction: holding X is evidence of holding what X needs, not the reverse. Second, the random held-out item: one item per sitting that the system did not choose gives a running check of whether stated confidence is truthful (Q77), at the cost of one item that works like a small examination (Q78, P2).

**Confidence.** Medium for the reported figures in procedural mathematics; low for transfer to Archē.

`[observation (large-scale logs reported by the system's makers; partly maker testimony); school pupils and undergraduates (US, procedural school and college mathematics, many at two-year colleges); bears on H22, P2, H21, H15; source Cosyn2021]`

#### G10. Evidence that later work protects earlier units is weak; the systems that have data keep explicit review

**Found.** ALEKS's makers grouped 8,352,006 held-out answers by how much learned material lay above the item in the learner's state. Items with more above them were retained better over about 70 days (the outer layer levelled at about 0.6 correct, layer 5 and deeper stayed near 0.8). The paper reads this as later material that "builds on the item" reinforcing it, "presumably", and does not control for the obvious confounds: deeper items tend to be prerequisites, easier and learned earlier [Cosyn2021, read in full]. A companion study claims, in its abstract, to control for confounds and to find that learning related content was linked with higher retention than being assessed on the item [Matayoshi2020, abstract only; full text refused]. Math Academy's maker builds its review scheduler on the same idea, with discounted credit to simpler topics a harder one "encompasses", and states that the spacing literature covers only independent, flashcard-like tasks; no evaluation appears in the passages read [MathAcademyWay, read in part]. The progress test in Dutch medical schools tracks knowledge growth with about 800 items a year in four scheduled tests, never decides on one sitting, and sets standards relative to the cohort [Tio2016, read in full].

**Bears on** H23, H13, H17, P2, P1. **Against:** the evidence for Q78's option (b), implicit protection through later work, is weak, uncontrolled where read, procedural, and covers weeks, not years; none concerns proofs. Both systems with long data on growth (ALEKS and the progress test) use dedicated, system-chosen assessments, which sits against an easy reading of P2; the progress test also compares learners with their cohort, against P1. Neither shows that these features are necessary.

**Means for Archē.** Implicit protection is plausible enough to design for: record which units later work actually used, and credit them partially. It is not evidence enough to drop explicit review. P2 needs a ruling on whether system-chosen review probes count as "ordinary work" (Q78). Whether using a theorem keeps its proof regenerable is untested in anything found.

**Confidence.** Low.

`[observation (makers' logs, no controls in the paper read; programme description); expert testimony (maker's account); abstract only for the controlled analysis; school pupils and college students on ALEKS; other: Dutch medical students; bears on H23, H13, H17, P2, P1; sources Cosyn2021, Matayoshi2020, MathAcademyWay, Tio2016]`

#### G11. Sequencing learned from data has not beaten sensible baselines on interconnected content

**Found.** A systematic review, read in full, found 34 papers with 41 controlled studies comparing a sequencing policy learned by reinforcement learning (a method that learns a policy from rewards) with a baseline. About half found the learned policy better than every baseline, but the successes cluster in narrow tasks such as flashcard-style word pairs (11 of 14). In "sequencing interdependent content", the cluster closest to a library of connected units, none of 8 studies found a significant win. 17 of the 24 positive results were against random order or a deliberately weak policy. The reviewers' own fractions-tutor trial predicted a gain of 0.31 to 2.23 points out of 16 and found none (7.97 against 8.12), because the new pupils differed from those the models were fitted on and changing the order changed how long each problem took. They conclude that learned sequencing "has been most successful" when constrained by theory, and recommend testing a policy offline against several plausible models and against strong baselines, and sharing control with the learner [DAB2019, read in full]. The review's counts disagree with themselves in places (36 or 41 studies; ten or 11 without a difference).

**Bears on** H23, H16, H19, P7. **Against:** a reading of H23 in which the one engine learns its sequencing from Archē's own data. Not against H23's order of tasks, which says what the engine does, not how it is built.

**Means for Archē.** The engine's rules should be written from theory and stated reasons first (prerequisites, spacing, H15's unlock rule). Any data-driven change is tested offline against several learner models and then against a strong rule-based baseline, never against random order. The fractions-trial failure, where time per problem changed with order, is a warning for P7's hours as well (our own inference).

**Confidence.** Medium that learned sequencing of interconnected content is unproven; low for any transfer to adults learning proofs.

`[observation (systematic review of controlled studies, with the reviewers' own trial); expert testimony (their interpretation); other: mixed (university students in laboratories, school pupils, online adults; vocabulary, artificial concepts, fractions, logic, physics); bears on H23, H16, H19, P7; source DAB2019]`

### C. The learner's own judgement

#### G12. A learner's own judgement of what they understand is weak evidence of what they know; for proofs it has not been measured

**Found.** A meta-analysis of 115 studies found that, with no intervention, the correlation within one person between judged and tested comprehension of texts averaged 0.178, about 54.5% correct discrimination against 50% for chance; corrected for unreliable measurement it is still 0.312. Accuracy rises with actual comprehension, so judgements are worst where comprehension is poor. This is **relative accuracy** (ranking one's own texts from better to worse understood), for judgements made before a test; the meta-analysis excluded **absolute accuracy** (whether a judged level, such as "I understand this", is right in level) [Yang2023, read in full]. Producing something first helps only after a delay: keywords or a summary written later raised accuracy by 0.184 and 0.210, written at once by 0.009 and 0.030 (not significant); self-explaining, concept mapping and practice tests also helped; all combined gave +0.316, "still far from perfect" [Yang2023]. Trying to explain lowers people's ratings of their own understanding, but the drop is not specific: in three preregistered experiments ratings of unexplained items fell too, and ratings fell in a control group that only copied text; nobody checked whether the lower rating was more accurate [Meyers2023, read in full]. Across 22 meta-analyses, people's ratings of their ability correlated about .29 with performance, more for narrow, familiar, objective tasks; that is a correlation between people [ZellKrizan2014, abstract only]. In a first-year real analysis course, a self-marked task averaged about 75% against 53% on teacher-marked tasks; five of the six weakest students gave themselves full marks [BeumannWegner2018, read in full]. Not found by these searches (listed in section 9 under Yang2023): any measure of relative accuracy across proofs, or of either kind of accuracy for a learner's judgement of their own written proofs. One dissertation on confidence in proof-comprehension items was seen as an abstract only [Preheim2023diss].

**Bears on** H22, H15, H21, P2, H1. **Against:** H22's start "from what the learner reports", if the report is taken as evidence of knowledge. H15's "statement fully intelligible", if the learner judges it. The ticket asks whether that clause can be self-judged: on this evidence it cannot, and must follow a produced explanation that is checked, not a feeling.

**Means for Archē.** Record self-report as data about the learner's judgement, not as evidence of knowledge (Q90 option (b)). If a self-judgement is collected, it follows an attempt to retrieve or produce, after a delay or after a checked item, never inside the sitting that taught the unit. The opening self-report and uploads (H21) record exposure, not knowledge (our own inference); the entrance examination, not the self-report, carries H22's starting picture. Stated confidence for proofs cannot be borrowed from any study, because none was found.

**Confidence.** High for texts read by young adults; low for proofs.

`[controlled study (meta-analyses; preregistered experiments); observation (classroom pilot; metasynthesis abstract); other: mostly young adults reading expository texts in laboratories (Yang2023); other: online adults rating everyday devices (Meyers2023); undergraduates (first-year real analysis, Germany; BeumannWegner2018); other: mixed adults across 22 meta-analyses (ZellKrizan2014, abstract only); bears on H22, H15, H21, P2, H1; sources Yang2023, Meyers2023, ZellKrizan2014, BeumannWegner2018, Preheim2023diss]`

#### G13. Learners marking their own work against a model answer over-credit themselves; showing correct examples reduces this but does not remove it

**Found.** University students generated examples of new concepts and then marked them against expert scoring. They overrated their own work by about 20 percentage points (Experiment 1, N = 139) and 19 points (Experiment 2, N = 170). Showing two correct examples that differ in surface features reduced the bias (d = 0.58 and 0.32) and improved absolute accuracy (d = 0.25 and 0.37); even the best-supported group "still showed substantial overconfidence". Asked to locate each idea unit of the model answer in their own work, learners agreed with experts at only κ = .21 and .22. Lists of idea units alone did not help in earlier work. Correct examples also improved later performance [Froese2024, read in full].

**Bears on** H22, H20, P3, Q90, Q93. **Against:** the case study's design of a typed proof "compared by the learner with its criteria" as evidence: it predicts over-credit.

**Means for Archē.** This is the nearest tested analogue to self-comparing a typed proof with a stored proof's criteria. A self-compared proof should carry a lower weight than any checked result, and should not move "produce" on its own. Showing two correct proofs that differ in form is cheap, needs no live AI (P3), and may help both learning and self-assessment. Whether a learner would recognise their own correct proof by another route against a stored proof was not tested; by our own inference it is harder still.

**Confidence.** Medium (two well-run experiments; one domain, not mathematics).

`[controlled study (two randomised experiments); undergraduates (Germany; social-psychology concepts); bears on H22, H20, P3; source Froese2024]`

#### G14. Showing learners their model did not by itself change their self-assessment or learning; peer comparison is common in such displays

**Found.** In a classroom study of 122 high-school geometry students (95 analysed), a paper "skill diary" in which students copied and assessed their skill bars gave a marginal gain on reproduction problems (p = .052) and none on transfer, and did not change self-assessment accuracy overall (condition by time, p = .881); only lower performers improved. The paper reports earlier work in which an open learner model alone affected neither learning nor self-assessment [Long2013, read in full]. A systematic review of 107 open learner models (displays of the system's model to the learner) is descriptive; 52% of them show a comparison with peers or a course standard [Bodily2018, read in full]. Not found by these searches: whether a visible profile acts as a scoreboard or a completion bar. Two outcome papers could not be read (MitrovicMartin2007, LongAleven2017).

**Bears on** H22, P1, P2, H24, Q81. **Against:** no hypothesis; the field's habit of peer comparison runs against P1 as practice, not as evidence.

**Means for Archē.** A truthful picture does not improve self-knowledge merely by being visible; any benefit came from making the learner compare their judgement with the model, and it was small. Q81 stays for a prototype and an owner ruling.

**Confidence.** Low.

`[controlled study (one classroom experiment); observation (systematic review of system papers); school pupils (US high-school geometry); other: published open-learner-model systems; bears on H22, P1, P2, H24; sources Long2013, Bodily2018]`

### D. Connections

#### G15. Direct measures of connections reach association against an expert's map, for about twenty concepts at most; none checks a stated reason

**Found.** In structural assessment of knowledge, the learner rates how related every pair of n concepts is, n(n−1)/2 ratings in all (66 for 12 concepts, 190 for 20), and an algorithm (Pathfinder) turns the ratings into a network. 35 psychology undergraduates studied a 12-concept toy programming language. Those who held all of a subset of links chosen in advance did better on the problem type said to need them (p = .032 and .035, uncorrected); only 8 and 12 of the 35 held each subset, and the "no difference on other problems" half rests on non-significant tests. Links carry no labels, so they record association, not a reason; a link exists only relative to the learner's other ratings; scoring needs a reference network averaged from experts, whose own ratings correlated as low as .31; the authors cap classroom use at about 20 concepts [Trumpower2010, read in full]. In a large service mathematics course (calculus, linear algebra, differential equations; N = 260), a concept-map score had β = .168 in predicting the final exam alongside quizzes and assignments; no model without the map score is reported, and the authors declined to compare maps with an expert map, so no rubric checked whether a link was right [Jeong2021, read in full]. A 2023 paper by the same authors reports, in its abstract, that map performance explains exam variance beyond other coursework [EvansJeong2023, abstract only]. Sorting problems by underlying idea separates experts from novices and shifted towards the experts after a month-long problem-solving course [SchoenfeldHerrmann1982; Chi1981; both abstract only]. Not found by these searches: any link-level measure shown to add validity beyond unit-level mastery.

**Bears on** H17, P6, H1, Q32, Q33. **Against:** H17's record cannot rest on direct link-level measures across a library of thousands of units; and no existing measure satisfies P6's "checkable reason" for a learner's connection.

**Means for Archē.** Relatedness ratings or sorting tasks can only be local probes of a cluster of about 12 to 20 units, scored against someone's reference structure, at the "recognise" level of Q32. The more direct evidence for a connection is ordinary work on tasks that need both units, which is also how Trumpower's link subsets were validated (our own inference). If a learner's connection is to carry a checked reason, Archē must design that check itself.

**Confidence.** Low to medium (one small study in a toy domain; maps in a non-proof course; sorting from abstracts).

`[observation (correlational studies); undergraduates (35 psychology students, toy language; 260 non-major mathematics students, New Zealand); other: students and experts in problem-solving courses (abstracts); bears on H17, P6, H1; sources Trumpower2010, Jeong2021, EvansJeong2023, SchoenfeldHerrmann1982, Chi1981]`

### E. Questioning, and forms that need no judge

#### G16. Follow-up questioning is said to catch what written work hides, but no study found measures it; its reliability is moderate unless structured; it teaches as it tests

**Found.** In the oral assessments studied in university mathematics, the examiner asks questions that depend on each answer, for example "where is the number 11 used explicitly in your solution?". Students say this exposes guessed methods and memorised write-ups, and that it changes how they prepare [Iannone2020, read in full; IannoneSimpson2015, read in full]. Both are small case studies of student perception, and one says it did not study validity or reliability; a Czech replication found the same perceptions [IannoneVondrova2024, read in part]. A randomised oral-against-written comparison in biology found higher marks in the oral, which is not the same as detecting more [Huxham2012, abstract only]. A 2026 systematic review of 102 studies of oral examinations in medicine reports moderate agreement between examiners (0.47 to 0.82; the source calls it an ICC in one place and kappa in another), better after examiner training, and 6 to 10 cases or examiners needed for 0.80 [TorabMiandoab2026, read in part]. In the Moscow problem-sheet tradition a written solution is accepted only after "a most detailed conversation with a stream of unexpected questions"; a stuck learner is helped "with side questions", so the same conversation tests and teaches; the checker must be able to judge a pupil "who invented a different solution"; critics in the tradition say a sheet on one topic is "itself a strong hint" [KovaldjiKanelBelov2015, read in part; Neretin2021, read in part; no comparison group; highly selected pupils]. Not found by these searches: any study that measures what follow-up questioning detects that written work misses, for example by questioning learners whose written proofs were marked correct.

**Bears on** H22, H20, P3, P2, H18. **Against:** P3 as a full account of measurement for the "produce" and "why" facets: the faculty said to do this work, an interlocutor who adapts to the answer, is what P3 removes from an ordinary sitting. In the Moscow tradition the record (a plus in the ledger) is granted only after live questioning by a qualified person.

**Means for Archē.** A prepared follow-up tied to a step of the learner's own answer (the "where is 11 used" pattern; compare the case study's "where is the compactness of Y used?") can be written at authoring. Whether it keeps what is claimed for the live version is unknown, so it should get no detection credit until tested, for example by asking such items of learners whose typed proofs were judged correct. One judged episode, by any judge, is weak evidence and the profile should say so. A "side question" to a stuck learner is a hint, and should be recorded as a cue (Q86).

**Confidence.** Medium that this is what the practice and its users claim; low that it detects more than written work.

`[observation (case studies, interviews, questionnaires; systematic review of mostly observational studies, read in part); expert testimony (Russian practitioners); controlled study known from abstract only; undergraduates (UK first-year discrete mathematics, n = 99 examined, 19 interviewed; UK third-year probability, small; Czech undergraduates); other: medical and paramedical students and residents; other: highly selected Russian school pupils aged about 13–17; other: biology undergraduates (abstract only); bears on H22, H20, P3, P2, H18; sources Iannone2020, IannoneSimpson2015, IannoneVondrova2024, Huxham2012, TorabMiandoab2026, KovaldjiKanelBelov2015, Neretin2021]`

#### G17. Forms that need no judge measure narrower facets: ordering is not producing, matching transfers in school algebra only, and response time is unproven as evidence of mastery

**Found.** *Ordering proof lines* ("Proof Blocks", a machine-marked task in which the learner orders prewritten lines). In a randomised trial with 332 first-year discrete-mathematics students, practice by ordering, by writing or by a mix gave the same gains on two written induction proofs a week later, and ordering took about a quarter of the time; the authors say all the learning may have come from the notes read beforehand [Poulsen2023a, read in full]. A second trial (201 analysed) added an off-topic ordering control: every group improved, and neither on-topic group beat it significantly (p = .348 and .114) [Poulsen2023b, read in full]. A third, seen as an abstract, found ordering alone gained least [Poulsen2024, abstract only]. Parsons-problem trials in programming report, in their abstracts, the same pattern of equal learning in less time, and a 2020 review calls effectiveness "uncertain due to a lack of replicated research" [Ericson2017; Ericson2018; Harms2016; Du2020; all abstract only]. Section 9 lists each study with what was measured and who was studied. As a measure, an ordering item can accept every order the author's dependency graph allows; the main marking error is an author who misses a valid rearrangement, caught by a second solver; a different proof idea needs its own item [PoulsenHerman2022, read in full]. *Matching and classification trials.* Matching linear functions across graph, equation and word problem improved pupils' production of graphs and equations more than practising production itself (68 pupils in grades 9 and 10; allocation not described); a module on legal algebraic moves cut solving time with no control group [Kellman2010, read in full]. *Response time.* A review by a designer of a large adaptive system concludes "it is not clear how to effectively use response time in student modeling"; time is clearly useful for item difficulty and for detecting guessing and gaming, is shaped by the interface, and is dominated by interruptions on long tasks [Pelanek2024, read in full]. In the ordering trial, time on ordering did not predict the posttest (r = 0.10); time spent writing did (r = 0.51) [Poulsen2023a]. Not found by these searches: any controlled study of classification, matching or sorting trials on proof-level content or with adult self-directed learners; any test of whether time tells a proof rebuilt from one recalled. Exercises that convert one representation into another were seen only through Kellman's matching module; the framework sources (Duval2006, Ainsworth2006) were not read.

**Bears on** H20, H22, H1, P3, H5, H6, P1. **Against:** treating ordering items as a substitute for production practice under P3 (Q27 option (c), Q93 option (c)). Against H5 and H6 as a measurement assumption: with many proofs per theorem, a rule-checked ordering item still fixes one proof idea.

**Means for Archē.** Record an ordering item under "rebuild from pieces", not "produce", and do not expect it to move "produce". Matching and classification items are cheap, judge-free and fit P3; their use as a measure of "tell apart from neighbours", or as practice towards proofs, is an extrapolation Archē must test. Store response time, use it pooled for item difficulty and to flag implausible attempts, and do not count it as evidence of knowing a proof (Q91). The design of these forms as practice is ticket #13's.

**Confidence.** Medium (randomised trials, but on novices, one technique, and the same two problems throughout); low for transfer to proof-level understanding.

`[controlled study (randomised trials; quasi-experiments); expert testimony (designers); observation (platform data); undergraduates (first-year discrete mathematics, one US university; introductory programming); school pupils (US grades 6–10); other: users of a Czech adaptive practice platform, mostly school pupils; bears on H20, H22, H1, P3, H5, H6; sources Poulsen2023a, Poulsen2023b, Poulsen2024, PoulsenHerman2022, Ericson2017, Ericson2018, Harms2016, Du2020, Kellman2010, Pelanek2024]`

#### G18. Every outside criterion for the profile has a known failure; comparative judgement by experts is reliable but ranks pieces of work

**Found.** The literature checks claims about learners against four kinds of criterion. (1) *Another instrument of the same construct.* A comparative-judgement scale of pupils' problem solving correlated .86 with marks and .71 and .76 with predicted grades [JonesInglis2015, read in full]; a comparative-judgement scale of 143 undergraduates' 40-word proof summaries correlated only .28 with a proof-comprehension test and .23 with course score, and that test, built in the USA, had alpha .53 in this English sample [Davies2020, read in full]. The outside instrument itself failed out of its context. (2) *Another way of presenting the same tasks:* methods converged at only .42 on average [Shavelson1993]. (3) *Expert judgement pooled across judges.* In comparative judgement experts repeatedly choose the better of two pieces of work, and a statistical model turns the choices into a scale; two independent judge groups agreed at r = .86 on pupils' work, and split-half agreement was .73 on proof summaries; judges reported weighing presentation as much as mathematics [JonesInglis2015; Davies2020]. (4) *Later performance forecast forward in time,* which standard models over-predicted [Schuetze2025]. Not found by these searches: any validation of a learner model for proof-based mathematics, or for adults studying it for its own sake, against an outside criterion.

**Bears on** H22, H1, P1, H20, Q108. **Against:** as practised, comparative judgement ranks learners' works against each other, which P1 forbids. The modest correlations for proof summaries weaken any claim that a short judged written product shows proof understanding in general (H1, H22).

**Means for Archē.** No single criterion suffices. A defensible pair is (a) delayed, unaided performance on fresh items from task families the profile did not use, which tests generalisation and retention, and (b) blind, pooled expert judgement of the written work of sampled learners, which tests extrapolation (our own inference; section 3.1). Pairing a learner's work with graded reference works from the library, instead of with other learners, would keep comparative judgement inside P1; whether it keeps its reliability is untested (our own inference). Any outside criterion needs its own validation in Archē's population.

**Confidence.** Medium for the reliability of expert panels; low for criterion validity on proof-related work; reference-work pairing untested.

`[observation (correlational validation studies); school pupils (750, aged 14–15, England); undergraduates (143, first- and second-year real analysis, England); bears on H22, H1, P1, H20; sources JonesInglis2015, Davies2020, Shavelson1993, Schuetze2025]`

## 3. Three constructions the ticket asks for

These are this report's own inferences, each step tied to a source. They are offered for the attack and for the synthesis, not as settled design.

### 3.1 The argument behind H22, from observed work to the engine's decision

The inference names follow Cook2015's account of Kane (abstract only); retention is split out of extrapolation as its own link (our own inference); the weakest-link rule is Kane1990's.

| Link | Claim | Main assumption | Evidence found | Grade |
|---|---|---|---|---|
| L0 Observation | On date d the learner produced this work on item i of family f, at cue level c | The log is complete | None needed beyond the record | Secure (our own inference) |
| L1 Scoring: work → judgement of that work | The verdict is what a competent mathematician would give | The judging method is right | Rule-checked answers are right by construction; trained raters added negligible variance on structured tasks [Shavelson1993]; expert panels agreed at .86 and .73 [JonesInglis2015; Davies2020]; for typed proofs judged by a model or by the learner, none here (ticket #12), and self-marking over-credits [Froese2024] | Strong for rule-checked items; moderate for expert panels; none for typed proofs |
| L2 Generalisation: judgement → the unit and facet | The items seen are a fair sample of the unit's items and occasions | Success is stable across tasks and occasions | Person-by-task 48–82% of variance; one task .15–.32; person-by-task-by-occasion 59% [Shavelson1993]; items within a case varied most [Norman2006]; part scores under about 20 items rarely add value [Sinharay2010rr] | Strong evidence against claims from one or two items (other populations) |
| L3 Extrapolation: the unit as Archē's items show it → the learner's use of it in real work | Success on Archē's items means success at proving, at using the unit unprompted, in other formats | Items represent the use | Methods converged at .42 [Shavelson1993]; a judged proof summary correlated .28 with a test of the same proof [Davies2020]; ordering proof lines did not detectably add to writing them [Poulsen2023a; Poulsen2023b]; near-identical items let half the pupils who met the rule fail transfer [Kelly2015] | Weak; specific to format |
| L4 Retention: holding now → holding later | What is held now will be held at the next use | Success now predicts success later | Models trained on one session over-predicted a week later and mis-ordered spacing [Schuetze2025]; no decay model for proofs or years [SettlesMeeder2016; Cosyn2021; Pelanek2017] | Direct evidence against, in another domain; none in ours |
| L5 Implications: the engine's decision (review, deepen, expand, unlock under H15) → better understanding than the alternative | The decisions the profile drives help | The engine's rules are right | None for this kind of engine; learned sequencing never beat baselines on interconnected content [DAB2019]; one unpublished association between using progress-test feedback and growth [Tio2016] | No evidence |

**The weakest link is L4, retention.** By Kane's test it has all three marks of doubt: contrary evidence (the models over-predicted), a rival reading (in-sitting success may be momentary performance), and no evidence in Archē's domain. L5 cannot be tested until L4 is, because H23's first task, preventing un-learning, is a decision taken on a retention estimate. L2 has the strongest contrary evidence but a known remedy (more varied tasks on more occasions; section 3.3). For typed proofs, L1 is as weak as L4 until ticket #12 says otherwise.

### 3.2 The form of a profile claim

| Form | What it says | Needs | Defensible? |
|---|---|---|---|
| (a) Dated record | "On d, item i (family f, cue level c), judged by method m: verdict v" | L0–L1 only | Always; the narrowest claim [Kane1990] |
| (b) Ordered level per unit and facet | none < seen < held, where "held" means successes on varied task families on separated occasions; "contradicted" and "stale" are flags beside the level | L2 evidence for the thresholds (section 3.3) | Yes on both sides of the quantity dispute, which agree that order is observed [Michell2008; BorsboomMellenbergh2004] |
| (c) Proportion of a stated item class | The estimated share of unseen, uncued items of this unit and facet the learner would answer correctly now | Pooled calibration [Mislevy2004]; about 20 items before it adds to an area estimate [Sinharay2010rr]; decay (L4) | Defensible in form, since it is a probability over observable successes, not a quantitative attribute (our own inference); not attainable early for one learner |
| (d) Latent number ("ability" in a unit or area) | A position on a quantitative scale | A measurement model | Disputed: Michell (2008) holds it untested; Borsboom and Mellenbergh (2004, abstract) reply that model tests address it jointly. May serve as internal machinery, never shown as a measurement of understanding (our own inference) |
| (e) "No evidence" | Nothing has been observed | Nothing | A state of its own, distinct from failure, from "stale" (evidence too old; G8) and from the learner's own "I don't know", which progress tests offer as an answer [Tio2016]. Evidence-centred design starts every learner from an uninformative distribution [Mislevy2004] |

On this evidence the profile Archē shows would be (a) and (b), with (e) explicit; (c) would be internal until calibrated; a sentence such as "understood in form F by proof P" would be a summary derived from (a) and (b), never a stored score (our own inference, for Q80).

### 3.3 A sampling rule

This is an illustration on borrowed data, not a rule ready to apply. Every input comes from populations unlike Archē's.

**Formulas.** In generalizability theory, the dependability of an absolute decision is Φ = σ²(p) / (σ²(p) + σ²(Δ)), where σ²(p) is the real variation between people and σ²(Δ) the absolute error. Projected to n_t tasks and n_o occasions with one rater, each error component is divided by the number of conditions it is averaged over [Huebner2019, read in part; Brennan2001, not read]:

σ²(Δ) = σ²(pr) + σ²(pt)/n_t + σ²(po)/n_o + σ²(prt)/n_t + σ²(pro)/n_o + (σ²(pto) + σ²(prto,e))/(n_t·n_o) + σ²(r) + σ²(t)/n_t + σ²(o)/n_o + σ²(rt)/n_t + σ²(ro)/n_o + (σ²(to) + σ²(rto))/(n_t·n_o).

The absolute standard error is √σ²(Δ), in points of the task's score. To reach a target coefficient r* from a one-task coefficient r₁, the Spearman–Brown formula gives n = r*(1 − r₁) / (r₁(1 − r*)) (written from memory and checked here only by reproducing the source's figures).

**Inputs.** Shavelson1993, Table 3: science notebooks of 26 US pupils in grades 5–6, two raters, two tasks, two occasions (May and October). Components: p .07; r 0; t 0; o .01; pr .01; pt .63; po 0; rt 0; ro 0; to 0; prt 0; pro .01; pto 1.16; rto 0; prto,e .08 (negative estimates set to zero by the source). This report re-read the table in the extracted text and recomputed the projections below.

| Tasks × occasions | Φ | Standard error (points of 6) |
|---|---|---|
| 1 × 1 | .04 | 1.38 |
| 5 × 1 | .15 | .64 |
| 5 × 2 | .21 | .52 |
| 10 × 2 | .33 | .38 |
| 20 × 2 | .46 | .29 |
| 10 × 5 | .41 | .32 |
| 40 × 5 | .66 | .19 |

Spearman–Brown on the source's one-task coefficients, target .80: science .15 → 23 tasks; mathematics .21 → 15; a third data set .32 → 8.5; Navy .19 → 17; Marine Corps .12 → 29 (the source reports 35; not reproduced, because its components are in a figure that did not extract).

**For an area** (a cluster or branch). Claim a level only after many varied tasks across task families and on at least two occasions; in the borrowed data 8 to 35 tasks reached .80 for ranking people. Since P1 excludes ranking, set an absolute claim by a tolerable standard error instead. Within an area, give a unit its own number only if it has about 20 items and correlates below about .85 with its neighbours [Sinharay2010rr]; otherwise show the area estimate plus per-unit dated records, or borrow strength across units and say so.

**For one unit and facet.** No input exists for proof-based mathematics, so this is a procedure. (i) One item supports only a dated record. (ii) "Held" needs successes on items from at least two task families, on at least two occasions separated by at least the review gap, because the task-by-occasion interaction was the largest error [Shavelson1993] and items within a case varied most [Norman2006]. (iii) The count is then set from Archē's own study: give a sample of learners n_t items on n_o occasions per unit and facet, estimate the components, and solve for a tolerable standard error. Pooling learners' data to estimate components does not compare learners, but such data may be thin (Q109).

**Warnings on the inputs.** The .80 target is a convention for ranking people, which P1 excludes. Coefficients of this kind are ratios to the spread between people, so they fall in a homogeneous group; the source blames its .04 partly on a homogeneous, high-scoring sample; the standard error is the safer guide, though its components come from that same population. The raters were trained humans; their negligible variance says nothing about a rule engine, a model or the learner as judge. The difference between a claim about one unit and a claim about an area is the main point: an area claim can be made dependable by sampling many units' tasks; a one-unit claim is limited by how many distinct task families the unit has, which for proofs is few (case study Q68, Q163).

## 4. The person opposite the learner (for ticket #33)

The ticket asks what the person opposite the learner does in this material, and whether anything stands in for them. This section reports; ticket #33 rules.

- **The examiner who asks follow-up questions** checks that the learner can say why each step holds and where each hypothesis is used (G16). In the Moscow tradition the same person also teaches, by "side questions" to a stuck learner, and judges solutions nobody foresaw [KovaldjiKanelBelov2015; Neretin2021].
- **The tutor** in Chi et al.'s study did best by prompting the learner to construct, not by explaining: eleven tutors told to give no explanations or feedback, only prompts, saw their eleven eighth-graders learn about as well as with full tutoring (two small, non-randomised groups; a null result, not a demonstration of equivalence). Learning correlated with the learners' own self-initiated monitoring statements (r about .8), not with how often they answered the tutor's "are you following?". The authors judge that scaffolding needs an understanding of whether what the learner said is "locally correct, incorrect, or incomplete, or somehow globally flawed", and that machine tutors would need language understanding to do it [Chi2001, read in part].
- **What stands in.** A review found step-based tutoring systems nearly as effective as human tutors (effect sizes 0.76 against 0.79 over no tutoring) [VanLehn2011, abstract only]. That such tutors need a structured, machine-checkable step format, which typed proofs lack, is our own inference. For self-assessment, correct examples stood in partly for an expert's judgement (G13). Nothing found stands in for a qualified questioner who judges an unforeseen solution without a live language model, which P3 excludes from an ordinary sitting.

`[controlled study, weak (Chi2001: school pupils, 11 per study, circulatory system); review (VanLehn2011, abstract only); expert testimony (Russian practitioners); our own inference for the stand-in remark]`

## 5. The case study's questions

The case study routed 75 questions to field G (its section 5.14); ten of them block the design (in bold). "Answers" means this report's evidence settles the question as far as research can; "in part" means it narrows the options; "does not bear" means nothing found here bears on it. Questions mainly for ticket #12 or #13 are answered only for what the profile does.

### 5.1 The blocking questions

| Q | Verdict | What the evidence says |
|---|---|---|
| **Q18** technique units | In part | Only indirectly: in tutor data a distinction earned its own measured component only where it changed difficulty or learning, and the one found was unexpected (G7). That suggests a data test for which moves get their own *measured* unit once data exist, separate from which get a library page; it concerns procedural steps, not proof techniques. |
| **Q32** evidence of seeing a connection | In part | Direct measures reach "recognise" only: relatedness networks and sorting, scored against an expert reference, for about 20 concepts (G15). Self-report records the feeling (G12). Unprompted transfer or savings as evidence: not found by these searches. Success on tasks that need both units remains the most direct evidence (our own inference). |
| **Q37** what H15's clauses need | In part | "Statement fully intelligible" cannot be self-judged: self-judged comprehension ranks near chance and explanation lowers ratings non-specifically (G12); it needs checked items. A strict "nothing missing" rule worked in ALEKS, with narrow items and a structure refined on large data (learners succeeded at items offered as ready: median 0.863 in one course) (G9). Thresholds and recursion are an owner ruling. |
| **Q44** which proof first | In part | Not which proof; only how such a rule is built: learned sequencing never beat sensible baselines on interconnected content, and theory-driven rules with shared learner control are advised (G11). |
| **Q77** what "stated confidence" is | In part | Option (a), a proportion of a stated class of unseen, uncued items, is the right definition in form (G3) but needs pooled calibration and many items (G2, G6), and fitted probabilities can be confidently wrong (G4). Until calibrated, show a dated record and an ordered level with the evidence count; keep the number internal (section 3.2). A random held-out item per sitting is a working truthfulness check (G9). |
| **Q78** probes and P2; implicit review | In part | Evidence for implicit protection is weak and uncontrolled where read (G10). The systems with data keep explicit, system-chosen assessments (G9, G10). Whether those are "ordinary work" is an owner ruling; the evidence favours option (c), probes where nothing later touches the unit. |
| **Q93** who judges a typed proof | In part; mainly #12 | Ordering items are reliably rule-checked but measure "rebuild", not "produce" (G17); live questioning is the traditional judge, untested in detection and only moderately reliable unstructured (G16); scaffolding needs language understanding (section 4). For the profile: record the judging method with every entry and treat one judged episode as weak evidence. |
| **Q94** when the judgement cannot be trusted | In part; mainly #12 | Judges were calibrated against each other before marking alone, on a rubric stripped of judgement [Poulsen2023a]; medicine needed 6–10 cases or examiners for .80 (G16). For the profile: "unjudged" is a state, and an unforeseen correct proof needs a qualified judge (G16). |
| **Q95** recognising techniques in a typed proof | Does not bear; #12 | Nothing found tests technique recognition. Slot-based rubrics catch a missing step only for techniques whose slots are fixed in advance [Poulsen2023a]; the oral tradition asks about the collapsed step (G16). |
| **Q108** an outside criterion | In part | Four kinds of criterion are used, each with a known failure (G18). A defensible pair: delayed, unaided performance on fresh items from unused task families, and blind, pooled expert judgement of sampled learners' work (section 3.1). Not found: any outside validation of a learner model for proof-based mathematics. |

### 5.2 The other questions

| Q | Verdict | Note |
|---|---|---|
| Q05 layer beneath the library | Does not bear | — |
| Q07 tempting false statements | Does not bear | — |
| Q08 what one example is | Does not bear | — |
| Q11 records when units move | In part | Keep raw attempts tagged finely and recompute entries, as tutor-log repositories do (G7) |
| Q23 choosing the property is part of a technique | Does not bear | — |
| Q27 definition- and conjecture-making moves | In part; #13 | Recognition and ordering forms are cheap to mark; transfer to production shown for school algebra, not for proofs; "recognition in place of production" is a real risk (G17) |
| Q28 "by the usual argument" | In part; #12 | The oral answer is to ask about the collapsed step; it rests on interviews (G16) |
| Q29 "leaning on" a technique | Does not bear | — |
| Q33 connections first-class | In part | No existing measure checks a stated reason; Archē must design it if wanted (G15) |
| Q34 types of connection | Does not bear | — |
| Q35 "illuminates" | In part | Only option (d), asking the learner, is touched, and it records a self-judgement that moves non-specifically (G12) |
| Q39 trust and debt | Does not bear | — |
| Q40 what a learner sees out of reach | Does not bear | — |
| Q43 near-neighbour facts beyond reach | Does not bear | — |
| Q46 hours before learners | In part | Time per problem changed with the order of problems, so hours fitted under one order failed under another (G11); hours come only from logs after use [Cosyn2021] |
| Q47 measure for "simpler" | Does not bear | — |
| Q52 results to find oneself | Does not bear | One practitioner warns that pupils who felt they found limit theory themselves were "led by small steps" [Neretin2021]: "found it" needs defining |
| Q53 thickening against extending | Does not bear | — |
| Q61 worked example of a proof | Does not bear; #13 | — |
| Q68 spending unseen instances | Does not bear; #13 | Section 3.3 adds that few task families per unit limit any one-unit claim |
| Q69 "where else" against unprompted selection | In part; #13 | A topical sheet is "itself a strong hint" [KovaldjiKanelBelov2015]; sorting by principle could measure without hidden instances (abstract only) (G15, G16) |
| Q70 key of "does not apply" | Does not bear; #13 | — |
| Q71 trusting variants and keys | In part; #13 | A second solver catches authoring errors in ordering items [PoulsenHerman2022] |
| Q72 proof unit and exercise | Does not bear; #13 | — |
| Q73 when an exercise is in reach | Does not bear; #13 | — |
| Q74 faded worked examples | Does not bear; #13 | — |
| Q75 key of an ordering item | Answers | Accept every order the proof's dependency graph allows, keep cases contiguous, have a second person solve it; another proof route is another item [PoulsenHerman2022] (G17) |
| Q76 typed formula or set | Does not bear; #13 | Judge-free items in the sources avoided free entry; no comparison of methods found (G17) |
| Q79 grain of an entry; rule for "held" | In part | Grain is found from data and differs from designers' (G7); a counting rule does about as well as a model, and the threshold and admitted evidence matter most (G5); "two" is far too few for more than a dated record (G2) |
| Q80 does the profile say "understands" | In part | Narrower claims are more solid; "understood in form F by proof P" only as a summary of records and levels; the definition is an owner ruling (G1, section 3.2) |
| Q81 what the learner sees of the profile | In part | Showing alone did not change self-assessment or learning; scoreboard risk not found studied (G14) |
| Q82 what is protected for a proof | Does not bear | No source studies forgetting of proofs or regenerability (G8) |
| Q83 entry into the protected set | In part | Systems add provisionally and confirm later; "held" is temporary (G5, G9); nothing on proofs |
| Q84 how old evidence fades | In part | Decay models exist for words over weeks and months only; show the age of the evidence (G8) |
| Q85 size of the entrance examination | In part | About 30 adaptive questions placed learners on 314 narrow items, with a structure refined on large data; neither size nor accuracy carries over; infer downward only (G9) |
| Q86 practice and measurement one stream | In part | Cue level and method shape performance (methods converged at .42) and in-sitting success over-predicts later success, so cued attempts are weak evidence and must be marked (G2, G4, G16) |
| Q87 which target takes a failure | In part | No universal solution; conjunctive, compensatory and weakest-skill rules exist [Pelanek2017]; ALEKS lowers states only mildly after a wrong answer [Cosyn2021]; nothing on proofs |
| Q88 another route and technique choice | Does not bear | A missing observation is evidence only if the task made the route its target (our own inference from Mislevy2004) |
| Q89 a proof of a narrower claim | Does not bear | — |
| Q90 self-assessed items beyond "reported" | Answers in part | Option (b): self-assessment measures the learner's calibration, not knowledge; self-marking over-credits by about 20 points (G12, G13) |
| Q91 time and hints as evidence | In part | Store time, use it pooled for difficulty and gaming, not as mastery evidence (G17); hints not quantified in any source |
| Q92 telling a learner of a correction | Does not bear | — |
| Q98 what a passing Lean item shows | Does not bear; #12 | — |
| Q109 enough learners | In part | Every fitted estimator needs pooled data; stated rules come close; pooling is not a comparison under P1 (our own inference; owner to rule) (G6) |
| Q111 well-foundedness of reach | Does not bear | — |
| Q113 near-neighbour relation | Does not bear | Sorting tasks show what novices group by surface (abstract only) and could collect confusions (G15) |
| Q115 notions at several generalities | Does not bear | — |
| Q116 which omissions are gaps | Does not bear; #12 | — |
| Q117 default work on a new proof | Does not bear; #13 | — |
| Q119 false beliefs as entries | In part | Concept inventories build wrong options from learners' own wrong answers [Melhuish2015, abstract only]; whether each wrong option signals one belief, and whether recording beliefs helps, not found |
| Q120 an exercise as a thing of its own | Does not bear; #13 | Evidence-centred design treats tasks as families written to produce evidence for named claims [Mislevy2004], which leans towards option (b) |
| Q125 completeness of "to read" lists | Does not bear | — |
| Q126 recourse when a correct answer is rejected | Does not bear; #12 | The profile can hold "unjudged" with the judging method recorded (section 3.2) |
| Q128 anything beyond knowledge in the profile | Does not bear | — |
| Q142 facets per kind of unit | In part | Facets are chosen for the engine's purpose, not read off existing items (G3); a facet gets its own number only if well sampled and distinct (G2); a seven-part model of proof comprehension exists [MejiaRamos2012, known through Davies2020] |
| Q143 the judging method as a dimension | Answers in part | Record it with every entry: methods converged at only .42, and evidence rules are a separate layer in evidence-centred design (G2, G3); the words are an owner ruling |
| Q144 recording reading and being shown | Does not bear | Our own inference: log exposure separately from evidence of knowing |
| Q145 learning met outside Archē | In part | Broad self-reports correlate about .29 with performance; uploads record exposure, not knowledge (G12) |
| Q147 what the learner is shown after an answer | In part; #13 | In the ordering trials, the first wrong line, three tries, then the solution; misconception feedback gave no significant gain [Poulsen2023a; Poulsen2023b] |
| Q149 a held prerequisite found not held | In part | ALEKS removes the item from the state, which changes what is offered next, and relearning is fast-tracked [Cosyn2021] |
| Q154 lesson computed once or piece by piece | Does not bear | — |
| Q155 technique pages and their parts | Does not bear | — |
| Q159 commentary on proofs | Does not bear; #13 | — |
| Q160 which way a judge should err | Does not bear; #12 | For the profile: one judged episode is weak evidence either way (G16) |
| Q163 may a review repeat an item | In part | ALEKS shows a different instance of equal difficulty each time; vocabulary systems repeat; nothing tests whether a repeated success shows recall of the answer or of the mathematics (G8, G9) |

## 6. What the evidence says about each hypothesis

Only hypotheses this report bears on are listed. "Against" means evidence goes against the hypothesis as written or as commonly read.

| Hypothesis | Verdict here | Findings |
|---|---|---|
| H1 what understanding is | Unchanged; the "produce" and "why" parts are the hardest to observe without a judge, and narrower judged products correlate modestly with broader tests | G1, G17, G18 |
| H15 unlock rule | Sharpened: "statement fully intelligible" cannot be self-judged; it needs checked items | G12 |
| H17 progress on connections | Against, as a record built from direct link-level measures; it must rest on work on tasks needing both units, and a number per connection needs many items | G2, G15 |
| H21 uploads as evidence | Sharpened: an upload is evidence of exposure, not of knowledge | G12 |
| H22 faithful profile with stated confidence | Partly against: the self-report start is weak evidence; "stated confidence" as a calibrated number is unattainable early for one learner; a faithful picture is defensible as dated records and ordered levels with "no evidence" explicit | G1–G6, G12, G13 |
| H23 one engine | Sharpened: rules from theory, not a learned policy; its first task rests on the weakest link (retention) | G1, G8, G11 |
| P1 nothing compares learners | Strained: progress tests, comparative judgement and many learner-model displays compare learners; pooled estimation need not | G6, G10, G14, G18 |
| P2 profile from ordinary work | Strained: the systems with data rely on system-chosen assessments; ordinary work gives few varied items per unit | G2, G9, G10 |
| P3 no live AI in a sitting | Strained for "produce" and "why": the adaptive questioner that is said to catch gaps is what P3 removes | G16, section 4 |
| P5 one thing of one kind | Not against as library design; against the library unit being the measurement unit | G7 |

## 7. What was left out, and follow-ups

Left out, by choice or for lack of access:

- **Cognitive diagnostic models** (models that classify which of a set of skills or misconceptions a learner holds) and misconception-signalling wrong options: not searched; bears on Q119.
- **Computerized adaptive testing** beyond ALEKS; deep and neural knowledge tracing in primary sources; memory models (ACT-R, DASH, MCM) in primary sources.
- **Calibration of probabilistic forecasts** (Brier scores, reliability diagrams) as a check on stated confidence: not searched.
- **Fairness of population-fitted learner models** across groups, relevant to a rare audience (seen as a snippet).
- **Open and negotiated learner models** that let learners contest the profile; two outcome papers unread.
- **Representation-conversion exercises** (Duval, Ainsworth): frameworks not read; only Kellman's matching module stands in.
- **Peer and overnight batch judging** (Q93 option (d)): not searched.
- **Judging written proofs and exercise design as such**: tickets #12 and #13.

Proposed follow-ups, each aimed at one field:

1. **Retention of proofs and techniques (A, with G).** The weakest link of the H22 argument. Search the memory literature for long-term retention of complex, regenerable material, and obtain Bahrick and Hall 1991.
2. **A G-study on proof material (G, for a prototype).** Section 3.3's one-unit rule needs inputs from adults working on proofs; design the smallest study that would estimate the person-by-task and person-by-occasion components for one cluster.
3. **Does follow-up questioning detect more? (G with #12 and #33).** No study was found; specify a test (question learners whose typed proofs were judged correct) for a prototype.
4. **Calibration on proof items (G or B).** Fetch the one dissertation found (Preheim 2023) and search for relative and absolute accuracy of judgements about proofs.
5. **Cognitive diagnostic models for false beliefs (G).** For Q119.

## 8. Objections and answers

*To be written after the attack.*

## 9. Sources and how each was read

"Carries" marks a source that a finding rests on. A flag asks the owner to fetch a source that matters and could not be read.

### 9.1 Learner models and estimation

| Key | Source | How read | Carries | Flag |
|---|---|---|---|---|
| DAB2019 | Doroudi, Aleven, Brunskill (2019). Where's the reward? A review of reinforcement learning for instructional sequencing. Int. J. AI in Education 29. <https://link.springer.com/content/pdf/10.1007/s40593-019-00187-x.pdf> | read in full (body, appendices A and B) | G6, G11 | |
| Pelanek2017 | Pelánek (2017). Bayesian knowledge tracing, logistic models, and beyond: an overview of learner modeling techniques. UMUAI 27. Preprint <https://www.fi.muni.cz/~xpelanek/publications/umuai-overview.pdf> | read in full | G4, G7, G8 | |
| PelanekRihak2018 | Pelánek, Řihák (2018). Analysis and design of mastery learning criteria. New Review of Hypermedia and Multimedia. Preprint <http://www.fi.muni.cz/~xpelanek/publications/nrhm-mastery.pdf> | read in full | G5, G6 | |
| Kelly2015 | Kelly, Wang, Thompson, Heffernan (2015). Defining mastery: knowledge tracing versus N-consecutive correct responses. EDM 2015 poster. <https://www.educationaldatamining.org/EDM2015/proceedings/poster630-631.pdf> | read in full (two pages) | G5 | |
| SettlesMeeder2016 | Settles, Meeder (2016). A trainable spaced repetition model for language learning. ACL 2016. <https://aclanthology.org/P16-1174.pdf> | read in full | G6, G8 | |
| DoroudiBrunskill2017 | Doroudi, Brunskill (2017). The misidentified identifiability problem of Bayesian knowledge tracing. EDM 2017. <https://files.eric.ed.gov/fulltext/ED596611.pdf> | read in full | G4 | |
| KMS2012 | Koedinger, McLaughlin, Stamper (2012). Automated student model improvement. EDM 2012. <http://educationaldatamining.org/EDM2012/uploads/procs/Full_Papers/edm2012_full_10.pdf> | read in full | G6, G7 | |
| Cosyn2021 | Cosyn, Uzun, Doble, Matayoshi (2021). A practical perspective on knowledge space theory: ALEKS and its data. Preprint. <https://www.mheducation.com/content/dam/mhe/research/prek-12/essa-tier-4/aleks-practical-perspective-knowledge-space-theory.pdf> | read in full | G6, G8, G9, G10 | |
| MathAcademyWay | Skycak and others. The Math Academy Way (working draft). Maker's account. <https://www.justinmath.com/files/the-math-academy-way.pdf> | read in part (pp. 77–79, 257–258, found by keyword) | G10 | |
| Matayoshi2020 | Matayoshi, Uzun, Cosyn (2020). Studying retrieval practice in an intelligent tutoring system. L@S 2020. <https://doi.org/10.1145/3386527.3405927> | abstract only (publisher refused) | G10 | Fetch: the strongest candidate evidence for implicit review (Q78) |
| BahrickHall1991 | Bahrick, Hall (1991). Lifetime maintenance of high school mathematics content. J. Exp. Psych.: General 120. <https://doi.org/10.1037/0096-3445.120.1.20> | search snippet only | not relied on | Fetch: the one decades-long field study of retained mathematics (Q84, Q78) |
| Koedinger2013 | Koedinger, Stamper, McLaughlin, Nixon (2013). Using data-driven discovery of better student models to improve student learning. AIED 2013. <https://doi.org/10.1007/978-3-642-39112-5_43> | known only from Pelanek2017's account | not relied on | Fetch: whether a re-cut grain improves learning (G7) |
| Lindsey2014 | Lindsey, Shroyer, Pashler, Mozer (2014). Improving students' long-term knowledge retention through personalized review. Psychological Science 25. <https://doi.org/10.1177/0956797613504302> | abstract only | not relied on | |
| BeckChang2007 | Beck, Chang (2007). Identifiability: a fundamental problem of student modeling. User Modeling 2007. | known only from DoroudiBrunskill2017 and Pelanek2017 | not relied on | |

### 9.2 Validity and sampling

| Key | Source | How read | Carries | Flag |
|---|---|---|---|---|
| Kane1990 | Kane (1990). An argument-based approach to validation. ACT Research Report 90-13. <https://files.eric.ed.gov/fulltext/ED336428.pdf> | read in full | G1, 3.1, 3.2 | |
| Kane2013 | Kane (2013). Validating the interpretations and uses of test scores. J. Educ. Measurement 50(1). <https://doi.org/10.1111/jedm.12000> | abstract only | not relied on beyond Kane1990 | Fetch: the current statement of the framework |
| Cook2015 | Cook, Brydges, Ginsburg, Hatala (2015). A contemporary approach to validity arguments: a practical guide to Kane's framework. Medical Education 49(6). <https://doi.org/10.1111/medu.12678> | abstract only | G1 (the names of the four inferences) | |
| Mislevy2004 | Mislevy, Almond, Lukas (2004). A brief introduction to evidence-centered design. CSE Report 632 (the CRESST release of ETS RR-03-16). <https://files.eric.ed.gov/fulltext/ED483399.pdf> | read in full (appendices skimmed or not read) | G3, G6, 3.2 | |
| Michell2008 | Michell (2008). Is psychometrics pathological science? Measurement 6. <https://errorstatistics.com/wp-content/uploads/2018/03/michell-2008-is-psychometrics-pathological-science.pdf> | read in full | G3, 3.2 | |
| BorsboomMellenbergh2004 | Borsboom, Mellenbergh (2004). Why psychometrics is not pathological: a comment on Michell. Theory and Psychology 14(1). <https://doi.org/10.1177/0959354304040200> | abstract only | G3 | Fetch: the reply's argument is known from its abstract only |
| BMvH2004 | Borsboom, Mellenbergh, van Heerden (2004). The concept of validity. Psychological Review 111(4). <https://doi.org/10.1037/0033-295X.111.4.1061> | abstract only | G3 | |
| Shavelson1993 | Shavelson, Baxter, Gao (1993). Sampling variability of performance assessments. CSE Technical Report 361. <https://cresst.org/wp-content/uploads/TECH361.pdf> | read in full (two figures did not extract) | G2, G18, 3.1, 3.3 | |
| Huebner2019 | Huebner, Lucht (2019). Generalizability theory in R. Practical Assessment, Research and Evaluation 24(5). <https://files.eric.ed.gov/fulltext/EJ1222666.pdf> | read in part (pp. 2–4, formulas) | 3.3 | |
| Brennan2001 | Brennan (2001). Generalizability theory. Springer. | known only from Huebner2019 and Shavelson1993 | not relied on | |
| Norman2006 | Norman, Bordage, Page, Keane (2006). How specific is case specificity? Medical Education 40(7). <https://doi.org/10.1111/j.1365-2929.2006.02511.x> | abstract only | G2, 3.3 | |
| Sinharay2010rr | Sinharay (2010). When can subscores be expected to have added value? ETS RR-10-16 (report version of J. Educ. Measurement 47(2)). <https://files.eric.ed.gov/fulltext/ED523969.pdf> | read in full (appendix in part) | G2, G3, 3.3 | |
| Tio2016 | Tio and others (2016). The progress test of medicine: the Dutch experience. Perspectives on Medical Education 5. <https://doi.org/10.1007/s40037-015-0237-1> | read in full | G10, 3.2 | |
| Wrigley2012 | Wrigley, van der Vleuten, Freeman, Muijtjens (2012). A systemic framework for the progress test. AMEE Guide 71. <https://doi.org/10.3109/0142159X.2012.704437> | abstract only | not relied on | |
| Schuetze2025 | Schuetze, Yan, Carvalho. Capturing session-to-session dynamics of learning and forgetting: testing the limits of knowledge tracing models. Preprint. <https://osf.io/yu8tr/download> | read in full | G1, G4, G8, G18, 3.1 | |
| JonesInglis2015 | Jones, Inglis (2015). The problem of assessing problem solving: can comparative judgement help? Educational Studies in Mathematics 89. Accepted manuscript <https://ndownloader.figshare.com/files/16978610> | read in full | G18 | |
| Davies2020 | Davies, Alcock, Jones (2020). Comparative judgement, proof summaries and proof comprehension. Educational Studies in Mathematics 105. <https://discovery.ucl.ac.uk/id/eprint/10118849/1/Davies2020_Article_ComparativeJudgementProofSumma.pdf> | read in full | G18, 3.1 | |
| MejiaRamos2012 | Mejía-Ramos and others (2012). An assessment model for proof comprehension in undergraduate mathematics. Educational Studies in Mathematics 79. | known only from Davies2020's account | Q142 note only | |
| Melhuish2015 | Melhuish (2015). The design and validation of a group theory concept inventory. PhD thesis, Portland State University. | abstract only | Q119 note only | |

### 9.3 The learner's own judgement, and connections

| Key | Source | How read | Carries | Flag |
|---|---|---|---|---|
| Yang2023 | Yang, Zhao, Yuan, Luo, Shanks (2023). Mind the gap between comprehension and metacomprehension: meta-analysis of metacomprehension accuracy and intervention effectiveness. Author manuscript <https://discovery.ucl.ac.uk/10150804/2/Shanks_Mind%20the%20Gap%20Between%20Comprehension%20and%20Metacomprehension_AAM.pdf> | read in full | G12 | |
| Meyers2023 | Meyers, Gretton, Budge, Fugelsang, Koehler (2023). Broad effects of shallow understanding: explaining an unrelated phenomenon exposes the illusion of explanatory depth. Judgment and Decision Making 18. <https://doi.org/10.1017/jdm.2023.24> | read in full | G12 | |
| RozenblitKeil2002 | Rozenblit, Keil (2002). The misunderstood limits of folk science: an illusion of explanatory depth. Cognitive Science 26(5). | abstract only | not relied on beyond Meyers2023 | |
| Froese2024 | Froese, Roelle (2024). How to support self-assessment through standards in dissimilar-solution-tasks. Learning and Instruction 94. <https://hss-opus.ub.ruhr-uni-bochum.de/opus4/files/13667/FroeseLinda24082024.pdf> | read in full | G13 | |
| BeumannWegner2018 | Beumann, Wegner (2018). An outlook on self-assessment of homework assignments in higher mathematics education. Int. J. STEM Education. <https://arxiv.org/pdf/1707.05688> | read in full | G12 | |
| ZellKrizan2014 | Zell, Krizan (2014). Do people have insight into their abilities? A metasynthesis. Perspectives on Psychological Science 9(2). <https://doi.org/10.1177/1745691613518075> | abstract only (open copy behind a bot challenge) | G12 | Fetch: the ticket's named starting point; needed to confirm moderators |
| Preheim2023diss | Preheim (2023). Accuracy indices for measuring the alignment of student metacognition in undergraduate mathematics education. Dissertation; ERIC ED635373. | abstract only | G12 (absence statement) | Fetch: the only candidate found for calibration on proof items |
| Preheim2023 | Preheim, Dorfmeister, Snow (2023). Assessing confidence and certainty of students in an undergraduate linear algebra course. J. STEM Education Research. | abstract only | not relied on | |
| Hodds2014 | Hodds (2014). Improving proof comprehension in undergraduate mathematics. PhD thesis, Loughborough. | read in part (keyword search only) | G12 (absence statement) | |
| Long2013 | Long, Aleven (2013). Skill diaries: improve student learning in an intelligent tutoring system with periodic self-assessment. AIED 2013. <https://www.cs.cmu.edu/~ylong/papers/SkillDiaries.pdf> | read in full | G14 | |
| Bodily2018 | Bodily and others (2018). Open learner models and learning analytics dashboards: a systematic review. LAK 2018. | read in full (submission version) | G14 | |
| MitrovicMartin2007 | Mitrovic, Martin (2007). Evaluating the effect of open student models on self-assessment. IJAIED 17(2). | not read (blocked) | not relied on | Fetch: outcome evidence for Q81 |
| LongAleven2017 | Long, Aleven (2017). Enhancing learning outcomes through self-regulated learning support with an open learner model. UMUAI 27. <https://doi.org/10.1007/s11257-016-9186-6> | not read | not relied on | Fetch: outcome evidence for Q81 |
| Trumpower2010 | Trumpower, Sharara, Goldsmith (2010). Specificity of structural assessment of knowledge. J. Technology, Learning, and Assessment 8(5). <https://ejournals.bc.edu/ojs/index.php/jtla/article/viewFile/1624/1468> | read in full | G15 | |
| Jeong2021 | Jeong, Evans (2021). Embedding concept mapping into university mathematics: comparison and validation of marking rubrics. Delta 2021. <https://auckland.figshare.com/articles/conference_contribution/Embedding_concept_mapping_into_university_mathematics_comparison_and_validation_of_marking_rubrics/20330460> | read in full | G15 | |
| EvansJeong2023 | Evans, Jeong (2023). Concept maps as assessment for learning in university mathematics. Educational Studies in Mathematics 113. <https://link.springer.com/content/pdf/10.1007/s10649-023-10209-0.pdf> | abstract only | G15 | Fetch: the main university-mathematics concept-map study |
| SchoenfeldHerrmann1982 | Schoenfeld, Herrmann (1982). Problem perception and knowledge structure in expert and novice mathematical problem solvers. J. Exp. Psych.: Learning, Memory, and Cognition 8(5). | abstract only | G15, G17 | |
| Chi1981 | Chi, Feltovich, Glaser (1981). Categorization and representation of physics problems by experts and novices. Cognitive Science 5(2). | abstract only | G15 | |
| RuizPrimoShavelson1996 | Ruiz-Primo, Shavelson (1996). Problems and issues in the use of concept maps in science assessment. J. Research in Science Teaching 33(6). | abstract only | not relied on | |

### 9.4 Questioning, and forms that need no judge

| Key | Source | How read | Carries | Flag |
|---|---|---|---|---|
| Iannone2020 | Iannone, Czichowsky, Ruf (2020). The impact of high stakes oral performance assessment on students' approaches to learning. Educational Studies in Mathematics 103. <https://researchonline.lse.ac.uk/id/eprint/103050/4/Iannone2020_Article_TheImpactOfHighStakesOralPerfo.pdf> | read in full | G16 | |
| IannoneSimpson2015 | Iannone, Simpson (2015). Students' views of oral performance assessment in mathematics. Assessment and Evaluation in Higher Education. <https://ueaeprints.uea.ac.uk/id/eprint/50251/1/Iannone_Simpson_2014_PURE.pdf> | read in full | G16 | |
| IannoneVondrova2024 | Iannone, Vondrová (2024). The novelty effect on assessment interventions. Int. J. Science and Mathematics Education. | read in part (introduction; keyword search) | G16 | |
| IannoneSimpson2012 | Iannone, Simpson (2012). Oral assessment in mathematics: implementation and outcomes. Teaching Mathematics and its Applications 31(4). | abstract only | not relied on | Fetch: the nearest thing to outcome data for orals in mathematics |
| Huxham2012 | Huxham, Campbell, Westwood (2012). Oral versus written assessments: a test of student performance and attitudes. Assessment and Evaluation in Higher Education 37(1). | abstract only | G16 | |
| TorabMiandoab2026 | Torab-Miandoab and others (2026). Structured approaches to improving outcomes of oral exam in medical and paramedical education: a systematic review. PLOS ONE. | read in part (abstract, outcomes, limitations) | G16 | |
| KovaldjiKanelBelov2015 | Kovaldji, Kanel-Belov (2015). Lessons in mathematics: sheets and dialogue (in Russian). arXiv:1502.01893 | read in part | G16, 4 | |
| Neretin2021 | Neretin (2021). Nikolay Konstantinov and the Konstantinov system (in Russian). arXiv:2110.03621 | read in part | G16, 4 | |
| Davidovich2008 | Davidovich, Pushkar, Chekanov (2008). Mathematical analysis in school 57 (in Russian). MCCME. | known only from the scouting report's account | not relied on | |
| Chi2001 | Chi, Siler, Jeong, Yamauchi, Hausmann (2001). Learning from human tutoring. Cognitive Science 25. <https://education.asu.edu/sites/default/files/lcl/image3_2.pdf> | read in part (participants, procedure of study 2, reflection, general discussion) | 4 | |
| VanLehn2011 | VanLehn (2011). The relative effectiveness of human tutoring, intelligent tutoring systems, and other tutoring systems. Educational Psychologist 46(4). <https://doi.org/10.1080/00461520.2011.611369> | abstract only | 4 | Fetch: the main comparison behind section 4 |
| Kellman2010 | Kellman, Massey, Son (2010). Perceptual learning modules in mathematics. Topics in Cognitive Science 2(2). PMC author manuscript. | read in full | G17 | |
| Rau2015 | Rau (2015). Enhancing undergraduate chemistry learning by helping students make connections among multiple graphical representations. Chemistry Education Research and Practice. | abstract only (download refused) | not relied on | Fetch: the ticket asks for it in full |
| Pelanek2024 | Pelánek (2024). Leveraging response times in learning environments: opportunities and challenges. UMUAI 34. | read in full | G17 | |
| Poulsen2023a | Poulsen, Gertner, Cosman, West, Herman (2023). Efficiency of learning from Proof Blocks versus writing proofs. SIGCSE 2023. arXiv:2211.09609 | read in full | G17, 3.1 | |
| Poulsen2023b | Poulsen, Chen, Gertner, Cosman, West, Herman (2023). Measuring the impact of distractors on student learning gains while using Proof Blocks. arXiv:2311.00792 (anonymised draft) | read in full | G17, 3.1 | |
| Poulsen2024 | Poulsen and others (2024). Disentangling the learning gains from reading a book chapter and completing Proof Blocks problems. SIGCSE 2024. | abstract only | G17 | |
| Poulsen2021 | Poulsen, Viswanathan, Herman, West (2021). Evaluating Proof Blocks problems as exam questions. ICER 2021. | abstract only | not relied on | |
| PoulsenHerman2022 | Poulsen, Viswanathan, Herman, West (2022). Proof Blocks: autogradable scaffolding activities for learning to write proofs. ITiCSE 2022. arXiv:2106.11032 | read in full | G17, Q75 | |
| Ericson2017 | Ericson, Margulieux, Rick (2017). Solving Parsons problems versus fixing and writing code. Koli Calling 2017. | abstract only | G17 | |
| Ericson2018 | Ericson, Foley, Rick (2018). Evaluating the efficiency and effectiveness of adaptive Parsons problems. ICER 2018. | abstract only | G17 | |
| Harms2016 | Harms, Chen, Kelleher (2016). Distractors in Parsons problems decrease learning efficiency for young novice programmers. ICER 2016. | abstract only | G17 | |
| Denny2008 | Denny, Luxton-Reilly, Simon (2008). Evaluating a new exam question: Parsons problems. ICER 2008. | abstract only | not relied on | |
| Du2020 | Du, Luxton-Reilly, Denny (2020). A review of research on Parsons problems. ACE 2020. | abstract only | G17 | |
| Duval2006 | Duval (2006). A cognitive analysis of problems of comprehension in a learning of mathematics. Educational Studies in Mathematics 61. | not read | not relied on | |
| Ainsworth2006 | Ainsworth (2006). DeFT: a conceptual framework for considering learning with multiple representations. Learning and Instruction 16(3). | not read | not relied on | |

### 9.5 Controlled studies of scrambled-line tasks

The ticket asks, for each study, whether learning was measured and who was studied.

| Study | Read | Design | Who | Learning measured? | Result |
|---|---|---|---|---|---|
| Poulsen2023a | in full | Randomised, three arms (ordering, writing, mix), after notes; no no-activity control | 332 first-year computing students in discrete mathematics, one US university | Yes: the same two written induction proofs before, during and a week after, on a rubric (agreement α .82) | No difference; ordering about four times faster |
| Poulsen2023b | in full | Randomised, three arms (off-topic ordering, ordering, ordering with distractors), after a chapter | 201 analysed of 253 | Yes: same two proofs; rubric α .88 | All improved; on-topic arms not significantly above off-topic (p = .348, .114) |
| Poulsen2024 | abstract | Randomised: reading, ordering, both | not stated | Yes (details not in abstract) | Ordering alone gained least; reading plus ordering marginally above reading |
| Poulsen2021 | abstract | Exam data (measurement, not learning) | hundreds in one discrete mathematics course | No | "About as much information about student knowledge" as written proofs |
| Ericson2017 | abstract | Parsons with distractors against fixing and writing code | not stated | Yes, with retention a week later | Parsons faster; no difference in learning |
| Ericson2018 | abstract | Adaptive against non-adaptive Parsons against writing | not stated | Yes | Adaptive "more efficient, but just as effective" |
| Harms2016 | abstract | Parsons with and without distractors | young novice programmers | Yes, a transfer task | No transfer difference; distractors cost time and success |
| Denny2008 | abstract | Exam correlation and interviews | introductory programming students | No | Parsons scores correlated with code writing |
| Du2020 | abstract | Review | introductory programming | n/a | Effectiveness "uncertain due to a lack of replicated research" |

## 10. How this report was made

**Run.** One session, on 30 November 2026. The plan was pushed first. A sweep workflow (run wf_7e0511ef-fe0) ran four agents at once, one per cluster of section 1.1, each searching, downloading and reading its sources and checking every quoted number against the extracted text. The main session read their results, re-checked the generalizability table and recomputed section 3.3's projections, and wrote this draft. The attack and the corrections are recorded in section 8.

**Searching.** The agents searched mainly through the OpenAlex, arXiv, ERIC and Crossref indexes and downloaded papers directly, using 11 web searches in all. No search was refused. Many downloads were refused by publishers or bot challenges (Springer, ACM, Wiley, the Royal Society of Chemistry, PubMed Central, CORE, two university repositories); one agent's retry with browser-like headers, and another's download of an author version, were refused by the session's permission rules and not repeated. The flagged sources in section 9 are the ones that mattered.

**Limits.** No learner or mathematician took part. Every number about people comes from other populations. Findings rest on one agent's reading of each source, re-checked against the text by that agent; the attack in section 8 is the second check.
